import OMAStatements.S_oeis_a240239

-- Problem: oeis-a240239 (A240239: a(n) never ends with the digit 5)
-- Credit: @davidiach

/-!
Let `p` be prime and `q` a prime divisor of `Fibonacci p` with `q = 2kp ± 1`.
We show `k % 10 ≠ 5`.

Suppose `k = 10j + 5`.  Then `q ≡ ±1 (mod 5)`, so `5` is a square modulo `q` (quadratic
reciprocity): `s ^ 2 = 5` in `ZMod q`.  Put `a = (1 + s) / 2`, `b = (1 - s) / 2`, so that
`a + b = 1`, `a * b = -1` and `s * Fibonacci n = a ^ n - b ^ n` (Binet).  From `q ∣ Fibonacci p`
we get `a ^ p = b ^ p`, hence `a ^ (2p) = (a * b) ^ p = -1` (`p` is odd), and therefore
`a ^ (2kp) = (-1) ^ k = -1` because `k` is odd.

* If `q = 2kp + 1`, Fermat gives `a ^ (q - 1) = 1`, so `-1 = 1` in `ZMod q`, impossible for odd `q`.
* If `q = 2kp - 1`, Fermat gives `a ^ 2 = a ^ (q + 1) = -1`; with `a ^ 2 = a + 1` this forces
  `a = -2` and `5 = 0` in `ZMod q`, so `q = 5`, which is not of the form `2kp - 1` with `5 ∣ k`.
-/

namespace OMA.P_oeis_a240239

open OMA.S_oeis_a240239

lemma binet {R : Type*} [CommRing R] (s a b : R) (hab : a + b = 1) (hmul : a * b = -1)
    (hs : a - b = s) : ∀ n : ℕ, s * (Nat.fib n : R) = a ^ n - b ^ n ∧
      s * (Nat.fib (n + 1) : R) = a ^ (n + 1) - b ^ (n + 1) := by
  have ha : a ^ 2 = a + 1 := by linear_combination a * hab - hmul
  have hb : b ^ 2 = b + 1 := by linear_combination b * hab - hmul
  intro n
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    rw [Nat.fib_add_two]
    push_cast
    linear_combination h0 + h1 - a ^ n * ha + b ^ n * hb

lemma isSquare_four : IsSquare ((4 : ℕ) : ZMod 5) := ⟨2, by decide⟩

lemma key (q p k : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ Nat.fib p)
    (hform : q = 2 * k * p + 1 ∨ q = 2 * k * p - 1) (hk : k % 10 = 5) : False := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h1 : q ∣ 1 := by simpa using hdvd
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨j, rfl⟩ : ∃ j, k = 10 * j + 5 := ⟨k / 10, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (2 * j + 1) * p := ⟨_, rfl⟩
  have h2kp : 2 * (10 * j + 5) * p = 10 * t := by rw [ht]; ring
  rw [h2kp] at hform
  have hq2 : q ≠ 2 := by rcases hform with h | h <;> omega
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hsq : IsSquare ((5 : ℕ) : ZMod q) := by
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by norm_num : 5 % 4 = 1) hq2]
    rcases hform with h | h
    · have h1 : (q : ZMod 5) = ((1 : ℕ) : ZMod 5) :=
        (ZMod.natCast_eq_natCast_iff' q 1 5).2 (by omega)
      rw [h1]
      exact ⟨1, by simp⟩
    · have hq' := hq.two_le
      have h4 : (q : ZMod 5) = ((4 : ℕ) : ZMod 5) :=
        (ZMod.natCast_eq_natCast_iff' q 4 5).2 (by omega)
      rw [h4]
      exact isSquare_four
  obtain ⟨s, hs⟩ := hsq
  have hs5 : s * s = 5 := by rw [← hs]; norm_num
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hq.two_le
    omega
  obtain ⟨a, ha⟩ : ∃ a : ZMod q, a = (1 + s) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ZMod q, b = (1 - s) / 2 := ⟨_, rfl⟩
  have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
  have hmul : a * b = -1 := by rw [ha, hb]; field_simp; linear_combination -hs5
  have hsub : a - b = s := by rw [ha, hb]; field_simp; ring
  have hbin := (binet s a b hab hmul hsub p).1
  have hfib : ((Nat.fib p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  rw [hfib, mul_zero] at hbin
  have hpow : a ^ p = b ^ p := sub_eq_zero.mp hbin.symm
  have h2p : a ^ (2 * p) = -1 := by
    calc a ^ (2 * p) = a ^ p * a ^ p := by rw [two_mul, pow_add]
      _ = a ^ p * b ^ p := by rw [hpow]
      _ = (a * b) ^ p := (mul_pow a b p).symm
      _ = -1 := by rw [hmul, hpodd.neg_one_pow]
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact one_ne_zero (neg_eq_zero.mp hmul.symm)
  have hferm : a ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have h10t : a ^ (10 * t) = -1 := by
    have h : 10 * t = 2 * p * (10 * j + 5) := by rw [ht]; ring
    rw [h, pow_mul, h2p]
    exact Odd.neg_one_pow ⟨5 * j + 2, by ring⟩
  rcases hform with h | h
  · have h' : q - 1 = 10 * t := by omega
    rw [h', h10t] at hferm
    apply h2
    linear_combination -hferm
  · have hq' := hq.two_le
    have hq1 : q - 1 + 2 = 10 * t := by omega
    have ha2 : a ^ 2 = -1 := by
      have h' : a ^ (q - 1 + 2) = -1 := by rw [hq1]; exact h10t
      rw [pow_add, hferm, one_mul] at h'
      exact h'
    have ha' : a ^ 2 = a + 1 := by linear_combination a * hab - hmul
    have ha3 : a = -2 := by linear_combination ha2 - ha'
    have h5 : ((5 : ℕ) : ZMod q) = 0 := by
      rw [ha3] at ha2
      push_cast
      linear_combination ha2
    rw [ZMod.natCast_eq_zero_iff] at h5
    have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
    omega

end OMA.P_oeis_a240239

theorem OMA.solution : type_of% @OMA.S_oeis_a240239.main := by
  intro q p k h hform hk
  exact OMA.P_oeis_a240239.key q p k h.1 h.2.2.1 h.2.2.2 hform hk
