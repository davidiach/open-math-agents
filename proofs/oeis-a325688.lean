import OMAStatements.S_oeis_a325688

-- Problem: oeis-a325688 (A325688: generating function and recurrence, conjectured by Colin Barker)
-- Credit: @davidiach

/-!
A325688: compositions `(x, y, z)` of `n` whose consecutive subsequences have distinct sums.

For positive `x, y, z` the condition of the statement is equivalent to
`x ≠ y + z`, `z ≠ x + y` and `(x = z → x = y)`.  The three excluded families are pairwise
disjoint, so the count is

  (number of compositions) - #{x = y + z} - #{z = x + y} - #{x = z ≠ y},

each of which is counted by an explicit bijection.  This gives a closed form for `a n`
(a quadratic polynomial plus terms depending on `n mod 2` and `n mod 3`), from which the
recurrence and the generating function follow.
-/

namespace OMA.P_oeis_a325688

open Finset OMA.S_oeis_a325688

lemma good_iff (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (∀ u ∈ consecutive x y z, ∀ v ∈ consecutive x y z, u.sum = v.sum → u = v) ↔
      (x ≠ y + z ∧ z ≠ x + y ∧ (x = z → x = y)) := by
  simp only [consecutive, List.forall_mem_cons, List.sum_cons, List.sum_nil, List.cons.injEq,
    and_true, add_zero]
  simp
  omega

/-- Positive triples with sum `n`. -/
def T (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t => t.1 + t.2.1 + t.2.2 = n

lemma mem_T {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ T n ↔ 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n := by
  simp only [T, mem_filter, mem_product, mem_Icc]
  omega

lemma a_eq (n : ℕ) : a n = #((T n).filter fun t =>
    ¬ (t.1 = t.2.1 + t.2.2 ∨ t.2.2 = t.1 + t.2.1 ∨ (t.1 = t.2.2 ∧ t.1 ≠ t.2.1))) := by
  unfold a T
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro t ht
  simp only [mem_product, mem_Icc] at ht
  rw [good_iff _ _ _ (by omega) (by omega) (by omega)]
  omega

lemma card_split (n : ℕ) :
    #(T n) = a n + #((T n).filter fun t => t.1 = t.2.1 + t.2.2)
      + #((T n).filter fun t => t.2.2 = t.1 + t.2.1)
      + #((T n).filter fun t => t.1 = t.2.2 ∧ t.1 ≠ t.2.1) := by
  rw [a_eq]
  simp only [card_filter]
  rw [card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [mem_T] at ht
  split_ifs <;> omega

lemma card_T (n : ℕ) : #(T n) * 2 = (n - 1) * (n - 2) := by
  have h : #(T n) = #((range (n - 1)).sigma fun k => range k) := by
    apply card_nbij' (fun t => (⟨t.1 + t.2.1 - 1, t.1 - 1⟩ : (_ : ℕ) × ℕ))
      (fun p => (p.2 + 1, p.1 - p.2, n - 1 - p.1))
    · rintro ⟨x, y, z⟩ ht
      simp only [mem_coe, mem_T, mem_sigma, mem_range] at ht ⊢
      omega
    · rintro ⟨k, j⟩ hp
      simp only [mem_coe, mem_T, mem_sigma, mem_range] at hp ⊢
      omega
    · rintro ⟨x, y, z⟩ ht
      simp only [mem_coe, mem_T] at ht
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨k, j⟩ hp
      simp only [mem_coe, mem_sigma, mem_range] at hp
      simp only [Sigma.mk.injEq, heq_eq_eq]
      omega
  rw [h, card_sigma]
  simp only [card_range]
  rw [sum_range_id_mul_two, Nat.sub_sub]

lemma card_bad1 (n : ℕ) :
    #((T n).filter fun t => t.1 = t.2.1 + t.2.2) = if n % 2 = 0 then n / 2 - 1 else 0 := by
  have h : #((T n).filter fun t => t.1 = t.2.1 + t.2.2)
      = #((Icc 1 (n / 2 - 1)).filter fun _ => n % 2 = 0) := by
    apply card_nbij' (fun t => t.2.1) (fun y => (n / 2, y, n / 2 - y))
    · rintro ⟨x, y, z⟩ ht
      simp only [mem_coe, mem_filter, mem_T, mem_Icc] at ht ⊢
      omega
    · rintro y hy
      simp only [mem_coe, mem_filter, mem_T, mem_Icc] at hy ⊢
      omega
    · rintro ⟨x, y, z⟩ ht
      simp only [mem_coe, mem_filter, mem_T] at ht
      simp only [Prod.mk.injEq, true_and]
      omega
    · rintro y hy
      rfl
  rw [h, filter_const]
  split_ifs <;> simp

lemma card_bad2 (n : ℕ) :
    #((T n).filter fun t => t.2.2 = t.1 + t.2.1) = if n % 2 = 0 then n / 2 - 1 else 0 := by
  have h : #((T n).filter fun t => t.2.2 = t.1 + t.2.1)
      = #((Icc 1 (n / 2 - 1)).filter fun _ => n % 2 = 0) := by
    apply card_nbij' (fun t => t.2.1) (fun y => (n / 2 - y, y, n / 2))
    · rintro ⟨x, y, z⟩ ht
      simp only [mem_coe, mem_filter, mem_T, mem_Icc] at ht ⊢
      omega
    · rintro y hy
      simp only [mem_coe, mem_filter, mem_T, mem_Icc] at hy ⊢
      omega
    · rintro ⟨x, y, z⟩ ht
      simp only [mem_coe, mem_filter, mem_T] at ht
      simp only [Prod.mk.injEq, true_and]
      omega
    · rintro y hy
      rfl
  rw [h, filter_const]
  split_ifs <;> simp

lemma card_bad3 (n : ℕ) :
    #((T n).filter fun t => t.1 = t.2.2 ∧ t.1 ≠ t.2.1)
      = (n - 1) / 2 - (if n % 3 = 0 ∧ 0 < n then 1 else 0) := by
  have h : #((T n).filter fun t => t.1 = t.2.2 ∧ t.1 ≠ t.2.1)
      = #((Icc 1 ((n - 1) / 2)).filter fun x => n ≠ 3 * x) := by
    apply card_nbij' (fun t => t.1) (fun x => (x, n - 2 * x, x))
    · rintro ⟨x, y, z⟩ ht
      simp only [mem_coe, mem_filter, mem_T, mem_Icc] at ht ⊢
      omega
    · rintro x hx
      simp only [mem_coe, mem_filter, mem_T, mem_Icc, true_and] at hx ⊢
      omega
    · rintro ⟨x, y, z⟩ ht
      simp only [mem_coe, mem_filter, mem_T] at ht
      simp only [Prod.mk.injEq, true_and]
      omega
    · rintro x hx
      rfl
  rw [h]
  by_cases h3 : n % 3 = 0 ∧ 0 < n
  · rw [if_pos h3]
    have he : ((Icc 1 ((n - 1) / 2)).filter fun x => n ≠ 3 * x)
        = (Icc 1 ((n - 1) / 2)).erase (n / 3) := by
      ext x
      simp only [mem_filter, mem_erase, mem_Icc]
      omega
    rw [he, card_erase_of_mem (by simp only [mem_Icc]; omega)]
    simp
  · rw [if_neg h3, filter_true_of_mem (fun x hx => by simp only [mem_Icc] at hx; omega)]
    simp

/-- The part of the closed form depending on the parity of `m`. -/
def E (m : ℕ) : ℤ := if m % 2 = 0 then 2 * (m : ℤ) - 4 else 0

/-- The part of the closed form depending on `m mod 3`. -/
def D (m : ℕ) : ℤ := if m % 3 = 0 then 1 else 0

lemma closed (m : ℕ) (hm : 1 ≤ m) :
    2 * (a m : ℤ) = ((m : ℤ) - 1) * ((m : ℤ) - 2) - E m - 2 * (((m - 1) / 2 : ℕ) : ℤ) + 2 * D m := by
  have h1 := card_split m
  have h2 := card_T m
  rw [card_bad1, card_bad2, card_bad3] at h1
  have h2' : (#(T m) : ℤ) * 2 = ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
    have : ((#(T m) * 2 : ℕ) : ℤ) = (((m - 1) * (m - 2) : ℕ) : ℤ) := by rw [h2]
    push_cast at this
    rcases Nat.lt_or_ge m 2 with h | h
    · have hm1 : m = 1 := by omega
      subst hm1
      simpa using this
    · rw [Nat.cast_sub hm, Nat.cast_sub h] at this
      simpa using this
  unfold E D
  split_ifs at h1 ⊢ <;> push_cast at h1 ⊢ <;> omega


lemma E_rel (k : ℕ) : E (k + 4) - 2 * E (k + 2) + E k = 0 := by
  unfold E
  split_ifs <;> push_cast <;> omega

lemma D_rel (k : ℕ) : D (k + 3) = D k := by
  unfold D
  split_ifs <;> omega

lemma rec_add (m : ℕ) :
    (a (m + 8) : ℤ) = 2 * a (m + 6) + a (m + 5) - a (m + 4) - 2 * a (m + 3) + a (m + 1) := by
  have c8 := closed (m + 8) (by omega)
  have c6 := closed (m + 6) (by omega)
  have c5 := closed (m + 5) (by omega)
  have c4 := closed (m + 4) (by omega)
  have c3 := closed (m + 3) (by omega)
  have c1 := closed (m + 1) (by omega)
  have e1 := E_rel (m + 4)
  have e2 := E_rel (m + 1)
  have d1 := D_rel (m + 5)
  have d2 := D_rel (m + 3)
  have d3 := D_rel (m + 1)
  have hH : ((m : ℤ) + 7) / 2 - 2 * (((m : ℤ) + 5) / 2) - ((m : ℤ) + 4) / 2 + ((m : ℤ) + 3) / 2
      + 2 * (((m : ℤ) + 2) / 2) - (m : ℤ) / 2 = 0 := by omega
  push_cast at c8 c6 c5 c4 c3 c1
  have key : 2 * ((a (m + 8) : ℤ) - (2 * a (m + 6) + a (m + 5) - a (m + 4) - 2 * a (m + 3)
      + a (m + 1))) = 0 := by
    linear_combination c8 - 2 * c6 - c5 + c4 + 2 * c3 - c1 - e1 + e2 - 2 * hH
      + 2 * d1 - 4 * d2 + 2 * d3
  omega

lemma recurrence (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = 2 * a (n - 2) + a (n - 3) - a (n - 4) - 2 * a (n - 5) + a (n - 7) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have h := rec_add m
  rw [show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega,
    show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega,
    show m + 8 - 7 = m + 1 by omega]
  exact h

lemma a_zero : a 0 = 0 := by
  rw [a_eq]
  have : T 0 = ∅ := by
    ext t
    simp only [mem_T, notMem_empty, iff_false]
    omega
  rw [this]
  rfl

lemma a_small : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 0 ∧ a 5 = 4 ∧ a 6 = 5 ∧ a 7 = 12 := by
  have c1 := closed 1 (by norm_num)
  have c2 := closed 2 (by norm_num)
  have c3 := closed 3 (by norm_num)
  have c4 := closed 4 (by norm_num)
  have c5 := closed 5 (by norm_num)
  have c6 := closed 6 (by norm_num)
  have c7 := closed 7 (by norm_num)
  simp only [E, D] at c1 c2 c3 c4 c5 c6 c7
  norm_num at c1 c2 c3 c4 c5 c6 c7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega


open PowerSeries in
lemma gf :
    (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (PowerSeries.X : PowerSeries ℤ) ^ 3 *
        (1 + 2 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 + 5 * PowerSeries.X ^ 4)) := by
  set f : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ)) with hf
  have hL : f * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X + X ^ 2))
      = f - (f * X ^ 2 + f * X ^ 2) - f * X ^ 3 + f * X ^ 4 + (f * X ^ 5 + f * X ^ 5)
        - f * X ^ 7 := by ring
  have hR : (X : PowerSeries ℤ) ^ 3 * (1 + 2 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4)
      = X ^ 3 + (X ^ 5 + X ^ 5) + (X ^ 6 + X ^ 6 + X ^ 6 + X ^ 6)
        + (X ^ 7 + X ^ 7 + X ^ 7 + X ^ 7 + X ^ 7) := by ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_X_pow, hf, coeff_mk]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := a_small
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp [a_zero, h1, h2, h3, h4, h5, h6, h7]
  · have hr := recurrence n (by omega)
    simp only [show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 5 ≤ n by omega, show 7 ≤ n by omega, if_true, show ¬ n = 3 by omega,
      show ¬ n = 5 by omega, show ¬ n = 6 by omega, show ¬ n = 7 by omega, if_false]
    linarith

end OMA.P_oeis_a325688

theorem OMA.solution : type_of% @OMA.S_oeis_a325688.main :=
  ⟨OMA.P_oeis_a325688.gf, OMA.P_oeis_a325688.recurrence⟩
