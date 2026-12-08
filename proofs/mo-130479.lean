import OMAStatements.S_mo_130479
import Mathlib

/-!
The derivative along a feasible transfer of mass from `i` to `j` is nonpositive.
Adapted from the merged derivative proof by @follperson, which builds on Marcus Buffett's
original formalization and Pedro Martins Rodrigues's argument at
https://mathoverflow.net/questions/130479.
-/

open OMA.S_mo_130479 Filter Topology

private theorem transfer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (hxs : x ∈ simplex n) (hx : IsLocalMaxOn (f G) (simplex n) x)
    (i j : Fin n) (hi : 0 < x i) : nbSum G x j ≤ nbSum G x i := by
  by_cases hij : i = j
  · subst j; rfl
  let v : Fin n → ℝ := fun a => (if a = j then 1 else 0) - (if a = i then 1 else 0)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝[simplex n] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hi] with t ht
      refine ⟨fun a => ?_, ?_⟩
      · have := hxs.1 a
        by_cases ha : a = i
        · subst a; simpa [v, hij] using sub_nonneg.mpr ht.2.le
        · simp [v, ha]; split_ifs <;> linarith [ht.1]
      · simp [v, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hxs.2]
  have hmax : IsLocalMaxOn (fun t : ℝ => f G (x + t • v)) (Set.Ioi 0) 0 := by
    change ∀ᶠ t in 𝓝[>] (0 : ℝ), f G (x + t • v) ≤ f G (x + 0 • v)
    simpa using ht.eventually hx
  have d (a : Fin n) : HasDerivAt (fun t : ℝ => x a + t * v a) (v a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (x a)
  have hd := ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      ((d a).mul (d b)).const_mul (if G.Adj a b then (1 : ℝ) else 0))).const_mul (1/2 : ℝ)
  have he : (1/2 : ℝ) * ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) *
      (v a * x b + x a * v b) = nbSum G x j - nbSum G x i := by
    simp [v, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, nbSum, Finset.sum_filter, G.adj_comm]
    ring
  have hd' : HasDerivAt (fun t : ℝ => f G (x + t • v)) (nbSum G x j - nbSum G x i) 0 := by
    simpa only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, mul_assoc, zero_mul, add_zero, he] using hd
  simpa using hmax.hasFDerivWithinAt_nonpos hd'.hasFDerivAt.hasFDerivWithinAt
    (show (1 : ℝ) ∈ posTangentConeAt (Set.Ioi 0) (0 : ℝ) by simp [one_mem_posTangentConeAt_iff_mem_closure])

theorem OMA.solution : type_of% @OMA.S_mo_130479.main := by
  intro n G _ x hxs hx
  have step := transfer G x hxs hx
  exact ⟨step, fun i j hi hj => le_antisymm (step j i hj) (step i j hi)⟩
