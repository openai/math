module

public import OAI.NumberTheory.Langlands.BlochKato.Curve.Roof
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Optimization of the variance term

Pointwise optimization over strictly bent mesh polygons, for SW:X6.

We give a curvature-coordinate version of the manuscript's edgewise ground-state identity
(Picone inequality). In Euclidean matrix notation with Gram matrix `Gᵢⱼ=min(i,j)`,
if `p > 0` is curvature and `P=Gp` the polygon, then
`x'(diag(p*P)-diag(p)G diag(p))x = 1/2 ∑ᵢⱼ Gᵢⱼ pᵢpⱼ(xᵢ-xⱼ)² ≥ 0`.
Dualizing gives the Picone bound.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Curve
open scoped RealInnerProductSpace Topology
open Filter

variable {M : Mesh}

private lemma pos_eval (P : Curve M) (hp : ∀ i, 0 < P.curv i) (i : M.Index) :
    0 < P.eval i.val :=
  Finset.sum_pos (fun j _ => mul_pos (hp j) (lt_min j.pos i.pos)) ⟨i, Finset.mem_univ _⟩

private lemma schur (P : Curve M) (hp : ∀ i, 0 < P.curv i)
    (x : M.Index → ℝ) :
    ‖mk (fun i => P.curv i * x i)‖ ^ 2 ≤ ∑ i, P.curv i * x i ^ 2 * P.eval i.val := by
  let f (i j : M.Index) := P.curv i * x i ^ 2 * (P.curv j * min j.val i.val)
  rw [← pair_self]
  simp only [pair, eval, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, (f i j + f j i) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        unfold f
        rw [min_comm i.val]
        have h := mul_nonneg (mul_pos (mul_pos (hp i) (hp j)) (lt_min j.pos i.pos)).le
          (sq_nonneg (x i - x j))
        linarith
    _ = ∑ i, ∑ j, f i j := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      ring

lemma picone (P : Curve M) (hp : ∀ i, 0 < P.curv i) (C : Curve M) :
    ∑ i, P.curv i / P.eval i.val * C.eval i.val ^ 2 ≤ ‖C‖ ^ 2 := by
  let x (i : M.Index) := C.eval i.val / P.eval i.val
  let Q := mk (fun i => P.curv i * x i)
  have h : ‖Q‖ ^ 2 ≤ ⟪Q, C⟫ := by
    apply (schur P hp x).trans
    rw [← pair_eq_inner, pair]
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := pos_eval P hp i
    simp only [Q, x]
    field_simp
  calc
    _ = ⟪Q, C⟫ := by
      rw [← pair_eq_inner, pair]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Q, x]
      ring
    _ ≤ _ := by linarith [norm_sub_sq_real Q C, sq_nonneg ‖Q - C‖]

lemma canopy_pair_data (h : M.Index → ℝ) :
    ⟪canopy h, valueEquiv.symm h⟫ = ‖canopy h‖ ^ 2 := by
  rw [← pair_self, ← pair_eq_inner, pair, pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (canopy h).curv i = 0
  · simp [hi]
  · rw [canopy_contact h i hi, eval_valueEquiv_symm]

private lemma tangent (h : M.Index → ℝ)
    (P : Curve M) (hp : ∀ i, 0 < P.curv i) :
    2 * ⟪P, valueEquiv.symm h⟫ - ‖P‖ ^ 2 ≤
      ∑ i, P.curv i / P.eval i.val * h i ^ 2 := by
  rw [← pair_self, ← pair_eq_inner, pair, pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [eval_valueEquiv_symm, div_mul_eq_mul_div, le_div_iff₀ (pos_eval P hp i)]
  linarith [mul_nonneg (hp i).le (sq_nonneg (h i - P.eval i.val))]

/-- Any pointwise bound for the variable variance cost bounds the canopy energy.
We approximate by adding infinitesimal positive curvature. -/
lemma canopy_sq_le (h : M.Index → ℝ) {b : ℝ}
    (hb : ∀ P : Curve M, (∀ i, 0 < P.curv i) →
      ∑ i, P.curv i / P.eval i.val * h i ^ 2 ≤ b) :
    ‖canopy h‖ ^ 2 ≤ b := by
  let P (t : ℝ) := canopy h + t • mk (fun _ => 1)
  let f t := 2 * ⟪P t, valueEquiv.symm h⟫ - ‖P t‖ ^ 2
  have hf : Continuous f := by unfold f P; fun_prop
  have hzero : f 0 ≤ b := by
    apply le_of_tendsto ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hp (i) : 0 < (P t).curv i := by
      simp only [P, curv_add, curv_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      exact add_pos_of_nonneg_of_pos (canopy_curv h i) ht
    exact (tangent h _ hp).trans (hb _ hp)
  simpa [f, P, canopy_pair_data, two_mul] using hzero

/-- Supremum of the pointwise variance terms, before the common factor 1/2. -/
theorem canopy_isLUB (h : M.Index → ℝ) (hh : ∀ i, 0 ≤ h i) :
    IsLUB
      ((fun P : Curve M => ∑ i, P.curv i / P.eval i.val * h i ^ 2) ''
        {P | ∀ i, 0 < P.curv i})
      (‖canopy h‖ ^ 2) := by
  constructor
  · rintro _ ⟨P, hp, rfl⟩
    apply le_trans _ (picone P hp (canopy h))
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hh i) (le_canopy h i) _)
      (div_nonneg (hp i).le (pos_eval P hp i).le)
  · exact fun _ hb => canopy_sq_le h (fun P hp => hb ⟨P, hp, rfl⟩)

lemma vertex_le_canopy (h : M.Index → ℝ) (i : M.Index) (hi : 0 ≤ h i) :
    h i ^ 2 / i.val ≤ ‖canopy h‖ ^ 2 := by
  have hl := (le_canopy h i).trans ((le_abs_self _).trans (eval_le _ i))
  rw [div_le_iff₀ i.pos]
  simpa only [mul_pow, Real.sq_sqrt i.pos.le, mul_comm i.val] using pow_le_pow_left₀ hi hl 2

end OAI.NumberTheory.Langlands.BlochKato.Curve
