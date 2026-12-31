module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import Mathlib.Analysis.Calculus.ContDiff.Operations -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Thickening a spacelike map in coordinates
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Extend with prescribed timelike transverse derivative. Only positivity
on tangent vectors and negativity on the specified vector are needed. -/
public theorem exists_thickening {d : ℕ} {k : ℕ∞} {F : X d → X (d+1)} {x : X d}
    {g : Mat (d+1)} {v : X (d+1)}
    (hk : 1 ≤ k) (hf : CAt k F x) (hp : (g.pull (jac F x)).PosDef)
    (hv : g.bil v v < 0) :
    ∃ φ : X (d+1) → X (d+1), CAt k φ (X.cons 0 x) ∧
      (∀ y, φ (X.cons 0 y) = F y) ∧
      (jac φ (X.cons 0 x)).det ≠ 0 ∧
      (jac φ (X.cons 0 x)).mv (X.cons 1 0) = v := /-impl-/ by
  let l := X.tailL d
  let t : X (d+1) →L[ℝ] X (d+1) := (ContinuousLinearMap.proj 0).smulRight v
  have e : l (X.cons 0 x) = x := X.tail_cons 0 x
  have hr : CAt k F (l (X.cons 0 x)) := e.symm ▸ hf
  let φ := ⇑t + F ∘ l
  have mv (u) : (jac φ (X.cons 0 x)).mv u = u 0 • v + (jac F x).mv u.tail := by
    have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
    have h := t.hasFDerivAt.add
      ((hr.differentiableAt (by exact_mod_cast hk0)).hasFDerivAt.comp _ l.hasFDerivAt)
    rw [jac_mv, jac_mv, h.fderiv, add_apply, ContinuousLinearMap.comp_apply, e]
    rfl
  refine ⟨φ, t.contDiff.contDiffAt.add (hr.comp _ l.contDiff.contDiffAt), ?_, ?_, ?_⟩
  · intro y
    change X.cons 0 y 0 • v + F (X.cons 0 y).tail = F y
    rw [X.cons_zero, X.tail_cons, zero_smul, zero_add]
  · refine Mat.det_ne_iff.mpr fun a b he => sub_eq_zero.mp ?_
    let u := a - b
    have z : (jac φ (X.cons 0 x)).mv u = 0 := by rw [Mat.mv_sub, he, sub_self]
    rw [mv] at z
    have ht : u.tail = 0 := by
      by_contra hn
      have pos := hp.pos _ hn
      rw [Mat.pull_bil, eq_neg_of_add_eq_zero_right z, Mat.bil_neg_left, Mat.bil_neg_right,
        neg_neg, Mat.bil_smul_left, Mat.bil_smul_right, smul_smul, smul_eq_mul] at pos
      exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hv.le)
    rw [ht, Mat.mv_zero, add_zero, smul_eq_zero] at z
    have vn : v ≠ 0 := by rintro rfl; exact hv.ne (Mat.bil_zero_left ..)
    exact X.ext_tail (z.resolve_right vn) ht
  · rw [mv, X.tail_cons, X.cons_zero, Mat.mv_zero, one_smul, add_zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
