module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Similarity.CycleSimilarity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Covariance

Covariance of the Einstein tensor under arbitrary charts, in contravariant-density normalization.
Also the variation, and the special case of spatial similarities. Finally, divergence
under spatial rotations.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

section
namespace Red

open Mat Filter Topology

/-- Weighted Einstein tensor in a chart with normalization radius r. -/
@[expose] public def eChart (r : ℝ) (g : Met) (x : X 4) : Mat 4 :=
  (r ^ 2 * Real.sqrt |(g x).det|) • (ein g x).pull (g x).inv

/-- Linearization, with normalization radius r. -/
@[expose] public def dChart (r : ℝ) (g h : Met) (x : X 4) : Mat 4 :=
  pd () (fun s : ℝ => eChart r (g + s • h) x) 0

variable {g h : Met} {x : X 4} {F : X 4 → X 4}

-- begin internal

theorem cancel {B : Mat 4} (ne : B.det ≠ 0) (u : Mat 4) :
    B.mm (u.pull B.inv.tp) = u.mm B.inv.tp := by
  rw [pull, tp_tp, ← mm_assoc, mm_inv ne, one_mm]

def pullEquiv (A : Mat 4) (ne : A.det ≠ 0) : Mat 4 ≃L[ℝ] Mat 4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := (·.pull A)
    map_add' := by intros; rw [add_pull]
    map_smul' := by intros; rw [smul_pull]; rfl
    invFun := (·.pull A.inv)
    left_inv := by intro _; dsimp; rw [← pull_mm, mm_inv ne, pull_one]
    right_inv := by intro _; dsimp; rw [← pull_mm, inv_mm_self ne, pull_one] }

theorem pd_map {f g : ℝ → Mat 4} (k : ℝ) (A : Mat 4) (ne : A.det ≠ 0)
    (h : f =ᶠ[𝓝 0] k • (pullEquiv A ne ∘ g)) :
    pd () f 0 = k • (pd () g 0).pull A := by
  rw [pd, h.fderiv_eq]
  by_cases hk : k = 0
  · simp [hk]
  let := invertibleOfNonzero hk
  rw [fderiv_const_smul_of_invertible, (pullEquiv A ne).comp_fderiv]
  rfl

-- end internal

/-- Pull the Einstein tensor into a chart with radius convention `a` (= `b` times
the radius downstairs). `E` already includes a squared radius multiplier. -/
public theorem eChart_pull (hg : MetricAt 2 g (F x)) (hF : CAt 3 F x)
    (ne : (jac F x).det ≠ 0) {a b : ℝ} (ab : b * len (F x) = a) :
    eChart a (pullMetric F g) x =
      (b ^ 2 * |(jac F x).det|) • (E g (F x)).pull (jac F x).inv.tp := /-impl-/ by
  rw [eChart, E, Red.dens, ein_pull hg hF ne]
  rw [pullMetric, det_pull, inv_pull, ← pull_mm, cancel ne, pull_mm, smul_pull]
  rw [smul_smul, abs_mul, abs_sq, Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq_eq_abs, ← ab]
  congr 1; ring

public theorem dChart_pull (hg : MetricAt 2 g (F x)) (hF : CAt 3 F x)
    (ne : (jac F x).det ≠ 0) (hh : CAt 2 h (F x))
    (hs : ∀ᶠ y in 𝓝 (F x), (h y).Symm) {a b : ℝ} (ab : b * len (F x) = a) :
    dChart a (pullMetric F g) (pullMetric F h) x =
      (b ^ 2 * |(jac F x).det|) • (dE g h (F x)).pull (jac F x).inv.tp := /-impl-/ by
  rw [dChart, dE]
  apply pd_map _ _ (by rw [det_tp, det_inv]; exact inv_ne_zero ne)
  filter_upwards [hg.perturb hh hs] with r hr
  have field_eq : pullMetric F g + r • pullMetric F h = pullMetric F (g + r • h) := by
    funext y
    simp only [pullMetric, Pi.add_apply, Pi.smul_apply, add_pull, smul_pull]
  rw [field_eq]
  exact eChart_pull hr hF ne ab

end Red
end

namespace Similarity
open scoped TensRing

open Mat Filter Topology Red

section
variable {c : ℝ} {A : Mat 3} (ha : Similarity c A) {g h : Met} {x : X 4}

-- begin internal

theorem metricPull : pullG A g = pullMetric (P A).mv g := by
  funext y
  rw [pullG, pullMetric, jac_mat]

include ha in
theorem ratio_mul :
    ratio A x * len ((P A).mv x) = len x := by
  by_cases hx : x = 0
  · simp [hx]
  have h : (P A).mv x ≠ 0 := by rwa [← mv_zero (P A), Ne, (mv_injective ha.det_p).eq_iff]
  exact div_mul_cancel₀ _ (len_pos.mpr h).ne'

-- end internal

include ha

public theorem E_pull (hg : MetricAt 2 g ((P A).mv x)) :
    E (pullG A g) x = pullS A (E g) x := /-impl-/ by
  have h := eChart_pull hg ((P A).clm.contDiff.contDiffAt)
    (by rw [jac_mat]; exact ha.det_p) (ratio_mul ha)
  rw [jac_mat] at h
  rw [metricPull]
  exact h

public theorem dE_pull (hg : MetricAt 2 g ((P A).mv x))
    (hh : CAt 2 h ((P A).mv x)) (hs : ∀ᶠ y in 𝓝 ((P A).mv x), (h y).Symm) :
    dE (pullG A g) (pullG A h) x = pullS A (dE g h) x := /-impl-/ by
  have h := dChart_pull hg ((P A).clm.contDiff.contDiffAt)
    (by rw [jac_mat]; exact ha.det_p) hh hs (ratio_mul ha)
  rw [jac_mat] at h
  rw [metricPull, metricPull]
  exact h

end

/-! ### Divergence under rotations -/

variable {A : Mat 3} (ha : Similarity 1 A) {g : Met} {x : X 4}
include ha

-- begin internal

theorem pd_pull (i : Fin 4) :
    pd i (pullG A g) x =
      (∑ a, P A a i • pd a g ((P A).mv x)).pull (P A) := by
  change pd i (pullEquiv (P A) ha.det_p ∘ (g ∘ ⇑((P A).equiv ha.det_p))) x = _
  rw [pd, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  change (fderiv ℝ g ((P A).mv x) ((P A).mv _)).pull _ = _
  rw [fderiv_eq_sum]
  have e a : Axes.coord a ((P A).mv (axis _ i)) = P A a i := mv_axis_apply _ _ _
  simp only [e]

theorem invP : (P A).inv = (P A).tp := by
  simpa only [tp_tp] using congrArg tp ha.P_inv_tp

theorem orth (i j : Fin 4) :
    ∑ k, P A i k * P A j k = if i = j then 1 else 0 := by
  simpa only [invP ha, tp_apply] using mm_inv_sum ha.det_p i j

theorem christP (hg : MetricAt 1 g ((P A).mv x)) (i j k : Fin 4) :
    christ (pullG A g) x i j k =
      ∑ a, P A a i * ∑ b, ∑ c, christ g ((P A).mv x) a b c * P A b j * P A c k := by
  have jac1 l : pd l (P A).mv = fun _ r => P A r l :=
    funext fun y => funext fun r => congrFun (congrFun (jac_mat (P A) y) r) l
  rw [metricPull, christ_pull hg ((P A).clm.contDiff.contDiffAt) (by rw [jac_mat]; exact ha.det_p)]
  simp only [pullChrist, jac_mat, invP ha, tp_apply, jac1, pd_const, Pi.zero_apply, zero_add, bil]

theorem divP (hg : MetricAt 1 g ((P A).mv x)) (f : Met) :
    Red.div (pullG A g) (pullG A f) x = (P A).tp.mv (Red.div g f ((P A).mv x)) := by
  funext i
  rw [mv_apply]
  simp only [Red.div, christP ha hg, pd_pull ha]
  simp only [pullG, pull, mm_apply, tp_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring [orth ha]

-- end internal

public theorem C_pull : C (pullG A g) x = (P A).tp.mv (C g ((P A).mv x)) := /-impl-/ by
  funext i
  rw [mv_apply]
  simp only [C, pd_pull ha, pull, mm_apply, tp_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ha.len_P]
  tens_ring [orth ha]

public theorem D_pull (hg : MetricAt 1 g ((P A).mv x)) (f : Met) :
    D (pullG A g) (pullG A f) x = (P A).tp.mv (D g f ((P A).mv x)) := /-impl-/ by
  have e : (fun y => (len y)⁻¹ ^ 2 • pullG A f y) =
      pullG A (fun y => (len y)⁻¹ ^ 2 • f y) := by
    funext y; rw [pullG, pullG, ha.len_P, smul_pull]
  rw [D, D, e, divP ha hg, ha.len_P, mv_smul]

end Similarity

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
