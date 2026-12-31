module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coordinate scaling formulas

Lengths scale by `c` under multiplication of the metric by `c ^ 2`.
Derivatives behave homogeneously even on total fields away from any
prescribed regularity set, so we can use unconditional identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

variable {d e : ℕ}

namespace Mat

variable (a b c : ℝ) (g h k : Mat d)

theorem trace_smul₂ : trace (a • g) (b • h) = (a⁻¹ * b) * trace g h := by
  simp only [trace, inv_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_mul_mul_comm _ _ _ _

theorem pair_smul₃ :
    pair (a • g) (b • h) (c • k) = (a⁻¹ ^ 2 * b * c) * pair g h k := by
  simp only [pair, inv_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_mul_mul_comm a⁻¹, mul_mul_mul_comm (a⁻¹ * a⁻¹),
    mul_mul_mul_comm (a⁻¹ * a⁻¹ * b), pow_two]

theorem pair4_smul₃ (R S : Arr4 d) :
    pair4 (a • g) (b • R) (c • S) = (a⁻¹ ^ 4 * b * c) * pair4 g R S := by
  simp only [pair4, inv_smul, Pi.smul_apply, pair_smul₃, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_mul_mul_comm a⁻¹, mul_mul_mul_comm (a⁻¹ * a⁻¹),
    show a⁻¹ * a⁻¹ * (a⁻¹ ^ 2 * b * c) = a⁻¹ ^ 4 * b * c by ring]

end Mat

variable {a : ℝ}

theorem MetricAt.smul {k : ℕ∞} {g : X d → Mat d} {x : X d}
    (h : MetricAt k g x) (ha : a ≠ 0) :
    MetricAt k (a • g) x where
  reg := h.reg.const_smul a
  symm := h.symm.mono fun _ h => h.smul _
  det := by
    rw [Pi.smul_apply, Mat.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ha) h.det

theorem pullMetric_smul (a : ℝ) (F : X d → X e) (g : X e → Mat e) :
    pullMetric F (a • g) = a • pullMetric F g := by
  funext x
  exact Mat.smul_pull _ _ _

private theorem pd_scale_field (a : ℝ) (g : X d → Mat d) (i : Fin d) :
    pd i (a • g) = a • pd i g := by
  funext x
  unfold pd
  rw [fderiv_const_smul_field]
  rfl

theorem christ_smul (ha : a ≠ 0) (g : X d → Mat d) :
    christ (a • g) = christ g := by
  funext x k i j
  simp only [christ, pd_scale_field, Pi.smul_apply, Mat.inv_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_add, ← mul_sub, mul_mul_mul_comm a⁻¹, inv_mul_cancel₀ ha, one_mul]

theorem ric_smul (ha : a ≠ 0) (g : X d → Mat d) :
    ric (a • g) = ric g := by
  unfold ric
  rw [christ_smul ha]

theorem riem_smul (ha : a ≠ 0) (g : X d → Mat d) :
    riem (a • g) = a • riem g := by
  funext x i j p q
  simp only [riem, christ_smul ha, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem scal_smul (ha : a ≠ 0) (g : X d → Mat d) :
    scal (a • g) = a⁻¹ • scal g := by
  funext x
  rw [scal, Pi.smul_apply, ric_smul ha, Pi.smul_apply, scal, smul_eq_mul]
  simpa only [one_smul, mul_one] using Mat.trace_smul₂ a 1 (g x) (ric g x)

theorem ein_smul (ha : a ≠ 0) (g : X d → Mat d) :
    ein (a • g) = ein g := by
  funext x
  simp only [ein, ric_smul ha, scal_smul ha, Pi.smul_apply, smul_eq_mul, smul_smul]
  rw [div_mul_eq_mul_div, mul_right_comm _ _ a, inv_mul_cancel₀ ha, one_mul]

theorem hess_smul (ha : a ≠ 0) (g : X d → Mat d) :
    hess (a • g) = hess g := by
  unfold hess
  rw [christ_smul ha]

theorem box_smul (ha : a ≠ 0) (g : X d → Mat d) (f : X d → ℝ) :
    box (a • g) f = a⁻¹ • box g f := by
  funext x
  rw [box, Pi.smul_apply, hess_smul ha, Pi.smul_apply, box, smul_eq_mul]
  simpa only [one_smul, mul_one] using Mat.trace_smul₂ a 1 (g x) (hess g f x)

theorem kretsch_smul (ha : a ≠ 0) (g : X d → Mat d) :
    kretsch (a • g) = a⁻¹ ^ 2 • kretsch g := by
  have hc : a⁻¹ ^ 4 * a * a = a⁻¹ ^ 2 := by field_simp
  funext x
  simp only [kretsch, riem_smul ha, Pi.smul_apply, Mat.pair4_smul₃, hc, smul_eq_mul]

theorem second_smul₂ (ha : a ≠ 0) (b : ℝ) (F : X d → X e) (g : X e → Mat e)
    (x : X d) (n : X e) :
    second F (a • g) x (b • n) = (a * b) • second F g x n := by
  funext i j
  simp only [second, christ_smul ha, Pi.smul_apply, smul_eq_mul]
  rw [Mat.smul_bil, Mat.bil_smul_left]
  simp only [smul_eq_mul, mul_neg, mul_assoc]

theorem nabla2_smul₂ (ha : a ≠ 0) (b : ℝ) (g T : X d → Mat d) :
    nabla2 (a • g) (b • T) = b • nabla2 g T := by
  funext x i j k
  simp only [nabla2, christ_smul ha, pd_scale_field, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.mul_sum, mul_add]
  simp_rw [mul_left_comm _ b]

theorem div2_smul₂ (ha : a ≠ 0) (b : ℝ) (g T : X d → Mat d) :
    div2 (a • g) (b • T) = (a⁻¹ * b) • div2 g T := by
  funext x i
  simp only [div2, nabla2_smul₂ ha, Pi.smul_apply, Mat.inv_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact mul_mul_mul_comm _ _ _ _

theorem momentum_smul₂ (ha : a ≠ 0) (b : ℝ) (h k : X d → Mat d) :
    momentum (a • h) (b • k) = (a⁻¹ * b) • momentum h k := by
  have aux :
      (fun y => (b • k) y - Mat.trace ((a • h) y) ((b • k) y) • (a • h) y)
      = b • fun y => k y - ((h y).trace (k y)) • h y := by
    funext y
    simp only [Pi.smul_apply, Mat.trace_smul₂, smul_sub, smul_smul]
    rw [mul_right_comm _ _ a, mul_right_comm _ _ a, inv_mul_cancel₀ ha, one_mul]
  funext x
  rw [momentum, aux, div2_smul₂ ha]
  rfl

variable {c : ℝ}

theorem kretsch_scale (hc : c ≠ 0) (g : X d → Mat d) :
    kretsch (c ^ 2 • g) = c⁻¹ ^ 4 • kretsch g := by
  rw [kretsch_smul (pow_ne_zero _ hc), ← inv_pow, ← pow_mul]

theorem second_scale (hc : c ≠ 0) (F : X d → X e) (g : X e → Mat e)
    (x : X d) (n : X e) :
    second F (c ^ 2 • g) x (c⁻¹ • n) = c • second F g x n := by
  rw [second_smul₂ (pow_ne_zero _ hc), pow_two, mul_assoc, mul_inv_cancel₀ hc, mul_one]

private theorem coeff (hc : c ≠ 0) : (c ^ 2)⁻¹ * c = c⁻¹ := by field_simp

theorem momentum_scale (hc : c ≠ 0) (h k : X d → Mat d) :
    momentum (c ^ 2 • h) (c • k) = c⁻¹ • momentum h k := by
  rw [momentum_smul₂ (pow_ne_zero _ hc), coeff hc]

theorem hamilton_scale (hc : c ≠ 0) (h k : X d → Mat d) :
    hamilton (c ^ 2 • h) (c • k) = c⁻¹ ^ 2 • hamilton h k := by
  have coeff₂ : (c ^ 2)⁻¹ ^ 2 * c * c = (c ^ 2)⁻¹ := by field_simp
  funext x
  simp only [hamilton, scal_smul (pow_ne_zero _ hc), Pi.smul_apply, smul_eq_mul,
    Mat.trace_smul₂, Mat.pair_smul₃, coeff hc, coeff₂]
  rw [mul_pow, inv_pow, mul_sub, mul_add]

theorem ConstraintsAt.scale {Λ : ℝ} {h k : X d → Mat d} {x : X d}
    (he : ConstraintsAt Λ h k x) (hc : c ≠ 0) :
    ConstraintsAt (Λ / c ^ 2) (c ^ 2 • h) (c • k) x := by
  rw [ConstraintsAt, hamilton_scale hc, momentum_scale hc, Pi.smul_apply, Pi.smul_apply, he.1,
      he.2, smul_zero, smul_eq_mul, inv_pow, mul_comm _ (2 * Λ),
      div_eq_mul_inv, mul_assoc]
  exact ⟨rfl, rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
