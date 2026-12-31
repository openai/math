module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import Mathlib.Tactic.FieldSimp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSecondProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

-- end internal

/-!
# Weyl tensor and conformal transformation formulas

First the Ricci decomposition and algebraic properties of Weyl (all indices
down). Then the formulas for the metric change `g ↦ Ω⁻² g`, including
conformal covariance of Weyl. For Riemann we use the second derivative
formula; from there on it's tensor algebra. Includes the three-dimensional
scalar curvature change by the fourth power of a function.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

open scoped PD TensRing

variable {d : ℕ} {x : X d} {g : X d → Mat d}

/-! ## Schouten and Weyl -/

-- begin internal

open Filter Topology

private theorem denom (hd : 3 ≤ d) : (d : ℝ) - 1 ≠ 0 ∧ (d : ℝ) - 2 ≠ 0 := by
  have : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  constructor <;> linarith only [this]

private theorem tr {m : Mat d} (hm : m.IsMetric) :
    ∑ i, ∑ j, m.inv i j * m i j = d := hm.trace_self

-- end internal

theorem schouten_symm (hg : MetricAt 2 g x) :
    (schouten g x).Symm := /-impl-/
  ((ric_symm hg).sub (hg.isMetric.symm.smul _)).smul _

theorem trace_schouten (hd : 3 ≤ d) (hg : (g x).IsMetric) :
    (g x).trace (schouten g x) = scal g x / (2 * ((d : ℝ) - 1)) := /-impl-/ by
  obtain ⟨h1, h2⟩ := denom hd
  rw [schouten, Mat.trace_smul, Mat.trace_sub, Mat.trace_smul, hg.trace_self, ← scal]
  field_simp
  ring

theorem ric_schouten (hd : 3 ≤ d) (hg : (g x).IsMetric) :
    ric g x = ((d : ℝ) - 2) • schouten g x + (g x).trace (schouten g x) • g x := /-impl-/ by
  rw [trace_schouten hd hg, schouten, smul_smul, mul_inv_cancel₀ (denom hd).2, one_smul,
    sub_add_cancel]

theorem ric_zero_iff_schouten_zero (hd : 3 ≤ d) (hg : (g x).IsMetric) :
    ric g x = 0 ↔ schouten g x = 0 := /-impl-/ by
  constructor
  · intro h; simp [schouten, scal, h]
  · intro h; rw [ric_schouten hd hg, h]; simp

theorem weyl_skew_left (hg : MetricAt 2 g x) (a b i j : Fin d) :
    weyl g x a b i j = -weyl g x b a i j := /-impl-/ by
  simp only [weyl, Pi.sub_apply, kulkarni]
  tens_ring [riem_skew_left hg]

theorem weyl_skew_right (g : X d → Mat d) (x : X d) (a b i j : Fin d) :
    weyl g x a b i j = -weyl g x a b j i := /-impl-/ by
  simp only [weyl, Pi.sub_apply, kulkarni]
  tens_ring [riem_skew_right g x]

theorem weyl_exchange (hg : MetricAt 2 g x) (a b i j : Fin d) :
    weyl g x a b i j = weyl g x i j a b := /-impl-/ by
  simp only [weyl, Pi.sub_apply, kulkarni]
  tens_ring [riem_exchange hg, hg.isMetric.symm, schouten_symm hg]

theorem weyl_cyclic (hg : MetricAt 2 g x) (a b i j : Fin d) :
    weyl g x a b i j + weyl g x a i j b + weyl g x a j b i = 0 := /-impl-/ by
  simp only [weyl, Pi.sub_apply, kulkarni]
  tens_ring [riem_cyclic hg a b i j, hg.isMetric.symm, schouten_symm hg]

theorem trace_weyl (hd : 3 ≤ d) (hg : MetricAt 2 g x) (b j : Fin d) :
    ∑ a, ∑ i, (g x).inv a i * weyl g x a b i j = 0 := /-impl-/ by
  have e := congrFun (congrFun (ric_schouten hd hg.isMetric) b) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Mat.trace, ric_riem hg.det] at e
  simp only [weyl, Pi.sub_apply, kulkarni]
  tens_ring [e, hg.isMetric.symm, hg.isMetric.inv.symm,
    tr hg.isMetric, Mat.inv_mm_sum hg.det]

/-! ## Conformal change -/

variable {Ω : X d → ℝ}

-- begin internal

private theorem p₁ (hΩ : CAt 1 Ω x) (hne : Ω x ≠ 0) (i : Fin d) :
    pd i (fun y => (Ω y)⁻¹ ^ 2) x = -2 * (Ω x)⁻¹ ^ 3 * pd i Ω x := by
  pdiff
  ring

private theorem p₂ (hΩ : CAt 2 Ω x) (hne : Ω x ≠ 0) (i j : Fin d) :
    pd i (pd j (fun y => (Ω y)⁻¹ ^ 2)) x =
      6 * (Ω x)⁻¹ ^ 4 * pd i Ω x * pd j Ω x -
      2 * (Ω x)⁻¹ ^ 3 * pd i (pd j Ω) x := by
  have e : pd j (fun y => (Ω y)⁻¹ ^ 2) =ᶠ[𝓝 x] fun y => -2 * (Ω y)⁻¹ ^ 3 * pd j Ω y := by
    filter_upwards [hΩ.ev (by decide), hΩ.continuousAt.eventually_ne hne] with y hy hne
    exact p₁ (hy.lower (by decide)) hne _
  rw [pd_congr _ e]
  pdiff
  ring

-- end internal

theorem christ_conformal (hg : MetricAt 1 g x) (hΩ : CAt 1 Ω x)
    (hne : Ω x ≠ 0) (k i j : Fin d) :
    christ (fun y => (Ω y)⁻¹ ^ 2 • g y) x k i j =
      christ g x k i j -
        ((if k = i then 1 else 0) * pd j Ω x + (if k = j then 1 else 0) * pd i Ω x -
          g x i j * gradVec g Ω x k) / Ω x := /-impl-/ by
  have hf : CAt 1 (fun y => (Ω y)⁻¹ ^ 2) x := (hΩ.inv hne).pow 2
  unfold christ gradVec gradCov Mat.mv
  simp only [pd_smul _ hf.diff1 hg.reg.diff1, p₁ hΩ hne, Mat.inv_smul, ← inv_pow,
    inv_inv, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  tens_ring [Mat.inv_mm_sum hg.det, hg.isMetric.symm, mul_inv_cancel₀ hne]

theorem hess_conformal (hg : MetricAt 1 g x) (hΩ : CAt 1 Ω x)
    (hne : Ω x ≠ 0) (f : X d → ℝ) (i j : Fin d) :
    hess (fun y => (Ω y)⁻¹ ^ 2 • g y) f x i j =
      hess g f x i j +
        (pd i f x * pd j Ω x + pd j f x * pd i Ω x -
          g x i j * (g x).inv.bil (gradCov f x) (gradCov Ω x)) / Ω x := /-impl-/ by
  unfold hess
  simp only [christ_conformal hg hΩ hne, gradVec, gradCov, Mat.mv, Mat.bil]
  tens_ring

theorem box_conformal (hg : MetricAt 1 g x) (hΩ : CAt 1 Ω x)
    (hne : Ω x ≠ 0) (f : X d → ℝ) :
    box (fun y => (Ω y)⁻¹ ^ 2 • g y) f x =
      (Ω x) ^ 2 * box g f x -
        ((d : ℝ) - 2) * Ω x * (g x).inv.bil (gradCov f x) (gradCov Ω x) := /-impl-/ by
  unfold box Mat.trace
  simp only [Mat.inv_smul, ← inv_pow, inv_inv, hess_conformal hg hΩ hne,
    Pi.smul_apply, smul_eq_mul, Mat.bil, gradCov]
  tens_ring [tr hg.isMetric, hg.isMetric.inv.symm, mul_inv_cancel₀ hne]

theorem riem_conformal (hg : MetricAt 2 g x) (hΩ : CAt 2 Ω x)
    (hne : Ω x ≠ 0) :
    riem (fun y => (Ω y)⁻¹ ^ 2 • g y) x =
      (Ω x)⁻¹ ^ 2 • (riem g x + kulkarni (g x)
        ((Ω x)⁻¹ • hess g Ω x -
          ((g x).inv.bil (gradCov Ω x) (gradCov Ω x) / (2 * (Ω x) ^ 2)) • g x)) := /-impl-/ by
  have hf : CAt 2 (fun y => (Ω y)⁻¹ ^ 2) x := (hΩ.inv hne).pow 2
  have hG := hg.conformal hf (pow_ne_zero _ (inv_ne_zero hne))
  have g1 := hg.lower (l := 1) (by decide)
  have o1 : CAt 1 Ω x := hΩ.lower (by decide)
  funext a b i j
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [riem_formula hG, riem_formula hg]
  simp only [pd_pd_smul _ _ hf hg.reg, p₁ o1 hne, p₂ hΩ hne, christ_conformal g1 o1 hne,
    kulkarni, hess, gradVec, gradCov, Mat.mv, Mat.bil, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  tens_ring [pd_metric g1, hg.isMetric.symm, hg.isMetric.inv.symm,
    Mat.mm_inv_sum hg.det, christ_symm g1, fun i j => pd_comm i j hΩ]

theorem ric_conformal (hg : MetricAt 2 g x) (hΩ : CAt 2 Ω x)
    (hne : Ω x ≠ 0) :
    ric (fun y => (Ω y)⁻¹ ^ 2 • g y) x =
      ric g x + (((d : ℝ) - 2) / Ω x) • hess g Ω x +
        (box g Ω x / Ω x - ((d : ℝ) - 1) *
          (g x).inv.bil (gradCov Ω x) (gradCov Ω x) / (Ω x) ^ 2) • g x := /-impl-/ by
  have hm := hg.isMetric.smul (pow_ne_zero 2 (inv_ne_zero hne))
  funext b j
  rw [ric_riem hm.det]
  simp only [riem_conformal hg hΩ hne, Mat.inv_smul, ← inv_pow, inv_inv,
    kulkarni, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    div_eq_mul_inv, mul_inv_rev, box, Mat.trace]
  tens_ring [mul_inv_cancel₀ hne, tr hg.isMetric, ric_riem hg.det,
    Mat.mm_inv_sum hg.det, hg.isMetric.symm, hg.isMetric.inv.symm]

theorem scal_conformal (hg : MetricAt 2 g x) (hΩ : CAt 2 Ω x)
    (hne : Ω x ≠ 0) :
    scal (fun y => (Ω y)⁻¹ ^ 2 • g y) x =
      (Ω x) ^ 2 * scal g x + 2 * ((d : ℝ) - 1) * Ω x * box g Ω x -
        (d : ℝ) * ((d : ℝ) - 1) * (g x).inv.bil (gradCov Ω x) (gradCov Ω x) := /-impl-/ by
  unfold scal
  rw [ric_conformal hg hΩ hne]
  simp only [box, Mat.trace, Mat.inv_smul, ← inv_pow, inv_inv,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv]
  tens_ring [mul_inv_cancel₀ hne, tr hg.isMetric]

theorem schouten_conformal (hd : 3 ≤ d) (hg : MetricAt 2 g x) (hΩ : CAt 2 Ω x)
    (hne : Ω x ≠ 0) :
    schouten (fun y => (Ω y)⁻¹ ^ 2 • g y) x =
      schouten g x + (Ω x)⁻¹ • hess g Ω x -
        ((g x).inv.bil (gradCov Ω x) (gradCov Ω x) / (2 * (Ω x) ^ 2)) • g x := /-impl-/ by
  obtain ⟨h1, h2⟩ := denom hd
  unfold schouten
  rw [ric_conformal hg hΩ hne, scal_conformal hg hΩ hne]
  funext i j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem weyl_conformal (hd : 3 ≤ d) (hg : MetricAt 2 g x) (hΩ : CAt 2 Ω x)
    (hne : Ω x ≠ 0) :
    weyl (fun y => (Ω y)⁻¹ ^ 2 • g y) x = (Ω x)⁻¹ ^ 2 • weyl g x := /-impl-/ by
  unfold weyl
  rw [riem_conformal hg hΩ hne, schouten_conformal hd hg hΩ hne]
  funext a b i j
  simp only [kulkarni, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

theorem weyl_conformal_sq (hd : 3 ≤ d) (hg : MetricAt 2 g x) (hΩ : CAt 2 Ω x)
    (hne : Ω x ≠ 0) :
    weyl (fun y => (Ω y) ^ 2 • g y) x = (Ω x) ^ 2 • weyl g x := /-impl-/ by
  have hi : CAt 2 (fun y => (Ω y)⁻¹) x := hΩ.inv hne
  simpa only [inv_inv] using weyl_conformal hd hg hi (inv_ne_zero hne)

/-- Three-dimensional Yamabe formula. -/
theorem scal_conformal_three {x : X 3} {g : X 3 → Mat 3} {u : X 3 → ℝ}
    (hg : MetricAt 2 g x) (hu : CAt 2 u x) (hne : u x ≠ 0) :
    scal (fun y => (u y) ^ 4 • g y) x = (scal g x * u x - 8 * box g u x) / (u x) ^ 5 := /-impl-/ by
  have hf : CAt 2 (fun y => (u y)⁻¹ ^ 2) x := (hu.inv hne).pow 2
  have p (r : ℝ) : r^4 = (r⁻¹ ^ 2)⁻¹ ^ 2 := by rw [← inv_pow, inv_inv]; ring
  simp_rw [p (u _)]
  rw [scal_conformal hg hf (pow_ne_zero _ (inv_ne_zero hne))]
  have h1 : CAt 1 u x := hu.lower (by decide)
  simp only [box, Mat.trace, hess, Mat.bil, gradCov, p₁ h1 hne, p₂ hu hne, div_eq_mul_inv,
    ← inv_pow, Nat.cast_ofNat]
  tens_ring [mul_inv_cancel₀ hne]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
