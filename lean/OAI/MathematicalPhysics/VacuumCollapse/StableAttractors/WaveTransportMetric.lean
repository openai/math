module

import Mathlib.Analysis.SpecialFunctions.Sqrt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.PosDef -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WP -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

/-!
# Wave principal symbols and temporal metrics

`wpOf` and `WP.metric`: from a temporal metric take principal coefficients,
from coefficients take metric normalized to unit lapse.
`WP.Good.temporal`, `Temporal.wpOf_good`, `WP.Good.wpOf_metric`,
`Temporal.metric_wpOf`: equivalence up to conformal normalization.

Also properties of the two roots, classification of null covectors,
smoothness, bounds in terms of `temporalSize`.
`Temporal.root_wpOf`: the true sign gives precisely the null Hamiltonian
`Ray.ham`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Entries Price

open Wave

namespace Wave

theorem wpOf_smul {c : ℝ} (hc : c ≠ 0) (g : Mat 4) : wpOf (c • g) = wpOf g := /-impl-/ by
  unfold wpOf
  rw [Mat.shift_smul hc, Mat.inv_smul]
  congr 1
  funext i j
  simp only [Pi.smul_apply, smul_eq_mul]
  price +ideal

variable {q : WP} {ξ : X 3}

theorem root_neg (q : WP) (e : Bool) (ξ : X 3) : root q (!e) (-ξ) = -root q e ξ := /-impl-/ by
  have : q.quad (-ξ) = q.quad ξ := by simpa using q.quad_smul (-1) ξ
  unfold root
  rw [this, dotProduct_neg]
  cases e <;> simp only [Bool.not_false, Bool.not_true, sign, Bool.false_eq_true, ↓reduceIte] <;>
    ring

theorem root_sub (q : WP) (ξ : X 3) :
    root q true ξ - root q false ξ = 2 * Real.sqrt (q.quad ξ) := /-impl-/ by
  simp only [root, sign, Bool.false_eq_true, ↓reduceIte]
  price

theorem root_zero (q : WP) (e : Bool) : root q e 0 = 0 := /-impl-/ by
  simp only [root, WP.quad_zero, Real.sqrt_zero, mul_zero, dotProduct_zero, sub_zero]

theorem root_smul (q : WP) (e : Bool) (ξ : X 3) {r : ℝ} (hr : 0 ≤ r) :
    root q e (r • ξ) = r * root q e ξ := /-impl-/ by
  unfold root
  rw [q.quad_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr, dotProduct_smul, smul_eq_mul]
  price

theorem cAt_root (h : 0 < q.quad ξ) (e : Bool) :
    CAt ⊤ (fun y : WP × X 3 => root y.1 e y.2) (q, ξ) := /-impl-/ by
  unfold root
  have h₀ : CAt ⊤ (fun y => y) (q, ξ) := contDiffAt_id
  have hc : CAt ⊤ (fun y => y.1.c) (q, ξ) := h₀.fst.fst
  have hd := contDiffAt_pi.mp h₀.fst.snd
  have ha : CAt ⊤ (fun y => y.1.a) (q, ξ) :=
    CAt.mat_iff.mpr fun i j => (hc.entry i j).add ((hd i).mul (hd j))
  have hq : CAt ⊤ (fun y => y.1.quad y.2) (q, ξ) := ha.bil h₀.snd h₀.snd
  exact (contDiffAt_const.mul (hq.sqrt h.ne')).sub
    (ContDiffAt.sum fun i _ => (hd i).mul (contDiffAt_pi.mp h₀.snd i))

namespace WP

theorem cAt_ell (q : WP) : CAt ⊤ ell q := /-impl-/
  ell_smooth.contDiffAt

theorem ell_injective : Function.Injective ell := /-impl-/ by
  intro q r e
  apply Prod.ext
  · funext i j
    exact neg_injective (congrFun (congrFun e i.succ) j.succ)
  · funext i
    exact neg_injective (congrFun (congrFun e 0) i.succ)

theorem mv_zero (q : WP) (ζ : X 4) : q.ell.mv ζ 0 = ζ 0 - q.d ⬝ᵥ X.tail ζ := /-impl-/ by
  entries (defs := [ell])

theorem speed (q : WP) (e : Bool) (ξ : X 3) :
    q.ell.mv (cov q e ξ) 0 = -sign e * Real.sqrt (q.quad ξ) := /-impl-/ by
  entries (defs := [ell, cov, root])

theorem bil_ell (q : WP) (ζ : X 4) :
    q.ell.bil ζ ζ = (ζ 0 - q.d ⬝ᵥ X.tail ζ)^2 - q.quad (X.tail ζ) := /-impl-/ by
  entries (defs := [ell, quad, a])

theorem null_ell (h : 0 ≤ q.quad ξ) (e : Bool) :
    q.ell.bil (cov q e ξ) (cov q e ξ) = 0 := /-impl-/ by
  rw [bil_ell]
  change (-root q e ξ - q.d ⬝ᵥ ξ)^2 - q.quad ξ = 0
  cases e <;> simp only [root, sign, Bool.false_eq_true, ↓reduceIte] <;>
    price [Real.sq_sqrt h]

theorem quad_bil (q : WP) (ξ : X 3) : q.quad ξ = Mat.bil q.a ξ ξ := /-impl-/
  rfl

theorem good_iff : q.Good ↔ Mat.PosDef q.a := /-impl-/ by
  constructor
  · intro h
    exact ⟨fun i j => congrArg₂ (· + ·) (h.1 i j) (mul_comm _ _), h.2⟩
  · intro h
    refine ⟨fun i j => ?_, h.pos⟩
    have t := h.symm i j
    unfold a at t
    price only [t]

-- begin internal

private theorem dt_unit (q : WP) : Mat.bil (-q.ell) dtCov dtCov = -1 := by
  entries (defs := [dtCov, ell])

private theorem metric_eq (q : WP) : q.metric = Mat.inv (-q.ell) := by
  rw [metric, ← neg_one_smul ℝ q.ell, Mat.inv_smul, inv_neg, inv_one, neg_one_smul]

-- end internal

namespace Good

variable (h : q.Good)
include h

theorem ell_symm : q.ell.Symm := /-impl-/ by
  entries (defs := [ell]) [h.1]

-- begin internal

private theorem dual_lorentz : IsLorentz (-q.ell) := by
  refine ⟨h.ell_symm.neg, dtCov, ?_, ?_⟩
  · rw [dt_unit]; exact neg_one_lt_zero
  · intro v hv ho
    rw [Mat.neg_bil, Mat.bil_eq_dot, dtCov_dot, mv_zero, neg_eq_zero] at ho
    rw [Mat.neg_bil, bil_ell, ho]
    have : X.tail v ≠ 0 := fun he => hv (by entries [he, ho])
    price only [h.2 _ this]

-- end internal

theorem ell_det_ne : q.ell.det ≠ 0 := /-impl-/ by
  intro h0
  exact h.dual_lorentz.det (by rw [← neg_one_smul ℝ q.ell, Mat.det_smul, h0, mul_zero])

theorem metric_inv : q.metric.inv = -q.ell := /-impl-/ by
  rw [metric_eq, Mat.inv_inv h.dual_lorentz.det]

theorem temporal : Temporal q.metric := /-impl-/ by
  exact ⟨(metric_eq q) ▸ h.dual_lorentz.inv, by rw [h.metric_inv, dt_unit]; exact neg_one_lt_zero⟩

theorem wpOf_metric : wpOf q.metric = q := /-impl-/ by
  unfold wpOf Mat.shift
  rw [h.metric_inv]
  apply Prod.ext
  · change (fun _ _ => _) = q.c
    entries (defs := [ell])
  · change (fun _ => _) = q.d
    entries (defs := [ell])

theorem cAt_metric : CAt ⊤ metric q := /-impl-/
  ((cAt_ell q).matInv h.ell_det_ne).neg

theorem root_lt (hξ : ξ ≠ 0) : root q false ξ < root q true ξ := /-impl-/ by
  rw [← sub_pos, root_sub]
  price [h.2 _ hξ]

theorem speed_ne (e : Bool) (hξ : ξ ≠ 0) : q.ell.mv (cov q e ξ) 0 ≠ 0 := /-impl-/ by
  rw [speed]
  cases e <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> price [h.2 _ hξ]

theorem null (e : Bool) (ξ : X 3) : q.ell.bil (cov q e ξ) (cov q e ξ) = 0 := /-impl-/
  null_ell (h.quad_nonneg ξ) _

theorem exists_cov {ζ : X 4} (hζ : q.ell.bil ζ ζ = 0) :
    ∃ e, ζ = cov q e (X.tail ζ) := /-impl-/ by
  rw [bil_ell, sub_eq_zero, ← Real.sq_sqrt (h.quad_nonneg (X.tail ζ))] at hζ
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hζ with e | e
  · exact ⟨false, by entries (defs := [cov, root, sign]) [e]⟩
  · exact ⟨true, by entries (defs := [cov, root, sign]) [e]⟩

-- begin internal

private theorem bil_dual (v ζ : X 4) : q.metric.bil v (q.ell.mv ζ) = -(ζ ⬝ᵥ v) := by
  rw [metric, Mat.neg_bil, Mat.bil_eq_dot, Mat.inv_mv_mv h.ell_det_ne, dotProduct_comm]

private theorem lightlike_smul (e : Bool) {c : ℝ} (hc : 0 < c * q.ell.mv (cov q e ξ) 0) :
    Lightlike q.metric dtCov (c • q.ell.mv (cov q e ξ)) :=
  ⟨by rw [Mat.bil_smul_left, Mat.bil_smul_right, h.bil_dual, ← Mat.bil_eq_dot, h.null,
    neg_zero, smul_zero, smul_zero], by rw [dtCov_dot]; exact hc⟩

-- end internal

theorem lightlike (e : Bool) (hξ : ξ ≠ 0) :
    let v := q.ell.mv (cov q e ξ)
    Lightlike q.metric dtCov ((v 0)⁻¹ • v) := /-impl-/ by
  apply h.lightlike_smul
  rw [inv_mul_cancel₀ (h.speed_ne e hξ)]; exact zero_lt_one

-- Testing future/timelike against lightlike directions to bound
-- spatial speed between the two roots.
-- begin internal

private theorem test_dir (e : Bool) (hξ : ξ ≠ 0) :
    ∃ w, Lightlike q.metric dtCov w ∧ ∀ v, q.metric.bil v w =
      sign e * (ξ ⬝ᵥ X.tail v - root q e ξ * v 0) := by
  refine ⟨-sign e • q.ell.mv (cov q e ξ), h.lightlike_smul _ ?_, fun v => ?_⟩
  · rw [speed]
    cases e <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> price [h.2 _ hξ]
  · rw [Mat.bil_smul_right, h.bil_dual]
    entries (defs := [cov])

-- end internal

theorem root_le {v : X 4} (hv : Future q.metric dtCov v) (ξ : X 3) :
    root q false ξ * v 0 ≤ ξ ⬝ᵥ X.tail v ∧ ξ ⬝ᵥ X.tail v ≤ root q true ξ * v 0 := /-impl-/ by
  by_cases hξ : ξ = 0
  · simp only [hξ, root_zero, zero_dotProduct, zero_mul, le_refl, and_self]
  obtain ⟨w, hw, ew⟩ := h.test_dir false hξ
  obtain ⟨u, hu, eu⟩ := h.test_dir true hξ
  have a := h.temporal.bil_nonpos hv hw.future
  have b := h.temporal.bil_nonpos hv hu.future
  rw [ew, show sign false = -1 from rfl] at a
  rw [eu, show sign true = 1 from rfl] at b
  price only [a, b]

theorem root_strict {v : X 4} (hv : Timelike q.metric dtCov v) (hξ : ξ ≠ 0) :
    root q false ξ * v 0 < ξ ⬝ᵥ X.tail v ∧ ξ ⬝ᵥ X.tail v < root q true ξ * v 0 := /-impl-/ by
  obtain ⟨w, hw, ew⟩ := h.test_dir false hξ
  obtain ⟨u, hu, eu⟩ := h.test_dir true hξ
  have a := h.temporal.bil_neg hv hw.future hw.ne
  have b := h.temporal.bil_neg hv hu.future hu.ne
  rw [ew, show sign false = -1 from rfl] at a
  rw [eu, show sign true = 1 from rfl] at b
  price only [a, b]

end Good
end WP
end Wave

namespace Temporal

variable {g : Mat 4} (h : Temporal g)
include h

theorem cAt_wpOf : CAt ⊤ wpOf g := /-impl-/ by
  have e := CAt.mat_iff.mp (Mat.smoothAt_inv h.isMetric.det)
  have f (i j : Fin 4) := (e i j).neg.div (e 0 0) h.inv_zero_neg.ne
  unfold wpOf Mat.shift
  exact (CAt.mat_iff.mpr fun _ _ => f _ _).prodMk (contDiffAt_pi.mpr fun _ => f _ _)

theorem ell_wpOf : (wpOf g).ell = (g.inv 0 0)⁻¹ • g.inv := /-impl-/ by
  entries (defs := [wpOf, Mat.shift, WP.ell, WP.c, WP.d])
    [h.isMetric.symm.inv, h.inv_zero_neg.ne]

theorem metric_wpOf : (wpOf g).metric = (-g.inv 0 0) • g := /-impl-/ by
  rw [WP.metric, h.ell_wpOf, Mat.inv_smul, inv_inv, Mat.inv_inv h.isMetric.det, neg_smul]

theorem a_wpOf : (wpOf g).a = (g.lapse ^ 2) • g.slice.inv := /-impl-/ by
  funext i j
  change (-g.inv i.succ j.succ / _) + g.shift i * g.shift j = g.lapse ^ 2 * _
  rw [h.inv_succ_succ, h.inv_zero]
  price +ideal only [h.lapse_pos]

theorem wpOf_good : (wpOf g).Good := /-impl-/ by
  rw [WP.good_iff, h.a_wpOf]
  exact h.slice_posDef.inv.smul (pow_pos h.lapse_pos _)

-- begin internal

private theorem bound_size : 0 ≤ temporalSize g ∧ g.lapse ≤ temporalSize g ∧
    ‖g‖ ≤ temporalSize g ∧ ‖g.inv‖ ≤ temporalSize g := by
  unfold temporalSize
  price +defeq only [h.lapse_pos]

-- end internal

theorem norm_wpOf_le : ‖wpOf g‖ ≤ temporalSize g ^ 3 := /-impl-/ by
  have d (i j) : ‖-g.inv i j / g.inv 0 0‖ ≤ temporalSize g ^ 3 := by
    rw [h.inv_zero]
    price +logs only [g.inv.norm_entry_le i j, h.lapse_pos, h.bound_size]
  unfold wpOf Mat.shift
  rw [Prod.norm_mk, max_le_iff]
  simp only [pi_norm_le_iff_of_nonneg (pow_nonneg h.bound_size.1 3)]
  exact ⟨fun _ _ => d _ _, fun _ => d _ _⟩

theorem wpOf_quad_lo (ξ : X 3) : ‖ξ‖ ^ 2 ≤ temporalSize g ^ 2 * (wpOf g).quad ξ := /-impl-/ by
  have c : ‖g.slice‖ ≤ ‖g‖ := Mat.norm_le (norm_nonneg _) fun _ _ => g.norm_entry_le _ _
  have d := g.inv.norm_entry_le 0 0
  rw [h.inv_zero] at d
  rw [WP.quad_bil, h.a_wpOf, Mat.smul_bil, smul_eq_mul]
  have u := h.slice_posDef
  have t := u.inv.norm_sq_le ξ
  rw [Mat.inv_inv u.isMetric.det] at t
  price +logs only [c, d, t, h.lapse_pos, u.inv.nonneg ξ, h.bound_size]

theorem wpOf_future {v : X 4} : Future (wpOf g).metric dtCov v ↔ Future g dtCov v := /-impl-/ by
  rw [h.metric_wpOf, future_smul (neg_pos.mpr h.inv_zero_neg)]

theorem wpOf_timelike {v : X 4} :
    Timelike (wpOf g).metric dtCov v ↔ Timelike g dtCov v := /-impl-/ by
  rw [h.metric_wpOf, timelike_smul (neg_pos.mpr h.inv_zero_neg)]

theorem wpOf_lightlike {v : X 4} :
    Lightlike (wpOf g).metric dtCov v ↔ Lightlike g dtCov v := /-impl-/ by
  rw [h.metric_wpOf, lightlike_smul (neg_pos.mpr h.inv_zero_neg)]

theorem wpOf_isTime {σ : X 4} : IsTime (wpOf g).metric dtCov σ ↔ IsTime g dtCov σ := /-impl-/ by
  rw [h.metric_wpOf, isTime_smul (neg_pos.mpr h.inv_zero_neg)]

theorem root_wpOf (ξ : X 3) : root (wpOf g) true ξ = Ray.ham g 0 ξ := /-impl-/ by
  rw [root, WP.quad_bil, h.a_wpOf, Mat.smul_bil, smul_eq_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.lapse_pos.le,
    show sign true = 1 from rfl, one_mul, Ray.ham, Ray.energy, Ray.radicand, add_zero]
  rfl

end Temporal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
