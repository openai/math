module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Depth
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VShift
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Bounded arguments and sectors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec

def tau : ℂ := 2 * Real.pi * Complex.I

lemma tau_ne : tau ≠ 0 := by simp [tau,Real.pi_ne_zero]

variable {I : Type}

lemma log_qexp (w : I → ℂ) (i) :
    Real.log ‖qexp w i‖ = -(2 * Real.pi * (w i).im) := by rw [norm_qexp,Real.log_exp]

def phase : Bool → ℂ
  | false => 1
  | true => -1

lemma phase_ne (b) : phase b ≠ 0 := by cases b <;> simp [phase]

def slitLog (b : Bool) (z : ℂ) :=
  (Complex.log (phase b * z) - Complex.log (phase b)) / tau

lemma exp_slitLog (b) {z} (hz : z ≠ 0) :
    Complex.exp (tau * slitLog b z) = z := by
  rw [slitLog, mul_div_cancel₀ _ tau_ne, Complex.exp_sub,
    Complex.exp_log (mul_ne_zero (phase_ne b) hz), Complex.exp_log (phase_ne b)]
  field_simp [phase_ne]

lemma re_slitLog (b) (z) : |(slitLog b z).re| ≤ 1 := by
  have h : 0 < 2 * Real.pi := by positivity
  rw [slitLog, show tau = Complex.I * ↑(2 * Real.pi) by push_cast; rw [tau,mul_comm],
    ← div_div, Complex.div_ofReal_re]
  simp
  rw [abs_div, abs_of_pos h, div_le_one h]
  simpa [Complex.log_im] using (abs_sub _ _).trans ((add_le_add (Complex.abs_arg_le_pi (phase b*z))
    (Complex.abs_arg_le_pi (phase b))).trans_eq (two_mul _).symm)

lemma analytic_slitLog (b) {z} (hz : phase b * z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (slitLog b) z :=
  (((analyticAt_clog hz).comp (analyticAt_const.mul analyticAt_id)).sub
    analyticAt_const).div analyticAt_const tau_ne

def slitSector (b : Finset I) (σ : I → Bool) : Set (I → ℂ) :=
  {w | ∀ i ∈ b, phase (σ i) * w i ∈ Complex.slitPlane}

lemma isOpen_slitSector (b : Finset I) (σ : I → Bool) : IsOpen (slitSector b σ) :=
  isOpen_iff_mem_nhds.mpr fun _ h => show ∀ᶠ w in 𝓝 _, w ∈ slitSector b σ from
    b.eventually_all.mpr fun i hi => (continuous_const.mul (continuous_apply i)).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (h i hi))

lemma exists_slitSector {b : Finset I} {w} (hw : w ∈ away b) :
    ∃ σ, w ∈ slitSector b σ := by
  classical
  refine ⟨fun i => if w i ∈ Complex.slitPlane then false else true, fun i hi => ?_⟩
  dsimp only
  split
  · simpa [phase]
  · rename_i hn
    simpa [phase] using (Complex.mem_slitPlane_or_neg_mem_slitPlane (hw i hi)).resolve_left hn

lemma slit_div {r : ℝ} (hr : 0 < r) {z} (hz : z ∈ Complex.slitPlane) :
    z / r ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.div_ofReal_re, Complex.div_ofReal_im]
  exact hz.imp (fun h => div_pos h hr) (fun h => div_ne_zero h hr.ne')

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
