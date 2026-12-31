module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRSliceEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRTorDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRTorAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

-- internal

/-!
# Forcing in state coordinates

Linearity and estimate for L¹ mass from bounds on partial derivatives.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIR

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set Torus
variable {ι : Type} [Fintype ι] {t u : ℝ}
open MeasureTheory
variable {h j : X 4 → ι → ℝ}

omit [Fintype ι] in
lemma payload (h : X 4 → ι → ℝ) (r : ℝ) : ofRealFields 0 (slice h r) = LF.load h r := /-impl-/ by
  refine Prod.ext (funext fun i => ?_) rfl
  simp [ofRealFields, ofFields, LF.load, fc_zero]

omit [Fintype ι] in
lemma load_zero : LF.load (0 : X 4 → ι → ℝ) = 0 := /-impl-/
  funext fun _ => loadV_zero

omit [Fintype ι] in
lemma load_smul (c : ℝ) (h : X 4 → ι → ℝ) (r : ℝ) :
    LF.load (c • h) r = (c : ℂ) • LF.load h r := /-impl-/ by
  simp only [LF.load, fcr, slice, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Prod.smul_mk, smul_zero, Pi.smul_def, Prod.mk.injEq, true_and]
  exact funext fun i => fc_smul (c : ℂ) (fun x => h (X.cons r x) i)

lemma load_add (hh : ContinuousOn h (strip t u)) (hj : ContinuousOn j (strip t u))
    {r : ℝ} (hr : r ∈ Icc t u) : LF.load (h + j) r = LF.load h r + LF.load j r := /-impl-/
  (sub_eq_iff_eq_add).mp
    ((loadV_sub ((slice_cont hh hr).add (slice_cont hj hr)) (slice_cont hj hr)).symm.trans
      (congrArg loadV (add_sub_cancel_right _ _)))

lemma load_sum {α : Type} (s : Finset α) {f : α → X 4 → ι → ℝ}
    (hf : ∀ i, ContinuousOn (f i) (strip t u)) {r : ℝ} (hr : r ∈ Icc t u) :
    LF.load (∑ i ∈ s, f i) r = ∑ i ∈ s, LF.load (f i) r := /-impl-/
  map_sum_on (ContinuousOn · (strip t u)) (LF.load · r)
    (fun hx hy => hx.add hy) continuousOn_const
    (fun hx hy => load_add hx hy hr) (fun i _ => hf i)

variable (ι)

lemma payload_mass (htu : t < u) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {h : X 4 → ι → ℝ} {C}, SPer (Icc t u) h →
      JetsBd n h (strip t u) C →
      (Y ι).Mass n (LF.load h) (volume.restrict (Icc t u)) (K * C) := /-impl-/ by
  obtain ⟨F, hF, h⟩ := slice_bd (ι → ℝ) n
  refine ⟨(u - t) * (2 * Fintype.card ι * F), by positivity, fun {_ _} hp hb => ?_⟩
  simpa only [mul_assoc] using mass_load (s := n) htu.le hb.smooth.continuousOn
    (fun _ hr => (h hp (hb.subset brick_sub) _ hr).lower (by linarith only))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIR
