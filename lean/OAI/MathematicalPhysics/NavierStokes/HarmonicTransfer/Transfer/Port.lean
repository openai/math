module

public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition
import Mathlib.Data.Nat.Choose.Multinomial
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match.JetHistoriesWithRateProfile
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match.RegularReturn
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Exhale
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.TaylorMatching
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

/-!
# Constructing the two port matches

Match the singular port by warping and the regular port by correcting
the request. From time $3/4$ onward, the request vanishes and the
costs of the two corrections bound the regular return. The cavity
estimates then follow from `nearField_of_return_eq`.

Two steps:
* Convert the Match solution and delivery equations to exact port matches.
* Use the regular match for precision in observations on the side deck,
  and to compare fields (for return diagnostics).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Transfer

open Analysis.AsymptoticField Slot Set Filter Metric
open scoped Topology FastNormed FastCol FastVector FastRealJet FastVJet

/-! ## Transfer identities -/

section
open Program TwoRegionControl Match
variable [Scale] [Params]

section Singular
variable {d : ℕ} {e e' j : Wave d}

private theorem replace (h : Warped e j) (he : EqOn e e' collar) : Warped e' j := by
  have eqn : EqOn (preWarp e' j) (preWarp e j) collar :=
    fun _ ht => congrArg (· + _) (he ht).symm
  have ev {t} (ht : t ∈ collar) : preWarp e' j =ᶠ[𝓝 t] preWarp e j :=
    eventually_of_mem (collar_open.mem_nhds ht) eqn
  exact {
    reg := h.reg
    reg_pre := h.reg_pre.congr eqn
    exact_warp := fun t ht => (h.exact_warp t ht).trans (eqn (warp_collar t)).symm
    through := fun t ht => (h.through t ht).trans
      (eqn (warp_through ht ▸ warp_collar t)).symm
    error := fun t ht => by rw [eqn (le_mem_collar ht)]; exact h.error t ht
    der := h.der
    der_pre := fun t ht => by rw [(ev ht).deriv_eq]; exact h.der_pre t ht
    jet_pre := fun t ht => (h.jet_pre t ht).congr (ev ht)
  }

variable [FarApart]

private theorem sing_jet (h : Warped e j) (s) (hs : s ∈ collar) :
    JetBound (stepsAt s) j s emitAmp := by
  have sub : stepsAt s ⊆ stepsAt (warp s) :=
    steps_sub ((Real.exp_pos _).trans_le (le_max_left _ _))
      (max_le_max le_rfl (rapid_mono (warp_le s)))
  have low : Slot.inner s ≤ rapid s :=
    envelope_depth_mono s (Nat.sub_le _ _)
  have ev := eventually_of_mem (collar_open.mem_nhds hs)
    (fun t ht => h.exact_warp t (phi_collar ht))
  exact (((h.jet_pre _ (warp_collar s)).mono_set sub).comp
    (jet_warp (low.trans (le_max_right _ _)))).congr ev

private theorem sing_negative {y : Trial d} (h : y.OK) (s) (hs : s ≤ 0) :
    y.sing s = 0 := by
  rw [Trial.sing, h.slow.emit.early hs,
    h.fast.emit.early (phi_mono (hs.trans onset_pos.le)), add_zero]

end Singular

section Regular

variable {d : ℕ} {request : Wave d} {y : Trial d} {r : Readouts d}
  [FarApart]

private def corrected (request : Wave d) (y : Trial d) : Wave d :=
  fun s => request s + y.slow.ret s + y.fast.ret s

private theorem corrected_early (h : y.OK) (s) (hs : s ≤ onset) :
    corrected request y s = request s := by
  rw [corrected, h.slow.ret.early hs, h.fast.ret.early (hs.trans onset_lt_kick.le),
    add_zero, add_zero]

omit [FarApart] in
private theorem corrected_exact {s : 𝓡} {v : Col (VJet d)} (hs : s ∈ collar)
    (h : y.Matches r) (hq : request (phi s) = 0)
    (hl : v + down (phi s) (y.slow.ret (phi s)) = request s + r.regular s) :
    corrected request y s = v + down (phi s) (corrected request y (phi s)) := by
  have aux {Y : Type} [AddSemigroup Y] {q a b v w f u : Y}
      (hl : v + w = q + f) (hr : a + b = f + u) :
      q + a + b = v + (w + u) := by rw [add_assoc, hr, ← add_assoc v, hl, add_assoc]
  unfold corrected
  rw [hq, zero_add, map_add]
  exact aux hl (h.reg _ hs)

omit [FarApart] in
private theorem slow_est (hp : Playable request) (h : y.OK) :
    Pulse collar (fun _ => scalePowerNorm 4) (fun t => request t + y.slow.ret t) cost := by
  have hq : Pulse collar (fun _ => scalePowerNorm 4) request cost :=
    ⟨hp.reg.mono (subset_univ _),
     fun t _ => (hp.jet t).mono_set
       (fun _ hv => le_trans hv (show (scalePowerNorm 4)⁻¹ ≤ step by trop []))⟩
  exact (hq.add ((h.slow.ret.pulse.restrict (subset_univ _)).faster rhoS_pos
    (fun t _ => (rhoS_le t).trans (by trop [])))).mono (max_le le_rfl (by trop []))

private theorem corrected_est (hp : Playable request) (h : y.OK) :
    Pulse collar (fun t => max (scalePowerNorm 4) (rapid t)) (corrected request y) cost :=
  (((slow_est hp h).faster (fun _ => Real.exp_pos _) (fun _ _ => le_max_left _ _)).add
    (h.fast.ret.pulse.faster rapid_pos (fun _ _ => le_max_right _ _))).mono
      (max_le le_rfl (by trop []))

omit [FarApart] in
private theorem corrected_der (hp : Playable request) (h : y.Matches r)
    (s) (hs : s ∈ collar) : ‖deriv (corrected request y) s‖ ≤ scalePowerNorm 15 := by
  have hslo := slow_est hp h.ok
  have hd := (hslo.regAt hs).diff.hasDerivAt.add (h.ok.fast.ret.jet hs).reg.diff.hasDerivAt
  rw [show deriv (corrected request y) s = _ from hd.deriv]
  exact um_add ((hslo.der hs (Real.exp_pos _)).trans (by trop []))
    ((h.der_ret _ hs).trans (by trop []))

end Regular

omit [Scale] [Params] in
theorem echo : WStep (FarApart AlgebraLaw) (: Echo) := by
  filter_upwards
  intros
  obtain ⟨y, r, h, he, hj, hl, ho⟩ := AlgebraLaw.matched
  have hh : Event.H = corrected request y := funext he
  have est := corrected_est AlgebraLaw.play h.ok
  have warp : Warped broadcast Event.J := hj.symm ▸ replace h.warped (fun t ht => ho t ht)
  exact {
    agree := hh.symm ▸ corrected_early h.ok
    late_return_bound := by
      intro s hs hlate
      simpa only [AlgebraLaw.request_eq_zero s hlate, sub_zero]
        using h.ok.norm_regular_sub_request_le hs (he s)
    exact_eq := by
      intro s hs
      have late : (0.75 : 𝓡) ≤ phi s := le_trans (by norm_num [phi_zero]) (phi_mono hs.1)
      rw [hh]
      exact corrected_exact (le_mem_collar hs.2) h
        (AlgebraLaw.request_eq_zero _ late) (hl _ hs)
    negative := hj.symm ▸ sing_negative h.ok
    warp := warp
    reg := hh.symm ▸ est.reg
    jet := hh.symm ▸ fun _ hs => est.jet hs
    der := hh.symm ▸ corrected_der AlgebraLaw.play h
    sing := sing_jet warp
  }

variable [Capacity] [Nominal] [Stress] [Event]

/-- When the input is causal, both terms of `preWarp` vanish at early times with zero fade. -/
theorem preWarp_eq_zero [HarmFrame] (causal : ∀ s, s ≤ 0 → Event.J s = 0)
    {s} (hs : s ≤ 1) (e : Nominal.fade s = 0) :
    preWarp broadcast Event.J s = 0 := by
  have src : source s = fun _ => 0 := funext fun _ => by rw [source, e, zero_smul]
  rw [preWarp, singularPort_psi_eq_zero causal hs, map_zero, add_zero, broadcast, src, exhale_zero]

end

theorem nearField [HarmColRecovery] [HarmCol] [HarmColShift] [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Capacity.PortLaw Proper Foundation Echo) (: NearField) := by
  filter_upwards
  intros
  exact nearField_of_return_eq Echo.reg Echo.exact_eq

end HarmonicTransfer.Transfer

end

end OAI.MathematicalPhysics.NavierStokes
