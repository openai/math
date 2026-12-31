module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Display
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Bands
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Track
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.VelocityPotentialEstimatesAndHeat
import OAI.Analysis.AsymptoticField.Trajectory.Basic

/-!
# Into the cage: timing and rough budgets

First steps using geometry of the placements. In particular
establish the Euler velocity and initial jet budget for the
deployed vorticity.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.Cage

open Analysis.AsymptoticField ChamberPackets
open scoped FastCol

/-! ## Cage times fall in order -/

section
open HarmonicTransfer Guard BufferedCylinder Day ReelClock Cadence

section
wvariable GridOK

private theorem lo : dStart < t2.gate nodeF :=
  lt_trans (by norm_num [dStart])
    (GridOK.launch₂.trans (GridOK.timed₂.laws.launch_lt GridOK.f.lt.le))

private theorem hi : t2.gate nodeF < launch := by
  apply lt_trans (b := t2.gate t2.m) (GridOK.timed₂.laws.gate_lt GridOK.f.lt le_rfl)
  rw [GridOK.finish₂]
  exact sub_lt_self _ (by norm_num)

end

public theorem byDay : WStep (GridOK Dates) (: Hours) := by
  filter_upwards
  intros
  exact ⟨lo.trans hi, Dates.launch_lt GridOK.b.lt.le,
    Dates.gate_strict GridOK.b.lt le_rfl, Dates.park_lt.trans (by norm_num)⟩

public theorem byClock : WStep (GridOK Scheduled) (: Slots) := by
  filter_upwards
  intros
  refine ⟨?_, ?_, Scheduled.finish⟩
  · rw [Scheduled.entrance]; exact lo
  · rw [Scheduled.entrance]; exact hi

end

/-!
## Isotropic rates

From cap directions. For dot footage use also a time derivative
at some price. The price returns to nominal by interpolation
from pointwise bounds.
-/

section
open Set Metric VR

section
variable [Scale] [Params] [HarmonicTransfer.FarApart]

variable {s : Screen} {I : Set 𝓡} {Ω U : Set AsymptoticVector3}
  {v δ : ℝ} {x : AsymptoticVector3} {t : 𝓡}

/-- Label jet with offsets literally fixed (no angular compensation).
`U` carries the possibly sharper spatial rates. -/
theorem isotropic {f : Pt → AsymptoticVector3} (o : s.Ok)
    (hf : RegularOn f (scope I Ω)) (size : ∀ z ∈ scope I Ω, ‖f z‖ ≤ fee)
    (rates : Rates s I U v f) (ht : t ∈ I)
    (pos : 0 < δ) (width : δ ≤ v⁻¹) (small : δ ≤ sharpRate⁻¹)
    (room : ball x δ ⊆ U) (sub : U ⊆ Ω) (β) :
    JetBound (closedBall 0 δ) (exposeFrame f t β) x fee := by
  obtain ⟨r, A, j⟩ := rates
  refine label_fees hf pos room sub ht size ?_ j β
  intro _ u hu
  have q : ‖(u, (0 : VR.Ang))‖ ≤ δ := max_le hu (norm_zero.trans_le pos.le)
  exact o.mem_cap (norm_zero.trans_le (Real.exp_pos _).le) (q.trans width) (q.trans small)

end

open Inventory in
public theorem meter :
    WStep (HarmonicTransfer.FarApart Inventory.OK Inventory.Released) (: Meter) := by
  filter_upwards
  intros
  have a := OK.ready
  have o := a.patch.screen
  have f := a.look
  have g := Released.mute.band
  have slip : price ≤ fee := by tfast
  have size p (h : p ∈ scope I Ω) := (f.cost p h).Y.trans slip
  have op := VR.scope_open a.isOpen a.patch.isOpen
  have reg : RegularOn y.dot (scope I Ω) := f.Y.reg.cds_univ op [_]
  have full : Focus y l.η := by
    have width : sharpRate⁻¹ ≤ (bill 875)⁻¹ := by tfast
    have pos : 0 < sharpRate⁻¹ := by tfast
    constructor
    · intro t x ht hx bright β
      have room : ball x sharpRate⁻¹ ⊆ {x | x ∈ Ω ∧ tight s x} := by
        intro q h
        rw [mem_ball, dist_eq_norm] at h
        exact ⟨a.patch.margin hx (h.trans_le (by tfast)), o.near bright (h.le.trans width)⟩
      have sub : {x | x ∈ Ω ∧ tight s x} ⊆ Ω := fun _ h => h.1
      exact ⟨isotropic o f.Y.reg size f.tight ht pos width le_rfl room sub β,
        isotropic o reg (fun p h => (f.cost p h).dot.trans slip)
          (f.tight.derive o (Real.exp_pos _) _) ht pos width le_rfl room sub β⟩
    · exact fun _ β => isotropic o g.resolve.reg (fun _ _ => g.size _) g.rates (mem_univ (0 : 𝓡))
        pos width le_rfl (subset_univ _) subset_rfl β
  refine ⟨full, ?_, ?_⟩
  · constructor
    · intro t x ht hx bright β
      have j := full.sharp ht hx bright
      refine ⟨mean_label_fees a.patch.isOpen f.Y.reg ht hx (fun b => (j b).1) β,
        (mean_label_fees a.patch.isOpen reg ht hx (fun b => (j b).2) β).congr ?_⟩
      exact Filter.eventually_of_mem (a.patch.isOpen.mem_nhds hx) fun _ h =>
        dot_mute f.Y.reg op ⟨ht, h, trivial⟩
    · exact fun x β =>
        mean_label_fees isOpen_univ g.resolve.reg (mem_univ (0 : 𝓡)) (mem_univ x) (full.eta x) β
  · intro t x ht hx
    refine isotropic a.patch.screen f.Y.reg size f.Y.rates ht (by tfast) le_rfl (by tfast)
      ?_ subset_rfl 0
    intro v h
    rw [mem_ball, dist_eq_norm] at h
    exact a.patch.margin hx (h.trans_le (by tfast))

end

/-!
## Vorticity and rough velocity

On the film's image we have the nominal velocity, so `Display`
also supplies the Euler equation. The vorticity comes through the
active region of the film, allowing a global jet budget by implicit
jets at the sharp `Meter` rate. Self-velocity prices by Biot–Savart;
first order via the zero-order gradient-BS bound.
-/

open HarmonicTransfer Guard Inventory ReelClock RankOneShear Set Metric
open scoped Matrix Matrix.Norms.Elementwise

section
wvariable Display FarApart Inventory.OK Meter

open Material in
private lemma ω_jet {t} (ht : t ∈ span) (z) :
    JetBound (closedBall 0 (micro 877.3)) (Basin.ω t) z (large 877.3) := by
  refine (Display.smooth.sliceAt ht z).cjet_of_nonzero (Real.exp_pos _).le ?_
  filter_upwards with w hw
  obtain ⟨x, hx, live, rfl⟩ := Display.lift ht hw
  have ti := OK.inside ht
  have bright : s.A x ≤ 0.8 ∨ s.B x ≤ 0.8 :=
    (OK.ready.launch.live (x, 0) live).imp
      (fun h => h.le.trans (by norm_num)) (fun h => h.le.trans (by norm_num))
  have j := (Meter.full.sharp ti hx bright 0).1
  -- Pullback by placement gets the sharp rate, hence so does ω.
  let Z := exposeFrame y.Y t 0
  have det : (jacobianWithin univ Z x).det = 1 :=
    (OK.ready.look.cost (t, x, 0) ⟨ti, hx, trivial⟩).jac
  have rate : 1 ≤ large 877.1 := by tfast
  have sub : closedBall (0 : AsymptoticVector3) (large 877.1)⁻¹ ⊆ closedBall 0 sharpRate⁻¹ :=
    closedBall_subset_closedBall (by tfast)
  have jz : Soft (large 877.1) Z x := (j.mono_set sub).mono (by tfast)
  have prod : Soft (large 877.1) (Basin.ω t ∘ Z) x := by
    have k := (j.cjac (by tfast) subset_rfl).mulVec (Meter.full.eta x 0)
    refine ((k.mono_set sub).mono (by tfast)).congr ?_
    filter_upwards [OK.ready.patch.isOpen.mem_nhds hx] with p hp using Display.omega ht hp
  have out := jz.down rate (by rw [det, norm_one]; exact inv_le_one_of_one_le₀ rate) prod
  exact (out.mono (by tfast)).mono_set (closedBall_subset_closedBall (by tfast))

end

public theorem sail [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Hours Slots Inventory.OK Meter Display
      Atmosphere Forecast Security) (Jib : Sail) := by
  filter_upwards
  intros
  have w := Display.smooth
  have safe {t z} (ht : t ∈ span) (hz : Basin.ω t z ≠ 0) : Secure t z := by
    obtain ⟨x, hx, rfl⟩ := Display.covered ht hz
    exact Display.place ht hx
  have home : Home span 1 Basin.ω :=
    fun _ ht _ h => of_not_not fun k => h.not_ge ((safe ht k).inside (Slots.span_d ht)).1
  have amp : Small span Basin.ω stretch := by
    intro t ht z
    by_cases hz : Basin.ω t z = 0
    · rw [hz, norm_zero]; exact (Real.exp_pos _).le
    obtain ⟨x, hx, rfl⟩ := Display.covered ht hz
    rw [Display.omega ht hx]
    exact Display.small ht hx 0
  -- With u as the test velocity we get exact transport.
  have driven {t} (ht : t ∈ span) :=
    Display.steers ht (u t) (fun _ hx => Display.run ht hx)
  have sol : Sol span Basin.ω := fun _ ht => (driven ht).sol
  have wind := w.selfVel Display.compact
  have h := Atmosphere.smooth.mono Slots.span_d
  have hj {t} (ht : t ∈ span) := Atmosphere.jet (Slots.span_d ht)
  have v : Velocity span 1 u Cloud.H Basin.ω :=
    ⟨h.add wind, h, w, fun _ ht => Atmosphere.sol (Slots.span_d ht), sol, home, fun _ _ => rfl⟩
  -- Biot–Savart bounds v and one derivative at stretch cost.
  have ha : Small span Cloud.H stretch :=
    fun _ ht x => (hj ht x).norm.trans (by tfast)
  have hjac : Small span (RankOneShear.jac Cloud.H) stretch :=
    fun _ ht x => ((hj ht x).cjac (by tfast) subset_rfl).norm.trans (by tfast)
  have small : Small span u stretch :=
    (v.small zero_lt_one ha amp).mono (by rw [one_mul, max_self])
  have small_jac : Small span (RankOneShear.jac u) stretch :=
    (v.small_jac hjac amp).mono (max_self _).le
  refine ⟨⟨w, @amp, @safe, ?_, ?_, wind, v.smooth, fun ht => v.sol ht,
    fun ht x => VGap.iff_zero.mpr ⟨small ht x, small_jac ht x⟩, ?_⟩,
    sol, ?_, home, fun ht => ω_jet ht⟩
  · intro t ht z hz
    obtain ⟨x, hx, rfl⟩ := Display.covered (Slots.late_span ht) hz
    exact Display.late_place ht hx
  · have d : Small deep Basin.ω (micro 310) :=
      fun _ ht => Display.deep (Slots.deep_span ht) (ht.2.trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (cpowN_pos _).le)))
    have m := d.selfVel (w.mono Slots.deep_span) (home.shrink Slots.deep_span) zero_lt_one
    rw [one_mul] at m
    exact fun _ ht x => VGap.iff_zero.mpr
      ⟨m ht x, jac_selfVel w home (Slots.deep_span ht) (d ht) x⟩
  -- Higher spatial jets (rough scale).
  · have b : RankOneShear.Band span (large 877.3) u := by
      apply v.band
      · exact fun _ ht => ⟨_, fun x => (hj ht x).mono_set fun _ hx =>
          mem_closedBall_zero_iff.mpr (le_trans hx (by tfast))⟩
      · exact fun _ ht => ⟨_, fun x => (ω_jet ht x).mono_set fun _ hx =>
          mem_closedBall_zero_iff.mpr (le_trans hx (by tfast))⟩
    exact fun _ ht x => ((b.jet v.smooth small ht x).mono (by tfast)).mono_set fun _ hx =>
      (mem_closedBall_zero_iff.mp hx).trans (by tfast)
  · intro t ht
    funext x
    rw [dt_dirDerivWithin, RankOneShear.curl_cross v.smooth w v.sol sol ht, jac_apply, jac_apply]
    exact eq_sub_of_add_eq (driven ht |>.eqn x)

end PressureFeedback.Cage

end OAI.MathematicalPhysics.NavierStokes
