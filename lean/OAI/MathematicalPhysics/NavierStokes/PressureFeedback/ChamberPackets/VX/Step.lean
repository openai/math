module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.TrialAtmosphere
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Realizes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Weft
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Castle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Manifest
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Scenery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX.License
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Score
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.Analysis.AsymptoticField.VectorRepresentatives

/-!
# Through the license

Deploy the solver including sharp pilot pricing, from nominal
geometry and timing.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ChamberPackets.VX

open Analysis.AsymptoticField Set IV Main Downbeat LayerGeneration Cage Filter
open scoped FastNormed FastVector FastPacket

/-! ## Credentialing the stage -/

/-- Stage credentials ready at the reference. -/
public class Staged [Params] [Scale] [Premiere] [Cage.Cloud] [PhysicalCascade.Almanac] [Scenery] :
    Prop where
  clearance : Ev i, Clearance (daylight i) i
  stage : Ev i, RN.Stage (daylight i) (Scenery.c i) (Scenery.f i)

private theorem room : ∀ᶠ p in separated, ∀ [Scale],
    @PhysicalCascade.pad p ≤ (0.01 : ℝ) ∧
      (Ev i, @PhysicalCascade.acr _ p 1062 i ≤ @PhysicalCascade.cash _ p 218 i / 1000) := by
  have h : ∀ᶠ p in separated, @PhysicalCascade.pad p ≤ 0.01 := by separate
  have e : ∀ᶠ p in separated, @HarmonicTransfer.Ex.Rc p - p.S 1062 < p.S 218 := by separate
  filter_upwards [h, e] with p h e scale
  refine ⟨h, ?_⟩
  filter_upwards [holds_mul_scalePower_le e 1000] with i hi
  exact (le_div_iff₀' (by norm_num)).mpr hi

public theorem arrangeStage :
    WStep (Venue.Ap Prepares Ready
      PhysicalCascade.Classic ReelClock.Fixed Scenery.Timed Portico Fortified
      AmbientField.TrajectoryColumnBounds.Prices Scenery.Seated) (: Staged) := by
  filter_upwards [room, provided_ready] with p le ready
  intro scale
  intros
  refine (fun h : (Ev i, Clearance (daylight i) i ∧
    RN.Stage (daylight i) (Scenery.c i) (Scenery.f i)) =>
      ⟨(holds_and.mp h).1, (holds_and.mp h).2⟩) ?_
  obtain ⟨hpad, space⟩ := @le scale
  filter_upwards [Venue.Ap.length, Prepares.length, Ready.times,
    PhysicalCascade.Classic.good, Portico.good, Fortified.bill,
      AmbientField.TrajectoryColumnBounds.Prices.basis.roll, ready,
    Scenery.Seated.primed, space]
    with i booth length start stamp suit bill sky ready primed space

  let s := daylight i
  let f := Scenery.f i
  have a : f.a = s.a := (Scenery.Timed.a i).trans (congrFun ReelClock.Fixed.entrance i)
  have b : f.b = s.b := (Scenery.Timed.b i).trans (congrFun ReelClock.Fixed.finish i)
  have period : s.L = PhysicalCascade.cash 218 i := length.trans booth
  have sub : s.I ⊆ PhysicalCascade.wakes i := by
    apply Icc_subset_Icc_left
    rw [Prepares.stop_eq] at start
    exact le_trans (by norm_num) start.1
  have times : f.period = s.I := by unfold Staff.period; rw [a, b]
  constructor
  · rintro t ht y ⟨_, ⟨x, hx, rfl⟩, hy⟩
    have core := suit.core (times.symm ▸ ht) hx
    rw [one_div] at hy
    have near := stamp.d.near (sub ht) (sub ht) (by
      rw [sub_self, abs_zero]; exact (inv_pos.mpr (scalePower_pos _ _)).le) hy
    have : ∀ u v : ℝ, 0.98 ≤ u → |v - u| ≤ 0.01 → 0.86 ≤ v := by
      intro _ _ hi d; linarith only [hi, (abs_le.mp d).1]
    have h := this _ _ core (near.trans hpad)
    refine ⟨?_, h⟩
    have h' := (stamp.d.small (sub ht) (le_trans (by norm_num) h)).trans space
    rw [← period] at h'
    linarith only [h', norm_nonneg y]

  change RN.Stage s _ f
  refine
    { primed with
      a := a
      b := b
      period := period
      room := ?_
      ambient := ?_
      jet := ?_
      w := fun _ => rfl
      castle := fun t y => by rw [suit.vorticity]; exact bill.small ..
      castle_jet := fun t => by rw [suit.vorticity]; exact bill.jet _
      det := suit.det
      residual := ?_ }
  · intro t x hx
    have mem : clip f.a f.b t ∈ f.period :=
      ⟨le_max_left .., max_le primed.woven.duration.le (min_le_right ..)⟩
    have wk := suit.work mem hx
    have norm := stamp.d.small (sub (times ▸ mem)) (le_trans (by norm_num) wk)
    have frozen : f.Y₀ (clip f.a f.b t) = f.Y₀ t :=
      congrArg (slice · 0) (primed.woven.panel.frozen t)
    rw [period, ← frozen]
    exact norm.trans space
  · rw [period]
    exact CxPer.cxRPer ⟨cxOn_of_contDiff sky.smooth, fun t _ => sky.per t⟩
      (scalePower_pos ..) isCompact_Icc
  · intro t ht k
    have fee : (bills i).a 299.5 ≤ (bills i).a 510 := by spend []
    have shrink : ((bills i).a 510)⁻¹ ≤ ((bills i).a 23)⁻¹ := by spend []
    exact ((sky.price k (sub ht)).shrink shrink).weaken fee
  · intro t x ht hx
    rw [vortex, suit.vorticity]
    exact suit.speed (times.symm ▸ ht) hx

/-! ## Issuing the license

We pass through the raw solver once for the coarse visit with its
optional finer readings. Pilots are used both in the rough solve
and on the compact momentum returned by a sharp call. In particular
we do not need to identify momentum by uniqueness, or to
differentiate a Colombeau momentum representation.
-/

section

/-- Close the final agreement test in the ultrametric; no accumulation
cost for using two comparison stages. -/
private theorem reconcile [Scale] {W : RepresentativeSequence ℝ}
    {w : 𝓡} (hw : Represents W w) (hW : Ev i, 1 ≤ W i)
    {x y : RepresentativeSequence R3} {b : AsymptoticVector3} (hx : VNear x b (‖w‖ ^ 2)⁻¹)
    (h : Ev i, ‖y i - x i‖ ≤ voucherError (W i)) :
    VNear y b (‖w‖ ^ 2)⁻¹ := by
  obtain ⟨a, ha, hab⟩ := hx
  have nw : w ≠ 0 := (zero_lt_one.trans_le (Represents.one.le hw hW)).ne'
  have r := (hw.pow 2).inv (pow_ne_zero _ nw)
  refine VNear.shift ?_ hab
  have e := Real.exp_log (show 0 < (‖w‖ ^ 2)⁻¹ by positivity)
  rw [← e, VNear.exp_iff ha]
  refine (r.norm_le_exp_iff.mp (by rw [e]; simp)).mono ?_
  internal i
  refine h.trans (le_trans ?_ (le_abs_self _))
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hW (by decide))

variable [Params] [Scale] [Scenery] [Premiere]
  [Cache] [Width] [FourierSynthesis.Machine] [View] [Spotlight]
  [Theater] [Relay.Helm] [Scenery.Playbill]

private theorem launches {c : Call} {R : RepresentativeSequence Entry.Register}
    {r : RepresentativeSequence ℝ} {π}
      (given : Entry.Given Scenery.c Premiere.program FourierSynthesis.Machine.spectrum
      View.S Spotlight.fire c.W c.echo c.x R r π)
    {q} (tone : Tone c r q) :
    (Ev i, Entry.Marked (Scenery.c i) (π i)) ∧
      q.Launches Theater.scene Scenery.c π := by
  cases q with
  | echo =>
    have h := given.marked (Or.inl tone)
    exact ⟨h, h⟩
  | known | cast =>
    obtain ⟨_, K, info, solo⟩ := tone
    have hk : Entry.Carried Scenery.c Premiere.program FourierSynthesis.Machine.spectrum View.S
        Spotlight.fire c.echo K r :=
      ⟨info.lights, solo, fun y hy => Scenery.Playbill.active (info.kept y hy)⟩
    exact ⟨given.marked (Or.inr ⟨K, hk⟩), fun _ y hy =>
      info.introduces y ▸ given.nominal K hk hy⟩
  | curb | air | dark =>
    change Entry.Dark .. at tone
    exact ⟨given.marked (Or.inl tone.1), given.zero tone⟩

private theorem emit
    (pin : Entry.PinnedBank Cache.p)
    (pilots : Cargo.Pilots Theater.scene Scenery.c Scenery.f)
    (entry : Entry.EntryTheorem)
    (ready : Ev i, (bills i).Ready)
    (solver : Ev i, RN.SolverLaw (bills i))
    {H} (stage : Ev i, RN.Stage (schedule H i) (Scenery.c i) (Scenery.f i)) :
    Licensed H := by
  intro c admitted
  obtain ⟨_, scene⟩ := Scenery.Playbill.scene
  obtain ⟨R, issued⟩ := entry Cache.p pin _ _ _ _ _ _ _ scene 500 le_rfl _ _ _ _ _ admitted.visit
  -- Raw visit once.
  have : ∃ n : RepresentativeSequence Movie, Ev i, RN.Receipt
    (schedule H i) (Scenery.c i) (Scenery.f i) (c.W i)
      (c.l i) (R i) (.atTime (schedule H i).a (c.x i).C) (n i) := by
    rw [← holds_exists]
    filter_upwards [solver, stage, pilots.coerces, issued.good, admitted.eligible]
      with i _ hs hc hr he
    exact RN.receipt hs hc he hr
  obtain ⟨n, hn⟩ := this
  refine ⟨n, hn.mono (fun _ h => h.coarse), hn.mono (fun _ h => h.begins), ?_⟩
  intro r wind q ask w hw
  obtain ⟨π, given⟩ := issued.offer r ask.bound
  obtain ⟨good, launch⟩ := launches given ask.tone
  -- File sharp report with pilot comparison.
  have : Ev i, ∃ m report,
      Cargo.Loaded (Scenery.c i) (Scenery.f i) (c.W i) (π i) (wind i) m ∧
      Filed (bills i) (schedule H i) (c.W i) (r i • (n i).w₁) report ∧
      RN.Tags (schedule H i) (Scenery.f i) (c.W i) m report := by
    filter_upwards [hn, ask.bound, ask.breeze, good, given.hand] with i hi hr hb hg hand
    obtain ⟨_, _, hrig, rest⟩ := hi.sharpen hr hb hand
    exact ⟨_, _, hrig.loaded hg.support, rest⟩
  simp only [holds_exists, holds_and] at this
  obtain ⟨m, report, loaded, filed, tags⟩ := this
  obtain ⟨M, forecast, close⟩ :=
    pilots.grants _ hw _ _ _ loaded q ⟨ask.valid, launch, ask.winds⟩
  refine ⟨report, M, filed, forecast, ?_⟩
  intro T t Y y ht hT hy
  have hin : Ev i, T i ∈ (Scenery.f i).period := by
    internal i [stage, hT]
    rwa [Staff.period, stage.a, stage.b]
  have hW : Ev i, 1 ≤ c.W i := by
    filter_upwards [ready, admitted.eligible] with i _ e
    exact le_trans (by spend []) e.voucher.low
  apply reconcile hw hW (close ⟨ht, hin⟩ hy)
  internal i [tags, hT]
  exact tags _ hT _

end

public theorem issue [Entry.EntryTheory] [RN.SolverLawTheory] :
    WStep (Staged Cache.Pins Cargo.Afloat Scenery.Playbill) (: Ward) := by
  filter_upwards [Entry.EntryTheory.invoke, RN.SolverLawTheory.provided,
    provided_ready] with p entry solve ready
  intros
  exact ⟨Staged.clearance,
    emit Cache.Pins.has Cargo.Afloat.pilots entry ready solve Staged.stage⟩

end PressureFeedback.ChamberPackets.VX

end

end OAI.MathematicalPhysics.NavierStokes
