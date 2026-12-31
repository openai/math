module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Splice
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Incident.IncidentProfiles
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Tale
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Glue
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule

/-!
# Gluing the pre- and post-cut layers separately

Produce the post-cut layer, parameterized by all outer dials (before
any matching). Likewise produce a pre-cut layer for each appropriate
packing input. They have a common ambient and tension prescription
when the dials correspond. They need *not* agree across the cut
at this stage — see Close for that final gluing, after matching.

Across the other seams we have clean exact gluing (even with the dials
still variable); we can use readings that straddle these seams.

In parallel to the splicing mechanism in the solvers
(`HyperfiniteJoining.Splice`); now also gluing with an archive piece,
without propagating stability here.
-/

open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative Harmonic.SolidHarmonic
open PotentialTheory.BiotSavart
open scoped AsymptoticField.Hyperfinite AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.JoinedLayer
open scoped AsymptoticField.FastCol FastVJet FastControl FastPack
open AsymptoticField Set Slot Transfer ChamberSolution HyperfiniteJoining

/-! ## Two halves -/

section
variable [Scale] [Params]

/-- Time domain from the cut (a little before). -/
def suffixTime : Set 𝓡 := foldStage ∪ ChamberSolution.hours

/-- Time domain up to the cut (a little past). -/
def prefixTime [BufferedCylinder.Signal] : Set 𝓡 := rtStage ∪ tipStage

theorem open_fold : OpenRep foldStage := openRep_stage ..

theorem open_suffix : OpenRep suffixTime := open_fold.union open_hours

theorem open_prefix [BufferedCylinder.Signal] : OpenRep prefixTime :=
  (openRep_stage ..).union (openRep_stage ..)

variable [Tick]

theorem suffix_eq : suffixTime = after Slot.flip ∩ collar :=
  union_end Tick.fold.le before_entry

theorem early_or_suffix {s} (hs : s ∈ collar) : s ∈ early ∨ s ∈ suffixTime := by
  rw [early, suffix_eq]
  exact (le_total s Slot.flip).imp Or.inl (fun h => ⟨Or.inl h, hs⟩)

theorem suffix_after {s} (hs : s ∈ suffixTime) : TwoRegionControl.tBack < s :=
  (Tick.rt.trans Tick.tip).right (suffix_eq ▸ hs : s ∈ after Slot.flip ∩ collar).1

omit [Tick] in
theorem phi_archive {s} (hs : s ∈ Icc 0 last) : phi s ∈ hours :=
  ⟨after_of_le ((show ChargingGeometry.entry ≤ 1 by norm_num [ChargingGeometry.entry]).trans
    (phi_zero ▸ phi_mono hs.1)), phi_collar (le_mem_collar hs.2)⟩

open BufferedCylinder
variable [Signal] [SignalOK] [FarApart]

theorem prefix_eq : prefixTime = stage Signal.launch Slot.flip :=
  stage_union rt_end.le Tick.tip.le

theorem prefix_edges : prefixTime = after Signal.launch ∩ early := by
  rw [prefix_eq, stage_eq launch_flip.le, early]

theorem two_overlap : prefixTime ∩ suffixTime = stage Slot.flip Slot.flip := by
  rw [prefix_eq, suffix_eq, inter_end launch_flip.le before_flip]

theorem both_times : prefixTime ∪ suffixTime = after Signal.launch ∩ collar := by
  rw [prefix_eq, suffix_eq, union_end launch_flip.le before_flip]

variable [Page]

theorem day_of (h : Page.launch = Signal.launch) : prefixTime ∪ suffixTime = Page.day := by
  rw [both_times, ← h, inter_comm]
  rfl

theorem tock_of (h : Page.launch = Signal.launch) : Tock := by
  refine {
    launch := h
    past := h ▸ past_launch
    future := h ▸ future_launch
    day := day_of h
    interval := fun _ ht => ⟨le_mem_collar ht.2, Or.inl ht.1⟩
    ord := collar_ord.inter (upper_after _).ordConnected }

end

/-!
## Common ambient and stress for all phases

The layer family uses a single prescription (even on the overlaps)
once the parameters are set. In the first part up to the end of Plus
it is precisely the nominal main signal, while later it includes
slot-incident (two-way correction inputs, including singular;
extended prescription) and program exactly.
-/

section
variable [Scale] [Params] [Capacity] [Program.Script] [Nominal]

/-- Velocity of the ambient, outside the zone using the extended incident. -/
def Both.vector (q : Both) (s : 𝓡) :=
  if s < TwoRegionControl.tBack then VJet.ceval (Nominal.main s)
  else Program.play q.1 s + Incident.slotVel q.2.veil s

/-- Which ambient and tension we get on a given interval. -/
structure Lines (q : Both) (I : Set 𝓡)
    (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (γ : 𝓡 → 𝓡) : Prop where
  ambient : EqOn q.vector v I
  gamma : EqOn Nominal.gamma γ I

def tipWave [Tip.Cmd] (c : Tip.Ctrl) (s : 𝓡) := VJet.ceval (Tip.Cmd.wave c s)

/-- The prescription matches across all phases (even before gluing
or setting dials). -/
class Scripted [BufferedCylinder.Signal] [Program.Percent] [Tip.Cmd]
    [Router] [FoldingLayer.Cmd] [MovingLoop] [MovingLoop.Wind] : Prop where
  reg : Regular Nominal.gamma
  bound (s) : ‖Nominal.gamma s‖ ≤ 1
  main : ∀ q ∈ bothSet, ∀ s ≤ TwoRegionControl.tBack,
    q.vector s = VJet.ceval (Nominal.main s)
  rt : ∀ q ∈ bothSet, Lines q rtStage BufferedCylinder.command BufferedCylinder.gamma
  tip : ∀ q ∈ bothSet, Lines q tipStage (tipWave q.1.trim) (fun _ => 1)
  fold : ∀ q ∈ bothSet, Lines q foldStage FoldingLayer.velocity (fun _ => 1)
  archive : ∀ q ∈ bothSet, Lines q ChamberSolution.hours (ChamberSolution.input q.prompt) (fun _ => 1)

end

section
open Tick BufferedCylinder Program TwoRegionControl

section
variable [Scale] [Params] {s : 𝓡}

variable [FarApart] [Signal] [SignalOK]

private theorem early_total (hs : s ≤ tBack) : Signal.total s = Signal.before s := by
  have e : Signal.after s = 0 := by
    by_contra h
    exact (SignalOK.after.supp h).1.not_ge (hs.trans back_lt.le)
  rw [Signal.total, Pi.add_apply, e, add_zero]

wvariable Excursions

private theorem late_gamma (hs : s ∈ after tEnd) : Nominal.gamma s = 1 := by
  have gap : Spaced (tEnd - gap) tEnd := by
    refine ⟨sub_lt_self _ gap_pos, ?_⟩
    rw [sub_sub_cancel, norm_gap]
    trop []
  have e : Signal.dip s = 0 := by
    by_contra h
    exact (SignalOK.dip_supp h).2.not_ge (gap.right hs).le
  rw [Excursions.gamma, e, zero_mul, sub_zero]

end

section
wvariable Tick Script Nominal FarApart

private theorem dry [HarmColAlgebra] {q : Both} (hq : q ∈ bothSet)
    {s} (hs : tBack ≤ s) (h : s ∈ before ChargingGeometry.entry) :
    q.vector s = play q.1 s := by
  rw [Both.vector, ite_eq_right (not_lt.mpr hs),
    Incident.earlyVel hq.2 (arch.left h).le, add_zero]

wvariable Excursions SignalOK

section
wvariable Reference OnRT

variable [HarmColAlgebra]

private theorem rt_lines {q : Both} (hq : q ∈ bothSet) :
    Lines q rtStage BufferedCylinder.command BufferedCylinder.gamma := by
  refine ⟨fun s hs => ?_, fun s _ => Excursions.gamma s⟩
  rcases lt_or_ge s tBack with l | l
  · rw [Both.vector, ite_eq_left l, Reference.main, command, early_total l.le]
  have k := before_mono (tip.trans fold).le (stage_before hs)
  rw [dry hq l k, OnRT.eq hq.1 (stage_right rt.le hs l), command,
    SignalOK.total_eq_after (watch.reset_back.le.trans l)]

end
end

theorem Steps.score [HarmColAlgebra] :
    WStep (FarApart Tick Reference Excursions SignalOK OnRT OnTip OnFold OnAccel Router MovingLoop)
        (: Scripted) := by
  filter_upwards with p
  intros
  exact {
    reg := by
      rw [funext Excursions.gamma]
      exact (RegularOn.const _).sub (SignalOK.dip_regular.mul (RegularOn.const _))
    bound s := by
      rw [Excursions.gamma]
      have h := AsymptoticField.norm_mono (SignalOK.dip_bound s).1 (SignalOK.dip_bound s).2
      trop [h, Percent.bound]
    main q hq s hs := by
      rcases hs.lt_or_eq with l | rfl
      · rw [Both.vector, ite_eq_left l]
      have h : tBack ∈ rtStage := Icc_subset_stage ⟨future_launch.le, rt.le⟩
      rw [(rt_lines hq).ambient h, Reference.main, command, early_total le_rfl]
    rt _ h := rt_lines h
    tip q h := by
      refine ⟨fun s hs => ?_, fun _ hs => late_gamma (stage_after hs)⟩
      rw [dry h (rt.right (stage_after hs)).le (before_mono fold.le (stage_before hs))]
      exact OnTip.eq h.1 hs
    fold q h := by
      refine ⟨fun s hs => ?_, fun _ hs => late_gamma (after_mono tip.le (stage_after hs))⟩
      rw [dry h ((rt.trans tip).right (stage_after hs)).le (stage_before hs)]
      exact OnFold.eq h.1 hs
    archive q h := by
      refine ⟨fun s hs => ?_, fun _ hs => late_gamma (after_mono (tip.trans fold).le hs.1)⟩
      have l := ((rt.trans tip).trans fold).right hs.1
      rw [Both.vector, ite_eq_right l.not_gt]
      rw [OnAccel.eq h.1 hs.1]
      rfl
  }

end

/-! ## Reads from the packing pieces -/

section
variable [Scale] [Params]

/-- Read L from M on time set I, in the common stress germ. -/
def Reads (I : Set 𝓡) (L M : Vortex) : Prop := EqOn L M (scope I)

theorem Reads.agrees {I L M} (h : Reads I L M) {s} (hs : s ∈ I) :
    LocalAgreement L M s :=
  scope_agrees h hs

theorem Reads.chain {I L M J N} (h : Reads I L M) (k : Reads J M N)
    (s : J ⊆ I) : Reads J L N :=
  fun _ hp => (h ⟨s hp.1, hp.2⟩).trans (k hp)

open Metric
variable [Stress]

/-- Combined exterior-read jet for one of the packing stages. -/
theorem Reads.exterior {I L M} (h : Reads I L M)
    {H γ C A W} (g : Harvest I H γ C A M)
    (a : A ≤ W) (b : ‖tau‖ * variationCost ≤ W)
    {s} (hs : s ∈ I) {x} (hx : 1 < ‖x‖) :
    JetBound (proxyDirections x) (Function.uncurry L.combined) (s, x) W := by
  have k : JetBound (closedBall 0 sight ×ˢ closedBall 0 ‖x‖)
      (Function.uncurry M.combined) (s, x) W :=
    ((g.far.jet _ hs _ hx).add ((JetBound.const tau).smul (g.far1.jet _ hs _ hx))).mono (max_le a b)
  refine k.congr ?_
  filter_upwards [(g.isOpen.preimage continuous_fst).mem_nhds (x := (s, x)) hs] with p hp
  exact congrFun (h.agrees hp).combined _

/-- Disc analyticity of exterior reads. -/
theorem glow_disc {I} {L M : 𝓡 → Vortex}
    (h : ∀ z, ‖z‖ < 1 → Reads I (L z) (M z))
    (g : Glow I M) {s} (hs : s ∈ I) {x} (hx : 1 < ‖x‖) :
    Disc (fun z => (L z).combined s x) := by
  have k : Disc (fun z => (M z).combined s x) :=
    (g.base _ hs _ hx).add ((Disc.const tau).smul (g.variation _ hs _ hx))
  exact k.congr (fun z hz => (congrFun ((h z hz).agrees hs).combined _).symm)

end

/-!
## Gluing layers at a seam

On a tiny overlap we use the available coarse local uniqueness;
so equality at a single time suffices. All stress values in the
common germ.
-/

section
open Metric Filter

variable [Scale]

open scoped Classical in
/-- Staple layers, using the left-hand one on the whole overlap. -/
def staple (I : Set 𝓡) (L M : Vortex) : Vortex :=
  fun p => if p.1 ∈ I then L p else M p

variable [Params] {I J : Set 𝓡}

variable [Stress] [Capacity] [Program.Script] [Nominal]
  {q : Both} {L M : Vortex}

/-- What is propagated at each gluing. We only need the price
for seam uniqueness, so keep that bound only through archive entry. -/
structure Ribbon (q : Both) (I : Set 𝓡) (L : Vortex) : Prop where
  evolving : L.Evolving (scope I) (fun p => q.vector p.1) (fun p => p.2 * Nominal.gamma p.1)
  contains : ∀ p ∈ scope I, ∀ x, L p x ≠ 0 → Slot.clearance p.1 x
  small : ∀ s ∈ I, ∀ x, 1 < ‖x‖ → ‖L.combined s x‖ ≤ Real.exp (-10)
  price : ∀ p ∈ scope I, p.1 ∈ ChamberSolution.before ChargingGeometry.entry → L.Price deep 1 p

/-- Successful gluing: also agreement with both originals (even on
their overlap). -/
structure Joint (q : Both) (I J : Set 𝓡) (L M N : Vortex) : Prop where
  ribbon : Ribbon q (I ∪ J) N
  left : Reads I N L
  right : Reads J N M

namespace Ribbon

theorem congr (h : Ribbon q I L) (ho : IsOpen I) (e : Reads I M L) : Ribbon q I M where
  evolving := h.evolving.congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ hp => (e hp).symm)
  contains p hp := by
    rw [e hp]
    exact h.contains p hp
  small s hs := by
    rw [(e.agrees hs).combined]
    exact h.small s hs
  price p hp hp' := (h.price p hp hp').price_congr
    (EqOn.eventuallyEq_of_mem (EqOn.symm e) ((isOpen_scope ho).mem_nhds hp))

theorem union (h : Ribbon q I L) (h' : Ribbon q J L) (ho : OpenRep I) (ho' : OpenRep J) :
    Ribbon q (I ∪ J) L := by
  have e : scope (I ∪ J) = scope I ∪ scope J := union_prod ..
  exact {
    evolving := e ▸ h.evolving.union h'.evolving (openScope ho) (openScope ho')
    contains p hp := by rw [e] at hp; exact hp.elim (h.contains p) (h'.contains p)
    small s hs := hs.elim (h.small s) (h'.small s)
    price p hp := by rw [e] at hp; exact hp.elim (h.price p) (h'.price p) }

variable [FarApart]

/-- The gluing criterion. -/
theorem glue [NearlyInternal.ColKernelTheory] (h : Ribbon q I L) (h' : Ribbon q J M)
    (reg : Regular Nominal.gamma)
    (hi : OpenRep I) (hj : OpenRep J) {a : 𝓡} (ha : a ≤ ChargingGeometry.entry)
    (overlap : I ∩ J = stage a a)
    (eq : ∀ σ, ‖σ‖ < tiny → L (a, σ) = M (a, σ)) :
    Joint q I J L M (staple I L M) := by
  have left : Reads I (staple I L M) L := fun _ hp => ite_eq_left hp.1
  suffices right : Reads J (staple I L M) M from
    ⟨(h.congr hi.isOpen left).union (h'.congr hj.isOpen right) hi hj, left, right⟩

  -- Agreement throughout the overlap follows from price control there.
  have l : scope (stage a a) ⊆ scope I := scope_mono (overlap ▸ inter_subset_left)
  have r : scope (stage a a) ⊆ scope J := scope_mono (overlap ▸ inter_subset_right)
  have pre : stage a a ⊆ before ChargingGeometry.entry := stage_before.trans (before_mono ha)
  have o := (openScope (HyperfiniteJoining.openRep_stage a a)).isOpen
  have both := HyperfiniteJoining.overlap (h.evolving.mono o l) (h'.evolving.mono o r)
    (fun p hp => h.price p (l hp) (pre hp.1)) (fun p hp => h'.price p (r hp) (pre hp.1))
    (reg.ni.mono (subset_univ _)) eq

  intro p hp
  by_cases t : p.1 ∈ I
  · exact (left ⟨t, hp.2⟩).trans (both ⟨overlap ▸ ⟨t, hp.1⟩, hp.2⟩)
  exact ite_eq_right t

/-- Single piece (RT, Tip, or Fold), in particular with price bounds. -/
theorem harvest [Tick] {H γ C A} (g : Harvest I H γ C A L) (l : Lines q I H γ)
    (early : I ⊆ before ChargingGeometry.entry) (c : C ≤ deep) (a : A ≤ Real.exp (-10)) :
    Ribbon q I L where
  evolving := g.evolving.congr (fun _ hp => (l.ambient hp.1).symm)
    (fun _ hp => congrArg (_ * ·) (l.gamma hp.1).symm) (fun _ _ => rfl)
  contains p hp x hx :=
    ⟨mem_closedBall_zero_iff.mp (g.confined p hp hx),
      fun h => (not_le.mpr ((Tick.arch.left (early hp.1)).trans onset_lt_one) h).elim⟩
  small s hs x hx := by
    have self : Reads I L L := fun _ _ => rfl
    exact (self.exterior g a (by trop [Stress.bound]) hs hx).norm
  price p hp _ := (g.price p hp).weaken c le_rfl zero_le_one

end Ribbon

end

/-! ## Coarse and exterior bounds on the archive pieces -/

namespace Steps
open Topology

section

wvariable AnnalsLaw ParcelLaw FarApart

variable {p : ThroughLayer.Prompt}

variable [NearlyInternal.ColKernelTheory] [Stress]

private theorem velocity (hp : p.OK) {s} (hs : s ∈ hours) (x) :
    JetBound (Metric.closedBall 0 parcelCost⁻¹) ((Annals.layer p).b (s, 0)) x variationCost ∧
    JetBound (Metric.closedBall 0 parcelCost⁻¹)
      (fun y => tau • (Annals.layer p).b1 s y) x (Real.exp (-10)) := by
  have g := ParcelLaw.parcel hp
  have w : ∃ D, 0 ≤ D ∧ (Annals.layer p).Price parcelCost D (s, 0) := by
    rw [hours_split] at hs
    rcases hs with h | h
    · exact ⟨_, zero_le_one, g.price_first _ ⟨h, zero_mem_disk⟩⟩
    · exact ⟨_, (spanWidth_pos _).le, g.price_second _ ⟨h, zero_mem_disk⟩⟩
  obtain ⟨D, d, k⟩ := w
  have e := (AnnalsLaw.historic hp).toEvolving
  have t : (s, 0) ∈ base hours := ⟨hs, zero_mem_disk⟩
  have near : ∀ᶠ q in 𝓝 (s, 0), Function.support (Annals.layer p q) ⊆
      Metric.closedBall 0 parcelCost := by
    filter_upwards [e.isOpen.mem_nhds t] with q hq
    exact fun y hy => mem_closedBall_zero_iff.mpr ((g.containment hq hy).1.trans (by trop []))
  have vel := Vortex.fix_temperature (e.jet_b t k near x) k.pos d
  have small := Vortex.fix_date (e.jet_b1 t d k near x) k.pos d
  exact ⟨(Vortex.fix_date vel k.pos d).mono (by trop []),
    ((JetBound.const tau).smul small).mono (by trop [Stress.bound])⟩

/-- Coarse spatial bound on the combined field on the archive piece. -/
theorem coarse_jet (hp : p.OK) {s} (hs : s ∈ hours) (x) :
    JetBound (Metric.closedBall 0 parcelCost⁻¹) ((Annals.layer p).combined s) x variationCost :=
  let h := velocity hp hs x
  h.1.add_same (h.2.mono (by trop []))

wvariable SharpLaw

/-- Exterior bound on the archive piece. -/
private theorem archive_small (hp : p.OK) (s) (hs : s ∈ hours) (x) (hx : 1 < ‖x‖) :
    ‖(Annals.layer p).combined s x‖ ≤ Real.exp (-10) :=
  um_add ((SharpLaw.exterior _ hp s hs x hx).trans (by trop [])) (velocity hp hs x).2.norm

end

end Steps

/-! ## The two half layers -/

section
variable [Scale] [Params]

section
variable [Capacity] [Router] [FoldingLayer.Tale] [Annals]

/-- Right half, parameterized by all outer dials. -/
def suffixLayer (q : Both) := staple foldStage
    (FoldingLayer.Tale.layer q.prompt) (Annals.layer q.prompt)

/-- Gluing worked: both pieces correctly sourced for each setting. -/
class SuffixLaw [Program.Script] [Nominal] [Stress] : Prop where
  joint : ∀ q ∈ bothSet,
    Joint q foldStage hours (FoldingLayer.Tale.layer q.prompt) (Annals.layer q.prompt) (suffixLayer q)
end

section
variable [BufferedCylinder.Signal] [BufferedCylinder.Tale] [Tip.Tale]

/-- Left half, parameterized by a season. -/
def prefixLayer (s : Tip.Season) := staple rtStage (BufferedCylinder.Tale.layer s) (Tip.Tale.layer s)

/-- Gluing worked: both pieces correctly sourced for dials with the same trim. -/
class PrefixLaw [Tip.Rigging] [Capacity] [Program.Script] [Nominal] [Stress] : Prop where
  joint : ∀ q ∈ bothSet, ∀ ⦃s : Tip.Season⦄, s.Valid → s.trim = q.1.trim →
    Joint q rtStage tipStage (BufferedCylinder.Tale.layer s) (Tip.Tale.layer s) (prefixLayer s)
end
end

private theorem base_sub [Scale] [Params] [FarApart] {I} : scope I ⊆ base I :=
  fun _ hp => ⟨hp.1, (mem_ball_zero_iff.mp hp.2).trans_le (by trop [])⟩

namespace Steps

theorem suffixStep [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Tick Scripted RouterLaw SharpLaw Stress
          FoldingLayer.ArchiveSeam FoldingLayer.TaleLaw AnnalsLaw ParcelLaw)
        (: SuffixLaw) := by
  filter_upwards
  intros
  constructor
  intro q hq
  have hp := Both.prompt_ok hq
  refine (Ribbon.harvest (FoldingLayer.TaleLaw.ambient hp).toHarvest (Scripted.fold q hq)
    stage_before (by trop []) (by trop [])).glue ?_ Scripted.reg
    open_fold open_hours le_rfl
    (inter_end Tick.fold.le before_entry) (FoldingLayer.ArchiveSeam.seam hp)
  have pars := ParcelLaw.parcel hp
  have l := Scripted.archive q hq
  refine ⟨((AnnalsLaw.historic hp).toEvolving.mono (isOpen_scope open_hours.isOpen)
    base_sub).congr (fun _ ht => (l.ambient ht.1).symm) ?_ (fun _ _ => rfl),
    fun _ ht _ => pars.containment (base_sub ht), archive_small hp,
    fun t ht h => (pars.price_first t (base_sub ⟨⟨ht.1.1, Tick.arch.left h⟩, ht.2⟩)).weaken
      (by trop []) le_rfl zero_le_one⟩
  intro t ht
  exact (mul_one _).symm.trans (congrArg (_ * ·) (l.gamma ht.1).symm)

open BufferedCylinder

theorem prefixStep [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Tick Scripted SignalOK TaleLaw Tip.TaleLaw Stress)
        (: PrefixLaw) := by
  filter_upwards
  intros
  constructor
  intro q hq s hs e
  have a : pe (-1000) ≤ Real.exp (-10) := by trop []
  have d := (Tick.tip.trans Tick.fold).le
  have l := Scripted.tip q hq
  rw [← e] at l
  exact (Ribbon.harvest (TaleLaw.ambient hs).toHarvest (Scripted.rt q hq)
    (stage_before.trans (before_mono d)) (by trop []) a).glue
    (Ribbon.harvest (Tip.TaleLaw.ambient hs).toHarvest l
      (stage_before.trans (before_mono Tick.fold.le)) (by trop []) a)
    Scripted.reg (openRep_stage ..) (openRep_stage ..) d
    (stage_inter rt_end.le Tick.tip.le)
    (fun σ h => (TaleLaw.seam hs σ h).trans (Tip.TaleLaw.output hs σ h).symm)

end Steps

section
wvariable Tip.Tuned Boxes PrefixLaw

/-- One can always read the prefix as the two packing stages, even when
we don't yet associate it with specific dials. -/
theorem exists_joint {s : Tip.Season} (hs : s.Valid) :
    ∃ q, Joint q rtStage tipStage (BufferedCylinder.Tale.layer s)
      (Tip.Tale.layer s) (prefixLayer s) := by
  have valid := Tip.Tuned.runs_good (hs.run 0 (norm_zero.trans_le (Real.exp_pos _).le))
  have z := Boxes.control.zero
  let q : Both := (((s.trim, 0), 0), 0)
  exact ⟨q, PrefixLaw.joint q
    ⟨⟨⟨valid, z.1.2⟩, z.2⟩, Match.Trial.ok_zero⟩ hs rfl⟩

end

/-! ## Fading to the whole interval

An operation we use both on the left and later for the whole day's layer.
-/

section

variable [Scale] [Params] [Capacity] [Nominal] [Stress]

theorem Ribbon.reg_combined [Program.Script] [NearlyInternal.ColKernelTheory]
    {q I L} (h : Ribbon q I L) :
    RegularOn (Function.uncurry L.combined) (I ×ˢ univ) :=
  h.evolving.reg_combined.mono (fun _ hp => ⟨zero_mem_scope hp.1, trivial⟩)

/-- The exterior furnishing the proxy and the transfer source starts faded,
letting us extend it through times before the launch. -/
theorem reg_fade [Proper] {I J : Set 𝓡} {L : Vortex}
    (reg : RegularOn (Function.uncurry L.combined) (I ×ˢ univ))
    (oi : OpenRep I) (sub : ∀ s ∈ J, Nominal.launch ≤ s → s ∈ I) :
    RegularOn (fun p => Nominal.fade p.1 • L.combined p.1 p.2) (J ×ˢ univ) := by
  refine (((Proper.fade_regular.after RegularOn.id.fst).smul reg).union ?_
    (oi.prod .univ) ((OpenRep.Iio Nominal.launch).prod .univ)).mono ?_
  · exact (RegularOn.const 0).congr (fun p hp => by
      change Nominal.fade p.1 • L.combined p.1 p.2 = 0
      rw [Proper.fade_early (mem_Iio.mp hp.1).le, zero_smul])
  intro p hp
  exact (le_or_gt Nominal.launch p.1).imp (fun h => ⟨sub _ hp.1 h, trivial⟩)
    (fun h => ⟨h, trivial⟩)

end

end HarmonicTransfer.JoinedLayer

end

end OAI.MathematicalPhysics.NavierStokes
