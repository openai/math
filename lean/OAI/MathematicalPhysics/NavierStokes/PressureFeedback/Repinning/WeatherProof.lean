module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Forecast
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Climate
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular

import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # Forecasts

From the station baseline, it suffices to know base pricing in
`Profile` and the *exact* playing intervals `Pattern`. The proof
extends the playing description to forecasts on all launches:

* overlapping play and actual suffix agree, so spill no cost in
  the derivative estimates — no cutoffs needed;
* on the early program, compare also to the zero station. Its
  wider estimates follow pointwise by covering the timeline with
  T2, neck, T1.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField PressureFeedback Ports Set
open scoped FastCol

variable [Scale] [p : Params]

open MovingDomain Asymptotic.Wind VJet LaunchDepth Cadence WindingPlacement
open BufferedCylinder (Day Hall)
open scoped Fast Topology
open Return (fee)
open Function (uncurry)

local notation "ST" => 𝓡 × AsymptoticVector3

/-- Literal playback at baseline, not just narrow-region identity. -/
class Pattern [Base] [BufferedCylinder.Day]
    [BufferedCylinder.Hall] [Act] [Encore] [Interlude] : Prop where
  one : EarlyPlay t1 t1.m 0
  two : EarlyPlay t2 t2.m 0
  dock : EqOn (Pack.ambient 0) (fun t => ceval (reel.cmd t)) neckBand

variable {d : Dial} {x : Pack}

/-! ## General atmospheric report -/

section
variable [Return.Baseline] [Base]
variable [FarApart] [HarmCol]

theorem ambient_sky (hd : d.OK)
    (m : Mute Base.outgoing startup)
    (hm : PathExtensionBound d.clock Base.effective (Return.fee 299))
    (ho : PathExtensionBound d.clock Base.outgoing (Return.fee 299))
    (hx : Cheap d x) :
    Climate d sky x.ambient (Return.fee 300) := by
  have e : PathExtensionBound d.clock x.model (Return.fee 299) :=
    hm.add_same ((hx.effective hd).mono (by tfast)) hd.clock
  have j : PathExtensionBound d.clock x.J (Return.fee 299) :=
    ho.add_same (hx.bill.j.mono (by tfast)) hd.clock
  have mute : Mute x.J startup := fun t ht hs =>
    (congrArg₂ (· + ·) (m t ht hs) (hx.bill.mute t ht hs)).trans (add_zero _)
  exact (incident_sky hd e j mute).mono (by tfast)

theorem report (hd : d.OK)
    (m : Mute Base.outgoing startup)
    (hr : PathExtensionBound d.clock Base.regular (Return.fee 299))
    (hm : PathExtensionBound d.clock Base.effective (Return.fee 299))
    (ho : PathExtensionBound d.clock Base.outgoing (Return.fee 299)) :
    Report d where
  reg := hr
  model := hm
  outgoing := ho
  ambient hx := (ambient_sky hd m hm ho hx).region hd

end

namespace Predict

/-! ## Strong jets on programmed intervals -/

abbrev mild := Real.exp (p.S 212)
abbrev wide := {v : ST | ‖v.1‖ ≤ mild⁻¹ ∧ ‖v.2‖ ≤ 1}

def Mild (b : TwoRegionControl.Wind) (t : 𝓡) : Prop :=
  ∀ y : AsymptoticVector3, ‖y‖ ≤ 1 → JetBound wide (uncurry b) (t, y) mild

variable {b b' : TwoRegionControl.Wind} {t : 𝓡} {c : LaunchDepth.Track} {W ε : ℝ}

theorem Mild.congr (h : Mild b t) {I : Set 𝓡} (ho : IsOpen I)
    (e : EqOn b' b I) (ht : t ∈ I) :
    Mild b' t := by
  intro y hy
  apply (h y hy).congr
  filter_upwards [(ho.preimage continuous_fst).mem_nhds
    (show (t, y) ∈ Prod.fst ⁻¹' I from ht)] with q hq
  exact congrFun (e hq) _

theorem mild_ceval [ColFunctions] {k : 𝓡 → Col (VJet 2)}
    (h : JetBound (Metric.closedBall 0 mild⁻¹) k t mild) :
    Mild (fun t => ceval (k t)) t := by
  intro y hy
  have hi : JetBound wide (fun q => k q.1) (t, y) mild :=
    h.comp_fst (fun _ hv => mem_closedBall_zero_iff.mpr hv.1)
  refine NearlyInternal.CJet.ceval hi ?_
  exact PositiveOrderJetBound.cjet
    (positiveOrderJetBound_snd (norm_zero.trans_le zero_le_one) (fun _ hv => hv.2)) hy

theorem mild_cmd {P : Play} {T L}
    (g : P.Good W ε T L univ) (hw : mild⁻¹ ≤ T) (t) :
    JetBound (Metric.closedBall 0 mild⁻¹) P.cmd t mild :=
  have h := (g.time (inv_pos.mpr (Real.exp_pos _)) hw).jet_cmd t
  h.mono (inv_inv mild).le

theorem mild_track [ColFunctions] [FarApart] {P : Play} {L}
    (m : Timed c W ε) (g : P.Good W ε c.width L univ) (t) :
    Mild P.prog t :=
  mild_ceval (mild_cmd g (le_trans (by tfast) m.wide.le) t)

theorem wide_ball [FarApart] {v : ST} (hv : ‖v‖ ≤ mild⁻¹) : v ∈ wide := by
  rw [Prod.norm_def, max_le_iff] at hv
  exact ⟨hv.1, hv.2.trans (by tfast)⟩

theorem Mild.dot [FarApart] (h : Mild b t) (y : AsymptoticVector3) (hy : ‖y‖ ≤ 1) :
    JetBound wide (MovingDomain.dot (uncurry b)) (t, y) clear := by
  have p : Metric.closedBall 0 mild⁻¹ ⊆ wide :=
    fun _ hv => wide_ball (mem_closedBall_zero_iff.mp hv)
  exact ((h y hy).dirDerivWithin_of_ball_subset (by tfast) p (1, 0)).mono (by
    rw [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one]
    tfast)

theorem short_climate [FarApart] [HarmCol]
    (m : Timed c W ε) {i : ℕ} (hi : i ≤ c.m) (hd : d.OK) :
    Climate d sky (c.short i).prog (Return.fee 300) := by
  have s := sky_stable hd
  have g := m.laws.short hi
  have r : RegularOn (uncurry (c.short i).prog) sky :=
    NearlyInternal.RegOn.ceval (g.regular_cmd.after RegularOn.id.fst) RegularOn.id.snd
  have p : padBall ⊆ wide := fun _ hv => wide_ball (le_trans hv (by tfast))
  have h := mild_track m g
  exact {
    wind := lineExtensionBound_air hd s (by tfast) r (fun _ hq =>
      ((h _ _ hq.2.1).mono_set p).mono (by tfast))
    dot := lineExtensionBound_air hd s (by tfast) (r.timeDot s.open_dom) (fun _ hq =>
      (((h _).dot _ hq.2.1).mono_set p).mono (by tfast))
    potential := fun _ _ _ =>
      ⟨(regular_ceval_at_jetNorm _).regAt Filter.univ_mem, cdiv_ceval .., ccurl_ceval ..⟩
  }

/-! ## Winding cover -/

abbrev zone (I : Set 𝓡) := sky ∩ Prod.fst ⁻¹' I

theorem band_stable [FarApart] (hd : d.OK) (I) :
    Stable d (zone (thicken Cadence.collar I)) := by
  have s := sky_stable hd
  exact s.restrict inter_subset_left (fun _ _ h k =>
    ⟨s.mem h.1 k, mem_thicken_of_close h.2
      ((k.1.trans_lt (hd.span_small h.1.1)).trans (by tfast))⟩)

variable {i k : ℕ}

theorem before_gate (h : t ≤ c.gate i) : t ∈ (Track.toGate c) i :=
  subset_thicken (Real.exp_pos _) h

theorem after_gate (h : c.gate i ≤ t) : t ∈ (Track.suffixBand c) i :=
  subset_thicken (Real.exp_pos _) h

theorem exists_dial [FarApart] : ∃ d : Dial, d.OK :=
  ⟨⟨0.3, Return.fee 303, cpowN (p.B 302)⟩, by constructor <;> norm_num, cpowN_pos _,
    by dsimp; tfast, by dsimp; tfast⟩

variable (R : (Track.Routing c) W ε)
include R

theorem splice [FarApart] (hd : d.OK) (h : i ≤ c.m) :
    Splice d (zone (Track.shortBand c i)) (zone (Track.suffixBand c i))
      (zone (Track.path c i)) (c.gate i) where
  left := band_stable hd _
  right := band_stable hd _
  whole := band_stable hd _
  before m t := by rw [R.short h]; exact ⟨m.1, m.2, before_gate t⟩
  after m t := ⟨m.1, after_gate t⟩

theorem suffix_path (h : i ≤ c.m) :
    (Track.suffixBand c) i ⊆ (Track.path c) 0 := by
  rw [R.path (Nat.zero_le _)]
  exact (R.suffix_anti (Nat.zero_le _) h).trans subset_union_right

variable [Base]

theorem forecast (hk : k ≤ c.m) (e : EarlyPlay c k x) :
    Forecast c k x := by
  have eq {i} (hi : i ≤ c.m) :
      EqOn (Track.play c i).prog x.ambient
        (Track.suffixBand c i ∩ (Track.toGate c) k) := by
    rintro t ⟨a, b⟩
    rw [e ⟨suffix_path R hi a, b⟩, Play.prog, (R.play_suffix hi a).cmd]
    rfl
  constructor
  · intro t ht
    unfold Pack.shorter
    split
    next h => rw [e ⟨ht, R.to_mono (Nat.zero_le _) hk (before_gate h)⟩, R.play_zero]
    rfl
  · intro i hi t ht
    unfold Pack.shorter
    split
    next h => exact eq (hi.trans hk) ⟨ht, R.to_mono hi hk (before_gate h)⟩
    rfl
  · intro i hi t ht
    unfold Pack.shorter
    split
    · rfl
    next h => exact (eq (hi.trans hk) ⟨after_gate (le_of_not_ge h), ht.2⟩).symm

theorem short (hk : k ≤ c.m) (f : Forecast c k x) (hi : i ≤ k) :
    EqOn (x.shorter c i) (c.short i).prog (Track.shortBand c i) := by
  rw [R.short (hi.trans hk)]
  rintro t ⟨a, b⟩
  rw [f.prog hi ⟨a, R.to_mono hi hk b⟩, Play.prog, (R.play_initial (hi.trans hk) b).cmd]
  rfl

variable [HarmCol]

omit R in
theorem held (pin : Pin d x) : EqOn x.ambient (Pack.ambient 0) (d.pin ∩ Iio 1) := by
  intro t ht
  rw [Pack.ambient_eq, Pi.add_apply, pin.incident_eq_zero ht.1 ht.2, add_zero]

variable [FarApart] [Return.Baseline] [Profile]
variable (m : Timed c W ε)
include m

/-- Splice the short program climate with that of the original pack,
using the exact overlaps established in `forecast` and `short`. -/
theorem fair (hk : k ≤ c.m) (e : EarlyPlay c k x)
    (hd : d.OK) (hx : Cheap d x) (hi : i ≤ k) :
    Fair d (patch (Track.path c i)) (x.shorter c i) (Return.fee 300) := by
  have f := forecast R hk e
  have him := hi.trans hk
  have play := short_climate m him hd
  have r := Profile.report hd
  have original := ambient_sky hd Profile.mute r.model r.outgoing hx
  have s := splice R hd him
  exact (s.climate
    ((play.mono_set inter_subset_left).congr s.left
      (fun _ _ h => congrFun (short R hk f hi h.2) _))
    ((original.mono_set inter_subset_left).congr s.right
      (fun _ _ h => congrFun (f.suffix_eq hi h.2) _))).fair s.whole
    (inter_subset_inter_left _ region_sky)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

theorem forecasts (s : Seasons c) (plan : EarlyPlay c c.m 0)
    (base : ∀ t ∈ (Track.path c) 0 ∩
      (Track.early t1), Mild (Pack.ambient 0) t) :
    Forecasts c where
  initial := plan
  earlyPlay g hk sub _ h := by
    have e := R.to_mono hk le_rfl h.2
    exact (held g ⟨sub h, lt_trans (s.before e) (by norm_num)⟩).trans (plan ⟨h.1, e⟩)
  forecast := forecast R
  fair hd hx hk e hi := fair R m hk e hd hx hi
  early {x I i} o sub eq hi := by
    -- Pointwise estimates: on short use baseline short play;
    -- on suffix use the baseline mildness for the suffix.
    have f := forecast R le_rfl plan
    have k : ∀ t ∈ (Track.path c) i ∩ I, Mild (Pack.shorter 0 c i) t := by
      rintro t ⟨h, hI⟩
      rw [R.path hi] at h
      rcases h with a | a
      · exact (mild_track m (m.laws.short hi) t).congr isOpen_thicken (short R le_rfl f hi) a
      · exact (base t ⟨suffix_path R hi a, sub hI⟩).congr isOpen_thicken (f.suffix_eq hi) a
    have e : EqOn (x.shorter c i) (Pack.shorter 0 c i) (Track.path c i ∩ I) := by
      intro _ ht
      unfold Pack.shorter
      split
      · rfl
      next n => exact eq ⟨suffix_path R hi (after_gate (le_of_not_ge n)), ht.2⟩
    have l : ∀ t ∈ (Track.path c) i ∩ I, Mild (x.shorter c i) t :=
      fun t ht => (k t ht).congr (isOpen_thicken.inter o) e ht
    -- Take global regularity too, already known on the full path.
    obtain ⟨d, hd⟩ := exists_dial
    have r := (fair R m le_rfl plan hd (Profile.resident hd).cheap hi).reg
    exact {
      reg := (r.mono (fun _ h => ⟨h.1, h.2.1⟩)).congr (fun _ h => congrFun (e h.2) _)
      jet := fun _ h => ((l _ h.2 _ h.1.2.1).mono (by tfast)).mono_set
        (fun _ v => ⟨v.1.trans (by tfast), v.2⟩)
      time := fun _ h => ((l _ h.2).dot _ h.1.2.1).norm
    }

end Predict

namespace Predict

theorem scheduled_mild [Base] [FarApart] [ColFunctions] {c : LaunchDepth.Track} {W ε}
    (m : Timed c W ε) (s : EarlyPlay c c.m 0) (t)
      (h : t ∈ (Track.path c) 0 ∩ (Track.early c)) :
    Mild (Pack.ambient 0) t :=
  (mild_track m m.laws.whole t).congr (isOpen_thicken.inter isOpen_thicken) s h

wvariable FarApart Pattern Recorded

theorem neck_mild [ColFunctions] {t} (h : t ∈ neckBand) :
    Mild (Pack.ambient 0) t := by
  have j : JetBound (Metric.closedBall 0 mild⁻¹) reel.cmd t mild :=
    JetBound.sum (F := fun i => (reel.play i).cmd) (Real.exp_pos _).le fun i hi =>
      mild_cmd (Recorded.play (Finset.mem_range.mp hi)) (by tfast) t
  exact (mild_ceval j).congr isOpen_thicken Pattern.dock h

variable [GridOK]

theorem chain [ColFunctions] (t)
    (h : t ∈ (Track.path t2) 0 ∩ (Track.early t1)) :
    Mild (Pack.ambient 0) t := by
  rcases le_total t neck with l | l
  · rw [← GridOK.finish₂] at l
    exact scheduled_mild GridOK.timed₂ Pattern.two _ ⟨h.1, before_gate l⟩
  rcases le_total t t1.launch with r | r
  · exact neck_mild (subset_thicken (Real.exp_pos _) ⟨l, r⟩)
  · rw [← GridOK.timed₁.laws.start_zero] at r
    exact scheduled_mild GridOK.timed₁ Pattern.one _ ⟨subset_thicken (Real.exp_pos _) r, h.2⟩

theorem weather [Routes] [Calendar] [Return.Baseline] [Profile]
    [HarmCol] : Weather where
  held := held
  one := forecasts Routes.routes₁ GridOK.timed₁ Calendar.one Pattern.one
    (scheduled_mild GridOK.timed₁ Pattern.one)
  two := forecasts Routes.routes₂ GridOK.timed₂ Calendar.two Pattern.two chain

end Predict

omit [Scale] [Params] in
theorem weather [HarmCol] :
    WStep (FarApart Pattern Recorded GridOK Routes Calendar Profile) (: Weather) := by
  filter_upwards
  intros
  exact Predict.weather

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
