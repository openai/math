module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playback
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.CleatRegister
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReferenceCore.CoreReferencePointEstimate
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Weather on playback

* Parcel clearance including the enlarged cavity interval.
* Incident agrees with cleat prescription on whole virtual paths
  and suffixes. Same shutter for source on the actual path.
* Stability for reading the regular port on perturbed paths.
-/

open OAI.Analysis AsymptoticField.Flow
open AsymptoticField.SeparatedParameters Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped AsymptoticField.Hyperfinite AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ReferenceMotion

open Cadence Ports PressureFeedback JoinedLayer BufferedCylinder Material AsymptoticField Set Filter
open Metric
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

namespace Week

variable [Scale] [p : Params]

open Plate

variable {t : 𝓡} {x : AsymptoticVector3} {i : ℕ}

/-! ## Clearance -/

section

wvariable FarApart Return.BaselineLaw Tick

lemma safety : Safety where
  early {t} ht x hx := by
    constructor
    · exact hx
    · rintro (h | h)
      · have m := ExposureLaw.later (ExposureLaw.phi h)
        exact False.elim ((m.trans_le ht).not_ge (by norm_num))
      · exact False.elim ((h.trans ht).not_gt (by norm_num))
    · rintro h ⟨y, hy, d⟩
      rw [mem_closedBall, dist_eq_norm] at d
      trop [Return.BaselineLaw.far _ h (ht.trans Tick.tip.le) _ hy, d, hx]

end

section

wvariable FarmLaw Contained

lemma cavity_right (hx : x ∈ work) (ht : t ∈ Page.day) (r : 1 ≤ t) :
    ‖Slot.rStar‖ ≤ ‖Farm.Y (t, x) - Slot.center t‖ := by
  have h := (Contained.contains _ (HyperfiniteJoining.zero_mem_scope ht) _ (farm_live ht hx)).2 r
  have m := AsymptoticField.norm_mono (div_nonneg Slot.rStar_pos.le (by norm_num)) h
  rwa [norm_div, show ‖(4 : 𝓡)‖ = 1 by norm_num, div_one, norm_cmag] at m

end

section

wvariable FarApart Calendar

lemma exposure_park (ht : t ∈ exposure) : Day.park ≤ t :=
  (front_lt (.inl le_rfl)).le.trans ((ExposureLaw.later ht).le.trans' (by norm_num))

wvariable Days

lemma exposure_common (ht : t ∈ exposure) : t ∈ common Day.passes :=
  (Days.card le_rfl).common_after ht.1 (exposure_park ht)

lemma exposure_day : exposure ⊆ Page.day := fun _ h => Days.day le_rfl (exposure_common h)

wvariable FarmLaw

/-- Depth-free motion estimate across this collar uses derivative in
actual time against the `lip` bill, not a width inversion. -/
lemma exposure_change (ht : t ∈ exposure) (hx : x ∈ work) :
    ‖Farm.Y (t, x) - Farm.Y (1, x)‖ ≤ ‖t - 1‖ * fieldCost := by
  have sub := ExposureLaw.ord.uIcc_subset ExposureLaw.one ht
  have m (s) (hs : s ∈ uIcc 1 t) :=
    (FarmLaw.late s ⟨exposure_day (sub hs), Or.inl (exposure_park (sub hs))⟩).motion x hx
  have n := (FarmLaw.motion.reg.ni.holdRight hx).mono (sub.trans exposure_day)
  exact n.norm_sub_le'
    (fun s hs => (hasDerivAt_dirDerivWithin_left (m s hs).jet.reg.diff).hasDerivWithinAt)
    (fun s hs => (m s hs).lip.norm)

wvariable Contained

lemma cavity (hx : x ∈ work) (ht : t ∈ exposure) :
    ‖Slot.rStar‖ ≤ ‖Farm.Y (t, x) - Slot.center t‖ := by
  rcases ht.2 with h | h
  · exact cavity_right hx (exposure_day ht) h
  have b := cavity_right hx (exposure_day ExposureLaw.one) le_rfl
  rw [Slot.center_one, sub_zero] at b
  trop [exposure_change ht hx, b, Slot.norm_center t, h]

wvariable Dates OnScreen Return.BaselineLaw Safety Recorded

lemma clear : Clear where
  label {i} hi t ht x hx := by
    have g := (OnScreen.steps hi).cage _ ht _ hx
    rw [cover hi] at ht
    rcases ht with h | h
    · exact Safety.early ((front_lt h.2).le.trans (by norm_num)) _ g
    refine ⟨g, ?_, ?_⟩
    · rw [farm_common hi h hx]
      rintro (q | q)
      · exact cavity hx (ExposureLaw.phi q)
      · exact cavity hx ⟨h.1, Or.inl q⟩
    · rw [farm_common hi h hx]
      intro hpa m
      have d := (Return.BaselineLaw.vacuum _ hpa _ (Return.tube_mono (by tfast) m)).1
      rw [Recorded.body] at d
      exact farm_live (Days.day hi h) hx d
  cavity _ ht _ hx := by
    rw [OnScreen.farm ⟨screen_zero le_rfl (exposure_common ht), hx⟩]
    exact cavity hx ht

end

/-! ## Cleat agreement -/

section

wvariable Days OnScreen Repinning.Continuation Return.Baseline

lemma incident_common (hi : i ≤ t1.m) (ht : t ∈ common i) (hx : Repinning.Safe t x) :
    (play i).ambient t x = Repinning.Pack.ambient 0 t x := by
  rw [(OnScreen.same hi).1 ht, OnScreen.actual.1 (screen_zero hi ht)]
  exact Repinning.Continuation.page _ ⟨Days.day hi ht, ht.1⟩ _
    ⟨ht.1, hx.here, fun r => hx.cavity (Or.inr r)⟩

wvariable FarApart Dates Repinning.Weather

lemma incident : Incident := by
  have f := Repinning.Weather.one.forecast le_rfl Repinning.Weather.one.initial
  have short {i} (hi : i ≤ t1.m) (t)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) (x) (hx : Repinning.Safe t x) :
      (play i).ambient t x = Repinning.Pack.shorter 0 t1 i t x := by
    rw [cover hi] at ht
    rcases ht with h | h
    · rw [(OnScreen.front.each hi).program h, f.prog hi ⟨h.1, front_early h.2⟩]
    · rw [f.suffix_eq hi h.2]
      exact incident_common hi h hx
  exact ⟨fun _ ht _ hx => by rw [short (Nat.zero_le _) _ ht _ hx, f.actual ht.2],
    short, fun hi _ ht _ => incident_common hi ht⟩

end

section

wvariable FarApart Tock Program.Reference SignalOK

open Transfer

lemma before_shutter (h : Fringe collar t Page.launch) :
    Nominal.fade t = 0 := by
  rw [Tock.launch] at h
  rw [Program.Reference.fade]
  apply SignalOK.shutter_zero
  exact (h.upper (lt_add_of_pos_right _ gap_pos) (by rw [add_sub_cancel_left, norm_gap]; tfast)).le

wvariable Dates GridOK Days OnScreen Repinning.Continuation Recorded

lemma source_law : Plate.Source where
  eq t ht := by
    funext x
    rw [Repinning.Continuation.source, Transfer.source, Recorded.combo, Pi.smul_apply]
    rcases le_total t Page.launch with h | h
    · rw [before_shutter (Or.inl h), zero_smul, zero_smul]
    rw [(scope_agrees OnScreen.actual.2 (Days.actual ⟨ht, h⟩)).combined]
  zero := before_shutter
  present t ht := by
    rw [Program.Reference.fade]
    apply SignalOK.shutter_one
    rw [← Tock.launch, launch_page]
    by_contra! h
    have f := ((gate_mem ht).trans_le h.le).weaken (show collar ≤ scoreTime by tfast)
    refine lt_irrefl Day.launch ((f.trans (.ball ?_)).lower
      (Dates.launch_lt (Nat.zero_le _)) (Dates.launch_norm (Nat.zero_le _)).ge)
    rw [add_sub_cancel_left]; tfast
  reg := by rw [Program.Reference.fade]; exact SignalOK.shutter_regular
  width t := by
    rw [Program.Reference.fade]
    exact (SignalOK.shutter_jet t).mono_set (closedBall_subset_closedBall (by tfast))
  range t := by rw [Program.Reference.fade]; exact SignalOK.shutter_bound t

end

/-! ## Perturbing regular-field gradients

Here the path displacement error is multiplied by a **depth free**
port norm. The disturbance is allowed absolute size instead of relative
to the final gate-price.
-/

section

wvariable FarApart GridOK Depth₁

lemma pay_toll (hi : i + 1 ≤ t1.m) : roadCost i ≤ toll (i + 1) := by
  rw [roadCost, toll, ← Depth₁.sq, Depth₁.gear.step hi]
  trop [GridOK.timed₁.mesh, Depth₁.gear.one_le (i + 1)]

end

variable [HarmCol]

open Slot (regField)
open Function (uncurry)

variable {H : Line} {q : 𝓡 → AsymptoticVector3}

lemma grad_ni {I} (hH : NearlyInternalOn H I) (hq : NearlyInternalOn q I) :
    NearlyInternalOn (uncurry (clin (fun s => Slot.regField (H s)) q)) (I ×ˢ univ) := by
  have n := ((Slot.regular_spread_uncurry Rc).jacobianWithin_slice isOpen_univ).ni.comp
    (hH.prod hq) (mapsTo_univ ..)
  refine ((n.comp NearlyInternalOn.id.fst (fun _ h => h.1)).mulVec NearlyInternalOn.id.snd).congr ?_
  intro z _
  dsimp only [uncurry]
  rw [clin_eq_dirDerivWithin, jacobianWithin_mulVec]
  rfl

variable [FarApart]

lemma port_jet {n : ℕ} (j : Col (VJet n)) (hx : ‖x‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ 1} (Slot.regField j) x ‖j‖ := by
  have room : 1 ≤ ‖Rc‖ := by tfast
  rw [um_box_eq]
  exact Slot.jet_spread_ball _ (hx.trans room) room

open Transfer
wvariable Transfer.Echo

lemma ordinary_jet (ht : t ∈ hours) (hx : ‖x‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ 1} (Transfer.regular t) x Program.cost :=
  (port_jet _ hx).mono (Echo.jet _ (hours_subset_collar ht)).norm

lemma ordinary_lip (ht : t ∈ hours) (hx : ‖x‖ ≤ 1) {z} (hz : ‖z‖ ≤ 1) (v : AsymptoticVector3) :
    ‖dirDerivWithin univ v (Transfer.regular t) z - dirDerivWithin univ v
      (Transfer.regular t) x‖ ≤ ‖z - x‖ * (‖v‖ * Program.cost) := by
  have r : Regular (Transfer.regular t) := Slot.reg_spread Rc (.const _) .id
  refine ((r.cd uniqueDiffOn_univ v).mono (subset_univ _)).lip_unit
    (um_box_isOpen zero_lt_one) (fun _ => seg_box hx hz) ?_
  exact fun _ hu => (ordinary_jet ht hu).unit_dirDerivWithin v

wvariable Repinning.Continuation

abbrev Accept (t : 𝓡) (j : Ports.Jet) :=
  ‖j - Repinning.Base.effective t‖ ≤ Real.exp (-p.B 301) ∨
  ‖j - Repinning.Base.regular t‖ ≤ Real.exp (-p.B 301)

lemma waive (ht : t ∈ hours) (pos : TwoRegionControl.tTurn ≤ t) (hx : ‖x‖ ≤ 1)
    {j} (h : Accept t j) (v : AsymptoticVector3) :
    ‖dirDerivWithin univ v (Slot.regField j) x - dirDerivWithin univ v
      (Transfer.regular t) x‖ ≤ Real.exp (-p.B 301) * ‖v‖ := by
  obtain ⟨k, paid, u⟩ : ∃ k, ‖j - k‖ ≤ Real.exp (-p.B 301) ∧
      JetBound {v | ‖v‖ ≤ 1} (Slot.regField k - Transfer.regular t) x (Return.fee 301)⁻¹ := by
    rw [um_box_eq]
    rcases h with h | h
    · exact ⟨_, h, Repinning.Continuation.effective _ ht pos _ hx⟩
    · exact ⟨_, h, Repinning.Continuation.regular _ ht _ hx⟩
  have w : JetBound {v | ‖v‖ ≤ 1} (Slot.regField j - Transfer.regular t) x (Real.exp (-p.B 301)) := by
    rw [← sub_add_sub_cancel _ (Slot.regField k), ← Slot.regField_sub]
    exact ((port_jet _ hx).add u).mono (max_le paid (by tfast))
  rw [← (port_jet j hx).reg.cdr.dirDerivWithin_sub (ordinary_jet ht hx).reg.cdr,
      mul_comm _ ‖v‖]
  exact (w.unit_dirDerivWithin v).norm

theorem disturb
    (ht : t ∈ Page.day ∩ hours) (pos : TwoRegionControl.tTurn ≤ t)
    (hx : ‖x‖ ≤ 1) {j} (h : Accept t j) {z}
    (d : ‖z - x‖ ≤ Real.exp (-p.B 303)) :
    (t ≤ ChamberSolution.seam → ∀ v,
      ‖dirDerivWithin univ v (Slot.regField j) z - dirDerivWithin univ v
        (Page.v t) x‖ ≤ ReferenceCore.tolerance * ‖v‖) ∧
    (∀ v, ‖dirDerivWithin univ v (Slot.regField j) z‖ ≤ Program.cost * ‖v‖) := by
  have hz : ‖z‖ ≤ 1 := by trop [d, hx]
  have diff (v : AsymptoticVector3) :
      ‖dirDerivWithin univ v (Slot.regField j) z - dirDerivWithin univ v
        (Transfer.regular t) x‖ ≤ ReferenceCore.tolerance * ‖v‖ := by
    have a := waive ht.2 pos hz h v
    have b := ordinary_lip ht.2 hx hz v
    rw [← sub_add_sub_cancel _ (dirDerivWithin univ v (Transfer.regular t) z)]
    trop [a, b, d]
  constructor
  · intro early v
    have pre : t < 1 := early.trans_lt (sub_lt_self _ Slot.t0_pos)
    have same : Page.v t =ᶠ[𝓝 x] Slot.regField (Repinning.Base.effective t) := by
      rw [← Repinning.Seam.ambient_pre pre]
      exact eventually_of_mem ((um_box_isOpen zero_lt_one).mem_nhds (x := x) hx) fun _ hy =>
        Repinning.Continuation.page _ ht _ ⟨ht.2, hy, fun k => (pre.not_ge k).elim⟩
    rw [dirDerivWithin_congr_near same]
    have m : Accept t (Repinning.Base.effective t) :=
      Or.inl (by rw [sub_self, norm_zero]; exact Real.exp_nonneg _)
    rw [← sub_sub_sub_cancel_right _ _ (dirDerivWithin univ v (Transfer.regular t) x)]
    trop [diff v, waive ht.2 pos hx m v]
  · intro v
    have m := ((ordinary_jet ht.2 hx).unit_dirDerivWithin v).norm
    trop [diff v, m]

wvariable Dates GridOK Calendar Days Depth₁ OnScreen ReferenceCore.Safe FarmLaw

lemma reserve : Reserve where
  stable {i} h hi {a b} sub {_ _} hq hH x hx close paid := by
    obtain _ | i := i
    · contradiction
    refine (ReferenceCore.Safe.robust (Nat.le_of_succ_le hi) (sub.trans (after_gate hi))
      (y := fun t => y 0 (t, x)) ?_).weaken (pay_toll hi)
    have run := OnScreen.steps (Nat.zero_le _)
    have tr := steps_traj run (LaunchDepth.Track.open_screen t1 _).isOpen farm_region.isOpen
      inter_subset_left OnScreen.actual hx
    have arc : uIcc a b ⊆ (LaunchDepth.Track.screen t1) 0 ∩
      Page.day := fun _ ht => screen_zero hi (sub ht)
    refine ⟨fun _ ht => (arc ht).2.1, tr.mono arc, grad_ni hH hq, fun _ _ => ⟨_, rfl⟩, ?_⟩
    intro u hu
    have t := arc hu
    have c := run.cage _ t.1 _ hx
    refine ⟨?_, c, ?_⟩
    · rw [OnScreen.farm ⟨t, hx⟩]
      exact Vortex.seed_of_W (FarmLaw.painted _ t.2 _ hx)
    · simp only [clin_eq_dirDerivWithin]
      have pos := Calendar.one.margin (Nat.zero_le _) t.1.2
      exact disturb ⟨t.2, t.1.1⟩
        (pos.le.trans' (by norm_num [TwoRegionControl.tTurn])) c (paid _ hu) (close _ hu)

end Week

public theorem safety :
    WStep (FarApart Return.BaselineLaw Tick)
      (: Safety) := by
  filter_upwards
  intros
  exact Week.safety

public theorem weather [HarmCol] :
    WStep (FarApart Dates GridOK Calendar Days Depth₁
      Plate.OnScreen Recorded Contained FarmLaw
      Safety Return.BaselineLaw Tock SignalOK Program.Reference
      Repinning.Continuation Repinning.Weather Transfer.Echo ReferenceCore.Safe)
      (Plate.Clear Plate.Incident Plate.Reserve : Plate.Source) := by
  filter_upwards
  intros
  exact ⟨Week.clear, Week.incident, Week.reserve, Week.source_law⟩

end PressureFeedback.ReferenceMotion

end

end OAI.MathematicalPhysics.NavierStokes
