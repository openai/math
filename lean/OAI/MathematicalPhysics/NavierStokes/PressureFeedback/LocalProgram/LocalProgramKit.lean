module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Survey
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.RouterAndNodalStability
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAPI
public import OAI.Analysis.AsymptoticField.Magnitude
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing
import OAI.Analysis.Harmonic.SolidHarmonic.Algebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Buffer
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open AsymptoticField.SpatialIntegral Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped AsymptoticField.Hyperfinite NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LocalProgram

open AsymptoticField PressureLaw Set Spool Ports PressureFeedback
open scoped FastCol FastVJet Quick Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

section
open Moments Office

variable [FarApart]

/-! ## Workspace -/

section

open ReferenceMotion Cadence Material

section Masks
variable [Farm] [YardLaws]
open Farm

theorem pad {K L} {r s} {v : Venue} (h : KSet K) (hk : K ⊆ yard r)
    (hl : yard s ⊆ L) (hp : r < s) : Pad v K L := by
  obtain ⟨f, hf⟩ := FinalInsertion.Arcs.yard_buffer r s hp
  refine ⟨h, hk.trans ((yard_mono hp.le).trans hl), f, ?_,
    fun _ _ hx => hl (hf.active hx),
    fun _ hx => Filter.eventuallyEq_of_mem ((YardLaws.isClopen r).isOpen.mem_nhds (hk hx))
      fun _ h => hf.full h⟩
  exact Tab.of_cjet rfl (hf.reg.mono (subset_univ _)) (by trop) fun x _ _ =>
    ((hf.jet x).mono (by trop)).mono_set
      (fun _ hv => le_trans hv (show (cost 548)⁻¹ ≤ Real.exp (-p.B 281) by trop))

omit [FarApart] in
theorem level (u : 𝓡) (hu : 1 ≤ u) (hu' : u ≤ 9) : ∃ x, garden.mark x = u := by
  have h := YardLaws.bands
  obtain ⟨x, hx⟩ := h.puncture
  have z : u ≤ garden.mark 0 := by
    by_contra! hz
    have b := h.axis 0 (hz.trans_le hu')
    simp at b
    exact (Real.exp_pos _).not_ge b
  have hw : NearlyInternalOn (fun t : 𝓡 => garden.mark (t • x)) (uIcc 1 0) :=
    h.marker.reg.ni.comp (NearlyInternalOn.id.smul (NearlyInternalOn.const x)) (mapsTo_univ ..)
  have w : garden.mark x ≤ u := le_trans (le_of_lt hx) hu
  obtain ⟨_, -, ht, -⟩ := hw.hit (c := u) (by simpa) (by simpa)
  exact ⟨_, ht⟩

end Masks

open Clock

abbrev loom := cost 541

def trigger (t : 𝓡) := rise t + 1

omit [FarApart] in
theorem beat_nonneg (t) : 0 ≤ beat t := div_nonneg (reach_pos _).le (Real.exp_pos _).le

theorem beat_le_rate (t) : beat t ≤ rate t :=
  div_le_div_of_nonneg_left (reach_pos _).le (Real.exp_pos _) (by trop)

omit [Scale] in
theorem bill_le : bill loom ≤ cost 542 := by trop

theorem beat_le {t} (ht : t ∈ hours) : beat t ≤ (bill loom)⁻¹ := by
  unfold beat
  trop [reach_le_one ht]

omit [FarApart] in
theorem regular_trigger : Regular trigger := regular_rise.add (RegularOn.const _)

theorem trigger_paid {t} (ht : t ∈ hours) :
    Paid False (steps (beat t)) 1 trigger t loom := by
  have sub : (steps (beat t) : Set 𝓡) ⊆ steps 1 :=
    fun _ hx => le_trans hx ((beat_le ht).trans (by trop))
  have j : JetBound (steps 1) trigger t loom := by
    unfold trigger rise
    simp only [div_eq_mul_inv]
    exact ((((JetBound.id (norm_hours ht) (fun _ hv => hv)).sub (JetBound.const _)).mul
      (JetBound.const _)).add (JetBound.const _)).mono (by trop)
  exact ⟨j.mono_set sub, (j.cd (norm_one (α := 𝓡)).le).mono_set sub, nofun⟩

variable [Office] [Compare]

abbrev light := hoursOn ∩ exposure

theorem light_of {t} (ht : t ∈ hoursOn) (h : -10 ≤ rise t) : t ∈ light :=
  ⟨ht, rise_exposure (Compare.hours ht) h⟩

theorem prices {I} (hI : I ⊆ hoursOn) (ho : IsOpen I) : Prices loom I beat :=
  ⟨by trop, ho, fun t ht => ⟨beat_nonneg t, beat_le (Compare.hours (hI ht))⟩⟩

omit [FarApart] in
theorem smooth_ok {t} (ht : t ∈ hoursOn) : (smooth.shot t).OK Ω :=
  Compare.matchup.day.vie.shot ht

variable [Clock]

/-- The inputs for moment construction. -/
structure Trays (r : Room) (Γ : Moments.Profile) : Prop where
  ok : r.OK venue smooth
  curl : venue.b.Holds r.base smooth.B
  div : DivOK smooth r
  ramp : Ramp loom hoursOn light beat False Γ parcel trigger
  cover {t} : t ∈ hoursOn → tube loom⁻¹ Γ t ⊆ (smooth.shot t).Y '' r.base
  parcel {t y} : t ∈ hoursOn → ‖y - Clock.parcel t‖ ≤ loom⁻¹ → y ∈ (smooth.shot t).Y '' r.base

omit [FarApart] in
theorem parcel_reg [Velocity] : RegularOn parcel hoursOn := by
  obtain ⟨x, hx, h⟩ := Velocity.fixed_label
  exact (Compare.matchup.day.rate.Y.reg.comp (RegularOn.id.prod (RegularOn.const x))
    (fun _ ht => ⟨ht, hx⟩)).congr h

omit [FarApart] in
theorem parcel_clear [Velocity] {t} (ht : t ∈ light) :
    1 ≤ ‖position t (parcel t)‖ := by
  obtain ⟨x, hx, h⟩ := Velocity.fixed_label
  rw [position, norm_smul, norm_inv, h t ht.1]
  exact (one_le_inv_mul₀ (by trop)).mpr
    ((Compare.smooth_space _ ⟨ht.1, hx⟩).room ht.2)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Farm] [Plate] [Roots]

omit [Compare] in
theorem relay_gate : ∃ i, i ≤ t1.m ∧ hoursOn ⊆ common i ∧ toll i ≤ loom := by
  obtain ⟨i, -, hi, hs, ht⟩ := Roots.gate
  exact ⟨i, hi, hs, ht.trans (by trop)⟩

variable [Plate.Static]

theorem stage_ramp [Velocity] {a b Γ} (g : Plate.Guide a b Γ) :
    Ramp loom hoursOn light beat False Γ parcel trigger := by
  obtain ⟨i, hi, -, ht⟩ := relay_gate
  have ho := venue_ok.board.openU.isOpen
  refine ⟨prices Subset.rfl ho, inter_subset_left,
    g.stage ((Plate.Static.order hi).2.trans ht) inter_subset_right
      (fun t _ => beat_le_rate t)
      (prices inter_subset_left (ho.inter ExposureLaw.region.isOpen)) _,
    parcel_reg, regular_trigger.mono (subset_univ _), ?_,
    (fun _ h => trigger_paid (Compare.hours h)), ?_, (fun _ h => parcel_clear h)⟩
  · intro t h
    have j := Roots.pace t h
    exact ⟨j.jet.mono (by trop), j.dot.mono (by trop), nofun⟩
  intro t h h'
  unfold trigger at h'
  exact light_of h (by linarith)

omit [Compare] [Plate.Static] in
theorem guide_cover {a b Γ} (g : Plate.Guide a b Γ) (hb : b ≤ 7.6) {t} (ht : t ∈ hoursOn) :
    tube loom⁻¹ Γ t ⊆ (smooth.shot t).Y '' yard b := by
  obtain ⟨i, hi, hs, hw⟩ := relay_gate
  rw [Roots.retains b hb t ht]
  exact g.inside hi hw t (hs ht)

variable [JoinedLayer.Page] [Days]

omit [Compare] [Plate.Static] in
theorem screen : hoursOn ⊆ (LaunchDepth.Track.screen t1) 0 := by
  obtain ⟨i, hi, hs, -⟩ := relay_gate
  exact hs.trans ((Days.nest (Nat.zero_le _) hi).trans (Days.card (Nat.zero_le _)).common_subset)

omit [Plate.Static] in
/-- Pay for the compact divergence inverse between ink and work using
one guide. The guide tube covers ink and is covered by work in
physical variables. This uses exact retention of each yard image. -/
theorem guide_div [CompactAPI] {a b Γ} (g : Plate.Guide a b Γ) (ha : a ≤ 7.6) (hb : b ≤ 7.6)
    {r : Room} (h : r.ink ⊆ yard a) (h' : yard b ⊆ r.work) :
    DivOK smooth r := by
  obtain ⟨i, hi, hs, hw⟩ := relay_gate
  have hp := prices Subset.rfl venue_ok.board.openU.isOpen
  obtain ⟨R, hR⟩ := CompactAPI.scalar_solver hp
    (g.atlas hi hw hs (fun t _ => beat_le_rate t) False)
  refine ⟨loom, hoursOn, beat, Γ, R, hp.gt, bill_le.trans (by trop), ?_, hR⟩
  intro j
  have ht := span_on (time_span j)
  refine ⟨ht, beat_nonneg _, (image_mono h).trans ?_,
    (guide_cover g hb ht).trans (image_mono h')⟩
  rw [Roots.retains a ha _ ht]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := g.covers _ (screen ht) hy
  exact ⟨_, hx, by rw [sub_self, norm_zero]; trop⟩

variable [Plate.Room]

omit [Compare] in
theorem sway {b} (hb : b ≤ 7.6) {t} (ht : t ∈ hoursOn) {y} (hy : y ∈ Plate.seen 0 t b)
    {z} (hz : ‖z - y‖ ≤ loom⁻¹) : z ∈ (smooth.shot t).Y '' yard b := by
  obtain ⟨i, hi, hs, hw⟩ := relay_gate
  rw [Roots.retains b hb t ht]
  exact Plate.Room.buffer (Nat.zero_le _) (screen ht) (by linarith) _ hy (by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz.trans (Plate.Static.margin hi hw t (hs ht)))

variable [Belts] [YardLaws]

/-- Lay out the room by nested compact sets. `l` and `u` compare
with lower and upper marker levels; the remaining gaps pay for
smooth masks. Use two guides, one for the ramp profiles and
one for the divergence inverse. -/
theorem trays [Velocity] [CompactAPI] : ∃ r Γ, Trays r Γ := by
  obtain ⟨base, h0, l0, u0⟩ := YardLaws.margin (by norm_num : (6.4 : ℝ) < 6.405) (by norm_num)
  obtain ⟨pen, h1, l1, u1⟩ := YardLaws.margin (by norm_num : (6.41 : ℝ) < 6.415) (by norm_num)
  obtain ⟨work, h3, l3, u3⟩ := YardLaws.margin (by norm_num : (6.44 : ℝ) < 6.445) (by norm_num)
  obtain ⟨shelf, h5, l5, u5⟩ := YardLaws.margin (by norm_num : (6.7 : ℝ) < 6.71) (by norm_num)
  obtain ⟨stash, h6, l6, u6⟩ := YardLaws.margin (by norm_num : (6.8 : ℝ) < 6.81) (by norm_num)
  obtain ⟨Γ, g⟩ := Plate.Static.guide (r := 2) (s := 6.4) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨_, d⟩ := Plate.Static.guide (r := 6.425) (s := 6.44) (by norm_num)
    (by norm_num) (by norm_num)
  let r : Room := ⟨base, pen, yard 6.425, work, yard 6.55, shelf, stash⟩
  refine ⟨r, Γ, ?_, (fun t ht x hx e => l0 (Belts.vortex t ht x hx e)),
    guide_div d (by norm_num) (by norm_num) Subset.rfl l3, stage_ramp g,
    (fun ht => (guide_cover g (by norm_num) ht).trans (image_mono l0)), ?_⟩
  · refine ⟨
      pad h0 u0 l1 (by norm_num),
      pad h1 u1 Subset.rfl (by norm_num),
      (yard_mono (by norm_num)).trans l3,
      pad h3 u3 Belts.inner (by norm_num),
      pad venue_ok.inner Belts.outer Subset.rfl (by norm_num),
      (yard_mono (by norm_num)).trans l5,
      pad h5 u5 l6 (by norm_num),
      pad h6 u6 Belts.belt (by norm_num),
      ?_⟩
    -- Desk and spare stay apart: an overly close spare image
    -- would also belong to the desk yard image by its buffer.
    obtain ⟨y, e⟩ := level 6.6 (by norm_num) (by norm_num)
    have hy : y ∈ yard 6.7 \ yard 6.55 :=
      yard_diff (c := 6.6) (by norm_num) (by norm_num) (by simp [e, fixed_ofScientific])
    refine ⟨y, fun _ hz => l5 (YardLaws.stable hy.1 (hz.trans (by trop))), ?_⟩
    intro i x hx
    rw [norm_sub_rev]
    by_contra! side
    have ht := span_on (time_span i)
    have here : smooth.Y (time i, x) ∈ Plate.seen 0 (time i) 6.55 := by
      rw [← Roots.retains _ (by norm_num) _ ht]
      exact ⟨_, hx, rfl⟩
    obtain ⟨z, hz, e⟩ := sway (by norm_num) ht here (side.le.trans (by trop))
    have small : yard 6.7 ⊆ Ω := Belts.yard_eq.symm ▸ yard_mono (by norm_num)
    have e' : z = y := (smooth_ok ht).inj (small (yard_mono (by norm_num) hz))
      (small hy.1) e
    exact hy.2 (e' ▸ hz)
  intro t y ht hy
  obtain ⟨_, _, step⟩ := Roots.trail
  exact image_mono ((yard_mono (by norm_num)).trans l0)
    (sway (by norm_num) ht (step _ ht).2 hy)

end

/-! ## Label pricing -/

open Clock

abbrev twist := cpowN (p.B 547)
abbrev low := hand 14

variable {t v : 𝓡}

theorem top_late (ht : low < t) (hv : v ∈ plan.pace t) :
    ‖v‖ ≤ beat t ∧ ‖v‖ ≤ (cost 640)⁻¹ ∧ twist * v ∈ sunny.pace t := by
  have hr (q : ℚ) (h : t ≤ finish - gap q) : ‖gap q‖ ≤ reach t :=
    (AsymptoticField.norm_mono (cpowN_pos _).le (by linarith : gap q ≤ finish - t)).trans
      ((norm_sub_rev ..).trans_le (norm_sub_le_reach t))
  unfold beat
  rcases hv with h | ⟨h, k⟩ | ⟨h, k⟩
  · exact False.elim (ht.not_ge h.1)
  · exact ⟨by trop [hr _ h, k], k, .inr (.inl ⟨h, by trop⟩)⟩
  · exact ⟨by trop [hr _ h, k], by trop, .inr (.inr ⟨h, by trop⟩)⟩

theorem sunny_plan : sunny.Gives plan := by
  exact Drum.Gives.design (by trop) fun _ =>
    pace_subset (hand_mono (by norm_num)) (by trop) (by trop)

theorem step_plan {x} : plan.steps x ⊆ sunny.steps x :=
  Drum.steps_subset (sunny_plan.pace _) (sunny_plan.thin _)

theorem twist_space {x u : Event} (h : u ∈ Drum.lift (plan.thin x.2)) :
    twist • u ∈ sunny.steps x := by
  have he : u.1 = 0 := h.1
  have k : ‖u.2‖ ≤ (cost 548)⁻¹ := h.2
  refine .inl ⟨by simp [he], ?_⟩
  change ‖twist • u.2‖ ≤ (cost 545)⁻¹
  trop

theorem low_rise (h : t ≤ low) : rise t < -10 := by
  rw [rise, div_lt_iff₀ (cpowN_pos _)]
  have k := (hand_bounds (x := 14) (by rw [norm_ofNat_col])).2
  have w : 10 * gap 306 < 1 / 2 := by
    by_contra! e
    have z := AsymptoticField.norm_mono (by norm_num) e
    trop
  rw [neg_mul]
  exact (sub_lt_sub_right (h.trans_lt k) _).trans
    ((show _ < -(1 / 2 : 𝓡) by norm_num).trans (neg_lt_neg w))

/-- Utilize an improved estimate on the pure time slice. Mixed
terms have a spatial derivative; spend `twist` of spatial width
to gain the improvement on that derivative. -/
theorem mixed {f : Event → AsymptoticVector3} {x A}
    (h : JetBound (sunny.steps (t, x)) f (t, x) (cost 545))
    (hp : JetBound (plan.pace t) (fun s => f (s, x)) t A)
    (ha : (bill loom)⁻¹ ≤ A) : JetBound (plan.steps (t, x)) f (t, x) A := by
  refine ((h.reg.ofJetLeft hp).enlarge h (fun _ hv => step_plan (.inr hv))
    (a := twist⁻¹) (by trop) (le_trans (by trop) ha)).mono_set ?_
  rintro v (hv | hv)
  · exact .inr ⟨_, twist_space hv, inv_smul_smul₀ (cpowN_pos _).ne' _⟩
  exact .inl hv

variable [Office] [Compare]

/-- Sharp relative estimate. Rate bounds at sunny width give the
coarse bound; movement gives sharp pure-time estimates. -/
theorem jet_relative (ht : t ∈ wide) {x y} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    JetBound (plan.steps (t, x)) (fun p => smooth.Y p - smooth.Y (p.1, y)) (t, x)
      (‖smooth.Y (t, x) - smooth.Y (t, y)‖ ⊔ (bill loom)⁻¹) := by
  have j a (ha : a ∈ Ω) := Compare.matchup.day.rate.Y.cjet (x := (t, a)) ⟨venue_ok.wide ht, ha⟩ ht
  refine mixed ((j x hx).sub_same ?_) ?_ le_sup_right
  · have k := (j y hy).left
      (P := {s | (s, (0 : AsymptoticVector3)) ∈ sunny.steps (t, y)}) (fun _ h => h)
    refine k.comp_fst (p := (t, x)) ?_
    rintro v (h | h)
    · exact .inl ⟨h.1, by change ‖(0 : AsymptoticVector3)‖ ≤ _; trop⟩
    exact .inr ⟨h.1, rfl⟩
  · -- Recenter the movement estimate in time.
    let i := ContinuousLinearMap.inl 𝓡 𝓡 AsymptoticVector3
    have move := Compare.matchup.day.move t ht x hx y hy
    unfold ShiftPair at move
    rw [← neg_add_cancel (i t)] at move
    apply JetBound.mono _ le_sup_left
    simpa [i] using move.comp_affine (-i t) i (fun _ h => .inr ⟨sunny_plan.pace _ h, rfl⟩)

def shuttle (q : Event) := (q.1, smooth.Y q)

abbrev hue (t : 𝓡) : Set Event := steps (beat t) ×ˢ steps (bill loom)⁻¹

theorem jet_shuttle {x} (hx : x ∈ venue.b.dom) (ht : x.1 ∈ wide) (h : low < x.1) :
    PositiveOrderJetBound (plan.steps x) shuttle x (hue x.1) := by
  refine (positiveOrderJetBound_fst ?_ ?_).prod ?_
  · simpa [steps] using beat_nonneg x.1
  · rintro w (hw | hw)
    · have e : w.1 = 0 := hw.1
      simpa [steps, e] using beat_nonneg x.1
    exact (top_late h hw.1).1
  · refine (((Compare.matchup.day.rate.Y.cjet hx ht).toOffset.shrink
      (r := twist) (cpowN_pos _).ne' step_plan ?_).mono (by trop)).toMap
    rintro w (hw|hw)
    · exact twist_space hw
    have e : w.2 = 0 := hw.2
    exact .inr ⟨(top_late h hw.1).2.2, by simp [e]⟩

/-- Label profile prices through the time derivative.
In particular always charged even when the plan drops its time
directions. -/
structure Linen (f : Profile) (A : ℝ) : Prop where
  nn : 0 ≤ A
  reg : RegularOn f venue.b.dom
  paid x : x ∈ venue.b.dom → x.1 ∈ wide →
    Paid False (plan.steps x) (1, 0) f x A

variable {f : Profile} {A : ℝ}

abbrev frame := plan.box venue.b

omit [Compare] [FarApart] in
theorem Linen.tab (l : Linen f A) : Tab frame f A :=
  Tab.of_cjet rfl l.reg l.nn fun x hx ht => (l.paid x hx ht).jet

omit [FarApart] in
theorem Linen.slope (l : Linen f A) : Tab frame (PressureLaw.dot f) A :=
  Tab.of_cjet rfl (l.reg.timeDot venue_ok.board.isOpen) l.nn fun x hx ht => (l.paid x hx ht).dot

omit [FarApart] in
theorem reg_shuttle : RegularOn shuttle venue.b.dom :=
  RegularOn.id.fst.prod Compare.matchup.day.rate.Y.reg

/-- After handoff, the plan time width can be very small
(or absent); cannot price the time derivative by shrinking the
plan width. Use chain rule and explicit speed prices. -/
theorem import_paid [Clock] [Velocity] {x B}
    (hx : x ∈ venue.b.dom) (ht : x.1 ∈ wide) (h : low < x.1)
    (j : Paid False (hue x.1) (1, 0) f (shuttle x) A)
    (hp : A * cost 545.4 ≤ B) :
    Paid False (plan.steps x) (1, 0) (f ∘ shuttle) x B := by
  have m := jet_shuttle hx ht h
  have nn := j.jet.nonneg
  refine ⟨(j.jet.comp m).mono (le_trans (by trop) hp), ?_, nofun⟩
  have k := (Velocity.dot.cjet hx ht).mono_set step_plan
  have pos : 0 < (bill loom)⁻¹ := by trop
  have jf := Geo.jet_frame j.jet pos (by
    intro i
    simp only [hue, steps, mem_prod, mem_ofPred_eq, Prod.smul_mk, smul_zero, norm_smul,
      norm_zero, norm_asymptoticUnitVec, mul_one]
    exact ⟨beat_nonneg _, (Geo.norm_rod pos).le⟩)
  refine (((j.dot.comp m).add ((jf.comp m).mulVec k)).mono (le_trans (by trop) hp)).congr ?_
  filter_upwards [m.reg.snd.eventually, m.reg.diff.continuousAt.eventually j.jet.reg.eventually]
    with _ y z
  exact MovingDomain.dot_comp z y

variable [Clock]

/-- Early pullback: use bump relative-scale bounds and the
sharp relative estimates comparing any label to the fixed parcel
label. -/
theorem linen_lift [Velocity] {Γ b m}
    (l : IsLift loom hoursOn light beat False Γ parcel trigger b m)
    {c B} (hp : ‖c‖ * cost 546 ≤ B) : Linen (m c ∘ shuttle) B := by
  refine ⟨le_trans (by trop) hp,
    (l.priced c).reg.comp reg_shuttle (fun _ h => ⟨h.1, trivial⟩), ?_⟩
  rintro ⟨t, x⟩ ht hw
  rcases lt_or_ge low t with h | h
  · exact import_paid ht hw h ((l.priced c).paid _ ht.1 _) (le_trans (by trop) hp)
  suffices j : JetBound (plan.steps (t, x)) (m c ∘ shuttle) (t, x) (‖c‖ * cost 544) by
    exact ⟨j.mono (le_trans (by trop) hp),
      (j.dirDerivWithin_of_smul_mem (c := margin) (cpowN_pos _).ne'
        (.inr (by simpa using show margin ∈ plan.pace t from .inl ⟨h, le_rfl⟩))).mono
          (le_trans (by trop) hp), nofun⟩
  obtain ⟨ht, hx⟩ := ht
  obtain ⟨a, ha, he⟩ := Velocity.fixed_label
  have k (y) : JetBound (steps (‖y‖ ⊔ (bill loom)⁻¹)) b y (bill loom) := by
    rcases max_choice ‖y‖ (bill loom)⁻¹ with h|h <;> rw [h]
    · exact l.bump.relative y
    exact l.bump.jet y
  let d (q : Event) := smooth.Y q - smooth.Y (q.1, a)
  refine ((((k (d (t, x))).comp_ball (f := d) (jet_relative hw hx ha)).smul
    (JetBound.const c)).mono (by trop)).congr ?_
  have h' : trigger t < 1 / 2 := by unfold trigger; linarith [low_rise h]
  have ho := ((OpenRep.Iio (1 / 2)).preimage regular_trigger.ni).isOpen
  filter_upwards [((venue_ok.board.openU.isOpen.inter ho).preimage continuous_fst).mem_nhds
    (show (t, x) ∈ _ from ⟨ht, h'⟩)] with q hq
  rw [Function.comp_apply, shuttle, l.early c _ hq.1 (le_of_lt hq.2), he _ hq.1]

section
variable {a : 𝓡}

section
omit [Office] [Compare] [Clock]

theorem time_paid {g : 𝓡 → 𝓡} {x : Event} {r : 𝓡} {B C}
    (h : low < x.1) (w : (cost 640)⁻¹ ≤ ‖r‖)
    (j : JetBound (steps ‖r‖) g x.1 B) (b : B ≤ C) (c : B / ‖r‖ ≤ C) :
    Paid False (plan.steps x) (1, 0) (fun q => g q.1) x C := by
  let P : Set Event := {v | ‖v.1‖ ≤ ‖r‖}
  have k := j.comp_fst (p := x) (R := P) fun _ h => h
  have p : plan.steps x ⊆ P := by
    rintro v (hv | hv)
    · change ‖v.1‖ ≤ ‖r‖
      rw [show v.1 = 0 from hv.1]
      exact norm_zero.trans_le (norm_nonneg _)
    exact (top_late h hv.1).2.1.trans w
  have e : r ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by trop) w)
  exact ⟨(k.mono_set p).mono b,
    ((k.dirDerivWithin_of_smul_mem e (by simp [P])).mono_set p).mono c, nofun⟩

theorem flap_paid (a) {x : Event} (h : low < x.1) :
    Paid False (plan.steps x) (1, 0) (fun q => flap a q.1) x (cost 307) := by
  refine time_paid (r := gap 306) (B := 1) h (by trop) ?_ (by trop) (by trop)
  have hj := CJetOffset.id_box x.1 (norm_nonneg (gap 306))
  exact (cjet_cstep (rise x.1 + a)).comp_offset (x := x.1) (f := fun t => rise t + a)
    ((((hj.sub_const 1).div_const (gap 306)).add_const a).mono (by trop))

omit p [FarApart] in
theorem paid_smul {P : Set Event} {x A B C} {g}
    (hg : Paid False P (1, 0) g x A) (hf : Paid False P (1, 0) f x B)
    (h : A * B ≤ C) :
    Paid False P (1, 0) (fun q => (g q : 𝓡) • f q) x C := by
  refine ⟨(hg.jet.smul hf.jet).mono h, (((hg.dot.smul hf.jet).add
    (hg.jet.smul hf.dot)).mono (sup_le h h)).congr ?_, nofun⟩
  filter_upwards [hg.jet.reg.eventually, hf.jet.reg.eventually] with y i j
  exact i.cdr.dirDerivWithin_smul j.cdr _

omit [FarApart] in
theorem paid_dark {x : Event} (h : rise x.1 < -10)
    (hz : ∀ y : Event, rise y.1 < -10 → f y = 0) (ha : 0 ≤ A) :
    Paid False (plan.steps x) (1, 0) f x A := by
  suffices j : JetBound univ f x A from
    ⟨j.mono_set (subset_univ _), (j.cd trivial).mono_set (subset_univ _), nofun⟩
  refine (JetBound.zero ha).congr ?_
  filter_upwards [((((OpenRep.Iio (-10)).preimage regular_rise.ni).isOpen.preimage
    continuous_fst).mem_nhds (show x ∈ _ from h))] with q hq
  exact hz q hq
end

theorem linen_wrap [Velocity] {B} (l : Priced loom light beat False f A)
    (ha : a ≤ 6) (hb : 0 ≤ B) (hp : A * cost 545.5 ≤ B) :
    Linen (wrap a f ∘ shuttle) B := by
  have dark x (h : rise x.1 < -a) : wrap a f (shuttle x) = 0 := gone h.le
  have e : (-10 : 𝓡) < -a := by linarith
  refine ⟨hb, ?_, fun x hx ht => ?_⟩
  · exact reg_wrap ha venue_ok.board.isOpen (l.reg.comp (reg_shuttle.mono inter_subset_left)
      fun _ hx => ⟨light_of hx.1.1 (le_of_lt hx.2), trivial⟩)
  rcases lt_or_ge (rise x.1) (-10) with h | h
  · exact paid_dark h (fun y hy => dark y (hy.trans e)) hb
  have ht' : low < x.1 := lt_of_not_ge fun z => (low_rise z).not_ge h
  have j := l.paid _ (light_of hx.1 h) (smooth.Y x)
  have k := import_paid hx ht ht' j le_rfl
  exact paid_smul (flap_paid a ht') k (le_trans (by trop [j.jet.nonneg]) hp)
end

end

/-! ## Columns -/

/-- Ordinary finite number of channels per node. Sharp unit
coordinate system (`ColCoords`). -/
def rays := Module.finrank ℝ (VJet Slot.highPort)

instance : NeZero rays := by
  have hi : Function.Injective (VJet.constant Slot.highPort) := by
    intro x y e
    rw [← VJet.eval_constant (d := Slot.highPort) x 0, e, VJet.eval_constant]
  have := hi.nontrivial
  exact ⟨Module.finrank_pos.ne'⟩

abbrev key : Fin rays → Jet →L[𝓡] 𝓡 := ColCoords.coord
abbrev bit : Fin rays → Jet := ColCoords.unit

lemma bit_le (j : Fin rays) : ‖bit j‖ ≤ 1 := ColCoords.norm_unit _

lemma sum_bit (x : Jet) : ∑ i, key i x • bit i = x := ColCoords.sum_coord _

theorem time_pin : Varies (fun i : Pin rays => time i.1) :=
  time_varies.pull Change.id.fst

open Moments Office Clock

variable [Office] [Clock]

/-- The moment ingredients. -/
structure Kit where
  room : Room
  Γ : Profile
  trays : Trays room Γ
  bump : AsymptoticVector3 → 𝓡
  M : AsymptoticVector3 →ₗ[𝓡] Profile
  C : Jet →ₗ[𝓡] Profile
  sensor : Fin rays → Profile
  lifted : IsLift loom hoursOn light beat False Γ parcel trigger bump M
  cloak : IsCloak loom light beat False Γ C
  sense (j) : IsSensor loom light beat Γ (key j) (sensor j)

theorem Trays.kit [FarApart] [MomentAPI] {r Γ} (t : Trays r Γ) :
    Nonempty Kit := by
  obtain ⟨_, _, hl⟩ := MomentAPI.impulse t.ramp
  obtain ⟨_, hc⟩ := MomentAPI.cloak t.ramp.stage
  choose f hf using (fun j => MomentAPI.sensor t.ramp.stage (key j) (ColCoords.norm_coord _))
  exact ⟨⟨_, _, t, _, _, _, f, hl, hc, hf⟩⟩

namespace Kit

variable (k : Kit)

/-- Cloak field in labels. -/
def cloud : Jet →ₗ[𝓡] Profile where
  toFun b := wrap 2 (k.C b) ∘ shuttle
  __ := LinearMap.pi fun x => flap 2 x.1 • (LinearMap.proj (shuttle x)).comp k.C

def ping (j) := wrap 6 (k.sensor j) ∘ shuttle

def force (z) := k.M z ∘ shuttle

/-- Strategies for Spool's game. Impulse columns pull back the
translation lift. Cloak column: wrapped cloak with that jet
unit, sampled at kick time. Hearing: moving backward weight
on the same-coordinate sensor. -/
def game : Game rays where
  P q := Matrix.of fun i j => k.force (asymptoticUnitVec j) q i
  cloak i := slice (k.cloud (bit i.2)) (time i.1)
  hear i q := LocalProgram.weight (time i.1) q.1 • k.ping i.2 q

theorem mul_force (q z) : k.game.P q *ᵥ z = k.force z q :=
  LinearMap.toMatrix'_mulVec ((LinearMap.proj (shuttle q)).comp k.M) z

/-- A single-time field fits into the base. -/
structure Packed (t : 𝓡) (m f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn m Ω
  inside : Inside Ω k.room.base m
  push : (smooth.shot t).push Ω m = f

variable [Compare] {t : 𝓡}

theorem inset : KSet k.room.base ∧ k.room.base ⊆ Ω := by
  have r := k.trays.ok
  have w := venue_ok
  exact ⟨r.base.closed, r.base.subset.trans (r.pen.subset.trans (r.ink.trans
    (r.work.subset.trans (w.core.trans (w.cover.trans w.workspace)))))⟩

/-- Pullback lemma shared by all three columns: check physical
support and regularity, conclude inside the base room and push
is identity. -/
theorem packed (ht : t ∈ hoursOn) {f : Profile}
    (hr : RegularOn (f ∘ shuttle) venue.b.dom)
    (hx : ∀ y, f (t, y) ≠ 0 → y ∈ (smooth.shot t).Y '' k.room.base) :
    k.Packed t (slice (f ∘ shuttle) t) (slice f t) := by
  have a := smooth_ok ht
  refine ⟨reg_slice hr ht, ?_, ?_⟩
  · intro x h he
    obtain ⟨z, hz, e⟩ := hx _ he
    exact (a.inj (k.inset.2 hz) h e) ▸ hz
  · exact (a.toIsChange venue_ok.board.openΩ).put_unique (fun _ _ => rfl)
      (fun y hy => Classical.byContradiction fun e => hy (image_mono k.inset.2 (hx y e)))

variable {k} in
theorem Packed.source {m f} (h : k.Packed t m f) : Source Ω m :=
  ⟨h.reg, _, k.inset.1, k.inset.2, h.inside⟩

variable {k} in
theorem Packed.mean {m f} (h : k.Packed t m f) (ht : t ∈ hoursOn) :
    (smooth.shot t).vol Ω m = spaceIntegral f := by
  rw [← h.push, (smooth_ok ht).spaceIntegral_push venue_ok.board.openΩ h.source]

theorem packed_force (ht : t ∈ hoursOn) (z) :
    k.Packed t (slice (k.force z) t) (slice (k.M z) t) := by
  refine k.packed ht ((k.lifted.priced z).reg.comp reg_shuttle (fun _ h => ⟨h.1, trivial⟩)) ?_
  intro y hy
  rcases k.lifted.support z _ ht y hy with h | h
  · exact k.trays.parcel ht h
  exact k.trays.cover ht h.2

theorem impulse : venue.b.Holds k.room.base k.game.P := by
  refine fun t ht => .of_zero fun x hx hn => ?_
  ext i j
  exact congrFun ((k.packed_force ht (asymptoticUnitVec j)).inside.zero_at hx hn) i

variable [FarApart]

theorem packed_wrap {f} {a : 𝓡} (ha : a ≤ 6) (ht : t ∈ hoursOn)
    (hr : RegularOn (wrap a f ∘ shuttle) venue.b.dom)
    (hs : t ∈ light → Function.support (slice f t) ⊆ tube loom⁻¹ k.Γ t) :
    k.Packed t (slice (wrap a f ∘ shuttle) t) (slice (wrap a f) t) := by
  refine k.packed ht hr fun y h => ?_
  have e : -a < rise t := lt_of_not_ge fun w => h (gone w)
  exact k.trays.cover ht (hs (light_of ht (by linarith)) (right_ne_zero_of_smul h))

variable [Velocity]

theorem ping_bill (j) : Linen (k.ping j) (cost 546) :=
  linen_wrap (k.sense j).priced le_rfl (by trop) (by trop)

theorem packed_ping (ht : t ∈ hoursOn) (j) :
    k.Packed t (slice (k.ping j) t) (slice (wrap 6 (k.sensor j)) t) :=
  k.packed_wrap le_rfl ht (k.ping_bill j).reg ((k.sense j).support t)

theorem cloud_bill (b) : Linen (k.cloud b) (‖b‖ * cost 546) :=
  linen_wrap (k.cloak.priced b) (by norm_num) (by trop) (by trop)

theorem packed_cloud (ht : t ∈ hoursOn) (b) :
    k.Packed t (slice (k.cloud b) t) (slice (wrap 2 (k.C b)) t) :=
  k.packed_wrap (by norm_num) ht (k.cloud_bill b).reg (k.cloak.support b t)

theorem cloud_mean (ht : t ∈ hoursOn) (b) :
    (smooth.shot t).vol Ω (slice (k.cloud b) t) = 0 := by
  rw [(k.packed_cloud ht b).mean ht]
  rcases le_or_gt (rise t) (-2) with h | h
  · rw [show slice (wrap 2 (k.C b)) t = (fun _ => 0) from funext fun _ => gone h,
      spaceIntegral_zero]
  have w := k.cloak.mean (flap 2 t • b) t (light_of ht (by linarith))
  rw [map_smul] at w
  exact w

theorem cloud_slice (ht : t ∈ span) (b) :
    Tab (spaceOld venue) (slice (k.cloud b) t) (‖b‖ * cost 546) :=
  (k.cloud_bill b).tab.slice (span_on ht) (span_wide ht)

theorem lift_fee (j) : Linen (k.force (asymptoticUnitVec j)) (cost 546) :=
  linen_lift k.lifted (by rw [norm_asymptoticUnitVec, one_mul])

theorem price : Tab frame k.game.P (cost 546) :=
  Tab.of_entry (by trop) fun i j => (k.lift_fee j).tab.apply i

theorem price_deriv : Tab frame (PressureLaw.dot k.game.P) (cost 546) := by
  refine Tab.of_entry (by trop) fun i j =>
    ((k.lift_fee j).slope.apply i).congr venue_ok.board.isOpen ?_
  intro x hx
  have u := venue_ok.board.isOpen.mem_nhds hx
  have v := k.price.reg.regAt u
  have w := (k.price.col j).reg.regAt u
  exact (v.cdr.dirDerivWithin_entry i j _).symm.trans (w.cdr.dirDerivWithin_apply i _)

omit [Velocity] [FarApart] [Compare] in
theorem force_silent {t} (ht : t ∈ hoursOn) (w : 1 ≤ t) (z) :
    Silent t (slice (k.M z) t) :=
  k.lifted.singular _ _ ht (by
    unfold trigger rise; exact le_add_of_nonneg_left
      (div_nonneg (sub_nonneg.mpr w) (cpowN_pos _).le))

theorem budget : Bill (spaceOld venue) k.game.cloak (cost 548) := by
  have hs : Store venue.b.dom (fun j => k.cloud (bit j)) :=
    .of_finite fun j => (k.cloud_bill _).reg
  refine ⟨(hs.pull Change.id.snd).comp (time_pin.store.prod (Store.const RegularOn.id))
    (fun i x hx => ⟨span_on (time_span i.1), hx⟩), fun i =>
    (k.cloud_slice (time_span i.1) _).mono (by trop [bit_le i.2])⟩

theorem store : Store venue.b.dom k.game.hear := by
  have hs : Store venue.b.dom k.ping :=
    .of_finite fun j => (k.ping_bill j).reg
  exact Store.smul (show Store _
    (fun i : Pin rays => fun q : Event => LocalProgram.weight (time i.1) q.1)
    from reg_weight time_pin.store.joint RegularOn.id.snd.fst) (hs.pull Change.id.snd)

theorem hear_fee (i) : Linen (k.game.hear i) (cost 641) := by
  refine ⟨by trop, k.store.slice i, fun q hq ht => ?_⟩
  rcases le_or_gt q.1 low with h | h
  · refine paid_dark (low_rise h) (fun x hx => ?_) (by trop)
    have e : k.ping i.2 x = 0 := gone (hx.le.trans (by norm_num))
    change _ • k.ping _ _ = 0
    rw [e, smul_zero]
  have j := jet_weight ((CJetOffset.const (time i.1)).mono (norm_nonneg _))
    (CJetOffset.id_box q.1 (norm_nonneg _))
  exact paid_smul (time_paid (C := cost 605) h (by trop) j (by trop) (by trop))
    ((k.ping_bill _).paid q hq ht) (by trop)

/-- This supplies all prices on the game itself, given a gauge.
Issue supplies the gauge. To win the individual contests, Issue
still has to check the intended aims match the target observations. -/
theorem game_ok (g : ∃ U V, Gauge venue smooth k.game U V) :
    k.game.OK venue smooth k.room where
  room := k.trays.ok
  curl := k.trays.curl
  div := k.trays.div
  lift := k.impulse
  price := k.price.mono (by trop)
  slope := k.price_deriv.mono (by trop)
  mean t ht c := by
    simp_rw [k.mul_force]
    exact ((k.packed_force (span_on ht) c).mean (span_on ht)).trans
      (k.lifted.regular c t (span_on ht)).mean
  gauge := g
  outer i := (k.packed_cloud (span_on (time_span i.1)) _).inside
  budget := k.budget
  meanFree i := k.cloud_mean (span_on (time_span i.1)) _
  inner i t ht := (k.packed_ping ht i.2).inside.smul (fun _ => LocalProgram.weight (time i.1) t)
  hear := ⟨k.store, fun i => (k.hear_fee i).tab⟩
  derivative i := (k.hear_fee i).slope
  buffer i x _ h := by
    change LocalProgram.weight _ _ • _ ≠ _ at h
    have w := weight_window (left_ne_zero_of_smul h)
    refine lt_sub_comm.mp (lt_of_lt_of_le ?_ w.1)
    by_contra! e
    trop [AsymptoticField.norm_mono slit_pos.le e]

end Kit
end PressureFeedback.LocalProgram

end

end OAI.MathematicalPhysics.NavierStokes
