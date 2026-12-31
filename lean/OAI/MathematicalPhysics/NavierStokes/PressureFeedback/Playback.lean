module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Screen
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Pure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Record
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Splice
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LaunchLabels

open Analysis.AsymptoticField HarmonicTransfer BufferedCylinder WindingPlacement Cadence Address Set
open Filter Metric
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

/-- Registration at each launch, accompanying `ReferenceMotion.Plate.OnScreen`. -/
class Placard [Scale] [Params] [Day] [Hall] [Address] [ReferenceMotion.Plate] : Prop where
  launch {i} : i ≤ t1.m →
    ∀ x ∈ disk, (ReferenceMotion.Plate.list.play i).y (t1.start i, x) = gate₁ i x

open ReferenceMotion (fee)

lemma fee_pos {d : ℝ} (hd : 0 < d) (j) : 0 < fee d j := by
  unfold ReferenceMotion.fee; split <;> positivity

/-! ## Winding scopes -/

variable [Scale] [Params]
variable [Day] [Hall]

/-- Path i, through parking and its collar. -/
abbrev filmHours (i : ℕ) := LaunchDepth.Track.path t1 i ∩ (LaunchDepth.Track.early t1)

/-- Overlap collar at gate i. -/
abbrev seam (i : ℕ) := LaunchDepth.Track.toGate t1 i ∩ (LaunchDepth.Track.suffixBand t1) i

/-- Suffix through parking. -/
abbrev span (i : ℕ) := LaunchDepth.Track.suffixBand t1 i ∩ (LaunchDepth.Track.early t1)

lemma span_open (i) : OpenRep (span i) :=
  (LaunchDepth.Track.open_suffixBand t1 i).inter (LaunchDepth.Track.open_toGate t1 _)

lemma hours_ord (i) : (filmHours i).OrdConnected :=
  (LaunchDepth.Track.ord_path t1 i).inter (LaunchDepth.Track.ord_toGate t1 _)

lemma seam_open (i) : OpenRep (seam i) :=
  (LaunchDepth.Track.open_toGate t1 i).inter (LaunchDepth.Track.open_suffixBand t1 i)

lemma seam_ord (i) : (seam i).OrdConnected :=
  (LaunchDepth.Track.ord_toGate t1 i).inter (LaunchDepth.Track.ord_suffixBand t1 i)

variable {i j : ℕ} {t : 𝓡}

lemma gate_seam (i) : t1.gate i ∈ seam i :=
  ⟨subset_thicken (Real.exp_pos _) le_rfl, subset_thicken (Real.exp_pos _) le_rfl⟩

section
variable [Encore] [Act]

lemma rt [Routes] : (LaunchDepth.Track.Routing t1) aperture scoreErr := Routes.routes₁
lemma laws [GridOK] : t1.Laws aperture scoreErr := GridOK.timed₁.laws

lemma start_short [GridOK] (hi : i ≤ t1.m) : t1.start i ∈ (LaunchDepth.Track.shortBand t1) i :=
  subset_thicken (Real.exp_pos _) ⟨le_rfl, (laws.start_lt hi).le⟩

variable [Routes]

lemma seam_short (hi : i ≤ t1.m) : seam i ⊆ (LaunchDepth.Track.shortBand t1) i := by
  rw [rt.short hi]
  rw [rt.path hi]
  exact fun _ h => ⟨.inr h.2, h.1⟩

lemma seam_left (hi : i < t1.m) : seam i ⊆ (LaunchDepth.Track.joinBand t1) i := by
  rw [rt.join hi]
  exact fun _ h => ⟨h.2, rt.to_mono (Nat.le_succ i) hi h.1⟩

lemma seam_right (hi : i < t1.m) : seam (i+1) ⊆ (LaunchDepth.Track.joinBand t1) i := by
  rw [rt.join hi]
  exact fun _ h => ⟨rt.suffix_anti (Nat.le_succ i) hi h.2, h.1⟩

lemma seam_span (hi : i ≤ t1.m) : seam i ⊆ span i :=
  fun _ h => ⟨h.2, rt.to_mono hi le_rfl h.1⟩

lemma span_anti (ij : i ≤ j) (hj : j ≤ t1.m) : span j ⊆ span i :=
  inter_subset_inter_left _ (rt.suffix_anti ij hj)

lemma join_span (hi : i < t1.m) : (LaunchDepth.Track.joinBand t1) i ⊆ span i := by
  rw [rt.join hi]
  exact fun _ h => ⟨h.1, rt.to_mono hi le_rfl h.2⟩

lemma short_hours (hi : i ≤ t1.m) : (LaunchDepth.Track.shortBand t1) i ⊆ filmHours i := by
  rw [rt.short hi]
  exact fun _ h => ⟨h.1, rt.to_mono hi le_rfl h.2⟩

lemma span_hours (hi : i ≤ t1.m) : span i ⊆ filmHours i := by
  rw [filmHours, rt.path hi]
  exact fun _ h => ⟨Or.inr h.1, h.2⟩

lemma start_hours [GridOK] (hi : i ≤ t1.m) : t1.start i ∈ filmHours i :=
  short_hours hi (start_short hi)

lemma park_span (hi : i ≤ t1.m) : Day.park ∈ span i :=
  span_anti hi le_rfl (seam_span le_rfl (gate_seam t1.m))

lemma park_hours (hi : i ≤ t1.m) : Day.park ∈ filmHours i := span_hours hi (park_span hi)

end

lemma root_depth [Depth₁] (t) : d₁ t1.m t = 1 :=
  ((Depth₁.line.ceiling le_rfl t).trans Depth₁.endR.le).antisymm (Depth₁.line.one_le le_rfl t)

omit [Hall] in
lemma front_open : OpenRep ReferenceMotion.front := Fringe.openRep_left (Real.exp_pos _) _

lemma stage_open (i) : OpenRep (ReferenceMotion.stage i) :=
  (LaunchDepth.Track.open_path t1 i).inter front_open

variable [FarApart]

lemma stage_hours : ReferenceMotion.stage i ⊆ filmHours i :=
    inter_subset_inter_right _ ReferenceMotion.front_early

end PressureFeedback.LaunchLabels

namespace PressureFeedback.ReferenceMotion

open Cadence Ports HarmonicTransfer JoinedLayer BufferedCylinder Material Analysis.AsymptoticField
open Set Filter Metric
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

namespace Week

variable [Scale] [p : Params]

section

variable {i : ℕ} {s t : 𝓡}

/-! ## Times -/

section
variable [FarApart]

/-- Stability even on the wider price panels (temporal width using [293]). -/
lemma zone_band {S} (ht : t ∈ hours ∩ thicken collar S) (lo : 0.28 < t)
    (h : ‖s - t‖ ≤ reach t / Real.exp (p.B 293)) :
    s ∈ hours ∩ thicken collar S ∧ reach s = reach t ∧ ‖s - t‖ < collar := by
  have a := h.trans_lt (div_lt_self (reach_pos t) (by tfast))
  have b : ‖s - t‖ < collar :=
    h.trans_lt ((div_le_div_of_nonneg_right (reach_le_one ht.1)
      (Real.exp_pos _).le).trans_lt (by tfast))
  exact ⟨⟨of_near_mem_hours ht.1 (lo.le.trans' (by norm_num)) a, mem_thicken_of_close ht.2 b⟩,
    reach_eq a, b⟩

lemma near_band {S} (ht : t ∈ hours ∩ thicken collar S) (lo : 0.28 < t)
    (h : ‖s - t‖ ≤ rate t) : s ∈ hours ∩ thicken collar S :=
  (zone_band ht lo
    (h.trans (div_le_div_of_nonneg_left (reach_pos t).le (Real.exp_pos _) (by tfast)))).1

end

variable [Day]

lemma front_ord : front.OrdConnected :=
  ⟨fun _ _ _ ht _ h => Fringe.of_le h.2 ht⟩

variable [Hall]

lemma stage_ord (i) : (stage i).OrdConnected := (LaunchDepth.Track.ord_path t1 i).inter front_ord

lemma gate_mem (h : t ∈ common i) : Fringe collar (Day.gate i) t := fringe_Ici h.2

open Day

wvariable FarApart Dates

lemma launch_common (hi : i ≤ t1.m) (h : t ∈ common i) : Day.launch < t :=
  (gate_mem h).lower (Dates.launch_lt hi) (by rw [Dates.launch_norm hi]; tfast)

lemma after_gate (hi : i + 1 ≤ t1.m) : common (i+1) ⊆ Ici (Day.gate i) :=
  fun _ h => ((gate_mem h).lower (Dates.gate_strict (Nat.lt_succ_self _) hi)
    (by rw [Dates.gate_norm (Nat.lt_succ_self _) hi]; tfast)).le

wvariable Calendar GridOK Routes

private lemma card (hi : i ≤ t1.m) : Card i := by
  have m : common i ⊆ (LaunchDepth.Track.path t1)
    i := by rw [LaunchLabels.rt.path hi]; exact fun _ h => Or.inr h.2
  have l : stage i ⊆ hours := fun _ h =>
    Icc_subset_hours ⟨(Calendar.one.margin hi h.1).le.trans' (by norm_num),
      (front_lt h.2).le.trans ((show (0.31 : 𝓡) ≤ 1 by norm_num).trans Slot.one_lt_last.le)⟩
  exact {
    stage_subset := fun _ h => ⟨l h, h.1⟩
    stage_open := LaunchLabels.stage_open _
    common_subset := fun _ h => ⟨h.1, m h⟩
    common_open := hours_openRep.inter (LaunchDepth.Track.open_suffixBand t1 _)
    common_gate := ⟨Calendar.one.short hi (LaunchLabels.seam_short hi (LaunchLabels.gate_seam _)),
      (LaunchLabels.gate_seam _).2⟩
    common_after ht ge := ⟨ht, subset_thicken (Real.exp_pos _) ge⟩
    launch_stage := ⟨(LaunchLabels.start_hours hi).1, .inl
      ((LaunchLabels.laws.start_lt hi).le.trans (Dates.gate_le hi))⟩
    stable ht := near_band ht (Calendar.one.margin hi ht.2)
    common_stable ht := near_band ht (Calendar.one.margin hi (m ht))
  }

lemma days [Page] (e : Page.launch = Day.launch) : Days := by
  have enter : Page.launch = t1.start 0 := e.trans LaunchLabels.laws.start_zero.symm
  have a : hours ∩ Ici Page.launch ⊆ (LaunchDepth.Track.screen t1) 0 ∩ Page.day := by
    rintro t ⟨ht, l⟩
    exact ⟨⟨ht, subset_thicken (Real.exp_pos _) (enter.symm ▸ l)⟩,
      hours_subset_collar ht, .inl l⟩
  exact {
    card := card
    nest := fun ij hj _ h => ⟨h.1, LaunchLabels.rt.suffix_anti ij hj h.2⟩
    day := fun hi _ h => (a ⟨h.1, e.le.trans (launch_common hi h).le⟩).2
    actual := a
    enter := enter
  }

end

section

wvariable Days
variable {i : ℕ}

open Day

lemma launch_path (hi : i ≤ t1.m) : t1.start i ∈ (LaunchDepth.Track.screen t1) i :=
  (Days.card hi).stage_subset (Days.card hi).launch_stage

lemma park_common (hi : i ≤ t1.m) : park ∈ common i :=
  Days.nest hi le_rfl (Days.card le_rfl).common_gate

lemma park_stage (hi : i ≤ t1.m) : park ∈ stage i :=
  ⟨((Days.card hi).common_subset (park_common hi)).2, .inl le_rfl⟩

wvariable Dates

lemma post_park (hi : i ≤ t1.m) {t} (ht : t ∈ hours) (hp : park ≤ t) : t ∈ common i :=
  (Days.card hi).common_after ht ((Dates.gate_le hi).trans hp)

lemma cover (hi : i ≤ t1.m) : (LaunchDepth.Track.screen t1) i = stage i ∪ common i := by
  have c := Days.card hi
  refine Subset.antisymm ?_ (union_subset c.stage_subset c.common_subset)
  exact fun t ht => (le_total t park).imp (fun h => ⟨ht.2, .inl h⟩) (post_park hi ht.1)

end

section

wvariable GridOK Days

lemma launch_page : Page.launch = Day.launch :=
  Days.enter.trans LaunchLabels.laws.start_zero

end

end Week

theorem days :
    WStep (FarApart AppointmentOK Dates GridOK Calendar Routes Tock)
      (: Days) := by
  filter_upwards
  intros
  exact Week.days (Tock.launch.trans AppointmentOK.launch)

namespace Week

variable [Scale] [p : Params]

open Playhead

variable {i : ℕ} {t : 𝓡} {x : AsymptoticVector3} {I J : Set 𝓡} {B D : Set AsymptoticVector3}
variable {P Q R : Playhead}

/-! ## Seams -/

/-- Playbacks coincide here. -/
structure Sync (P Q : Playhead) (t : 𝓡) (B : Set AsymptoticVector3) : Prop where
  incident : P.ambient t = Q.ambient t
  layer (σ : 𝓡) : σ ∈ Metric.ball 0 Slot.tiny → P.layer (t, σ) = Q.layer (t, σ)
  at_label {x : AsymptoticVector3} : x ∈ B → P.y (t, x) = Q.y (t, x)

lemma Sync.symm (e : Sync P Q t B) : Sync Q P t B :=
  ⟨e.incident.symm, fun _ h => (e.layer _ h).symm, fun h => (e.at_label h).symm⟩

lemma Sync.trans (e : Sync P Q t B) (f : Sync Q R t B) : Sync P R t B :=
  ⟨e.incident.trans f.incident, fun _ h => (e.layer _ h).trans (f.layer _ h),
   fun h => (e.at_label h).trans (f.at_label h)⟩

lemma Sync.mono (e : Sync P Q t B) (d : D ⊆ B) : Sync P Q t D :=
  ⟨e.incident, e.layer, fun h => e.at_label (d h)⟩

lemma of_same (e : P.Same Q I B) (ht : t ∈ I) : Sync P Q t B :=
  ⟨e.1 ht, fun _ h => e.2.1 ⟨ht, h⟩, fun h => e.2.2 ⟨ht, h⟩⟩

lemma same (e : ∀ t ∈ I, Sync P Q t B) : P.Same Q I B :=
  ⟨fun _ ht => (e _ ht).incident, fun _ h => (e _ h.1).layer _ h.2,
   fun _ h => (e _ h.1).at_label h.2⟩

lemma Sync.agree (e : Sync P Q t B) : LocalAgreement P.layer Q.layer t :=
  eventually_of_mem (ball_mem_nhds _ (Real.exp_pos _)) e.layer

lemma Sync.credit (e : Sync P Q t B) (hx : x ∈ B) :
    P.credit (t, x) = Q.credit (t, x) := by
  simp only [Playhead.credit, e.at_label hx, e.agree.b1]

lemma Sync.current (e : Sync P Q t B) :
    P.layer.current P.ambient t = Q.layer.current Q.ambient t := by
  simp only [Vortex.current, e.incident, e.agree.base]

/-! ## Concatenating steps -/

variable [Page] [Farm]

lemma steps_congr (e : ∀ t ∈ I, Sync P Q t work)
    (o : IsOpen I) (b : IsOpen work)
    (h : Q.Steps I work) : P.Steps I work where
  evolve := h.evolve.congr (fun _ hz => (e _ hz.1).incident.symm)
    (fun _ _ => rfl) (same e).2.1.symm
  reg := h.reg.congr (same e).2.2
  speed t ht x hx := by
    have n : P.y =ᶠ[𝓝 (t, x)] Q.y :=
      eventually_of_mem (prod_mem_nhds (o.mem_nhds ht) (b.mem_nhds hx))
        fun _ g => (same e).2.2 g
    rw [dirDerivWithin_congr_near n, (e _ ht).current, (e _ ht).at_label hx]
    exact h.speed _ ht _ hx
  snap _ ht := (h.snap _ ht).congr b (e _ ht).agree fun _ hx => (e _ ht).at_label hx
  cage _ ht _ hx := by rw [(e _ ht).at_label hx]; exact h.cage _ ht _ hx

lemma steps_mono (h : P.Steps I B) (s : J ⊆ I) (o : IsOpen J) (d : D ⊆ B) :
    P.Steps J D where
  evolve := h.evolve.mono (HyperfiniteJoining.isOpen_scope o) (HyperfiniteJoining.scope_mono s)
  reg := h.reg.mono (prod_mono s d)
  speed _ ht _ hx := h.speed _ (s ht) _ (d hx)
  snap _ ht := h.snap _ (s ht)
  cage _ ht _ hx := h.cage _ (s ht) _ (d hx)

lemma steps_union (h : P.Steps I B) (g : P.Steps J B)
    (o : OpenRep I) (u : OpenRep J) (b : OpenRep B) : P.Steps (I ∪ J) B where
  evolve := by
    rw [show HyperfiniteJoining.scope (I ∪ J) = HyperfiniteJoining.scope I ∪
      HyperfiniteJoining.scope J from union_prod]
    exact h.evolve.union g.evolve (HyperfiniteJoining.openScope o) (HyperfiniteJoining.openScope u)
  reg := by rw [union_prod]; exact h.reg.union g.reg (o.prod b) (u.prod b)
  speed _ ht := ht.elim (h.speed _) (g.speed _)
  snap _ ht := ht.elim (h.snap _) (g.snap _)
  cage _ ht := ht.elim (h.cage _) (g.cage _)

lemma stroke (h : P.Steps I B) (o : IsOpen I) (b : IsOpen B) (hx : x ∈ B) :
    CTraj (P.layer.current P.ambient) (fun t => P.y (t, x)) I where
  ni := h.reg.ni.holdRight hx
  deriv t ht := by
    rw [← h.speed _ ht _ hx]
    apply HasDerivAt.hasDerivWithinAt
    exact hasDerivAt_dirDerivWithin_left (p := (t, x))
      (h.reg.regAt (prod_mem_nhds (o.mem_nhds ht) (b.mem_nhds hx))).diff

lemma steps_traj (h : P.Steps I B) (o : IsOpen I) (b : IsOpen B)
    (j : J ⊆ I) (e : P.Matches J) (hx : x ∈ B) :
    CTraj (Page.layer.current Page.v) (fun s => P.y (s, x)) J :=
  ((stroke h o b hx).mono j).congr_field fun _ ht => by
    unfold Vortex.current
    rw [(scope_agrees e.2 ht).base, e.1 ht]

/-! ## The physical slot -/

/-- Actual data (motion on work band); no need for new impulses. -/
def today : Playhead := ⟨Farm.Y, Page.layer, Page.v, 0⟩

section
open Plate

wvariable Days

omit [Farm] in
lemma screen_zero (hi : i ≤ t1.m) (ht : t ∈ common i) :
    t ∈ (LaunchDepth.Track.screen t1) 0 ∩ Page.day :=
  ⟨(Days.card (Nat.zero_le _)).common_subset (Days.nest (Nat.zero_le _) hi ht), Days.day hi ht⟩

wvariable OnScreen

/-- Further agreement implied by the playback laws. -/
lemma today_common (hi : i ≤ t1.m) (ht : t ∈ common i) :
    Sync (play i) today t work :=
  (of_same (OnScreen.same hi) ht).trans (of_same
    ⟨OnScreen.actual.1, OnScreen.actual.2, OnScreen.farm⟩ (screen_zero hi ht))

lemma farm_common (hi : i ≤ t1.m) (ht : t ∈ common i) (hx : x ∈ work) :
    Plate.y i (t, x) = Farm.Y (t, x) :=
  (today_common hi ht).at_label hx

end

wvariable FarmLaw

lemma farm_region : OpenRep work := FarmLaw.bands.open_band _

lemma farm_live (ht : t ∈ Page.day) (hx : x ∈ work) :
    Page.layer (t, 0) (Farm.Y (t, x)) ≠ 0 :=
  fun h => FarmLaw.painted _ ht _ hx (congrArg (fun r => r.2.1) h)

/-! ## Continuation

After parking every run is actual. From the seam conditions and
trajectory uniqueness at parking, this agreement propagates back
through every common portion. Hence we have agreement over open
sets for gluing the dynamics.
-/

wvariable Evolving Contained

lemma steps_today : today.Steps Page.day work where
  evolve := Evolving.evolving
  reg := FarmLaw.motion.reg
  speed := FarmLaw.motion.speed
  snap := FarmLaw.motion.slice
  cage _ ht _ hx := (Contained.contains _
    (HyperfiniteJoining.zero_mem_scope ht) _ (farm_live ht hx)).1

wvariable Story

/-- Synchronize a short replay of the physical sheet once we know
its anchor lines up. -/
lemma today_agree (h : P.Steps I B) (o : IsOpen I) (a : I.OrdConnected)
    (b : IsOpen B) (w : work ⊆ B)
    (e : P.Matches (I ∩ Page.day)) (ht : t ∈ I ∩ Page.day)
    (at_anchor : ∀ x ∈ work, P.y (t, x) = Farm.Y (t, x)) :
    P.Same today (I ∩ Page.day) work := by
  refine ⟨e.1, e.2, ?_⟩
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  have j := (a.inter Story.full.ord).uIcc_subset ht hs
  have tr := (steps_traj h o b inter_subset_left e (w hx)).mono j
  have tr' := (stroke steps_today Story.full.openI farm_region.isOpen hx).mono
    (j.trans inter_subset_right)
  have g := Story.passage.good ht.2 hs.2 (Vortex.seed_of_W (FarmLaw.painted _ ht.2 _ hx))
  exact (g.unique s right_mem_uIcc _ tr (at_anchor _ hx)).trans
    (g.unique s right_mem_uIcc _ tr' rfl).symm

open Plate

wvariable Dates Days LaunchLabels.AddressOK Plate

/-- The seam conditions on the assembled playback suffice. -/
theorem finish (p : Plate.list.FrontLaw)
    (rear : ∀ i, ∀ {t}, t ∉ front → Sync (play i) today t work) : OnScreen := by
  have w := p.contains.trans p.sub
  have common' {i} (hi : i ≤ t1.m) {t} (ht : t ∈ common i) :
      Sync (play i) (play 0) t work := by
    by_cases h : t ∈ front
    · exact (of_same (p.replay hi) ⟨ht.2, h⟩).mono w
    · exact (rear i h).trans (rear 0 h).symm
  have physical {t} (ht : t ∈ (LaunchDepth.Track.screen t1) 0 ∩ Page.day) :
    Sync (play 0) today t work := by
    by_cases h : t ∈ front
    · have hi := Nat.zero_le t1.m
      have u := today_agree (p.each hi).steps
        (LaunchLabels.stage_open 0).isOpen
          (stage_ord _) LaunchLabels.AddressOK.region.isOpen w p.actual
        ⟨park_stage hi, Days.day hi (park_common hi)⟩ p.anchor
      exact of_same u ⟨⟨ht.1.2, h⟩, ht.2⟩
    · exact rear 0 h
  have e := same (fun _ => physical)
  refine ⟨p, ?_, fun hi => same (fun _ => common' hi), ⟨e.1, e.2.1⟩, e.2.2⟩
  intro i hi
  have c := Days.card hi
  rw [cover hi]
  apply steps_union _ _ c.stage_open c.common_open farm_region
  · exact steps_mono (p.each hi).steps Subset.rfl c.stage_open.isOpen w
  · refine steps_congr ?_ c.common_open.isOpen farm_region.isOpen
      (steps_mono steps_today (Days.day hi) c.common_open.isOpen Subset.rfl)
    exact fun _ ht => (common' hi ht).trans (physical (screen_zero hi ht))

end Week
end PressureFeedback.ReferenceMotion

end

end OAI.MathematicalPhysics.NavierStokes
