module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Volume
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RouteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Oculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Planet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Ray geometry for overlapping charts

All here in **reference** (un-echoed) coordinates unless specified.
To glue regular macro-residuals across a whole chart we match *throughout*
the overlap, not just at the gates, and do so before any gluing.
The diamond height choice ensures the matching trace can be taken
on full cuts, even for this larger matching problem ([V] K).

* `hall`, `room`, `overlap`, `join` for the regions.
* `Scene.cut_gate` and `cut_join`: cut membership.
* `Scene.join_back`, `join_phase` and `join_amp`: discrepancies can
  be traced to cuts.
* `Glue.extend`: put together regular fields agreeing throughout
  overlaps (in all echoes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

open scoped Accelerate FastAdditive
set_option autoImplicit false
@[expose] public section
noncomputable section

open Veil ER Set Filter Topology Rows Job.Venue
open Corner hiding Pt

variable {c : Source.Config} {j : Job c} {v : j.Venue} {i : j.Id}

namespace Job.Venue

/-- Open node chart, including axis. -/
def hall (v : j.Venue) (i : j.Id) := v.roomFull i 0

/-- From aligned to node coordinates. -/
def loc (v : j.Venue) (i : j.Id) := v.into i 0

/-- Regular node chart. -/
def room (v : j.Venue) (i : j.Id) := v.roomP i 0

/-- Band in the chart. -/
def beamlet (v : j.Venue) (i : j.Id) (a : ℝ) := v.room i ∩ (j.beam i).tube j.G a

/-- Overlap of regular charts. -/
def overlap (v : j.Venue) (i : j.Id) := v.room i ∩ v.exterior

/-- On-band part of overlap. -/
def join (v : j.Venue) (i : j.Id) := v.room i ∩ v.band i (2*j.w)

end Job.Venue

variable {x y : Pt} {a b : ℝ} {B : Branch} {t : ℝ} {n : ℤ}

lemma join_beamlet : v.join i ⊆ v.beamlet i (2*j.w) :=
  fun _ hx => ⟨hx.1, hx.2.2⟩

lemma join_overlap : v.join i ⊆ v.overlap i :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

lemma beamlet_mono (h : a ≤ b) : v.beamlet i a ⊆ v.beamlet i b :=
  inter_subset_inter_right _ (Beam.tube_mono h)

lemma loc_punct (hx : x ∈ v.room i) (b : ℝ) :
    v.loc i x ∈ (v.hub i b).punct := hx

lemma loc_dom (hx : x ∈ v.hall i) (b : ℝ) :
    v.loc i x ∈ (v.hub i b).dom := hx

lemma room_hall : v.room i ⊆ v.hall i := fun _ h => h.1

variable [c.Ready]

-- Keep uniform assumptions (ready; and scene for that API).

set_option linter.unusedSectionVars false

lemma loc_eq (v : j.Venue) (i : j.Id) (x : Pt) :
    v.loc i x = (j.beam i).a.localize x := by
  rw [loc, into_eq, neg_zero, j.echo_zero]

lemma loc_time (v : j.Venue) (i : j.Id) (x : Pt) : v.loc i x 0 = x 0 := by
  rw [loc_eq, Axis.localize_time]

lemma into_echo (v : j.Venue) (i : j.Id) (n : ℤ) (x : Pt) :
    v.into i n (j.echo n x) = v.loc i x := by
  rw [into_eq, j.echo_neg_echo, loc_eq]

namespace Scene

variable (hs : Scene v)
include hs

lemma hall_open : IsOpen (v.hall i) := hs.sound.roomFull_open hs.ground i _
lemma room_open : IsOpen (v.room i) := hs.sound.roomP_open hs.ground i _

lemma hall_core : v.hall i ⊆ (j.beam i).core v.T := by
  intro x hx
  simpa [j.echo_zero] using hs.sound.room_core hs.ground i 0 hx

lemma hall_arena : v.hall i ⊆ j.arena :=
  fun _ h => interior_subset (hs.sound.core i (hs.hall_core h)).1

lemma lab_loc (hx : x ∈ v.hall i) : (j.beam i).a.lab (v.loc i x) = x := by
  simpa [loc, j.echo_zero] using hs.sound.room_lab hs.ground i 0 hx

lemma loc_lab (hy : y ∈ (v.hub i b).dom) : v.loc i ((j.beam i).a.lab y) = y := by
  simpa [loc, Job.here, j.echo_zero] using hs.sound.into_here hs.ground i 0 hy

lemma hall_lab (hy : y ∈ (v.hub i b).dom) : (j.beam i).a.lab y ∈ v.hall i :=
  show v.loc i _ ∈ (v.hub i b).dom by rwa [hs.loc_lab hy]

lemma room_lab (hy : y ∈ (v.hub i b).punct) : (j.beam i).a.lab y ∈ v.room i :=
  show v.loc i _ ∈ (v.hub i b).punct by rwa [hs.loc_lab hy.1]

lemma loc_reg (hx : x ∈ v.hall i) : CAt ⊤ (v.loc i) x :=
  hs.sound.into_smooth hs.ground i 0 _ hx

lemma gem (hx : x ∈ v.hall i) : v.loc i x ∈ diamond (j.tv i) v.T :=
  hs.sound.gem hs.ground i 0 hx

lemma lab_reg : COn ⊤ (j.beam i).a.lab (diamond (j.tv i) v.T) :=
  fun _ hx => ((hs.sound.heart i).axis_diamond hx).lab_reg

lemma diamond_of (hx : x ∈ (v.hub i b).dom) : x ∈ diamond (j.tv i) v.T :=
  show |x 0 - j.tv i| + 4 * radius x ≤ v.T from le_of_lt hx

lemma loc_unit {G : Gauge} {x : ℋ Pt} (hx : Ev (x ∈ v.hall i)) :
    UnitSym G (v.loc i) x :=
  (hs.sound.into_est hs.ground i 0 x hx).of_ordinary

/-! ### Puncture density -/

lemma room_dense : v.hall i ⊆ closure (v.room i) := by
  intro x hx
  have ho : IsOpenMap (X.tail : Pt → X 3) :=
    isOpenMap_snd.comp (X.consEquiv 3).symm.toContinuousLinearEquiv.isOpenMap
  have hd : Dense {y : Pt | X.tail y ≠ 0} := (dense_compl_singleton _).preimage ho
  have h := (v.hub i 0).open_dom.inter_closure ⟨loc_dom hx 0, hd _⟩
  rw [← hs.lab_loc hx]
  refine closure_mono ?_ (mem_closure_image (hs.lab_reg _ (hs.gem hx)).continuousAt h)
  rintro _ ⟨y, ⟨hy, hn⟩, rfl⟩
  exact hs.room_lab (b := 0) ⟨hy, radius_pos.mpr hn⟩

lemma overlap_dense : v.hall i ∩ v.exterior ⊆ closure (interior (v.overlap i)) := by
  rw [overlap, interior_inter, hs.room_open.interior_eq]
  apply (inter_subset_inter_right _ (hs.sound.exterior_dense hs.ground.deck)).trans
  apply hs.hall_open.inter_closure.trans
  apply closure_minimal _ isClosed_closure
  rw [inter_comm, inter_comm (v.room i)]
  exact (inter_subset_inter_right _ hs.room_dense).trans isOpen_interior.inter_closure

lemma join_dense : v.join i ⊆ closure (interior (v.join i)) := by
  rw [Job.Venue.join, interior_inter, hs.room_open.interior_eq]
  exact (inter_subset_inter_right _ (hs.sound.exterior_tube_dense hs.ground.deck hs.two)).trans
    hs.room_open.inter_closure

/-! ### On-label properties -/

section

variable (ha : a ≤ 32*j.w)
include ha

lemma room_punct (hx : x ∈ v.room i) (ht : x ∈ j.tubes a) :
    x ∈ (j.beam i).punct j.G a := by
  simpa [j.echo_zero] using hs.sound.room_tube hs.ground i 0 hx ha ht

lemma beamlet_punct (hx : x ∈ v.beamlet i a) :
    x ∈ (j.beam i).punct j.G a :=
  hs.room_punct ha hx.1 (Job.tube_tubes hx.2)

lemma beamlet (hx : x ∈ v.room i) (ht : x ∈ j.tubes a) :
    x ∈ v.beamlet i a :=
  ⟨hx, Beam.punct_tube (hs.room_punct ha hx ht)⟩

lemma beamlet_interior (hx : x ∈ v.beamlet i b) (hb : b < a) :
    x ∈ interior (v.beamlet i a) := by
  rw [Job.Venue.beamlet, interior_inter, hs.room_open.interior_eq]
  exact ⟨hx.1, interior_mono Beam.punct_tube
    ((hs.sound.beam_of ha i).punct_interior hb (hs.beamlet_punct (hb.le.trans ha) hx)
      (hs.sound.lt_hi (hs.sound.core_time (hs.hall_core (room_hall hx.1)))))⟩

lemma label (hx : x ∈ v.beamlet i a) (b : ℝ) :
    ∃ B, (v.hub i b).label B (v.loc i x) ∈ Labels (j.beam i).o a :=
  (hs.sound.room_label hs.ground i 0 hx.1 ha b).mp (Job.tube_tubes hx.2)

section
variable (hx : x ∈ v.room i)
variable (hl : (v.hub i b).label B (v.loc i x) ∈ Labels (j.beam i).o a)
include hx hl

lemma beam_label : x ∈ v.beamlet i a :=
  hs.beamlet ha hx ((hs.sound.room_label hs.ground i 0 hx ha b).mpr ⟨B, hl⟩)

lemma dec_label : (j.beam i).dec x = (v.hub i b).label B (v.loc i x) := by
  have g := hs.gem (room_hall hx)
  simpa [hs.lab_loc (room_hall hx)] using
    (hs.sound.dec_germ g hx.2 (labels_mono ha hl)).eq_of_nhds

end

lemma ray_beamlet (hx : x ∈ v.room i) (hr : (v.hub i b).ray a (v.loc i x)) :
    x ∈ v.beamlet i a ∧ (j.beam i).dec x ∈ (v.hub i b).cap a := by
  obtain ⟨B, hB⟩ := hr
  have h := (v.hub i b).cap_subset_labels a hB
  rw [hs.dec_label ha hx h]
  exact ⟨hs.beam_label ha hx h, hB⟩

end

lemma gate_overlap (hx : x ∈ v.gate i n) : j.echo (-n) x ∈ v.overlap i := by
  have e : v.loc i (j.echo (-n) x) = v.into i n x := by rw [into_eq, loc_eq]
  refine ⟨show v.loc i _ ∈ (v.hub i 0).punct from ?_, hs.echo_ext.mpr hx.1⟩
  rw [e]; exact hx.2.2

lemma overlap_join (hx : x ∈ v.overlap i) (ht : x ∈ j.tubes (2*j.w)) : x ∈ v.join i :=
  ⟨hx.1, hx.2, (hs.beamlet hs.two.2 hx.1 ht).2⟩

lemma gate_join (hx : x ∈ v.gate i n) (ht : x ∈ v.optics) :
    j.echo (-n) x ∈ v.join i :=
  hs.overlap_join (hs.gate_overlap hx) ((j.echo_tubes _).mpr ht.2)

/-! ### The two cuts -/

lemma cut_abs (i : j.Id) (B : Branch) : |v.cutTime i B - j.tv i| = v.half := by
  rw [cutTime, add_sub_cancel_left, abs_mul, B.abs_sgn, abs_of_pos hs.sound.half_pos, one_mul]

lemma cut_near (i : j.Id) (B : Branch) : |v.cutTime i B - j.tv i| ≤ v.T := by
  rw [hs.cut_abs]; linarith only [hs.sound.twice_half_lt, hs.sound.half_pos]

lemma cut_hi (i : j.Id) (B : Branch) : v.cutTime i B ≤ (j.beam i).hi :=
  (hs.sound.lt_hi (hs.cut_near i B)).le

lemma cut_time (i : j.Id) (B : Branch) (y : Pt) :
    v.cutPt i B y 0 = v.cutTime i B := Axis.fire_time ..

lemma label_near (hy : y ∈ Labels (j.beam i).o (4*j.w)) : |y 0 - j.tv i| ≤ v.T :=
  (labels_time (labels_mono hs.four.2 hy)).trans hs.sound.narrow_T.le

section
variable (hy : y ∈ Labels (j.beam i).o (4*j.w)) (B : Branch)
include hy

lemma cut_margin : v.half/2 < B.sgn * (v.cutTime i B - y 0) := by
  have h : |y 0 - j.tv i| < v.half/10 :=
    (labels_time (labels_mono hs.four.2 hy)).trans_lt hs.sound.tiny
  rw [abs_lt] at h
  cases B <;> rw [cutTime, Branch.sgn] <;> linarith only [h]

lemma cut_sign : 0 < B.sgn * (v.cutTime i B - y 0) :=
  (half_pos hs.sound.half_pos).trans (hs.cut_margin hy B)

lemma cut_ne : v.cutTime i B ≠ y 0 :=
  fun e => (hs.cut_sign hy B).ne' (by rw [e, sub_self, mul_zero])

lemma cut_rad : v.half/4 ≤ radius (v.loc i (v.cutPt i B y)) := by
  rw [loc_eq]
  apply le_trans _ ((hs.sound.heart i).radius_fire hy.1 (hs.label_near hy) (hs.cut_near i B)).1
  rw [B.abs_pos (hs.cut_sign hy B)]
  linarith only [hs.cut_margin hy B]

lemma cut_label (b : ℝ) : (v.hub i b).label B (v.loc i (v.cutPt i B y)) = y := by
  rw [loc_eq]
  exact (hs.sound.heart i).leaf_fire hy.1 (hs.label_near hy) (hs.cut_near i B) B (hs.cut_sign hy B)

lemma cut_dec : (j.beam i).dec (v.cutPt i B y) = y :=
  (hs.sound.beam i).dec_fire (labels_mono hs.four.2 hy) (hs.cut_hi i B) (hs.cut_ne hy B)

lemma cut_spot : v.cutPt i B y ∈ j.spot i (2*v.half) := by
  have h : v.half < 2*v.half := by linarith only [hs.sound.half_pos]
  apply (hs.sound.spot_clock ⟨h.le, le_rfl⟩
    (Beam.tube_mono hs.four.2 (hs.cutPt_mem i B hy).2)).mpr
  rwa [hs.cut_time, hs.cut_abs]

lemma cut_room : v.cutPt i B y ∈ v.room i := by
  have d := hs.sound.spot_dom le_rfl (subset_closure (hs.cut_spot hy B)) 0
  rw [← loc_eq v] at d
  exact ⟨d, (show 0 < v.half/4 by linarith only [hs.sound.half_pos]).trans_le (hs.cut_rad hy B)⟩

lemma cut_beamlet : v.cutPt i B y ∈ v.beamlet i (4*j.w) :=
  ⟨hs.cut_room hy B, (hs.cutPt_mem i B hy).2⟩

/-- Cut on full 4w aperture goes to gate (every echo). -/
lemma cut_gate (n : ℤ) : j.echo n (v.cutPt i B y) ∈ v.gate i n := by
  refine ⟨hs.echo_ext.mpr (hs.cutPt_mem i B hy).1, ?_, show v.into i n _ ∈ _ from ?_⟩
  · rw [j.echo_neg_echo]; exact hs.cut_spot hy B
  · rw [into_echo]; exact hs.cut_room hy B

lemma cut_reg : CAt ⊤ (v.cutPt i B) y := by
  have hb := hs.sound.beam_of hs.four.2 i
  have c := hb.clear _ hy _ (hs.cut_hi i B)
  exact ((c.fire_reg (hb.launch hy)).comp (f := fun z => (z, v.cutTime i B)) y
    (contDiffAt_id.prodMk contDiffAt_const) : _)

end

lemma cut_unit {G : Gauge} {y : ℋ Pt} (hy : Ev (y ∈ Labels (j.beam i).o (4*j.w))) (B : Branch) :
    UnitSym G (v.cutPt i B) y :=
  (Gauge.Safe.of_compact (labels_compact ..) hy).sym fun _ h => hs.cut_reg h B

/-- Cut on 2w aperture goes to join. -/
lemma cut_join (hy : y ∈ Labels (j.beam i).o (2*j.w)) (B : Branch) :
    v.cutPt i B y ∈ v.join i :=
  have h := labels_mono hs.gain hy
  ⟨hs.cut_room h B, (hs.cutPt_mem i B h).1, Beam.fire_mem hy (hs.cut_hi i B)⟩

/-! ### Backtrace through overlap -/

/-- Tracing a ray toward its vertex in the chart. -/
lemma return_room (hx : x ∈ v.room i) (B : Branch)
    (hy : (v.heart i).leaf B (v.loc i x) = y)
    (ht : t ∈ uIcc (y 0) (x 0)) (hn : t ≠ y 0) :
    (j.beam i).a.fire j.G y t ∈ v.room i ∧
      (v.heart i).leaf B (v.loc i ((j.beam i).a.fire j.G y t)) = y := by
  subst y
  let p := v.loc i x
  have g := hs.gem (room_hall hx)
  have h0 : p 0 = x 0 := loc_time ..
  rw [← h0] at ht
  have h := (hs.sound.heart i).height B g hx.2 ht
  obtain ⟨hr, he⟩ := (hs.sound.heart i).along B g hx.2 ht hn
  rw [← loc_eq v] at hr he h
  refine ⟨⟨show _ + _ < v.T from ?_, hr⟩, he⟩
  rw [← loc, loc_time, Axis.fire_time]
  exact h.trans_lt ((sub_le_self _ (abs_nonneg _)).trans_lt hx.1)

omit hs in
private lemma cut_choose {x y t d : ℝ}
    (hx : d ≤ |x - t|) (hy : |y - t| < d) :
    ∃ B : Branch, ∀ u ∈ uIcc (t + B.sgn * d) x,
      u ∈ uIcc y x ∧ u ≠ y ∧ d ≤ |u - t| := by
  rw [abs_lt] at hy
  rcases le_abs.mp hx with hl | hr
  · refine ⟨.outgoing, fun u hu => ?_⟩
    rw [Branch.sgn, uIcc_of_le (by linarith only [hl])] at hu
    have h : y < u := by linarith only [hu.1, hy.2]
    exact ⟨mem_uIcc_of_le h.le hu.2, h.ne', le_abs.mpr (.inl (by linarith only [hu.1]))⟩
  · refine ⟨.incoming, fun u hu => ?_⟩
    rw [Branch.sgn, uIcc_of_ge (by linarith only [hr])] at hu
    have h : u < y := by linarith only [hu.2, hy.1]
    exact ⟨mem_uIcc_of_ge hu.1 h.le, h.ne, le_abs.mpr (.inr (by linarith only [hu.2]))⟩

/-- Every point of the join is reached from one of the cuts by a ray
through the join (throughout). Indeed time lies outside the open window
of half-width `v.half` about center time, while the label time lies
strictly inside, so one cut intervenes. Going toward vertex keeps us
in the room by the diamond height bound; stopping at the cut keeps
us in the exterior by the clock property. -/
lemma join_back (hx : x ∈ v.join i) :
    ∃ B, ∃ y ∈ Labels (j.beam i).o (2*j.w),
      (j.beam i).a.fire j.G y (x 0) = x ∧
      y 0 ∉ uIcc (v.cutTime i B) (x 0) ∧
      ∀ u ∈ uIcc (v.cutTime i B) (x 0), (j.beam i).a.fire j.G y u ∈ v.join i := by
  have hh := ((hs.sound.exterior_clock (Beam.tube_mono hs.two.2 hx.2.2)).mp hx.2.1).2
  obtain ⟨D, hD⟩ := hs.label hs.two.2 (join_beamlet hx) 0
  obtain ⟨B, hB⟩ := cut_choose hh
    ((labels_time hD).trans_lt (hs.two.2.trans_lt hs.sound.narrow_half))
  have en := hs.dec_label hs.two.2 hx.1 hD
  refine ⟨B, _, hD, ?_, fun h => (hB _ h).2.1 rfl, fun u hu => ?_⟩
  · rw [← en]
    exact (hs.sound.beam_of hs.two.2 i).fire_dec (hs.beamlet_punct hs.two.2 (join_beamlet hx))
  obtain ⟨h1, h2, h3⟩ := hB u hu
  have hu' : u ≤ (j.beam i).hi :=
    hu.2.trans (max_le (hs.cut_hi i B) hx.2.2.1)
  have hr := (hs.return_room hx.1 D rfl h1 h2).1
  have ht := Beam.fire_mem (G := j.G) hD hu'
  refine ⟨hr, (hs.sound.exterior_clock (Beam.tube_mono hs.two.2 ht)).mpr
    ⟨hs.hall_arena (room_hall hr), ?_⟩, ht⟩
  rwa [Axis.fire_time]

/-- Zero phase discrepancy follows from cut matches. -/
lemma join_phase {f : ScalF}
    (h : ∀ x ∈ v.join i, CAt 1 f x ∧ eOp j i f x = 0)
    (hc : ∀ B, ∀ y ∈ Labels (j.beam i).o (2*j.w), f (v.cutPt i B y) = 0) :
    EqOn f 0 (v.join i) := by
  intro x hx
  obtain ⟨B, y, hy, e, hn, hr⟩ := hs.join_back hx
  rw [← e]
  exact hs.unique_phase (labels_mono hs.gain hy) hx.2.2.1 (by rw [e]; exact hx.2.1.1)
    (hs.cut_hi i B) (hs.cut_join hy B).2.1.1 hn (fun u hu => h _ (hr u hu)) (hc B y hy)

/-- Likewise for amplitudes. -/
lemma join_amp {f : Pt → Ten ℂ}
    (h : ∀ x ∈ v.join i, CAt 1 f x ∧ aOp j i f x = 0)
    (hc : ∀ B, ∀ y ∈ Labels (j.beam i).o (2*j.w), f (v.cutPt i B y) = 0) :
    EqOn f 0 (v.join i) := by
  intro x hx
  obtain ⟨B, y, hy, e, hn, hr⟩ := hs.join_back hx
  rw [← e]
  exact hs.unique_amp (labels_mono hs.gain hy) hx.2.2.1 (by rw [e]; exact hx.2.1.1)
    (hs.cut_hi i B) (hs.cut_join hy B).2.1.1 hn (fun u hu => h _ (hr u hu)) (hc B y hy)

end Scene

lemma UnitSym.chain {G : Gauge} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℋ (Pt → E)} {f : ℋ (Pt → Pt)} {x : ℋ Pt}
    (hg : UnitSym G g (f x)) (hf : UnitSym G f x) :
    UnitSym G (g ∘ f) x := hg.comp hf.drift.fits_one

/-! ### Gluing a regular (e.g. macro residual) field -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Agreement includes the entire overlaps. -/
structure Glue (v : j.Venue) (e : Pt → E) (f : Tag j E) (q : Pt → E) : Prop where
  smooth : COn ⊤ q j.arena
  outside : EqOn q e (j.boxes v.half)ᶜ
  room (i : j.Id) (n : ℤ) : EqOn (q ∘ j.echo n) (f i n) (v.room i)

/-- Smooth extension from room to hall. -/
def Swells (v : j.Venue) (i : j.Id) (f g : Pt → E) : Prop :=
  COn ⊤ g (v.hall i) ∧ EqOn g f (v.room i)

namespace Scene

variable (hs : Scene v)
include hs

lemma hall_echo (hx : x ∈ v.hall i) (n : ℤ) : j.echo n x ∈ j.arena :=
  (j.echo_arena hs.ground.deck n).mpr (hs.hall_arena hx)

lemma only_hall (hx : j.echo (-n) x ∈ v.hall i)
    {k m} (hy : j.echo (-m) x ∈ v.hall k) : i = k ∧ n = m := by
  have : j.echo (-m+n) (j.echo (-n) x) ∈ (j.beam k).core v.T := by
    rw [j.echo_add, j.echo_echo_neg]; exact hs.hall_core hy
  obtain ⟨hi, hn⟩ := hs.sound.isolated i k _ _ (.inr (hs.hall_core hx)) (.inr this)
  exact ⟨hi, by omega⟩

lemma cover (hx : x ∈ closure (j.boxes v.half)) :
    ∃ i n, j.echo (-n) x ∈ v.hall i := by
  have h : v.half ≤ 2*v.half := by linarith only [hs.sound.half_pos]
  obtain ⟨i, n, hx⟩ := (hs.sound.closure_boxes hs.ground.deck h).mp hx
  refine ⟨i, -n, show v.loc i _ ∈ (v.hub i 0).dom from ?_⟩
  rw [loc_eq, neg_neg]
  exact hs.sound.spot_dom h hx _

lemma arena_chart (hx : x ∈ j.arena) :
    x ∈ v.exterior ∨ ∃ i n y, y ∈ v.hall i ∧ j.echo n y = x := by
  by_cases hb : x ∈ j.boxes v.half
  · obtain ⟨i, n, h⟩ := hs.cover (subset_closure hb)
    exact .inr ⟨i, n, _, h, j.echo_echo_neg ..⟩
  · exact .inl ⟨hx, hb⟩

lemma hall_eq {f g : Pt → E} (hf : COn ⊤ f (v.hall i)) (hg : COn ⊤ g (v.hall i))
    (h : EqOn f g (v.room i)) : EqOn f g (v.hall i) :=
  fun _ hx => tendsto_nhds_unique_of_frequently_eq
    (hf _ hx).continuousAt (hg _ hx).continuousAt
    ((mem_closure_iff_frequently.mp (hs.room_dense hx)).mono fun _ ha => h ha)

/-- Regular gluing: agreement even through overlaps. -/
lemma glue {e : Pt → E} {f : Tag j E} (he : COn ⊤ e v.exterior)
    (hf : ∀ i n, ∃ g, Swells v i (f i n) g)
    (ha : ∀ i n, EqOn (e ∘ j.echo n) (f i n) (v.overlap i)) :
    ∃ q, Glue v e f q := by
  choose g hg using hf
  -- Agreement extends to the axis where still in exterior.
  have meet (i : j.Id) (n : ℤ) :
      EqOn (e ∘ j.echo n) (g i n) (v.hall i ∩ v.exterior) := by
    rintro x ⟨hx, hy⟩
    apply tendsto_nhds_unique_of_frequently_eq
      ((he _ (hs.echo_ext.mpr hy)).continuousAt.comp (j.echo_reg n x).continuousAt)
      ((hg i n).1 x hx).continuousAt
    apply (mem_closure_iff_frequently.mp (hs.overlap_dense ⟨hx, hy⟩)).mono
    intro y hy'
    have hm := interior_subset hy'
    exact (ha i n hm).trans ((hg i n).2 hm.1).symm
  -- Pointwise gluing.
  have h (x : Pt) : ∃ z, (x ∉ j.boxes v.half → z = e x) ∧
      ∀ i n, j.echo (-n) x ∈ v.hall i → z = g i n (j.echo (-n) x) := by
    by_cases hb : x ∈ j.boxes v.half
    · obtain ⟨i, n, hx⟩ := hs.cover (subset_closure hb)
      exact ⟨g i n (j.echo (-n) x), fun h => (h hb).elim, fun k m hy => by
        obtain ⟨rfl, rfl⟩ := hs.only_hall hx hy
        rfl⟩
    refine ⟨e x, fun _ => rfl, fun i n hx => ?_⟩
    have hy : j.echo (-n) x ∈ v.exterior :=
      ⟨hs.hall_arena hx, fun h => hb ((j.echo_boxes _).mp h)⟩
    simpa only [Function.comp_apply, j.echo_echo_neg] using meet i n ⟨hx, hy⟩
  choose q hq using h
  refine ⟨q, ?_, fun x => (hq x).1, ?_⟩
  · intro x hx
    by_cases hb : x ∈ closure (j.boxes v.half)
    · obtain ⟨i, n, h⟩ := hs.cover hb
      apply (((hg i n).1 _ h).comp x (j.echo_reg (-n) _)).congr_of_eventuallyEq
      exact ((j.echo_reg (-n) _).continuousAt.eventually (hs.hall_open.eventually_mem h)).mono
        fun y hy => (hq y).2 _ _ hy
    · apply (he x ⟨hx, fun h => hb (subset_closure h)⟩).congr_of_eventuallyEq
      exact (isClosed_closure.isOpen_compl.eventually_mem hb).mono
        fun y hy => (hq y).1 (fun h => hy (subset_closure h))
  · intro i n x hx
    have h := (hq (j.echo n x)).2 i n
    rw [j.echo_neg_echo] at h
    exact (h (room_hall hx)).trans ((hg i n).2 hx)

end Scene

namespace Glue

section
variable {e : Pt → E} {f : Tag j E} {q : Pt → E}
variable (hq : Glue v e f q) (hs : Scene v)
include hq

lemma exterior : EqOn q e v.exterior := fun _ h => hq.outside h.2

lemma off_germ (hx : x ∉ closure (j.boxes v.half)) : q =ᶠ[𝓝 x] e :=
  (isClosed_closure.isOpen_compl.eventually_mem hx).mono
    fun _ hy => hq.outside (fun h => hy (subset_closure h))

include hs

lemma hall (i : j.Id) (n : ℤ) : COn ⊤ (q ∘ j.echo n) (v.hall i) :=
  fun _ hx => (hq.smooth _ (hs.hall_echo hx n)).comp _ (j.echo_reg n _)

lemma hall_germ {g : Pt → E} (hg : Swells v i (f i n) g)
    (hx : j.echo (-n) x ∈ v.hall i) :
    q =ᶠ[𝓝 x] g ∘ j.echo (-n) := by
  have h := hs.hall_eq (hq.hall hs i n) hg.1 ((hq.room i n).trans hg.2.symm)
  filter_upwards [(j.echo_reg (-n) _).continuousAt.eventually (hs.hall_open.eventually_mem hx)]
    with y hy
  simpa [j.echo_echo_neg] using h hy

lemma periodic
    (he : ∀ x ∈ v.exterior, ∀ n, e (j.echo n x) = e x)
    (hf : ∀ i n, EqOn (f i n) (f i 0) (v.room i)) :
    ∀ x ∈ j.arena, ∀ n, q (j.echo n x) = q x := by
  intro x hx n
  rcases hs.arena_chart hx with hy | ⟨i, m, y, hy, rfl⟩
  · rw [hq.exterior (hs.echo_ext.mpr hy), he x hy, hq.exterior hy]
  · rw [← j.echo_add]
    have h l := (hq.room i l).trans (hf i l)
    exact hs.hall_eq (hq.hall hs i (n+m)) (hq.hall hs i m) ((h _).trans (h _).symm) hy

lemma past (ht : v.Seams)
    (he : ∀ x ∈ v.exterior, x 0 ≤ 0 → e x = 0)
    (hf : ∀ i, ∀ n < 0, EqOn (f i n) 0 (v.room i)) :
    ∀ x ∈ j.arena, x 0 ≤ 0 → q x = 0 := by
  intro x hx h0
  rcases hs.arena_chart hx with hy | ⟨i, n, y, hy, rfl⟩
  · rw [hq.exterior hy, he x hy h0]
  · have hn : n < 0 := lt_of_not_ge fun h => h0.not_gt (hs.late ht h (hs.hall_core hy))
    exact hs.hall_eq (hq.hall hs i n) (g := 0) (fun _ _ => contDiffAt_const)
      ((hq.room i n).trans (hf i n hn)) hy

end

/-- Gluing with estimates: result is smooth on arena and
keeps unit estimates on land. After internal gluing, near closed
boxes the estimates come from node data by germ agreement even
on axis; elsewhere by exterior germ agreement. -/
lemma extend (hs : Scene v) {G : Gauge} {e : ℋ (Pt → E)} {f : ℋ (Tag j E)}
    (he : Ev (COn ⊤ e v.exterior))
    (ha : Ev (∀ i n, EqOn (e ∘ j.echo n) (f i n) (v.overlap i)))
    (hu : ∀ x : ℋ Pt, Ev (x ∈ v.exterior) → Land j x → UnitSym G e x)
    (hf : ∀ (i : j.Id) (n : ℋ ℤ), ∃ g : ℋ (Pt → E), Ev (Swells v i (f i n) g) ∧
      ∀ x : ℋ Pt, Ev (x ∈ v.hall i) → UnitSym G g x) :
    ∃ q : ℋ (Pt → E), Ev (Glue v e f q) ∧
      ∀ x : ℋ Pt, Ev (x ∈ j.arena) → Land j x → UnitSym G q x := by
  have hh : Ev (∀ i n, ∃ g, Swells v i (f i n) g) := by
    refine Ev.forall_finite.mpr fun i => Ev.forall_iff.mpr fun n => ?_
    obtain ⟨g, hg, _⟩ := hf i n
    exact hg.mono fun h => ⟨_, h⟩
  have : Ev (∃ q, Glue v e f q) := by evt [he, ha, hh]; exact hs.glue he hh ha
  obtain ⟨q, hq⟩ := Ev.exists_iff.mp this
  refine ⟨q, hq, fun x hx hl => ?_⟩
  by_cases hb : Ev (x ∈ closure (j.boxes v.half))
  · obtain ⟨i, hi⟩ := Ev.exists_finite.mp (hb.mono hs.cover)
    obtain ⟨n, hn⟩ := Ev.exists_iff.mp hi
    obtain ⟨g, hg, h⟩ := hf i n
    apply (UnitSym.echo (h _ hn)).congr
    evt [hq, hg, hn]
    exact hq.hall_germ hs hg hn
  · have hn := Ev.not_iff.mpr hb
    have he' : Ev (x ∈ v.exterior) := by
      evt [hx, hn]; exact ⟨hx, fun h => hn (subset_closure h)⟩
    apply (hu x he' hl).congr
    evt [hq, hn]
    exact hq.off_germ hn

end Glue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
