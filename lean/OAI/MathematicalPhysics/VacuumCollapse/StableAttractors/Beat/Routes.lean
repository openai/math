module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Trip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondEncounter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondAirConn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Ray geometry for beat rigidity (V J2)

`Z.can`, `Z.Joins` wrap ray segments through extended phase points.
For rays with launch at the lobby, we control flight through and just
beyond the horizon in any open region covering the clear part of the
closed inside, e.g. a deck's interior. We use the aligned air API
(especially `Pilot`). `Fair` = past label avoids the two poles;
`Dry` = crossing label avoids the source pole. `Band` = phase space
reading region by mode. `Away` = can depart to exterior, e.g.
for `s.clear`, equivalent to existence of `Exit`; or
for `interior D.wedge`, a.k.a. `s.BackSky D` in cube continuation.

Hence `Trip.Valid.itinerary` for the listening ray up to an exterior
time F in the adjoint argument, and the probes up to the test event
(which may be interior or just on the horizon in this argument).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open scoped Accelerate FastAdditive
open Filter Topology Set Ray Kernel
open Cyl (tube rad)
open Veil (Pt)

variable {G : Pt → Mat 4} {z w y : Z} {U V : Set Pt} {T t u r : ℝ}

/-- Compose with a supplied equality of base points. -/
lemma Extensions.ContDiffAt.bafter {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → F} {g : F → H} {x : E} {y : F} {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g y) (hf : ContDiffAt ℝ n f x) (e : f x = y) :
    ContDiffAt ℝ n (fun a => g (f a)) x :=
  (e.symm ▸ hg : ContDiffAt ℝ n g (f x)).comp x hf

/-! ## Extended phase space API -/

open Beat.Extensions

namespace Z
variable {p : Phase 3}

@[simp] lemma event_phase : event z.time z.phase = z.1 := by
  simp [event, time]

@[simp] lemma time_ofPhase : (ofPhase t p).time = t := by
  simp [ofPhase, event, time]

@[simp] lemma phase_ofPhase : (ofPhase t p).phase = p := by
  simp [ofPhase, event, phase]

@[simp] lemma ofPhase_phase : ofPhase z.time z.phase = z := Prod.ext event_phase rfl

@[simp] lemma time_atTime : (z.atTime G t).time = t := time_ofPhase

@[simp] lemma phase_atTime :
    (z.atTime G t).phase = flow G 0 z.time t z.phase := phase_ofPhase

@[simp] lemma atTime_time : z.atTime G z.time = z := by simp [atTime]

/-- Dilation of momentum. -/
def stretch (r : ℝ) (z : Z) : Z := (z.1, r • z.2)

@[simp] lemma fst_stretch : (z.stretch r).1 = z.1 := rfl
@[simp] lemma snd_stretch : (z.stretch r).2 = r • z.2 := rfl
@[simp] lemma time_stretch : (z.stretch r).time = z.time := rfl
@[simp] lemma phase_stretch : (z.stretch r).phase = Ray.dil r z.phase := rfl

structure Joins (G : Pt → Mat 4) (U : Set Pt) (z w : Z) : Prop where
  can : z.can G U w.time
  lands : z.atTime G w.time = w

lemma reg_pack (k : ℕ∞) :
    CAt k (fun a : Z × ℝ => (a.1.time, a.2, a.1.phase)) (z, t) := by
  unfold time phase CAt
  fun_prop

lemma reg_out (k : ℕ∞) :
    CAt k (fun a : ℝ × Phase 3 => ofPhase a.1 a.2) (t, p) := by
  unfold ofPhase event CAt
  fun_prop

namespace can
variable (h : z.can G U t)
include h

lemma seg : Segment G z.time t z.phase U := h

lemma subset (g : U ⊆ V) : z.can G V t := h.seg.subset g

lemma mono (g : u ∈ uIcc z.time t) : z.can G U u := h.seg.mono g

lemma ne : z.2 ≠ 0 := h.seg.flows.start.snd_ne

lemma temporalAt : TemporalAt 2 G z.1 := event_phase ▸ h.seg.flows.start.metric

lemma start : z.1 ∈ U := event_phase ▸ h.seg.start

lemma joins : z.Joins G U (z.atTime G t) := ⟨by rwa [time_atTime], by rw [time_atTime]⟩

lemma mem : (z.atTime G t).1 ∈ U := h.seg.mem

lemma near (g : IsOpen U) : ∀ᶠ a in 𝓝 (z, t), a.1.can G U a.2 :=
  (reg_pack 0).continuousAt.eventually (h.seg.eventually g)

lemma cont : ContinuousAt (fun a : Z × ℝ => a.1.atTime G a.2) (z, t) :=
  (reg_out 0).continuousAt.comp_of_eq
    (continuousAt_snd.prodMk (h.seg.flows.reg.continuousAt.comp_of_eq
      (reg_pack 0).continuousAt rfl)) rfl

lemma cont_t : ContinuousAt (z.atTime G) t :=
  h.cont.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl

lemma cont_z : ContinuousAt (fun a : Z => a.atTime G t) z :=
  h.cont.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl

lemma near_t (g : IsOpen U) : ∀ᶠ a in 𝓝 t, z.can G U a :=
  (continuousAt_const.prodMk continuousAt_id).eventually (h.near g)

lemma near_z (g : IsOpen U) : ∀ᶠ a in 𝓝 z, a.can G U t :=
  (continuousAt_id.prodMk continuousAt_const).eventually (h.near g)

lemma reg (hg : COn ⊤ G U) :
    CAt ⊤ (fun a : Z × ℝ => a.1.atTime G a.2) (z, t) :=
  (reg_out ⊤).bafter (contDiffAt_id.snd.prodMk
    ((h.seg.reg_of (k := ⊤) hg).bafter (reg_pack ⊤) rfl)) rfl

lemma stretch (hr : 0 < r) : (z.stretch r).can G U t := h.seg.to_dil hr

lemma time_stretch (hr : 0 < r) :
    (z.stretch r).atTime G t = (z.atTime G t).stretch r := by
  unfold atTime
  rw [phase_stretch, Z.time_stretch, h.seg.flows.flow_dil hr]
  rfl

end can

namespace Joins
variable (h : z.Joins G U w)
include h

lemma start : z.1 ∈ U := h.can.start

lemma flow_eq : flow G 0 z.time w.time z.phase = w.phase := by
  rw [← phase_atTime, h.lands]

lemma symm : w.Joins G U z := by
  constructor
  · simpa only [Z.can, h.flow_eq] using h.can.seg.symm
  · unfold atTime
    rw [← h.flow_eq, h.can.seg.flows.flow_symm, ofPhase_phase]

lemma trans (q : w.Joins G U y) : z.Joins G U y := by
  have g := q.can.seg
  rw [← h.flow_eq] at g
  refine ⟨h.can.seg.trans g, ?_⟩
  unfold atTime
  rw [← h.can.seg.flows.flow_trans g.flows, h.flow_eq]
  exact q.lands

lemma subset (g : U ⊆ V) : z.Joins G V w := ⟨h.can.subset g, h.lands⟩

lemma stretch (hr : 0 < r) : (z.stretch r).Joins G U (w.stretch r) :=
  ⟨h.can.stretch hr, by rw [time_stretch, h.can.time_stretch hr, h.lands]⟩

end Joins

lemma cont_time : ContinuousAt Z.time z := by unfold Z.time; fun_prop

lemma cont_phase : ContinuousAt Z.phase z := by unfold Z.phase; fun_prop

lemma self (hg : TemporalAt 2 G z.1) (hz : z.2 ≠ 0) (hx : z.1 ∈ U) :
    z.can G U z.time :=
  Segment.self (good_null.2 ⟨event_phase.symm ▸ hg, hz⟩) (event_phase.symm ▸ hx)

end Z

/-! ### Raw sky -/

namespace Z

/-- Inverse to `Z.sky`. -/
def ofPort (G : Pt → Mat 4) (p : Port) : Z := (p.1, (G p.1).skyMom p.2)

variable {p : Port}

lemma sky_ofPort (hg : Temporal (G p.1)) : (ofPort G p).sky G = p :=
  Prod.ext rfl (by
    simp only [sky, ofPort, hg.skyMom, Mat.tp_inv]
    apply Mat.mv_inv_mv
    rw [Mat.det_tp]
    exact hg.skyFrame_slice.ne')

lemma ofPort_sky (hg : Temporal (G z.1)) : ofPort G (z.sky G) = z :=
  Prod.ext rfl (by
    simp only [sky, ofPort, hg.skyMom, Mat.tp_inv]
    apply Mat.inv_mv_mv
    rw [Mat.det_tp]
    exact hg.skyFrame_slice.ne')

lemma sky_ne (hg : Temporal (G z.1)) (hne : z.2 ≠ 0) : (z.sky G).2 ≠ 0 := by
  intro h
  apply hne
  rw [← ofPort_sky hg]
  change (G z.1).skyMom (z.sky G).2 = 0
  rw [hg.skyMom, h, Mat.mv_zero]

lemma ofPort_unit_sky (hg : Temporal (G z.1)) :
    ofPort G (z.sky G).unit = z.stretch (len (z.sky G).2)⁻¹ :=
  Prod.ext rfl (hg.skyMom_label _)

private lemma normalize (hg : Temporal (G z.1)) (hn : (z.sky G).2 ≠ 0) :
    ∃ r > 0, ofPort G (z.sky G).unit = z.stretch r :=
  ⟨_, inv_pos.mpr (len_pos.mpr hn), ofPort_unit_sky hg⟩

lemma ofPort_reg (hg : TemporalAt ⊤ G p.1) : CAt ⊤ (ofPort G) p := by
  have h : CAt ⊤ (fun q : Port => (G q.1, q.2)) p :=
    (hg.smooth.bafter contDiffAt_fst rfl).prodMk contDiffAt_snd
  unfold ofPort
  have j := (hg.temporal.skyMom_reg p.2).bafter h rfl
  exact contDiffAt_fst.prodMk j

lemma sky_reg (hg : TemporalAt ⊤ G z.1) : CAt ⊤ (fun a : Z => a.sky G) z := by
  have h : CAt ⊤ (fun a : Z => G a.1) z := hg.smooth.bafter contDiffAt_fst rfl
  have b := hg.temporal.skyFrame_reg.bafter h rfl
  have j := CAt.tp ((Mat.slice_reg _).bafter b rfl)
  unfold sky
  exact contDiffAt_fst.prodMk (CAt.mv j contDiffAt_snd)

lemma stretch_inv (hr : 0 < r) : (z.stretch r).stretch r⁻¹ = z :=
  Prod.ext rfl (inv_smul_smul₀ hr.ne' _)

lemma stretch_can (hr : 0 < r) : (z.stretch r).can G U t ↔ z.can G U t :=
  ⟨fun h => stretch_inv (z := z) hr ▸ h.stretch (inv_pos.mpr hr), fun h => h.stretch hr⟩

end Z

variable {c : Source.Config} {s : Station c} {x : Pt} {R : ℝ}
open Station

/-! ## Regions covering the clear part of the horizon -/

-- Convenient aliases in this namespace.

lemma open_clear : IsOpen s.clear := Station.isOpen_clear

lemma clear_temporal (hx : x ∈ s.clear) : TemporalAt ⊤ s.glass x :=
  Station.temporal_clear hx

lemma clear_reg : COn ⊤ s.glass s.clear := fun _ h => (clear_temporal h).smooth

lemma clear_tube : s.clear ⊆ tube 1 := Station.clear_subset_tube

/-- Open and covers the clear part of the closed inside region. -/
structure Covers (s : Station c) (U : Set Pt) : Prop where
  op : IsOpen U
  mem {x : Pt} : x ∈ s.clear → s.airGap x ≤ 0 → x ∈ U

lemma covers_clear : Covers s s.clear := ⟨open_clear, fun h _ => h⟩

lemma Covers.inter (h : Covers s U) (g : Covers s V) : Covers s (U ∩ V) :=
  ⟨h.op.inter g.op, fun hx he => ⟨h.mem hx he, g.mem hx he⟩⟩

lemma covers_deck {D : Wedge.Drum} (hd : s.Deck D) : Covers s (interior D.wedge) :=
  ⟨isOpen_interior, fun hx he =>
    interior_mono inter_subset_left (hd.air_interior he (hd.punct_of_clear hx))⟩

/-! ### Rays crossing the horizon -/

lemma Away.subset (h : Away s U z) (g : U ⊆ V) : Away s V z := by
  obtain ⟨t, ht, hz, he⟩ := h
  exact ⟨t, ht, hz.subset g, he⟩

lemma Away.near (h : Away s U z) (hs : s.Good) (ho : IsOpen U) :
    ∀ᶠ y in 𝓝 z, Away s U y := by
  obtain ⟨t, ht, hz, he⟩ := h
  filter_upwards [Z.cont_time.eventually (gt_mem_nhds ht), hz.near_z ho,
    hz.cont_z.fst.eventually (hs.airGap_outer_open.mem_nhds he)] with a h₁ h₂ h₃
  exact ⟨t, h₁, h₂, h₃⟩

lemma Away.stretch (h : Away s U z) (hr : 0 < r) : Away s U (z.stretch r) := by
  obtain ⟨t, ht, hz, he⟩ := h
  exact ⟨t, ht, hz.stretch hr, by rwa [hz.time_stretch hr]⟩

lemma Away.of_join (hg : s.Good) (ho : IsOpen U) {z w : Z} (h : z.Joins s.glass U w)
    (ht : z.time ≤ w.time) (he : 0 < hgap s w.1) : Away s U z := by
  rw [← h.lands] at he
  have out := h.can.cont_t.fst.eventually (hg.airGap_outer_open.eventually_mem he)
  obtain ⟨t, gt, hc, he⟩ :=
    ((frequently_gt_nhds _).and_eventually ((h.can.near_t ho).and out)).exists
  exact ⟨t, ht.trans_lt gt, hc, he⟩

lemma exit_sky_iff :
    (∃ t, s.Exit (z.sky s.glass) t) ↔ Away s s.clear z := by
  let p := z.sky s.glass
  change (∃ t, p.2 ≠ 0 ∧ (Z.ofPort s.glass p.unit).time < t ∧
      (Z.ofPort s.glass p.unit).can s.glass s.clear t ∧
      0 < s.airGap ((Z.ofPort s.glass p.unit).atTime s.glass t).1) ↔ _
  rw [exists_and_left]
  change p.2 ≠ 0 ∧ Away s s.clear (Z.ofPort s.glass p.unit) ↔ _
  constructor
  · rintro ⟨hne, h⟩
    have ht : Temporal (s.glass z.1) := h.choose_spec.2.1.temporalAt.temporal
    obtain ⟨r, hr, e⟩ := Z.normalize ht hne
    rw [e] at h
    exact Z.stretch_inv (z := z) hr ▸ h.stretch (inv_pos.mpr hr)
  · intro h
    have hz := h.choose_spec.2.1
    have ht := hz.temporalAt.temporal
    have hp := Z.sky_ne ht hz.ne
    obtain ⟨r, hr, e⟩ := Z.normalize ht hp
    exact ⟨hp, e ▸ h.stretch hr⟩

/-! ### Interior pilots -/

def Flying (s : Station c) (z : Z) := s.Pilot z.time z.phase

abbrev Z.label (s : Station c) (z : Z) := s.airLabel z.time z.phase
abbrev Z.cross (s : Station c) (z : Z) := s.airCross z.time z.phase
abbrev Z.markTime (s : Station c) (z : Z) := s.airTime z.time z.phase

def Fair (s : Station c) (z : Z) := z.label s ∉ s.poles

def Dry (s : Station c) (z : Z) := z.cross s ≠ s.mark.orbit.ang 0

lemma flying_iff : Flying s z ↔ z.2 ≠ 0 ∧ s.airGap z.1 < 0 := by
  unfold Flying
  rw [← Z.event_phase]
  exact ⟨fun h => ⟨h.ne, h.inside⟩, fun h => ⟨h.1, h.2⟩⟩

lemma Flying.pilot (h : Flying s z) : s.Pilot z.time z.phase := h

variable [c.Ready]

lemma Z.Joins.label_eq (h : z.Joins s.glass (tube 1) w) (hs : s.Good) :
    w.label s = z.label s := by
  simpa only [label, h.flow_eq] using hs.airLabel_flow h.can.seg

namespace Flying
variable (h : Flying s z) (hs : s.Good)
include h hs

lemma clear : z.1 ∈ s.clear := hs.clear_inside (flying_iff.mp h).2

lemma gt : z.time < z.markTime s := h.pilot.time_gt hs

lemma cross_eq (g : z.Joins s.glass (tube 1) w) :
    w.cross s = z.cross s := by
  simpa only [Z.cross, g.flow_eq] using h.pilot.cross_flow hs g.can.seg

section
variable (g : z.Joins s.glass (tube 1) w)
include g

lemma lt : s.airGap w.1 < 0 ↔ w.time < z.markTime s := by
  simpa only [land, g.flow_eq, Z.event_phase] using h.pilot.land_lt hs g.can.seg

lemma eq : s.airGap w.1 = 0 ↔ w.time = z.markTime s := by
  simpa only [land, g.flow_eq, Z.event_phase] using h.pilot.land_eq hs g.can.seg

lemma le : s.airGap w.1 ≤ 0 ↔ w.time ≤ z.markTime s := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h.lt hs g, h.eq hs g]

lemma dry_of_clear_horizon (hw : w.1 ∈ s.clear) (he : s.airGap w.1 = 0) :
    Dry s z := by
  intro hh
  apply (interior_subset hw).2.1
  simpa only [land, g.flow_eq, Z.event_phase] using
    (h.pilot.land_focus hs g.can.seg).mpr ⟨(h.eq hs g).mp he, hh⟩

end

lemma join_covers (hu : Covers s U) (g : z.Joins s.glass s.clear w)
    (hw : s.airGap w.1 ≤ 0) :
    z.Joins s.glass U w := by
  refine ⟨⟨g.can.seg.flows, fun t ht => ?_⟩, g.lands⟩
  have q := g.can.mono ht
  apply hu.mem q.mem
  apply (h.le hs (q.joins.subset clear_tube)).mpr
  rw [Z.time_atTime]
  exact ht.2.trans (max_le (h.gt hs).le ((h.le hs (g.subset clear_tube)).mp hw))

lemma can_lt (ht : t < z.markTime s) :
    z.can s.glass s.clear t := h.pilot.before hs ht

lemma through (hd : Dry s z) : z.can s.glass s.clear (z.markTime s) :=
  (h.pilot.through hs hd).self_of_nhds

lemma across (hd : Dry s z) (hu : Covers s U) :
    ∀ᶠ t in 𝓝[>] (z.markTime s), z.markTime s < t ∧
      z.can s.glass U t ∧ 0 < s.airGap (z.atTime s.glass t).1 := by
  have q := h.through hs hd
  have he := (h.eq hs (q.joins.subset clear_tube)).mpr Z.time_atTime
  have a := (h.join_covers hs hu q.joins he.le).can
  rw [Z.time_atTime] at a
  filter_upwards [self_mem_nhdsWithin,
    (a.near_t hu.op).filter_mono nhdsWithin_le_nhds,
    (q.near_t open_clear).filter_mono nhdsWithin_le_nhds] with t ht qa qb
  refine ⟨ht, qa, ?_⟩
  rw [← not_le, h.le hs (qb.joins.subset clear_tube), not_le, Z.time_atTime]
  exact ht

lemma away (hd : Dry s z) (hu : Covers s U)
    (g : z.Joins s.glass (U ∩ s.clear) w) : Away s U w := by
  have q := g.subset inter_subset_left
  have e := g.subset (inter_subset_right.trans clear_tube)
  rcases le_or_gt (s.airGap w.1) 0 with hw | hw
  · obtain ⟨t, ht, ha, hb⟩ := (h.across hs hd hu).exists
    refine .of_join hs hu.op (q.symm.trans ha.joins) ?_ hb
    rw [Z.time_atTime]
    exact ((h.le hs e).mp hw).trans ht.le
  · exact .of_join hs hu.op (q.symm.trans q) le_rfl hw

end Flying

/-! ### Visits to the lobby -/

structure Launch (R : ℝ) (z : Z) : Prop where
  rad : rad z.1 < R
  ne : z.2 ≠ 0

namespace Launch
variable (h : Launch R z)
include h

lemma tube_mem : z.1 ∈ tube R := h.rad.le

lemma near : ∀ᶠ w in 𝓝 z, Launch R w := by
  have g : ContinuousAt (fun a : Z => Cyl.rad a.1) z := by unfold Cyl.rad; fun_prop
  filter_upwards [g.eventually (gt_mem_nhds h.rad),
    continuousAt_snd.eventually (compl_singleton_mem_nhds h.ne)] with a ha hn
  exact ⟨ha, hn⟩

variable (hs : s.Good) (hl : s.Lobby R)
include hs hl

lemma flying : Flying s z := flying_iff.mpr ⟨h.ne, hl.inside hs h.tube_mem⟩

lemma clear : z.1 ∈ s.clear := (h.flying hs hl).clear hs

lemma temporal : Temporal (s.glass z.1) := (clear_temporal (h.clear hs hl)).temporal

lemma sky_ne : (z.sky s.glass).2 ≠ 0 := Z.sky_ne (h.temporal hs hl) h.ne

lemma label_sky : z.label s = s.past (z.sky s.glass) := by
  obtain ⟨r, hr, e⟩ := Z.normalize (h.temporal hs hl) (h.sky_ne hs hl)
  have g := hl.past_eq hs (p := z.sky s.glass) h.tube_mem
  change (Z.ofPort s.glass (z.sky s.glass).unit).label s = _ at g
  rw [e, Z.label, Z.phase_stretch, Z.time_stretch,
    hs.airLabel_dil ((h.flying hs hl).pilot.tube_mem hs) h.ne hr] at g
  exact g

lemma cross_sky : z.cross s = s.cross (z.sky s.glass) := by
  obtain ⟨r, hr, e⟩ := Z.normalize (h.temporal hs hl) (h.sky_ne hs hl)
  have g := hl.cross_eq hs (p := z.sky s.glass) h.tube_mem
  change (Z.ofPort s.glass (z.sky s.glass).unit).cross s = _ at g
  rw [e, Z.cross, Z.phase_stretch, Z.time_stretch, (h.flying hs hl).pilot.cross_dil hs hr] at g
  exact g

lemma fair_iff : Fair s z ↔ s.Inlet R (z.sky s.glass) := by
  rw [Fair, h.label_sky hs hl]
  exact ⟨fun g => ⟨h.rad, h.sky_ne hs hl, g⟩, fun g => g.past⟩

lemma dry_iff : Dry s z ↔ Miss s (z.sky s.glass) := by
  rw [Dry, h.cross_sky hs hl]
  rfl

end Launch

variable {m : Mode}

omit [c.Ready] in
lemma Pass.can (h : Pass s R m z T) : z.can s.glass s.clear T := h.2.1

omit [c.Ready] in
lemma Pass.launch (h : Pass s R m z T) : Launch R (z.atTime s.glass T) :=
  ⟨h.2.2, h.can.joins.symm.can.ne⟩

lemma Pass.label_eq (h : Pass s R m z T) (hs : s.Good) :
    z.label s = (z.atTime s.glass T).label s :=
  (h.can.joins.symm.subset clear_tube).label_eq hs

lemma Pass.cross_eq (h : Pass s R m z T) (hs : s.Good) (hl : s.Lobby R) :
    z.cross s = (z.atTime s.glass T).cross s :=
  (h.launch.flying hs hl).cross_eq hs (h.can.joins.symm.subset clear_tube)

lemma Pass.fair_iff (h : Pass s R m z T) (hs : s.Good) (hl : s.Lobby R) :
    Fair s z ↔ s.Inlet R ((z.atTime s.glass T).sky s.glass) := by
  rw [← h.launch.fair_iff hs hl, Fair, h.label_eq hs]
  rfl

lemma Pass.dry_iff (h : Pass s R m z T) (hs : s.Good) (hl : s.Lobby R) :
    Dry s z ↔ Miss s ((z.atTime s.glass T).sky s.glass) := by
  rw [← h.launch.dry_iff hs hl, Dry, h.cross_eq hs hl]
  rfl

omit [c.Ready] in
lemma Pass.near (h : Pass s R m z T) : ∀ᶠ w in 𝓝 z, Pass s R m w T := by
  have he : ∀ᶠ w in 𝓝 z, m.before w.time T := by
    cases m
    · exact Z.cont_time.eventually (gt_mem_nhds h.1)
    · exact Z.cont_time.eventually (lt_mem_nhds h.1)
  filter_upwards [he, h.can.near_z open_clear, h.can.cont_z.eventually h.launch.near]
    with a hat ca la
  exact ⟨hat, ca.seg, la.rad⟩

lemma Pass.label_reg (h : Pass s R m z T) (hs : s.Good) :
    ContinuousAt (Z.label s) z := by
  have ht := hs.airLabel_reg (h.can.subset clear_tube).seg.start h.can.ne
  have hg := ht.continuousAt.comp_of_eq
    ((Z.cont_time (z := z)).prodMk Z.cont_phase) rfl
  exact hg

lemma Pass.fair_near (h : Pass s R m z T) (hs : s.Good) (hf : Fair s z) :
    ∀ᶠ w in 𝓝 z, Fair s w :=
  (h.label_reg hs).eventually (hs.poles_finite.isClosed.isOpen_compl.mem_nhds hf)

lemma Flying.cross_cont (h : Flying s z) (hs : s.Good) :
    ContinuousAt (Z.cross s) z := by
  have hg := (h.pilot.cross_reg hs).continuousAt.comp_of_eq
    ((Z.cont_time (z := z)).prodMk Z.cont_phase) rfl
  exact hg

lemma Pass.cross_cont (h : Pass s R m z T) (hs : s.Good) (hl : s.Lobby R) :
    ContinuousAt (Z.cross s) z := by
  have g := ((h.launch.flying hs hl).cross_cont hs).comp_of_eq h.can.cont_z rfl
  exact g.congr (h.near.mono fun _ a => (a.cross_eq hs hl).symm)

lemma Pass.dry_near (h : Pass s R m z T) (hs : s.Good) (hl : s.Lobby R) (hd : Dry s z) :
    ∀ᶠ w in 𝓝 z, Dry s w :=
  (h.cross_cont hs hl).eventually (compl_singleton_mem_nhds hd)

lemma Pass.forward (h : Pass s R .forward z T) (hs : s.Good) (hl : s.Lobby R)
    (hf : Fair s z) : ForwardSky s R z :=
  ⟨T, h, (h.fair_iff hs hl).mp hf⟩

lemma Pass.flying (h : Pass s R .forward z T) (hs : s.Good) (hl : s.Lobby R) :
    Flying s z := by
  have q := h.launch.flying hs hl
  refine flying_iff.mpr ⟨h.can.ne, (q.lt hs (h.can.joins.symm.subset clear_tube)).mpr ?_⟩
  apply lt_trans _ (q.gt hs)
  rw [Z.time_atTime]
  exact h.1

/-- Sky region supplying the trips for rigidity, open on extended phase
space. Adjoint includes an overlap into the exterior. Forward trips also
require dry (we use a density argument). -/
def Band (s : Station c) (R : ℝ) (m : Mode) (z : Z) :=
  match m with
  | .forward => ForwardSky s R z
  | .adjoint => (∃ T, Pass s R .adjoint z T) ∧ Dry s z

lemma ForwardSky.fair (h : ForwardSky s R z) (hs : s.Good) (hl : s.Lobby R) :
    Fair s z := by
  obtain ⟨_, p, h⟩ := h
  exact (p.fair_iff hs hl).mpr h

lemma ForwardSky.flying (h : ForwardSky s R z) (hs : s.Good) (hl : s.Lobby R) :
    Flying s z :=
  h.choose_spec.1.flying hs hl

lemma ForwardSky.inside (h : ForwardSky s R z) (hs : s.Good) (hl : s.Lobby R) :
    s.airGap z.1 < 0 := (flying_iff.mp (h.flying hs hl)).2

lemma ForwardSky.near (h : ForwardSky s R z) (hs : s.Good) (hl : s.Lobby R) :
    ∀ᶠ y in 𝓝 z, ForwardSky s R y := by
  have f := h.fair hs hl
  obtain ⟨_, p, _⟩ := h
  filter_upwards [p.near, p.fair_near hs f] with a q hf
  exact q.forward hs hl hf

omit [c.Ready] in
lemma Band.exists_pass (h : Band s R m z) : ∃ T, Pass s R m z T := by
  cases m
  · obtain ⟨_, p, _⟩ := h
    exact ⟨_, p⟩
  · exact h.1

lemma Band.near (h : Band s R m z) (hs : s.Good) (hl : s.Lobby R) :
    ∀ᶠ y in 𝓝 z, Band s R m y := by
  cases m
  · exact ForwardSky.near h hs hl
  · obtain ⟨⟨_, p⟩, d⟩ := h
    filter_upwards [p.near, p.dry_near hs hl d] with y hy hd
    exact ⟨⟨_, hy⟩, hd⟩

lemma Band.exit (h : Band s R .adjoint z) (hs : s.Good) (hl : s.Lobby R) :
    ∃ t, s.Exit (z.sky s.glass) t := by
  rw [exit_sky_iff]
  obtain ⟨⟨_, p⟩, d⟩ := h
  rw [Dry, p.cross_eq hs hl] at d
  apply (p.launch.flying hs hl).away hs d covers_clear
  simpa using p.can.joins.symm

def Mode.ordered (m : Mode) (t u : ℝ) : Prop :=
  match m with
  | .forward => t ≤ u
  | .adjoint => u ≤ t

omit [c.Ready] in
lemma Launch.exists_pass (h : Launch R z)
    (g : z.Joins s.glass s.clear w) (hmo : m.ordered w.time z.time) :
    ∃ t, Pass s R m w t := by
  have he : ∃ᶠ t in 𝓝 z.time, m.before w.time t := by
    cases m
    · exact (frequently_gt_nhds _).mono fun _ ht => lt_of_le_of_lt hmo ht
    · exact (frequently_lt_nhds _).mono fun _ ht => lt_of_lt_of_le ht hmo
  have near := h.near
  rw [← g.symm.lands] at near
  obtain ⟨t, ht, q, l⟩ := (he.and_eventually ((g.symm.can.near_t open_clear).and
    (g.symm.can.cont_t.eventually near))).exists
  exact ⟨t, ht, q.seg, l.rad⟩

lemma Launch.forward (h : Launch R z) (hs : s.Good) (hl : s.Lobby R)
    (g : z.Joins s.glass s.clear w) (ht : w.time ≤ z.time)
    (hf : Fair s z) : ForwardSky s R w := by
  obtain ⟨_, p⟩ := h.exists_pass (m := .forward) g ht
  apply p.forward hs hl
  rwa [Fair, (g.subset clear_tube).label_eq hs]

lemma Launch.band (h : Launch R z) (hs : s.Good) (hl : s.Lobby R)
    (hd : Dry s z) (hf : m = .forward → Fair s z)
    (g : z.Joins s.glass s.clear w) (ht : m.ordered w.time z.time) :
    Band s R m w := by
  cases m
  · exact h.forward hs hl g ht (hf rfl)
  · exact ⟨h.exists_pass g ht, by rwa [Dry, (h.flying hs hl).cross_eq hs (g.subset clear_tube)]⟩

lemma Launch.forward_iff (h : Launch R z) (hs : s.Good) (hl : s.Lobby R) :
    ForwardSky s R z ↔ s.Inlet R (z.sky s.glass) := by
  rw [← h.fair_iff hs hl]
  have g : z.Joins s.glass s.clear z :=
    ⟨(h.flying hs hl).can_lt hs ((h.flying hs hl).gt hs), Z.atTime_time⟩
  exact ⟨fun f => f.fair hs hl, h.forward hs hl g le_rfl⟩

lemma Pass.can_before (h : Pass s R .forward z T) (hs : s.Good) (hl : s.Lobby R)
    (hu : Covers s U) (ht : t ≤ T) : z.can s.glass U t := by
  have f := h.flying hs hl
  have q := h.launch.flying hs hl
  have g := (f.lt hs (h.can.joins.subset clear_tube)).mp (flying_iff.mp q).2
  rw [Z.time_atTime] at g
  have e := lt_of_le_of_lt ht g
  have a := f.can_lt hs e
  have b := (f.le hs (a.joins.subset clear_tube)).mpr (by rw [Z.time_atTime]; exact e.le)
  simpa only [Z.time_atTime] using (f.join_covers hs hu a.joins b).can

lemma Pass.join_before (h : Pass s R .forward z T) (hs : s.Good) (hl : s.Lobby R)
    (hu : Covers s U) (ht : t ≤ T) :
    (z.atTime s.glass T).Joins s.glass U (z.atTime s.glass t) :=
  (h.can_before hs hl hu le_rfl).joins.symm.trans
    (h.can_before hs hl hu ht).joins

/-! ## Trip API -/

namespace Trip

variable {q : Trip} {i : Bool} {F : ℝ}

def vertex (q : Trip) (s : Station c) (i : Bool) := Z.ofPort s.glass (q.p i)

omit [c.Ready] in section

lemma vertex_time : (q.vertex s i).time = (q.p i).time := rfl

lemma probe_eq : q.probe s i t = (q.vertex s i).atTime s.glass t := rfl

@[simp] lemma time_probe : (q.probe s i t).time = t := Z.time_ofPhase

@[simp] lemma time_listen : (q.listen s t).time = t := Z.time_atTime

@[simp] lemma listen_time : q.listen s q.time = q.z := Z.atTime_time

lemma ProbeOK.hit (h : q.ProbeOK s R m i) :
    (q.probe s i t).1 = (q.p i).hit s.glass t := by
  rw [Port.hit, ang_of_mem h.shell]
  rfl

lemma ProbeOK.aim (h : q.ProbeOK s R m i) :
    (q.vertex s i).phase = s.aim (q.p i) := by
  rw [Station.aim, ang_of_mem h.shell]
  rfl

end

lemma Valid.tile (h : q.Valid s R m) (hs : s.Good) {n : ℕ} (hn : 0 < n) :
    q.Valid (s.tile n) R m := by
  refine ⟨h.point, h.pass, fun hm => ?_, h.miss, fun i => ?_, h.distinct⟩
  · exact (hs.inlet_tile n hn).mpr (h.inlet hm)
  · obtain ⟨a, b, c, d, e, f, g, h⟩ := h.probes i
    exact ⟨a, (hs.inlet_tile n hn).mpr b, c, d, e, f, g, h⟩

structure Leg (s : Station c) (U : Set Pt) (R : ℝ) (m : Mode) (launch z : Z) :
    Prop where
  joins : launch.Joins s.glass (U ∩ s.clear) z
  band : Band s R m z
  away : m = .adjoint → Away s U z

/-- Travel in both modes: for every point on the arc or probes,
a leg from launch to that point staying in the clear region and U,
itself in the band at arrival, and in adjoint mode still able
to proceed to exterior (useful e.g. for `interior D.wedge`). -/
structure Itinerary (q : Trip) (s : Station c) (U : Set Pt) (R : ℝ)
    (m : Mode) (F : ℝ) : Prop where
  far : m = .adjoint → q.Far s F
  time_mem : q.time ∈ q.times m F
  lobby_mem : q.T ∈ q.times m F
  far_mem : m = .adjoint → F ∈ q.times m F
  listen (t : ℝ) : t ∈ q.times m F →
    Leg s U R m (q.listen s q.T) (q.listen s t)
  probe (i : Bool) (t : ℝ) : t ∈ uIcc q.time (q.p i).time →
    Leg s U R m (q.vertex s i) (q.probe s i t)

structure Start (s : Station c) (R : ℝ) (m : Mode) (z : Z) : Prop
    extends Launch R z where
  dry : Dry s z
  fair : m = .forward → Fair s z

lemma Start.view (h : Start s R m z) (hs : s.Good) (hl : s.Lobby R) :
    s.InView (z.time, z.phase) :=
  ⟨h.ne, (h.toLaunch.flying hs hl).pilot.inside, h.dry⟩

lemma Start.leg (h : Start s R m z) (hs : s.Good) (hl : s.Lobby R)
    (hu : Covers s U)
    (g : z.Joins s.glass (U ∩ s.clear) w) (ht : m.ordered w.time z.time) :
    Leg s U R m z w :=
  ⟨g, h.toLaunch.band hs hl h.dry h.fair (g.subset inter_subset_right) ht,
    fun _ => (h.toLaunch.flying hs hl).away hs h.dry hu g⟩

lemma ProbeOK.start (h : q.ProbeOK s R m i) (hs : s.Good) (hl : s.Lobby R) :
    Start s R m (q.vertex s i) := by
  have k : Launch R (q.vertex s i) := ⟨h.inlet.rad, h.segment.flows.start.snd_ne⟩
  have eq : (q.vertex s i).sky s.glass = q.p i := Z.sky_ofPort (k.temporal hs hl)
  refine ⟨k, (k.dry_iff hs hl).mpr ?_, fun _ => (k.fair_iff hs hl).mpr ?_⟩
  · rw [eq]; exact h.miss
  · rw [eq]; exact h.inlet

namespace Valid

variable (h : q.Valid s R m)
include h

omit [c.Ready] in section

lemma before_vertex : m.before q.time (q.p i).time := by
  cases m
  · exact lt_trans h.pass.1 (h.probes i).time
  · exact lt_trans (h.probes i).time h.pass.1

lemma interval : uIcc q.time q.T ⊆ uIcc q.time (q.p i).time := by
  cases m
  · rw [uIcc_of_le (le_of_lt h.pass.1), uIcc_of_le (le_of_lt h.before_vertex)]
    exact Icc_subset_Icc_right (le_of_lt (h.probes i).time)
  · rw [uIcc_of_ge (le_of_lt h.pass.1), uIcc_of_ge (le_of_lt h.before_vertex)]
    exact Icc_subset_Icc_left (le_of_lt (h.probes i).time)

end

variable (hs : s.Good) (hl : s.Lobby R)
include hs hl

lemma start : Start s R m (q.listen s q.T) :=
  ⟨h.pass.launch, (h.pass.launch.dry_iff hs hl).mpr h.miss,
    fun hm => (h.pass.launch.fair_iff hs hl).mpr (h.inlet hm)⟩

variable (hu : Covers s U)
include hu

lemma probe_can :
    (q.vertex s i).can s.glass (U ∩ s.clear) q.time := by
  have k := h.probes i
  have g : (q.vertex s i).can s.glass s.clear q.time := k.segment
  have e : s.airGap (q.probe s i q.time).1 ≤ 0 := k.meets.symm ▸ h.point
  have a := (((k.start hs hl).toLaunch.flying hs hl).join_covers hs
    (hu.inter covers_clear) g.joins e).can
  rwa [Z.time_atTime] at a

lemma listen_join :
    (q.listen s q.T).Joins s.glass (U ∩ s.clear) q.z :=
  (h.pass.launch.flying hs hl).join_covers hs
    (hu.inter covers_clear) h.pass.can.joins.symm h.point

lemma probe_leg (ht : t ∈ uIcc q.time (q.p i).time) :
    Leg s U R m (q.vertex s i) (q.probe s i t) := by
  have g := (h.probe_can hs hl hu (i := i)).mono (u := t) (by rwa [uIcc_comm])
  apply ((h.probes i).start hs hl).leg hs hl hu g.joins
  rw [Z.time_atTime]
  cases m
  · rw [uIcc_of_le (le_of_lt h.before_vertex)] at ht
    exact ht.2
  · rw [uIcc_of_ge (le_of_lt h.before_vertex)] at ht
    exact ht.1

lemma itinerary_of (hf : m = .adjoint → q.Far s F)
    (hc : m = .adjoint → q.z.can s.glass (U ∩ s.clear) F) :
    q.Itinerary s U R m F := by
  cases m with
  | forward =>
    refine ⟨hf, le_of_lt h.pass.1, le_refl q.T, by simp, fun t ht => ?_,
      fun _ _ => h.probe_leg hs hl hu⟩
    exact (h.start hs hl).leg hs hl hu (h.pass.join_before hs hl (hu.inter covers_clear) ht)
      (by rw [time_listen, time_listen]; exact ht)
  | adjoint =>
    have te : q.T < q.time := h.pass.1
    have ef := (hf rfl).1
    have tf := (te.trans ef).le
    refine ⟨hf, ⟨te.le, ef.le⟩, ⟨le_rfl, tf⟩, fun _ => ⟨tf, le_rfl⟩, fun t ht => ?_,
      fun _ _ => h.probe_leg hs hl hu⟩
    apply (h.start hs hl).leg hs hl hu _ (by rw [time_listen, time_listen]; exact ht.1)
    have g := h.listen_join hs hl hu
    apply g.trans
    apply Z.can.joins
    rcases le_total q.time t with et | et
    · exact (hc rfl).mono (mem_uIcc_of_le et ht.2)
    · exact g.symm.can.mono (by rw [time_listen, uIcc_comm]; exact mem_uIcc_of_le ht.1 et)

/-- We may always find an itinerary on any covering region. In particular,
in adjoint mode this gives an arc reaching a far time F past the horizon. -/
lemma itinerary : ∃ F, q.Itinerary s U R m F := by
  cases m with
  | forward =>
    exact ⟨0, h.itinerary_of hs hl hu (by simp) (by simp)⟩
  | adjoint =>
    have hd := (h.start hs hl).dry
    have hw := hu.inter covers_clear
    obtain ⟨F, he, hc, hg⟩ := (h.pass.launch.flying hs hl).away hs hd hw
      (h.listen_join hs hl hw)
    exact ⟨F, h.itinerary_of hs hl hu (fun _ => ⟨he, (hc.subset inter_subset_right).seg, hg⟩)
      (fun _ => hc)⟩

omit hu in
lemma clear_itinerary (hf : m = .adjoint → q.Far s F) :
    q.Itinerary s s.clear R m F := by
  apply h.itinerary_of hs hl covers_clear hf
  intro hm
  rw [inter_self]
  exact (hf hm).2.1

end Valid

omit [c.Ready] in section

lemma Itinerary.join (h : q.Itinerary s U R m F) (ht : t ∈ q.times m F) :
    q.z.Joins s.glass (U ∩ s.clear) (q.listen s t) := by
  simpa only [listen_time] using
    (h.listen _ h.time_mem).joins.symm.trans (h.listen _ ht).joins

lemma Itinerary.can (h : q.Itinerary s U R m F) (ht : t ∈ q.times m F) :
    q.z.can s.glass (U ∩ s.clear) t := by
  simpa only [time_listen] using (h.join ht).can

end

end Trip

omit [c.Ready] in
lemma Z.Joins.reaches (h : z.Joins s.glass s.clear w) :
    s.Reaches (z.time, z.phase) w.1 :=
  ⟨(h.subset clear_tube).can.seg, show (z.atTime s.glass w.time).1 = _ from
    congrArg Prod.fst h.lands⟩

/-! ### Phase gradients and label separation -/

omit [c.Ready] in section
open ER Veil

def Z.seed (G : Pt → Mat 4) (a : Axis) (x : Pt) : Z :=
  Z.ofPort G (Port.onAxis a x)

variable {a : Axis} {b : Beam}

lemma Z.time_seed : (seed G a x).time = x 0 := rfl

lemma Z.fire_seed : ((seed G a x).atTime G t).1 = a.fire G x t := rfl

lemma Z.seed_reg (ha : a.GoodAt G (x 0)) : CAt ⊤ (Z.seed G a) x := by
  have p : CAt ⊤ (Port.onAxis a) x :=
    (ha.pos_reg.bafter (show CAt ⊤ (fun y : Pt => y 0) x by unfold CAt; fun_prop) rfl).prodMk
      (by fun_prop)
  exact (Z.ofPort_reg (p := Port.onAxis a x) ha.metric.self_of_nhds).bafter p rfl

lemma dec_grad {f : Pt → Pt} (h : CAt ⊤ f x) :
    grad4 (fun y => f y 0) x = jac f x 0 :=
  funext fun _ => pd_apply _ (h.differentiableAt (by simp)) 0

lemma beam_grad (h : b.a.Decodes G b.dec x t) :
    grad4 b.phase (b.a.fire G x t) = -((Z.seed G b.a x).atTime G t).q G :=
  (dec_grad h.smooth).trans h.jac

lemma Trip.ProbeOK.k {q : Trip} {i : Bool} (h : q.ProbeOK s R m i) :
    q.k s i = -(q.probe s i q.time).q s.glass := by
  rw [Trip.k, Port.q, ang_of_mem h.shell]
  rfl

end

lemma ray_oblique (hs : s.Good)
    (hz : z.2 ≠ 0) (hw : w.2 ≠ 0) (hzx : z.1 = x) (hwx : w.1 = x) (hx : x ∈ s.clear)
    (hne : z.label s ≠ w.label s) :
    (s.glass x).inv.bil (z.q s.glass) (w.q s.glass) ≠ 0 := by
  subst x
  intro h
  rw [Z.q, Z.q, hwx] at h
  obtain ⟨r, hr, he⟩ := mom_same_dir (clear_temporal hx).temporal hz hw h
  have e : w = z.stretch r := Prod.ext hwx he
  apply hne
  rw [e, Z.label, Z.label, Z.phase_stretch, Z.time_stretch]
  exact (hs.airLabel_dil (by rw [Z.event_phase]; exact clear_tube hx) hz hr).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
