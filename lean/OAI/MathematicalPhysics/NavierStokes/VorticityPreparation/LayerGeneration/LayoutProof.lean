module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.Venue.Anchor
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-! # Realizing the rigging

The schedule of Anchor manages both price and clearance
instant by instant, from release until replay starts. Tracking
its clocks (Journey) controls transitions, and it also fits
the rest of the motion (Tour). Given the purification we can
now record all of this as a rigging with a resonant hold.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Layout

open Set Filter Metric VortexLayer VortexWinding
open scoped Real Topology ContDiff FastVector

open LocalizedVorticity.Lens Unroll

/-! ## Ledger

Choose motions and clocks, including placements `C` for the full motion:
from a reference world at which `U` is at native depth and placement.
-/

structure Ledger (v : Venue) where
  pur : Motion
  sail : Motion
  C : Motion
  Θ : ℝ → ℝ
  J : ℝ → Pose
  R : ℝ → ℝ
  g : ℝ
  b : ℝ

namespace Ledger
open Venue
variable {v : Venue}

section
variable (l : Ledger v)

abbrev rig : Rigging where
  n := v.toNeedle
  port := v.port
  q := v.q
  R := l.R
  Rw := red l.J
  W := white l.J
  j := joinTime
  j' := v.leave
  g := l.g
  b := l.b
  pur := l.pur
  sail := l.sail
  globe := v.globe l.pur l.sail
  Θ := l.Θ
  row t := l.C t ∘ v.U.place
  bind := v.bind
  wind := v.transfer
  wingWarm := v.wing.warm
  specBase := v.spec
  pilotBase := v.pilot
  specF t := l.C t ∘ v.stow
  pilotF t := l.C t ∘ v.hang
  span := v.span

theorem insertion : l.rig.Insertion where
  roomsT b _ hx := hot_one (v.warm b hx)
  roomsU b _ hx := hot_one (v.warm b hx)
  peri := v.bind_per
  maps := v.bind_maps
  coarse := v.bind_coarse
  fine := v.bind_fine
  bind _ hx := hot_one (v.bind_heart hx).1
  room b _ hx := v.bind_room b hx
  wing _ hx := v.wing_hot hx
  wing_room b _ hx := v.wing_room b hx

theorem exit (e : ∀ x ∈ v.U.dom,
    l.C release (v.U.place x) = v.dock 1 (v.roll v.U.d v.portCount (v.U.place x))) :
    l.rig.Exit where
  maps := v.transfer_maps
  horizontal _ hx := v.transfer_horizontal hx
  room b _ hx := v.transfer_room b hx
  jet k x hx := by rw [vertScale_zoom]; exact v.transfer_jet k x hx
  place x hx := (e x hx).trans (v.transfer_place hx)
  turn := by rw [Rigging.turn]; bill []
  per_step := v.per_step
  peri := v.peri
  frequency := by bill []
  marked k b _ hx j close := (v.transfer_mark b hx j close).high k

end

structure Runs (l : Ledger v) : Prop where
  itinerary : v.Schedule l.J
  logbook : v.Tuned l.J l.R l.g l.b
  sea : v.Sea l.pur l.sail l.C
  position (t : ℝ) (ht : t ∈ Icc release v.s) : l.C t = (l.J t).f
  coarse : l.rig.Coarse

theorem runs {pur : Motion} (hp : Purification v.p v.booth pur) :
    ∃ l : Ledger v, l.pur = pur ∧ l.Runs := by
  obtain ⟨J, s⟩ := v.schedule
  obtain ⟨R, g, b, t⟩ := s.tune (by bill []) rfl
  obtain ⟨sail, C, sea, pos⟩ := canvas s.toJourney hp v.park rfl
  obtain ⟨Θ, c, m, r, late, bound⟩ := sea.coarse s.toJourney pos
  exact ⟨⟨pur, sail, C, Θ, J, R, g, b⟩, rfl, s, t, sea, pos,
    sea.per, sea.velocity, c.continuousOn, m.monotoneOn _, r, late,
    fun u w hu uw hw => bound u w hu uw hw⟩

namespace Runs
variable {l : Ledger v} (h : l.Runs)
include h

theorem launched : l.C release = v.stored.f := by
  rw [h.position _ ⟨le_rfl, v.until_s⟩, h.itinerary.left le_rfl]

theorem moored : l.C v.s = v.park 1 := by
  rw [h.position _ ⟨v.until_s, le_rfl⟩, h.itinerary.right le_rfl]; rfl

theorem held {t} (ht : t ∈ v.hold) : l.C t = v.peak.f := by
  rw [h.position _ (v.joint_sub (v.hold_sub ht)), h.itinerary.hold ht]

theorem held_spec {t} (ht : t ∈ v.hold) {x} (hx : x ∈ v.spec.dom) :
    l.C t (v.stow x) = v.finale (v.spec.model x) := by
  rw [h.held ht, v.peak_spec hx]

theorem held_data {t} (ht : t ∈ v.hold) {x} (hx : x ∈ v.U.dom) :
    l.C t (v.U.place x) = v.finale (v.seed x) := by
  rw [h.held ht, v.peak_data hx]

private theorem off {t} (ht : t ∈ Icc release v.s) (out : t ∉ v.joint) :
    v.Safe (v.p.tierBudget 98050) 1 ⟨l.C t, l.R t, white l.J t⟩ := by
  rw [h.position t ht, h.logbook.link.left ht.2]
  exact v.safe_apart (h.itinerary.off out)

private theorem afloat {t} (ht : t ∈ Icc release v.s) :
    v.Safe (v.p.tierBudget 98050) v.q ⟨l.C t, l.R t, white l.J t⟩ := by
  by_cases hj : t ∈ v.joint
  · rw [h.position t ht, h.logbook.link.left ht.2]
    exact (v.safe_together (h.itinerary.joint hj)).1
  exact (h.off ht hj).relax

/-! ### Clocks and clearance -/

private theorem cap {t} (ht : t ≤ v.s) :
    l.R t ≤ v.p.tierBudget 98200 * v.port.Sc := by
  rw [h.logbook.link.left ht]
  bill [h.itinerary.peak t]

theorem timing : l.rig.Timing := by
  have store : Within v.p.geo (white l.J release) v.p.Rt₀ := by
    rw [white, h.itinerary.w.left _ le_rfl]
    bill []
  exact {
    timeline := ⟨approach, v.joint_time, h.logbook.past, h.logbook.gb, h.logbook.bs⟩
    fast := h.logbook.first
    early := h.logbook.early
    late := h.logbook.late
    q := by bill []
    release_depth := by
      change Within _ (l.R release) _
      rw [h.logbook.link.left v.until_s, red, h.itinerary.r.left _ le_rfl]
      bill []
    fast_depth := fun t ht => ⟨(h.logbook.before ht.2).trans
      (by bill [h.logbook.dial.ge t]), (h.cap (ht.2.trans h.logbook.gs)).trans (by bill [])⟩
    b_depth := by bill [h.logbook.at_b]
    s_depth := h.logbook.at_s
    wing_R := fun _ ht => (h.logbook.link.left ht).symm
    wing_park := fun _ ht => h.itinerary.r.right _ ht
    storage := fun _ ht => (h.itinerary.w.left _ ht).trans (h.itinerary.w.left _ le_rfl).symm
    tune_storage := store
    cap_storage := fun t => (h.itinerary.below t).trans_eq (h.itinerary.w.left _ le_rfl).symm
    spec_mono := h.itinerary.approach
    joint_depth := fun t ht => ⟨h.itinerary.band ht, by
      bill [(v.safe_together (h.itinerary.joint ht)).2, h.itinerary.w.ge t,
        h.logbook.link.left (v.joint_sub ht).2]⟩
    gain := h.itinerary.gain (by bill [])
    spec_park := fun _ ht => h.itinerary.parked ht }

private theorem early : Icc release l.g ⊆ Icc release v.s :=
  Icc_subset_Icc_right h.logbook.gs

theorem safety : l.rig.Safe where
  spectator _ ht _ hx _ hy := le_trans (by bill []) ((h.afloat (h.early ht)).gap hx hy)
  away _ ht out _ hx _ hy := le_trans (by bill []) ((h.off (h.early ht) out).gap hx hy)
  pilot _ ht :=
    have a := h.afloat (h.early ht)
    ⟨fun _ hx _ hy => le_trans (by bill []) (a.pilotU hx hy),
     fun _ hx _ hy => le_trans (by bill []) (a.pilotS hx hy)⟩
  parked := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := v.pilot_cover hy
    have hx' : x ∈ v.pilot.dom := v.pilot_body.hot_inside (subset_tsupport _
      (by show v.pilot.hot x ≠ 0; exact ne_zero_of_eq_one hx))
    exact ⟨x, hx, by
      change l.C release _ = _
      rw [h.launched]
      exact v.berthed_pilot v.storage_short hx'⟩
  wing _ hx := v.wing_clear hx

theorem replay {t} (ht : v.s ≤ t) :
    EqOn (l.C t ∘ v.U.place ∘ v.bind) (v.replay t) v.T.dom :=
  fun x hx => by
    rw [Function.comp_apply, Function.comp_apply, h.sea.replays ht, h.moored, v.parked.replay x hx]
    rfl

theorem relates : l.rig.n.Relates l.rig.pre l.rig.plan :=
  ⟨h.sea.pre, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   fun _ ht => h.logbook.link.right ht.1, fun _ ht => h.replay ht.1⟩

/-! ### Decks

Each deck requires the *price* of chart `B` placed at world `f`,
then in position `C` through a given interval, depth tracked by
a single clock `R`. Other obligations (volume, periodization,
transport) don't require such a stage-by-stage analysis.

We use a common clock on `T`, `U`, and the wing, until parked.
During replay `T` follows the input estimate, `U` is no longer
needed, and all other charts enjoy a parked estimate. For
the spectator we also go back to the initial time.
-/

private theorem deck {B : Flat} {f R I}
    (b : Body v.p B)
    (g : Motion) (world : EqOn f (g 1 ∘ B.place) B.dom)
    (size : ∀ x ∈ B.dom, ‖f x‖ ≤ v.p.tierBudget 60000)
    (clock : Clocked R v.p.geo I)
    (depth : ∀ t ∈ I, B.r ≤ R t)
    (price : ∀ t ∈ I, Price (l.C t ∘ f) B.dom (R t) (v.p.tierBudget 110500)) :
    l.rig.Deck B (B.chart R (fun t => l.C t ∘ f)) I := by
  have near t x (hx : x ∈ B.dom) : ‖l.C t (f x)‖ ≤ v.p.seat := by
    apply h.sea.near (u := v.s)
    rw [h.moored]
    apply le_trans (norm_le_norm_sub_add _ (f x))
    bill [v.parked.free.cost.disp 1 (f x), size x hx]
  have c := b.shape.chart clock.one clock.smooth.continuous.continuousOn
    ((g.freeze 1).trans l.C)
    (F := fun t => l.C t ∘ f) (fun t _ hx => congrArg (l.C t) (world hx))
  exact {
    dom := rfl
    period := rfl
    size := by bill [b.size]
    one := b.one
    depth := depth
    clock := clock
    chart := chart_bound_of_rate c (by bill []) (by bill [])
      (fun t ht => (price t ht).rate)
      (fun t _ x hx => (near t x hx).trans (by bill []))
    fits := ⟨c, by bill [], fun t _ x hx => (near t x hx).trans (by bill [])⟩
    near := fun t _ => near t
    transport := fun u t _ _ x hx => h.sea.transport (near u x hx) t
    across := fun t ht x hx y hy => by
      rw [Chart.L, Chart.L, ax_eq, ← dist_eq_norm_sub]
      exact ((price t ht).mono (by bill [])).across x y hx hy
    hot_range := b.hot_range
    hot_per := b.hot_periodic
    interior := b.interior ..
    hot_jet := b.hot_jet }

private theorem parked {s : Set R3} {f : Placement} {D : ℝ → ℝ}
    (hs : IsOpen s)
    (stops : ∀ t, v.s ≤ t → D t = D v.s)
    (far : ∀ x ∈ s, v.p.tierBudget 31000 ≤ ‖v.park 1 (f x)‖)
    (price : ∀ t ∈ Icc release v.s, Price (l.C t ∘ f) s (D t) (v.p.tierBudget 98050)) :
    ∀ t ∈ Icc release v.f, Price (l.C t ∘ f) s (D t) (v.p.tierBudget 110500) := by
  intro t ht
  rcases le_total t v.s with ts | st
  · exact (price t ⟨ht.1, ts⟩).mono (by bill [])
  rw [stops t st, show l.C t ∘ f = v.M t ∘ l.C v.s ∘ f from
    funext fun x => h.sea.replays st (f x)]
  exact (v.parked_price hs ((price _ ⟨v.until_s, le_rfl⟩).mono (by bill []))
    (by rw [h.moored]; exact far) ⟨st, ht.2⟩).mono (by bill [])

theorem deckU : l.rig.Deck v.U l.rig.U (Icc release v.s) :=
  h.deck v.bodyU Motion.refl (fun _ _ => rfl)
    (fun _ hx => by bill [v.native_size hx])
    h.logbook.dial.into
    (fun t ht => (h.logbook.red_depth h.itinerary t).trans_eq (h.logbook.link.left ht.2).symm)
    (fun _ ht => (h.afloat ht).data.1.mono (by bill []))

theorem deckT : l.rig.Deck v.T l.rig.T (Icc release v.f) := by
  refine h.deck (R := l.R) (f := v.U.place ∘ v.bind) v.bodyT
    ((rollPlain v.t.M v.t.L v.is).dilate v.d0)
    (fun _ hx => v.bind_place hx) ?_ h.logbook.dial.into (fun t _ => h.logbook.floor t) ?_
  · exact fun _ hx => le_trans (v.native_size (v.bind_mapsTo hx)) (by bill [])
  intro t ht
  rcases le_total t v.s with ts | st
  · exact (h.afloat ⟨ht.1, ts⟩).data.2.mono (by bill [])
  rw [h.logbook.link.right st]
  exact ((v.replay_price ⟨st, ht.2⟩).congr v.shapeT.open_dom (h.replay st)).mono (by bill [])

theorem deckWing : l.rig.Deck l.rig.wingBase l.rig.wing (Icc release v.f) := by
  refine h.deck (R := red l.J) (f := v.U.place) v.wing_body Motion.refl (fun _ _ => rfl)
    (fun _ hx => by bill [v.native_size (v.wing_dom hx)])
    h.itinerary.r.into (fun t _ => h.logbook.red_depth h.itinerary t)
    (h.parked v.wing_body.shape.open_dom
      (fun _ ht => (h.itinerary.r.right _ ht).trans (h.itinerary.r.right _ le_rfl).symm)
      v.parked.far ?_)
  intro t ht
  rw [← h.logbook.link.left ht.2]
  exact (h.afloat ht).data.1.sub v.wing_dom

theorem deckPilot : l.rig.Deck v.pilot l.rig.pilot (Icc release v.f) :=
  h.deck (f := v.hang) v.pilot_body (Motion.translate v.pilotCenter) (fun _ _ => add_comm ..)
    (fun _ hx => by bill [v.hang_size hx])
    (Dial.into (a := 0) (b := 0) (.const le_rfl)) (fun _ _ => le_rfl)
    (h.parked v.pilot_body.shape.open_dom (fun _ _ => rfl)
      (fun _ hx => by rw [v.parked.free.fixed (by bill [v.hang_size hx])]; bill [v.hang_size hx])
      (fun _ ht => (h.afloat ht).pilot))

/-! ### Spectator through purification -/

/-- The tether acts from release back into purification time,
exactly on all spectator positions (stored in the exterior). -/
private theorem storage :
    ∃ U, (v.booth.budget (v.p.tierBudget 45000)).Tether start release U ∧
      ∀ t, t ≤ release → EqOn (l.C t ∘ v.stow) (U t ∘ l.C release ∘ v.stow) v.spec.dom := by
  obtain ⟨U, m, e⟩ := h.sea.purification.tether
  refine ⟨U, m, fun t ht x hx => ?_⟩
  have gap : v.p.tierBudget 45000 < ‖l.C release (v.stow x)‖ := by
    rw [h.launched]
    exact v.berthed_stored v.storage_short hx
  have out := mem_closedBall_zero_iff.not.mpr gap.not_ge
  have fixed : v.total l.pur l.sail release (l.C release (v.stow x)) =
      l.C release (v.stow x) := by
    rw [h.sea.purge le_rfl, e _ _ out, m.rest _ (by simp), id_eq]
  simp only [Function.comp_apply]
  rw [← h.sea.move release t]
  nth_rw 1 [← fixed]
  rw [Motion.symm_apply_apply, h.sea.purge ht, e _ _ out]

private theorem depot {x} (hx : x ∈ v.spec.dom) :
    dist (l.C release (v.stow x)) v.depot ≤ v.p.tierBudget 34000 := by
  rw [h.launched]
  exact (v.berthed_depot v.storage_short hx).trans (by bill [])

private theorem store_size {x} (hx : x ∈ v.spec.dom) {t} (ht : t ≤ release) :
    |‖l.C t (v.stow x)‖ - v.p.storage| ≤ v.p.tierBudget 36000 := by
  obtain ⟨U, m, e⟩ := h.storage
  have g := (abs_norm_sub_norm_le _ _).trans (le_trans (dist_eq_norm_sub _ _).symm.le (h.depot hx))
  rw [v.depot_norm] at g
  rw [show l.C t (v.stow x) = _ from e t ht hx]
  simp only [Function.comp_apply]
  apply (abs_sub_le _ ‖l.C release (v.stow x)‖ _).trans
  bill [m.pose t (l.C release (v.stow x)), g]

theorem deckSpec : l.rig.Deck v.spec l.rig.spec (Icc start v.f) := by
  have P := h.parked v.spec_body.shape.open_dom
    (fun _ ht => (h.itinerary.w.right _ ht).trans (h.itinerary.w.right _ le_rfl).symm)
    (fun _ hx => by rw [v.parked.free.fixed (by bill [v.stow_size hx])]; bill [v.stow_size hx])
    (fun _ ht => (h.afloat ht).spec)
  refine h.deck (R := white l.J) (f := v.stow) v.spec_body (Motion.translate v.depot)
    (fun _ _ => add_comm ..)
    (fun _ hx => by bill [v.stow_size hx]) h.itinerary.w.into (fun t _ => h.itinerary.w.ge t) ?_
  intro t ht
  rcases le_total release t with rt | tr
  · exact P t ⟨rt, ht.2⟩
  obtain ⟨U, b, e⟩ := h.storage
  have cost := Cost.of_bound (show U.Bound v.booth.P from b.bound)
  rw [show white l.J t = white l.J release from
    (h.itinerary.w.left _ tr).trans (h.itinerary.w.left _ le_rfl).symm]
  exact (((h.afloat ⟨le_rfl, v.until_s⟩).spec.post cost t).mono
    (by bill [])).congr v.spec_body.shape.open_dom (e t tr)

/-! ### Packing rigging -/

theorem plan : l.rig.plan.OK l.rig.p := by
  have sub : l.rig.plan.deep ⊆ Icc release v.f := Icc_subset_Icc_left v.until_s
  have begin : start ≤ release := by norm_num [start, release]
  refine {
    timeline := ⟨begin.trans h.logbook.after, h.logbook.gs, v.replay_time, v.ok.end_time⟩
    depth := ⟨fun t _ => h.logbook.dial.ge t, h.logbook.dial.smooth,
      fun t _ => h.logbook.dial.rate t trivial⟩
    anti := h.logbook.anti.mono Icc_subset_Ici_self
    at_g := ?_
    at_s := ?_
    at_f := ?_
    chart := h.deckT.chart.of_subset sub
    sub := fun x hx => h.deckT.hot x (lt_of_lt_of_le (by norm_num) (show 0.99 ≤ _ from hx))
    size := fun t ht x hx => (h.deckT.near t (sub ht) x hx).trans (by bill [])
    motion := ?_ }
  · change Within _ (l.R l.g) _; bill [h.logbook.at_g]
  · change Within _ (l.R v.s) _; bill [h.logbook.at_s]
  · change Within _ (l.R v.f) _; bill [h.logbook.at_f]
  · intro t ht x hx
    have k := l.rig.globe.hasDerivAt t (l.rig.globe.symm t (l.rig.T.F t x))
    rw [l.rig.globe.apply_symm_apply, h.coarse.velocity] at k
    exact k.hasDerivWithinAt.congr_of_mem (fun s hs => h.deckT.transport t s
      (sub ht) (sub hs) x hx) ht

theorem ok : l.rig.OK where
  needle := v.ok
  lengthShort := v.short_L
  aperture := v.aperture
  purification := h.sea.purification
  sail := h.sea.sails
  plan := h.plan
  relates := h.relates
  port := v.port_law.1
  timing := h.timing
  coarse := h.coarse
  chartT := h.deckT
  chartU := h.deckU
  chartWing := h.deckWing
  chartPilot := h.deckPilot
  chartSpec := h.deckSpec
  spec_base := rfl
  safe := h.safety
  depot x hx := by
    obtain ⟨U, m, k⟩ := h.storage
    rw [show l.rig.spec.F start x = U start (l.C release (v.stow x)) from
      k _ (by norm_num [start, release]) hx, m.rest _ (by simp)]
    exact h.depot hx
  stored _ ht _ hx := h.store_size hx ht.2
  insertion := l.insertion
  exit := l.exit fun _ hx => by rw [h.launched]; exact v.berthed_data v.storage_short hx

theorem times {w : Resonance} (left : w.left = v.pivot) (right : w.right = v.ringOut) :
    w.Times l.rig := by
  have sub : v.joint ⊆ Icc start v.f :=
    v.joint_sub.trans (Icc_subset_Icc (by norm_num [start, release]) v.replay_time)
  exact {
    left := by
      rw [left, show v.pivot - l.rig.j = v.burst from add_sub_cancel_left ..]
      exact ⟨by bill [], le_rfl⟩
    right := by
      rw [right, show l.rig.j' - v.ringOut = v.burst from add_sub_cancel_left ..]
      exact ⟨by bill [], le_rfl⟩
    duration := by rw [right, left]; exact add_sub_cancel_left ..
    u := chart_bound_of_rate (h.deckU.chart.toIsChart.of_subset v.joint_sub)
      (by bill []) (by bill [])
      (fun _ ht => (h.afloat (v.joint_sub ht)).data.1.rate)
      (fun t ht x hx => (h.deckU.near t (v.joint_sub ht) x hx).trans (by bill []))
    spec := chart_bound_of_rate (h.deckSpec.chart.toIsChart.of_subset sub) (by bill []) (by bill [])
      (fun _ ht => (h.afloat (v.joint_sub ht)).spec.rate)
      (fun t ht x hx => (h.deckSpec.near t (sub ht) x hx).trans (by bill []))
    depth := fun _ ht => h.cap (v.joint_sub ht).2
    gap := fun _ ht _ hx _ hy => le_trans (by bill []) ((h.afloat (v.joint_sub ht)).gap hx hy) }

end Runs
end Ledger

/-! ## A resonant hold; layout geometry result

The common cylinder, at full duet depth and resized, is precisely
where the signed area interaction will take place. Tune units so
that this calculation:

* works in a large box,
* uses a single harmonic (an integer number of oscillations),
* sees a Euclidean metric up to negligible error.

The two strands are described in these same units.

-/

open Resonance

/-! ### Closeness to an isometry -/

theorem near_frame (p : TierBudgets) {J : R3 → Mat 3 3} {x}
    (det : ∀ᶠ y in 𝓝 x, (J y).det = 1)
    (near : ∃ O : Mat 3 3, (∀ v, ‖O v‖ = ‖v‖) ∧ ‖J x - O‖ ≤ (p.tierBudget 10000)⁻¹)
    (rate : Rate J x 1 (p.tierBudget 10000)⁻¹) :
    JetBoundAt 2 2 1 J x (p.tierBudget 100) ∧
    JetBoundAt 2 2 1 (fun y => (J y).inverse) x (p.tierBudget 100) ∧
    JetBoundAt 2 2 1 (fun y => J y - transp (J y).inverse) x (p.tierBudget 9000)⁻¹ := by
  obtain ⟨O, hO, h⟩ := near
  have no : ‖O‖ ≤ 1 := O.opNorm_le_bound zero_le_one fun v => by simp [hO]
  have s : JetBoundAt 2 2 1 (fun y => J y - O) x (p.tierBudget 9800)⁻¹ :=
    ((rate.sub (Rate.const O one_pos)).jet 2).weaken (by bill [h])
  have f : JetBoundAt 2 2 1 J x 4 :=
    (rate.jet 2).weaken (by bill [no, h, norm_le_norm_sub_add (J x) O])
  have g : JetBoundAt 2 2 1 (fun y => (J y).inverse) x (p.tierBudget 100) :=
    (f.adjug3.weaken (by bill [])).congr (det.mono fun _ => inverse_eq_adjug_of_det)
  refine ⟨f.weaken (by bill []), g, ?_⟩
  refine ((s.add (((JetBoundAt.const (transp O)).mul s).mul g).mat_transp).weaken ?_).congr ?_
  · rw [norm_transp]
    bill [no]
  · filter_upwards [det] with y hy
    rw [mul_sub, transp_mul_of_isometry hO, sub_mul, one_mul, mul_assoc,
      mat_mul_inverse (hy ▸ one_ne_zero), mul_one, ← transpCLM_apply (_ - _), map_sub]
    simp

/-! ### The resonant scales -/

namespace Venue
variable (v : Venue)

def γ := v.contraction v.duet * v.ε

/-- Units from the model of the common cylinder. -/
def η := 2 * π * v.ε
def ζ := v.γ / (2 * π * v.q ^ 2)

def fromBox := diag v.ε v.η v.ζ
def toBox := diag v.ε⁻¹ v.η⁻¹ v.ζ⁻¹

/-- Relative slope units. -/
def angle := diag (v.ζ / v.ε) (v.ζ / v.η) 0

attribute [local trop_rule] γ.eq_1 η.eq_1 ζ.eq_1

abbrev resonance : Resonance where
  left := v.pivot
  right := v.ringOut
  c := v.hallChart
  a₀ := (v.hall.w * v.ε)⁻¹
  a₁ := (v.hall.w * v.η)⁻¹
  a₂ := v.ζ⁻¹
  τ := v.extent * v.γ
  wire := v.toBox ∘ v.seed
  b₀ := v.contraction v.common / v.U.w / v.ε
  b₁ := v.contraction v.common / v.U.w / v.η
  speed := (v.depthAfter v.common) ^ 2 / v.ζ / (v.q * v.port.Sc ^ 2)
  g x := hor (v.angle (slope (v.mountMap v.common) (v.d v.common) (v.U.model x)))

@[local trop_rule] theorem pi_est : Tropical.Trop.Trigger π (3 < π ∧ π < 4) :=
  ⟨Real.pi_gt_three, Real.pi_lt_four⟩

theorem units (l : Ledger v) : v.resonance.Units l.rig := by
  constructor
  case tunes =>
    obtain ⟨k, h⟩ := v.widthChoice.choose_spec.2
    refine ⟨k, ?_⟩
    change v.ζ⁻¹ * v.hall.per = _
    bill [show v.q ^ 2 / v.γ = k from h]
  all_goals bill []

theorem hall_coord (x) : v.hall.model (v.resonance.label x) = v.fromBox x := by
  ext i
  fin_cases i <;>
    simp [label, Flat.model, fromBox, hall_r, mul_assoc,
      show v.hall.w ≠ 0 by bill []]

theorem box_coord (x) : v.fromBox (v.toBox x) = x := by
  ext i
  fin_cases i <;> simp [fromBox, toBox,
    show v.ε ≠ 0 by bill [], show v.η ≠ 0 by bill [], show v.ζ ≠ 0 by bill []]

theorem box_dom (x) : x ∈ v.resonance.dom ↔ v.fromBox x ∈ v.w.zone := by
  rw [← v.hall_coord]
  rfl

theorem box_F (x) : v.resonance.F x = v.finale (v.fromBox x) := by
  rw [← v.hall_coord]
  rfl

theorem placement {l : Ledger v} (h : l.Runs) : v.resonance.Placement l.rig where
  fits := v.hall_fits
  same_period := rfl
  box x h₀ h₁ := (v.box_dom x).mpr (v.core (by
    unfold fromBox
    constructor
    · rw [diag_0, abs_mul]; bill [h₀]
    · rw [diag_1, abs_mul]; bill [h₁]))
  wave x h₀ h₁ := by
    have e : v.spec.model (v.resonance.label x) = v.fromBox x := v.hall_coord x
    apply v.spec_hot
    · rw [e, fromBox, diag_0]; bill [h₀.1, h₀.2]
    · rw [e, fromBox, diag_1, abs_mul]; bill [h₁]
  spec := v.spec_dom
  same _ ht _ hx := h.held_spec ht hx

/-! ### The data strand in these coordinates -/

private theorem speed (l : Ledger v) :
    v.resonance.speed * l.rig.Q = (v.depthAfter v.common) ^ 2 / v.ζ := by
  rw [Rigging.Q]
  bill []

/-- Frame calculation at change of units: transverse coefficients and
departure of the last column from vertical, after normalizing by speed. -/
private theorem rescale (a b c w s z : ℝ) (hz : z ≠ 0)
    (g u : R3) (hg : g 2 = 0) :
    diag a⁻¹ b⁻¹ z⁻¹
      (zoom (c * w⁻¹) s u + (s * u 2) • g) =
    !₂[c / w / a * u 0, c / w / b * u 1, (0 : ℝ)] +
    (s / z * u 2) • put (hor (diag (z / a) (z / b) 0 g)) 1 := by
  have h (r i j k : ℝ) :
      r⁻¹ * (c * w⁻¹ * i + s * k * j) =
      c / w / r * i + s / z * k * (z / r * j) := by
    field_simp
  ext i; fin_cases i
  · exact h a (u 0) (g 0) (u 2)
  · exact h b (u 1) (g 1) (u 2)
  · simp [hg]; ring

theorem wire {l : Ledger v} (h : l.Runs) : v.resonance.Wire l.rig where
  smooth := v.toBox.contDiff.comp ((v.mount_profile v.common_short).smooth.comp v.U.model.contDiff)
  core x hx := by
    have c : v.seed x ∈ _ := v.mount_tiny _ hx
    constructor
    · change |diag _ _ _ (v.seed x) 0| ≤ _
      rw [diag_0, abs_mul]; bill [c.1]
    · change |diag _ _ _ (v.seed x) 1| ≤ _
      rw [diag_1, abs_mul]; bill [c.2]
  place _ ht x hx := by
    rw [Function.comp_apply, v.box_F,
      show v.fromBox (v.resonance.wire x) = _ from v.box_coord (v.seed x)]
    exact h.held_data ht hx
  jac x hx u := by
    have g := (v.mount_profile v.common_short).toProfileBase
    have d := v.toBox.hasFDerivAt.comp x ((g.diff _).hasFDerivAt.comp x v.U.model.hasFDerivAt)
    rw [show fderiv ℝ v.resonance.wire x = _ from d.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, g.jac _ hx, v.speed]
    rw [Flat.model, zoom_zoom, third_zoom, ← mul_assoc _ _ (u 2),
      show _ * v.U.r ^ 2 = (v.depthAfter v.common) ^ 2 by bill []]
    exact rescale _ _ _ _ _ _ (by bill []) _ _ (g.slope_vert _)
  slope x _ := by
    rw [v.speed]
    let a := (v.depthAfter v.common) ^ 2 / v.ζ
    have i₀ : Rate (fun z : ℝ => z / a) 0 1 a⁻¹ := by
      simp only [div_eq_mul_inv, mul_comm _ a⁻¹]
      exact ((Rate.id _ zero_lt_one).smul a⁻¹).weaken (by bill [])
    have line := v.line_input x (r := a⁻¹) (by bill [])
    rw [show (0 : ℝ) = 0 / a by simp] at line
    have i := i₀.post line
    have j := (((v.mount_profile v.common_short).rate _).jac 1).comp'
      (i.c 1) ((i.high 1).trans (by bill []))
    have t := ((j.clm_apply (.const ez)).const_smul (v.d v.common ^ 2)⁻¹).sub (.const ez)
    exact ((t.map v.angle).map hor).weaken (by unfold angle; bill [norm_hor_le_one])

/-! ### The frame -/

theorem domain_open : IsOpen v.resonance.dom :=
  v.hall_fits.dom_open.preimage v.resonance.label.continuous

private theorem J_det_formula (w : Resonance) (h : IsChart w.c univ) {x} (hx : x ∈ w.dom) :
    (w.J x).det = w.τ⁻¹ ^ 3 * (w.a₀⁻¹ * w.a₁⁻¹ * w.a₂⁻¹) := by
  have d : DifferentiableAt ℝ (w.c.F 0) (w.label x) :=
    h.smooth.diff (by simp) ⟨trivial, hx⟩
  rw [J, mat_det_smul, show w.F = w.c.F 0 ∘ w.label from rfl,
    det_fderiv_comp d w.label.differentiableAt, w.label.fderiv,
    h.vol _ trivial _ hx, one_mul, label, diag_det]

theorem J_det {x} (hx : x ∈ v.resonance.dom) : (v.resonance.J x).det = 1 := by
  rw [J_det_formula _ v.hall_fits.toIsChart hx]
  bill []

private theorem meridian_factor (z) :
    zoom (v.contraction v.duet) (v.q ^ 2) (v.fromBox z) = v.γ • meridian z := by
  have a : v.contraction v.duet * v.η = v.γ * (2 * π) := by bill []
  have b : v.q ^ 2 * v.ζ = v.γ * (2 * π)⁻¹ := by bill []
  ext i; fin_cases i <;> simp [meridian, fromBox, ← mul_assoc, a, b]
  exact Or.inl rfl

/-- Applied to resonant units and scaled back, the frame amounts to
the circular-placement frame plus a single slope. -/
theorem J_apply {x} (hx : x ∈ v.resonance.dom) (z) :
    v.resonance.J x z =
      fderiv ℝ volumeCoordinates (v.mountMap v.duet (v.fromBox x))
        (meridian z + (meridian z 2) • slope (v.mountMap v.duet) v.q (v.fromBox x)) := by
  have g := (v.mount_profile v.duet_short).toProfileBase
  have h := (v.box_dom x).mp hx
  have d := (v.purse.rate _ (g.image h)).diff.hasFDerivAt.comp x
    ((g.diff _).hasFDerivAt.comp x v.fromBox.hasFDerivAt)
  have e : v.q ^ 2 * v.fromBox z 2 = v.γ * meridian z 2 :=
    by simpa using congrArg (fun x : R3 => x 2) (v.meridian_factor z)
  rw [J, funext v.box_F, show fderiv ℝ (fun y => v.finale (v.fromBox y)) x = _
    from (d.const_smul v.extent).fderiv,
    smul_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    g.jac _ h, v.meridian_factor, e, mul_smul, ← smul_add, map_smul, smul_smul, smul_smul,
    show v.resonance.τ⁻¹ * v.extent * v.γ = 1 by bill [], one_smul]

theorem J_near {x} (hx : x ∈ v.resonance.dom) :
    ∃ O : Mat 3 3, (∀ u, ‖O u‖ = ‖u‖) ∧ ‖v.resonance.J x - O‖ ≤ (v.p.tierBudget 10000)⁻¹ := by
  let y := v.mountMap v.duet (v.fromBox x)
  have h := (v.box_dom x).mp hx
  have hy : y ∈ region := v.zone (v.mount_maps _ h)
  let z := y - y 1 • unitVec 1
  have hz : z ∈ region := by simpa [region, ctube, z] using hy.1
  have dy : dist y z ≤ 10 * v.shrink := by
    simpa [dist_eq_norm_sub, z, norm_smul] using (v.mount_tiny _ h).2
  have lip : ‖fderiv ℝ volumeCoordinates y -
    fderiv ℝ volumeCoordinates z‖ ≤ (v.p.tierBudget 31800)⁻¹ := by
    rw [← dist_eq_norm_sub]
    bill [v.purse.lip_jac hy hz, v.purse.lip hy hz, dy]
  refine ⟨(fderiv ℝ volumeCoordinates z).comp meridian, meridian_isometry (by simp [z]), ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by bill [])
  intro u
  rw [sub_apply, v.J_apply hx, ContinuousLinearMap.comp_apply, map_add,
    add_sub_right_comm, ← sub_apply]
  refine (norm_add_le ..).trans ((add_le_add (ContinuousLinearMap.le_opNorm ..)
    (ContinuousLinearMap.le_opNorm ..)).trans ?_)
  rw [norm_smul]
  bill [lip, meridian.le_opNorm u, abs_entry (meridian u) 2, (v.purse.rate _ hy).jac_norm,
    v.mount_slope v.duet_short h, show ‖meridian‖ ≤ 32 by unfold meridian; bill []]

/-- In resonant coordinates, the frame varies slowly because these
are units much finer than the axes at this depth. -/
theorem F_rate {x} (hx : x ∈ v.resonance.dom) :
    Rate v.resonance.F x (v.q / v.p.tierBudget 33000) (v.p.tierBudget 32500) := by
  have g := (v.mount_profile v.duet_short).toProfileBase
  have h := (v.box_dom x).mp hx
  let L := diag 1 (2 * π) 1
  have e (y) : v.fromBox y = v.fromBox x + zoom v.ε v.ζ (L (y + -x)) := by
    have e (z) : zoom v.ε v.ζ (L z) = v.fromBox z := by
      ext i; fin_cases i <;> simp [L, fromBox, η]; ring
    rw [e, map_add, map_neg]; abel
  have f : Rate (fun y => v.mountMap v.duet (v.fromBox y)) x
      (v.q / v.p.tierBudget 33000) (v.p.tierBudget 0)⁻¹ := by
    have outer := g.zoom_rate (v.ward.zone_open.mem_nhds h) (a := v.ε) (b := v.ζ)
      (m := (v.p.tierBudget 0)⁻¹) (r := v.q / v.p.tierBudget 32900) (by bill [])
    rw [show (0 : R3) = L (x + -x) by simp] at outer
    refine (((((Rate.id x (by bill [])).add_const (-x)).map L).weaken
      (by unfold L; bill [])).post outer).congr ?_
    exact Eventually.of_forall fun y => congrArg _ (e y)
  rw [funext v.box_F]
  exact ((f.post (v.purse.rate _ (g.image h))).smul v.extent).weaken (by bill [])

theorem frame : v.resonance.Frame v.p := by
  have r (x) (hx : x ∈ v.resonance.dom) :
      Rate v.resonance.J x 1 (v.p.tierBudget 10000)⁻¹ :=
    ((v.F_rate hx).jac_rate.smul _).shrink (by bill [])
  have h (x) (hx : x ∈ v.resonance.dom) :=
    near_frame v.p ((v.domain_open.eventually_mem hx).mono fun _ hy => v.J_det hy)
      (v.J_near hx) (r x hx)
  exact ⟨fun _ => v.J_det, fun x hx => (h x hx).1,
    fun x hx => (h x hx).2.1, fun x hx => (h x hx).2.2⟩

theorem resonant {l : Ledger v} (h : l.Runs) : v.resonance.OK l.rig :=
  ⟨h.times rfl rfl, v.units l, v.placement h, v.frame, v.wire h⟩

end Venue

end VorticityPreparation.LayerGeneration.Layout

namespace VorticityPreparation.LayerGeneration
open Layout

/-- Obtain a resonant layout from the replay data.
First a port; then any purification event can be continued.
-/
theorem layout :
    ∀ᶠ p in funded, ∀ n : Needle, n.p = p → n.OK →
      Aperture n.p n.booth → n.L ≤ n.p.tierBudget 110000 →
        ∃ port : Port, port.OK n.p ∧
          ∀ pur, Purification n.p n.booth pur →
            ∃ d : Rigging, d.n = n ∧ d.port = port ∧ d.pur = pur ∧ d.OK ∧
              ∃ w : Resonance, w.OK d := by
  filter_upwards [purse] with p P n hn h b l
  subst p
  obtain ⟨k, t⟩ := h.twin
  obtain ⟨c, g, w⟩ := h.ward
  let v : Venue := ⟨n, k, c, h, b, l, t, g, w, P⟩
  refine ⟨v.port, v.port_law.1, fun _ hp => ?_⟩
  obtain ⟨l, e, r⟩ := Ledger.runs (v := v) hp
  exact ⟨l.rig, rfl, rfl, e, r.ok, v.resonance, v.resonant r⟩

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
