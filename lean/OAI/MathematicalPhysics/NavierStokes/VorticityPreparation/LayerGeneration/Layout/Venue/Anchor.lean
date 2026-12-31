module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.Tour
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.StackChoice

/-! # Anchor poses and journeys

Use world coordinates as follows:

* The large flat body $U$ is placed at its native circular position.
* The spectator is at the common-cylinder placement in storage.
* The pilot is parked.

For winding legs construct anchor poses (world to physical) at each
step. For hops, we can certify from a single cheap anchor at one end.
As well as the chart price (including across) we need lower bounds
on gaps; up to geometry factors: 1, except that $1/q$ suffices
between data and spectator during the excursion.

Thus we get an affordable itinerary with continuous-time pose
estimates by comparison with anchors. See below for the three legs
of the itinerary (counting excursion with hold as one leg).
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Layout

open Set Filter Metric VortexLayer VortexWinding
open scoped Real Topology ContDiff FastVector

open LocalizedVorticity.Lens

namespace Venue
variable (v : Venue)

@[scoped trop_rule] theorem depot_norm : ‖v.depot‖ = v.p.storage := by
  rw [depot, norm_smul, norm_unitVec]; bill []

private theorem norm_pair {x y : R3} (d : dist x y ≤ ‖y‖ / 4) : Within 2 ‖x‖ ‖y‖ := by
  bill [norm_le_norm_add_const_of_dist_le d,
    norm_le_norm_add_const_of_dist_le ((dist_comm _ _).trans_le d)]

theorem stow_size {x} (hx : x ∈ v.spec.dom) : Within 2 ‖v.stow x‖ v.p.storage := by
  have d : dist (v.stow x) v.depot ≤ v.p.tierBudget 32300 := by
    rw [stow, dist_eq_norm_sub, add_sub_cancel_left, Flat.place, norm_smul]
    bill [v.purse.size _ (v.zone (v.block hx))]
  rw [← v.depot_norm]
  exact norm_pair (d.trans (by bill []))

theorem hang_left {x} (hx : x ∈ v.pilot.dom) :
    v.hang x 0 ≤ -(v.p.tierBudget 35000 / 2) := by
  have h := v.pilot_dist hx
  rw [dist_eq_norm_sub] at h
  have t : v.hang x 0 - v.p.pilot 0 ≤ v.p.tierBudget 35000 / 2 :=
    (le_abs_self _).trans ((abs_entry (v.hang x - v.p.pilot) 0).trans (h.trans (by bill [])))
  simp [TierBudgets.pilot] at t
  linarith only [t]

theorem hang_size {x} (hx : x ∈ v.pilot.dom) : Within 2 ‖v.hang x‖ (v.p.tierBudget 35000) := by
  rw [← v.p.norm_pilot]
  exact norm_pair ((v.pilot_dist hx).trans (by bill [v.p.norm_pilot]))

/-! ## Price criterion -/

structure Safe (P q : ℝ) (a : Pose) : Prop where
  data : v.Dual (a.f ∘ v.U.place) a.r P
  spec : Price (a.f ∘ v.stow) v.spec.dom a.w P
  pilot : Price (a.f ∘ v.hang) v.pilot.dom 1 P
  gap {x y} : x ∈ v.U.dom → y ∈ v.spec.dom →
    (P * q)⁻¹ ≤ dist (a.f (v.U.place x)) (a.f (v.stow y))
  pilotU {x y} : x ∈ v.U.dom → y ∈ v.pilot.dom →
    P⁻¹ ≤ dist (a.f (v.U.place x)) (a.f (v.hang y))
  pilotS {x y} : x ∈ v.spec.dom → y ∈ v.pilot.dom →
    P⁻¹ ≤ dist (a.f (v.stow x)) (a.f (v.hang y))

theorem Safe.relax {v : Venue} {P} {a} (s : v.Safe P 1 a) : v.Safe P v.q a :=
  { s with gap := fun hx hy => le_trans (by bill [s.spec.one]) (s.gap hx hy) }

abbrev Apart := v.Safe (v.p.tierBudget 59000) 1
def Together (a : Pose) :=
  v.Safe (v.p.tierBudget 59000) v.q a ∧ a.r = v.depthAfter v.common * a.w

private theorem close_price {a} {q} (hq : 1 ≤ q)
    (h : Near v (v.Safe (v.p.tierBudget 59000) q) a) :
    v.Safe (v.p.tierBudget 98050) q a := by
  obtain ⟨b, s, ⟨F, c, e⟩, r, w⟩ := h
  have ef : a.f = F 0 ∘ b.f := funext fun x => (e 0 x).symm
  have lip (x y) : dist (b.f x) (b.f y) ≤ 4 * v.p.tierBudget 98010 * dist (a.f x) (a.f y) := by
    rw [ef]
    exact c.lip_back 0 (b.f x) (b.f y)
  constructor
  · rw [ef]
    exact ((s.data.post c 0).depth ⟨by bill [], r⟩).mono (by bill [])
  · rw [ef]
    exact ((s.spec.post c 0).depth ⟨by bill [], w⟩).mono (by bill [])
  · rw [ef]; exact (s.pilot.post c 0).mono (by bill [])
  · intro x y hx hy; bill [hq, s.gap hx hy, lip (v.U.place x) (v.stow y)]
  · intro x y hx hy; bill [s.pilotU hx hy, lip (v.U.place x) (v.hang y)]
  · intro x y hx hy; bill [s.pilotS hx hy, lip (v.stow x) (v.hang y)]

theorem safe_apart {a} (h : Near v v.Apart a) :
    v.Safe (v.p.tierBudget 98050) 1 a :=
  v.close_price le_rfl h

theorem safe_together {a} (h : Near v v.Together a) :
    v.Safe (v.p.tierBudget 98050) v.q a ∧
      Within (v.p.tierBudget 98050) a.r (v.port.Sc / v.q * a.w) := by
  obtain ⟨b, ⟨s, e⟩, t, r, w⟩ := h
  exact ⟨v.close_price (by bill []) ⟨b, s, t, r, w⟩, by bill [s.spec.pos, e, r, w]⟩

private theorem separate {x y : R3} (h : 4 ≤ ‖y‖ ∧ 4 * ‖x‖ ≤ ‖y‖) :
    1 ≤ dist x y := by
  rw [dist_comm, dist_eq_norm_sub]
  bill [h, norm_le_norm_sub_add y x]

private theorem pilot_price {a : Pose}
    (ey : EqOn (a.f ∘ v.hang) v.hang v.pilot.dom) :
    Price (a.f ∘ v.hang) v.pilot.dom 1 (v.p.tierBudget 59000) :=
  (((v.pilot_body.shape.price v.purse.toCircular (Q := v.p.tierBudget 34000)
    (by bill [])).add _).mono (by bill [])).congr v.pilot_body.shape.open_dom ey

private theorem apart {a}
    (u : v.Dual (a.f ∘ v.U.place) a.r (v.p.tierBudget 59000))
    (s : Price (a.f ∘ v.stow) v.spec.dom a.w (v.p.tierBudget 59000))
    (ey : EqOn (a.f ∘ v.hang) v.hang v.pilot.dom)
    (hu : ∀ x ∈ v.U.dom, ‖a.f (v.U.place x)‖ ≤ v.p.tierBudget 33000)
    (hs : ∀ x ∈ v.spec.dom, v.p.tierBudget 45000 ≤ ‖a.f (v.stow x)‖) :
    v.Apart a := by
  have e x (hx : x ∈ v.pilot.dom) : a.f (v.hang x) = v.hang x := ey hx
  refine ⟨u, s, v.pilot_price ey, ?_, ?_, ?_⟩ <;> intro x y hx hy
  · exact le_trans (by bill []) (separate (by bill [hu x hx, hs y hy]))
  · rw [e y hy]
    exact le_trans (by bill []) (separate (by bill [hu x hx, v.hang_size hy]))
  · rw [e y hy, dist_comm]
    exact le_trans (by bill []) (separate (by bill [hs x hx, v.hang_size hy]))

/-! ## Pure data poses -/

/-- Stack at native scale of U (ignores port; just the data). -/
def solo (i : ℕ) : Pose :=
  ⟨v.roll v.U.d i, v.depthAfter i, 1⟩

@[scoped trop_rule] theorem solo_r (i) : (v.solo i).r = v.depthAfter i := rfl
@[scoped trop_rule] theorem solo_w (i) : (v.solo i).w = 1 := rfl

theorem solo_id : (v.solo 0).f = id := v.roll_zero _

private theorem solo_spec {i} (hi : v.Short i) {x} (hx : x ∈ v.spec.dom) :
    (v.solo i).f (v.stow x) = v.stow x :=
  v.roll_fixed (by bill []) i (by bill [hi, v.stow_size hx])

private theorem solo_pilot {i} (hi : v.Short i) {x} (hx : x ∈ v.pilot.dom) :
    (v.solo i).f (v.hang x) = v.hang x :=
  v.roll_fixed (by bill []) i (by bill [hi, v.hang_size hx])

private theorem solo_data {i} (hi : v.Short i) {x} (hx : x ∈ v.U.dom) :
    ‖(v.solo i).f (v.U.place x)‖ ≤ v.p.tierBudget 30100 := by
  change ‖v.roll _ _ (_ • volumeCoordinates _)‖ ≤ _
  rw [v.roll_placed (by bill []) i hx, norm_smul]
  bill [hi, v.purse.size _ (v.zone ((v.ward.spine i).image hx))]

theorem solo_apart {i} (hi : v.Short i) : v.Apart (v.solo i) := by
  refine v.apart ((v.dual_roll hi).mono (by bill [])) ?_ (fun _ hx => v.solo_pilot hi hx)
    (fun _ hx => by bill [v.solo_data hi hx]) ?_
  · exact (((v.spec_body.shape.price v.purse.toCircular (Q := v.p.tierBudget 34000)
      (by bill [])).add v.depot).mono (by bill [])).congr v.spec_body.shape.open_dom
        fun _ hx => v.solo_spec hi hx
  · intro x hx; rw [v.solo_spec hi hx]; bill [v.stow_size hx]

/-! ## Port poses -/

/-- Ports for release: data at the dock, spectator in storage with
its own stack. The action about the depot doesn't disturb the dock. -/
def berthed (i : ℕ) : Pose :=
  ⟨fun x => v.depot + v.roll v.width i (-v.depot + v.dock 1 ((v.solo v.portCount).f x)),
   v.depthAfter v.portCount, v.d i⟩

@[scoped trop_rule] theorem berthed_r (i) : (v.berthed i).r = v.depthAfter v.portCount := rfl
@[scoped trop_rule] theorem berthed_w (i) : (v.berthed i).w = v.d i := rfl

theorem berthed_spec (i) {x} (hx : x ∈ v.spec.dom) :
    (v.berthed i).f (v.stow x) = v.depot + v.level i (v.spec.model x) := by
  simp only [berthed]
  rw [v.solo_spec v.port_short hx, v.dock_free.fixed (by bill [v.stow_size hx]), stow,
    neg_add_cancel_left]
  rfl

theorem berthed_depot {i} (hi : v.Short i) {x} (hx : x ∈ v.spec.dom) :
    dist ((v.berthed i).f (v.stow x)) v.depot ≤ v.p.tierBudget 32200 := by
  rw [v.berthed_spec i hx, dist_eq_norm_sub, add_sub_cancel_left]
  exact v.level_size hi (v.block hx)

theorem berthed_stored {i} (hi : v.Short i) {x} (hx : x ∈ v.spec.dom) :
    v.p.tierBudget 45000 < ‖(v.berthed i).f (v.stow x)‖ := by
  have h := v.berthed_depot hi hx
  rw [dist_comm] at h
  bill [norm_le_norm_add_const_of_dist_le h]

private theorem depot_clear {i} (hi : v.Short i) (x : R3) (hx : ‖x‖ ≤ v.p.tierBudget 40000) :
    v.depot + v.roll v.width i (-v.depot + x) = x := by
  rw [v.roll_fixed (by bill []), add_neg_cancel_left]
  have h := norm_le_norm_sub_add v.depot x
  rw [norm_sub_rev, sub_eq_neg_add] at h
  bill [hi, h, hx]

theorem berthed_pilot {i} (hi : v.Short i) {x} (hx : x ∈ v.pilot.dom) :
    (v.berthed i).f (v.hang x) = v.hang x := by
  simp only [berthed]
  rw [v.solo_pilot v.port_short hx, v.dock_free.fixed (by bill [v.hang_size hx])]
  exact v.depot_clear hi _ (by bill [v.hang_size hx])

private theorem dock_size {x} (hx : x ∈ v.U.dom) :
    ‖v.dock 1 ((v.solo v.portCount).f (v.U.place x))‖ ≤ v.p.tierBudget 33000 := by
  let y := (v.solo v.portCount).f (v.U.place x)
  apply le_trans (norm_le_norm_sub_add _ y)
  bill [v.solo_data v.port_short hx, v.dock_free.cost.disp 1 y]

theorem berthed_data {i} (hi : v.Short i) {x} (hx : x ∈ v.U.dom) :
    (v.berthed i).f (v.U.place x) = v.dock 1 ((v.solo v.portCount).f (v.U.place x)) :=
  v.depot_clear hi _ (by bill [v.dock_size hx])

theorem berthed_apart {i} (hi : v.Short i) : v.Apart (v.berthed i) := by
  refine v.apart ?_ ?_ (fun _ hx => v.berthed_pilot hi hx) ?_
    (fun _ hx => (v.berthed_stored hi hx).le)
  · exact (((v.dual_roll v.port_short).post v.dock_free.cost 1).mono (by bill [])).congr
      fun _ hx => v.berthed_data hi hx
  · exact (((v.level_spec hi).add v.depot).mono (by bill [])).congr v.spec_body.shape.open_dom
      fun _ hx => v.berthed_spec i hx
  · intro x hx; rw [v.berthed_data hi hx]; exact v.dock_size hx

/-! ## Joint excursion -/

def threshold := 0.1 * v.width * v.ε
attribute [scoped trop_rule] threshold.eq_1

theorem ferryChoice : ∃ F, Free F (v.p.tierBudget 50100) ∧ Ferry.Job F v.threshold v.p.storage :=
  let ⟨F, b, e⟩ := v.purse.ferries v.threshold v.p.storage (by bill [])
  ⟨F, b.mono (by bill []), e⟩

def ferry := v.ferryChoice.choose

theorem ferry_job : Ferry.Job v.ferry v.threshold v.p.storage :=
  v.ferryChoice.choose_spec.2

/-- Together in the common cylinder.
After resizing the data, we use the ferry (backwards) to get the
spectator into the same cylinder, and wind the pair.
In the axial coordinate the data are very near zero and the pilot
is far to the left: both fixed by the ferry endpoint map. -/
def raft (i : ℕ) : Pose :=
  ⟨v.roll v.width i ∘ v.ferry.symm 1 ∘ v.first 1 ∘ (v.solo v.common).f,
   v.depthAfter v.common * v.d i, v.d i⟩

@[scoped trop_rule] theorem raft_r (i) : (v.raft i).r = v.depthAfter v.common * v.d i := rfl
@[scoped trop_rule] theorem raft_w (i) : (v.raft i).w = v.d i := rfl

private theorem can_board {x} (hx : x ∈ v.w.zone) :
    ‖v.width • volumeCoordinates x‖ ≤ v.p.storage / 10 := by
  rw [norm_smul]; bill [v.purse.size _ (v.zone hx)]

theorem raft_spec (i) {x} (hx : x ∈ v.spec.dom) :
    (v.raft i).f (v.stow x) = v.level i (v.spec.model x) := by
  have board : (v.width • volumeCoordinates (v.spec.model x)) 0 / v.threshold ∈ Ferry.board := by
    right
    change v.width * v.spec.model x 0 / v.threshold ∈ Icc _ _
    rw [show v.width * v.spec.model x 0 / v.threshold =
      v.spec.model x 0 / (0.1 * v.ε) by bill [(v.aisle hx).1]]
    have p : 0 < 0.1 * v.ε := by bill []
    rw [mem_Icc, le_div_iff₀ p, div_le_iff₀ p]
    constructor <;> linarith only [(v.aisle hx).1, (v.aisle hx).2]
  have e := (v.ferry_job _ (v.can_board (v.block hx))).1 board
  rw [add_comm] at e
  change _ = v.stow x at e
  simp only [raft, Function.comp_apply]
  rw [v.solo_spec v.common_short hx, v.first_ok.free.fixed (by bill [v.stow_size hx]),
    ← e, v.ferry.symm_apply_apply]
  rfl

private theorem ferry_still {x : R3} (hx : ‖x‖ ≤ v.p.storage / 10)
    (h : x 0 / v.threshold ∈ Ferry.stay) :
    v.ferry.symm 1 x = x :=
  calc
    _ = v.ferry.symm 1 (v.ferry 1 x) := by rw [(v.ferry_job x hx).2 h]
    _ = x := v.ferry.symm_apply_apply ..

theorem raft_data (i) {x} (hx : x ∈ v.U.dom) :
    (v.raft i).f (v.U.place x) = v.level i (v.seed x) := by
  have e : v.first 1 ((v.solo v.common).f (v.U.place x)) = v.width • volumeCoordinates (v.seed x) :=
    v.first_ok.place _ hx
  simp only [raft, Function.comp_apply]
  rw [e, v.ferry_still (v.can_board (v.seed_maps hx))]
  · rfl
  · left
    have d : |v.width * v.seed x 0 / v.threshold| ≤ 0.1 := by
      rw [abs_div, abs_mul]
      have h : |v.seed x 0| ≤ 10 * v.shrink := (v.mount_tiny _ hx).1
      bill [h]
    exact ⟨le_trans (by norm_num) (abs_le.mp d).1, (abs_le.mp d).2.trans (by norm_num)⟩

theorem raft_pilot {i} (hi : v.Short i) {x} (hx : x ∈ v.pilot.dom) :
    (v.raft i).f (v.hang x) = v.hang x := by
  have s := v.hang_size hx
  simp only [raft, Function.comp_apply]
  rw [v.solo_pilot v.common_short hx, v.first_ok.free.fixed (by bill [s]),
    v.ferry_still (by bill [s]), v.roll_fixed (by bill []) _ (by bill [hi, s])]
  exact Or.inr ((div_le_iff₀ (by bill [])).mpr ((v.hang_left hx).trans
    (by rw [neg_mul, neg_le_neg_iff]; bill [])))

theorem raft_together {i} (le : i ≤ v.duet) : v.Together (v.raft i) := by
  have hi := v.shorter v.duet_short le
  refine ⟨⟨?_, ?_, v.pilot_price (fun _ hx => v.raft_pilot hi hx), ?_, ?_, ?_⟩, rfl⟩
  · exact ((v.level_price hi).mono (by bill [])).congr fun _ hx => v.raft_data i hx
  · exact ((v.level_spec hi).mono (by bill [])).congr v.spec_body.shape.open_dom
      fun _ hx => v.raft_spec i hx
  · intro x y hx hy
    rw [v.raft_data i hx, v.raft_spec i hy]
    bill [v.level_gap hi hx hy, v.d_le le]
  · intro x y hx hy
    rw [v.raft_data i hx, v.raft_pilot hi hy]
    exact le_trans (by bill [])
      (separate (by bill [v.level_size hi (v.seed_maps hx), v.hang_size hy]))
  · intro x y hx hy
    rw [v.raft_spec i hx, v.raft_pilot hi hy]
    exact le_trans (by bill [])
      (separate (by bill [v.level_size hi (v.block hx), v.hang_size hy]))

/-! ## Principal stops -/

/-- Release. -/
abbrev stored := v.berthed v.storageCount

/-- Enter and leave the joint excursion here. -/
abbrev junction := v.solo v.common

theorem junction_together : v.Together v.junction :=
  ⟨(v.solo_apart v.common_short).relax, by bill []⟩

/-- Hold. -/
def peak : Pose := {v.raft v.duet with f := v.second 1 ∘ (v.raft v.duet).f}

@[scoped trop_rule] theorem peak_r : v.peak.r = v.depthAfter v.common * v.q := rfl
@[scoped trop_rule] theorem peak_w : v.peak.w = v.q := rfl

theorem peak_spec {x} (hx : x ∈ v.spec.dom) :
    v.peak.f (v.stow x) = v.finale (v.spec.model x) := by
  rw [v.finale_eq (v.block hx), ← v.raft_spec _ hx]; rfl

theorem peak_data {x} (hx : x ∈ v.U.dom) :
    v.peak.f (v.U.place x) = v.finale (v.seed x) := by
  rw [v.finale_eq (v.seed_maps hx), ← v.raft_data _ hx]; rfl

def park := v.parks.choose

theorem parked : v.Parks v.park := v.parks.choose_spec

/-- Ready for replay. -/
def ready : Pose := ⟨v.park 1, v.U.r, 1⟩

@[scoped trop_rule] theorem ready_r : v.ready.r = v.U.r := rfl
@[scoped trop_rule] theorem ready_w : v.ready.w = 1 := rfl

/-! ## Whole itinerary

1. Approach from release:
   unwind spectator to level zero; undo dock; wind to junction.
2. Excursion from junction:
   get data and spectator together; wind the pair; resize to hold.
   Then hold, and all the way back to junction.
3. Return:
   unwind data to level zero; park. Now ready for the prescribed replay.
-/

private theorem sail_solo {l} (le : l ≤ v.common) {a b}
    (dur : (v.p.tierBudget 98990)⁻¹ ≤ b - a) (j : Trend) :
    Leg v v.Apart .down j 1 a b v.junction (v.solo l) :=
  unwind v.solo le dur (by bill [])
    (fun _ h => v.solo_apart (v.shorter v.common_short h.2))
    (v.through_zero (r := v.U.d) (by bill []) id fun _ _ => rfl)
    (.ratio v.U.r (by bill []) (fun _ => rfl) rfl)
    (.const 1 le_rfl fun _ => rfl)

private theorem first_leg :
    Leg v v.Apart .up .down 3 release joinTime v.stored v.junction := by
  have t : Leg v v.Apart .up .down 1 release 0.205 v.stored (v.berthed 0) :=
    unwind v.berthed (Nat.zero_le _) (by norm_num [release]; bill []) (by bill [])
      (fun _ h => v.berthed_apart (v.shorter v.storage_short h.2))
      ⟨v.depot, by bill [], v.width, by bill [],
        fun x => -v.depot + v.dock 1 ((v.solo v.portCount).f x), fun _ _ => rfl⟩
      (.const (v.depthAfter v.portCount) (by bill []) fun _ => rfl)
      (.ratio 1 le_rfl (fun _ => (one_mul _).symm) rfl)
  have k : Leg v v.Apart .up .down 1 0.205 0.21 (v.berthed 0) (v.solo v.portCount) :=
    .hop (by norm_num; bill []) (v.berthed_apart (v.short (by bill [])))
      ⟨_, v.dock_free.symm.mono (by bill []), fun x => by simp [berthed, v.roll_zero]⟩
      (by bill [])
  exact (t.trans k).trans (v.sail_solo v.counts (by norm_num [joinTime]; bill []) .up).reverse

private theorem venture (a) :
    Leg v v.Together .up .up 3 a (a + v.burst) v.junction v.peak := by
  have dur : (v.p.tierBudget 99000)⁻¹ ≤ v.burst / 3 := by bill []
  have j : Leg v v.Together .up .up 1 a (a + v.burst / 3) v.junction (v.raft 0) := by
    have f : Free v.ferry (v.p.tierBudget 50100) := v.ferryChoice.choose_spec.1
    refine .hop (by linarith) v.junction_together
      ⟨_, (v.first_ok.free.trans f.symm).mono (by bill []), fun x => ?_⟩ (by bill [])
    simp [raft, v.roll_zero, junction]
  have k : Leg v v.Together .down .down 1 (a + v.burst / 3) (a + 2 * v.burst / 3)
      (v.raft v.duet) (v.raft 0) :=
    unwind v.raft (Nat.zero_le _)
      (by linarith [show (v.p.tierBudget 98990)⁻¹ ≤ v.burst / 3 by bill []])
      (by bill []) (fun _ h => v.raft_together h.2)
      (v.through_zero (r := v.width) (by bill [])
        (v.ferry.symm 1 ∘ v.first 1 ∘ v.junction.f) fun _ _ => rfl)
      (.ratio (v.depthAfter v.common) (by bill []) (fun _ => rfl) rfl)
      (.ratio 1 le_rfl (fun _ => (one_mul _).symm) rfl)
  exact Leg.trans (n := 1) (j.trans k.reverse)
    (.hop (by linarith) (v.raft_together le_rfl)
      ⟨_, v.second_ok.free.mono (by bill []), fun _ => rfl⟩ (by bill []))

private theorem last_leg :
    Leg v v.Apart .down .down 2 v.leave v.s v.junction v.ready := by
  have dur : (v.p.tierBudget 98990)⁻¹ ≤ 0.25 - v.leave := by
    linarith [v.leave_small, show (v.p.tierBudget 98990)⁻¹ ≤ 0.01 by bill []]
  refine Leg.trans (n := 1) (v.sail_solo (Nat.zero_le _) dur .down) (.hop ?_
    (v.solo_apart (v.short (by bill []))) ⟨_, v.parked.free.mono (by bill []), ?_⟩ (by bill []))
  · linarith [v.ok.begin_time, show (v.p.tierBudget 99000)⁻¹ ≤ 0.01 by bill []]
  · rw [v.solo_id]; exact fun _ => rfl

abbrev Schedule := v.Tour v.Apart v.Together v.stored v.peak v.ready

theorem schedule : ∃ J, v.Schedule J :=
  tour rfl rfl (by bill []) v.first_leg v.venture v.last_leg

end Venue

end VorticityPreparation.LayerGeneration.Layout

end

end OAI.MathematicalPhysics.NavierStokes
