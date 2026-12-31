module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Fronts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPastStep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart

/-!
# The early-late split and the retained early piece
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Input

set_option autoImplicit false
noncomputable section

open Filter Set SmoothBranching.World SmoothBranching.World.Panel Pulse Pulse.Old
open scoped Topology ContDiff Matrix
variable {a : Hearth} {beacon : Law.Beacon} {b : Ferry}

/-!
## Matching to the cylinder and the cap

In the coordinates for late evolution, the early tile meets the
initial slice where the radial variable is at most the edge graph,
including the edge itself. This identifies the non-retained cap
exactly.
-/

open SmoothBranching
variable {u : Setup a beacon b} {f : News} {m : V 4 → Mat 4 4}
variable (h : u.Input f m) {x y : u.X.N} {p q : V 4}
include h

lemma t_ff (hp : p ∈ Ferry.deck) : u.foot.t (u.foot.ff p) = p 0 :=
  congrArg (· 0) (u.foot.ff.left_inv (h.src_deck hp))

lemma deck_metric (hp : p ∈ Ferry.deck) :
    (u.X.h.inChart u.foot.ff.symm).cone =ᶠ[𝓝 p] (stage m).lor.cone :=
  (h.ff_metric (h.src_deck hp)).trans (h.finale.agree p hp)

lemma deck_arena : u.foot.D ⊆ u.arena :=
  fun _ d n => disjoint_right.mp h.foot.MD d ((h.K_minus (.inr d)).mp n)

lemma wall_iff (hp : p ∈ Ferry.deck) :
    u.foot.ff p ∈ u.wall ↔ Kerr.x p = wallX := by
  refine ⟨?_, fun hz => ⟨_, ⟨hp, hz⟩, rfl⟩⟩
  rintro ⟨q, hq, e⟩
  rw [← u.foot.ff.injOn (h.src_deck hq.1) (h.src_deck hp) e]
  exact hq.2

lemma late_iff (hp : p ∈ Ferry.deck) :
    u.foot.ff p ∈ u.scene.L ↔ Kerr.x p < wallX := by
  have d : u.foot.ff p ∈ u.foot.D := ⟨_, hp, rfl⟩
  have n := h.deck_arena d
  refine ⟨fun l => hp.2.2.lt_of_ne fun e => l.1.2 (.inl ((h.wall_iff hp).mpr e)), ?_⟩
  intro lt
  refine ⟨⟨?_, fun c => lt.ne ((h.wall_iff hp).mp (c.resolve_right n))⟩, d⟩
  rcases hp.2.1.lt_or_eq with k | k
  · left
    change 0 < u.X.Ω _
    rw [h.foot.omegaF (h.src_deck hp)]
    exact div_pos k h.foot.shape.Rpos
  · exact .inr ⟨_, k.symm, rfl⟩

lemma late_eq :
    u.scene.L = u.foot.ff '' (u.deck m).half := by
  ext x
  refine ⟨fun l => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := l.2
    exact ⟨_, ⟨hp, (h.late_iff hp).mp l⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (h.late_iff hp.1).mpr hp.2

lemma t_nonneg (hx : x ∈ u.foot.D) : 0 ≤ u.foot.t x := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [h.t_ff hp]
  exact hp.1

lemma seam_iff :
    x ∈ u.scene.G ↔ x ∈ u.scene.L ∧ u.foot.t x = 0 :=
  ⟨fun g => ⟨g.2, le_antisymm (not_lt.mp fun k => g.1.2 ⟨g.2.2, k⟩) (h.t_nonneg g.2.2)⟩,
    fun g => ⟨⟨g.1.1, fun k => k.2.ne' g.2⟩, g.1⟩⟩

lemma seam_eq :
    u.scene.G = u.foot.ff '' {z ∈ (u.deck m).half | z 0 = 0} := by
  ext x
  erw [h.seam_iff, h.late_eq]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, z⟩
    exact ⟨_, ⟨hp, (h.t_ff hp.1).symm.trans z⟩, rfl⟩
  · rintro ⟨p, ⟨hp, z⟩, rfl⟩
    exact ⟨⟨_, hp, rfl⟩, (h.t_ff hp.1).trans z⟩

lemma top_seam : u.foot.T ⊆ u.scene.G := by
  rintro _ ⟨p, ⟨hp, z, t⟩, rfl⟩
  have k := (h.foot.shape.edge_val (Kerr.rad_ang (hp.2.2.trans_lt wallX_lt_two))).2
  exact h.seam_iff.mpr ⟨(h.late_iff hp).mpr (t.trans_lt k), (h.t_ff hp).trans z⟩

lemma top_iff :
    x ∈ u.foot.T ↔ x ∈ u.early ∧ x ∈ u.foot.D := by
  rw [← h.foot.interD]
  exact ⟨fun k => ⟨.inr k.1, k.2⟩, fun k =>
    ⟨Or.resolve_left k.1 (disjoint_right.mp h.old_disjoint_D k.2), k.2⟩⟩

lemma early_in (hx : x ∈ u.early) (ha : x ∈ u.arena) : x ∈ u.scene.E := by
  by_cases d : x ∈ u.foot.D
  · exact (h.top_seam (h.top_iff.mpr ⟨hx, d⟩)).1
  refine ⟨⟨?_, fun k => d (u.wall_sub (k.resolve_right ha))⟩, fun k => d k.1⟩
  rcases hx with k | k
  · exact .inl (h.old_arena k ha)
  rcases (h.foot.omegaS k).lt_or_eq with q | q
  · exact .inl q
  right
  rw [face, ← h.foot.scri]
  exact ⟨⟨.inl k, fun n => ha ((h.S_minus k).mpr n)⟩, q.symm⟩

lemma edge_in (hx : x ∈ u.edge) : x ∈ u.scene.E :=
  h.early_in (h.edge_sub hx) (h.physical_arena (h.positive_edge hx))

lemma subE0 : u.scene.E0 ⊆ u.scene.E :=
  fun _ hx => h.early_in hx.1.1 hx.1.2

lemma scri_E0 : u.scene.scri ∩ u.scene.E ⊆ u.scene.E0 := by
  rintro x ⟨s, e⟩
  refine ⟨⟨.inr ?_, u.A_arena s.1⟩, fun k => s.2 (h.positive_edge k)⟩
  rw [h.scri_eq] at s
  obtain ⟨p, hp, rfl⟩ := s
  change Kerr.x p = 0 at hp
  refine .inr ⟨_, ⟨le_of_not_gt fun k => ?_, .inl hp⟩, rfl⟩
  have d : p ∈ Ferry.deck := ⟨k.le, hp.ge, hp.le.trans wallX_pos.le⟩
  exact e.2 ⟨⟨_, d, rfl⟩, k.trans_eq (h.t_ff d).symm⟩

lemma front_eq : u.edge ∩ u.scene.G = u.foot.ff '' b.topCH := by
  rw [← h.foot.edge]
  ext x
  exact ⟨fun k => have s := h.foot.subT (h.top_iff.mpr ⟨h.edge_sub k.1, k.2.2.2⟩)
                  ⟨(h.S_edge s).mp k.1, k.2.2.2⟩,
         fun k => ⟨.inr k.1,
           h.top_seam (h.top_iff.mpr ⟨h.edge_sub (.inr k.1), k.2⟩)⟩⟩

lemma seat_zero (hp : p ∈ Ferry.deck) (z : p 0 = 0) :
    u.foot.ff p ∈ u.scene.E0 ↔ Kerr.x p < b.f (Kerr.ang p) := by
  have d : u.foot.ff p ∈ u.foot.D := ⟨_, hp, rfl⟩
  constructor
  · intro e
    have t := h.top_iff.mpr ⟨e.1.1, d⟩
    obtain ⟨q, hq, w⟩ := t
    obtain rfl := u.foot.ff.injOn (h.src_deck hq.1) (h.src_deck hp) w
    refine hq.2.2.lt_of_ne fun eq => e.2 ?_
    exact (h.front_eq.ge ⟨_, ⟨hp, z, eq⟩, rfl⟩).1
  · intro lt
    have t : u.foot.ff p ∈ u.foot.T := ⟨_, ⟨hp, z, lt.le⟩, rfl⟩
    refine ⟨⟨.inr (h.foot.subT t), h.deck_arena d⟩, fun k => ?_⟩
    obtain ⟨q, hq, w⟩ := h.front_eq.le ⟨k, h.top_seam t⟩
    obtain rfl := u.foot.ff.injOn (h.src_deck hq.1) (h.src_deck hp) w
    exact lt.ne hq.2.2

lemma cap_eq : u.scene.cap = u.foot.ff '' ((u.deck m).cap ∩ (u.deck m).half) := by
  rw [Scene.cap, h.seam_eq]
  ext x
  constructor
  · rintro ⟨⟨p, ⟨hp, z⟩, rfl⟩, n⟩
    exact ⟨_, ⟨⟨hp.1, z, le_of_not_gt ((h.seat_zero hp.1 z).not.mp n)⟩, hp⟩, rfl⟩
  · rintro ⟨p, ⟨⟨_, z, w⟩, hp⟩, rfl⟩
    exact ⟨⟨_, ⟨hp, z⟩, rfl⟩, (h.seat_zero hp.1 z).not.mpr (not_lt.mpr w)⟩

lemma late : (u.deck m).Late where
  target := h.src_deck
  chart := h.foot.chartF
  R_pos := h.finale.R_pos
  metric _ := h.deck_metric
  omega _ hz := h.ff_omega (h.src_deck hz)
  ambient := h.finale.ambient
  edge := h.edge
  late_eq := h.late_eq
  seam_eq := h.seam_eq
  cap_eq := h.cap_eq

/-!
## The early-late split

At the interface the late time function is temporal; this gives a
local and then a global one-way principle, including acausality of
the interface.
-/

section

lemma closedL : closure u.scene.L ∩ u.scene.A ⊆ u.scene.L := by
  have c : closure u.scene.L ⊆ u.foot.D :=
    closure_minimal inter_subset_right h.foot.closedD
  exact fun _ hx => ⟨u.A_iff.mp hx.2, c hx.1⟩

lemma near_L (hx : x ∈ u.scene.L) :
    ∀ᶠ y in 𝓝 x, y ∈ u.scene.E → u.foot.t y ≤ 0 := by
  obtain ⟨p, hp, rfl⟩ := h.late_eq.le hx
  have c := u.foot.ff.map_source (h.src_deck hp.1)
  have k := Kerr.continuous_x.continuousAt.comp (u.foot.ff.continuousAt_symm c)
  have lt : Kerr.x (u.foot.ff.symm (u.foot.ff p)) < wallX := by
    rw [u.foot.ff.left_inv (h.src_deck hp.1)]
    exact hp.2
  filter_upwards [u.foot.ff.open_target.mem_nhds c, k.eventually (gt_mem_nhds lt)]
    with y hy w e
  refine le_of_not_gt fun t => e.2 ⟨⟨_, ⟨t.le, ?_, le_of_lt w⟩, u.foot.ff.right_inv hy⟩, t⟩
  have eq := h.foot.omegaF (u.foot.ff.map_target hy)
  rw [u.foot.ff.right_inv hy] at eq
  simpa only [zero_mul] using (le_div_iff₀ h.foot.shape.Rpos).mp
    ((h.omega_kept e.1).trans_eq eq)

variable [Lor.PathTheory]

lemma temp_deck : u.X.h.TemporalOn u.foot.t u.foot.D := by
  have portal : u.X.h.Portal (stage m).lor u.foot.ff Ferry.deck :=
    ⟨h.src_deck, h.foot.chartF.of_le (by decide), fun p hp =>
      ⟨1, one_pos, by rw [Cone.scale_one]; exact (h.deck_metric hp).eq_of_nhds⟩⟩
  exact portal.temporal (Lor.temporalOn_ofSlice
    fun _ hp => (h.finale.ambient hp).2.self_of_nhds)

lemma closedE : closure u.scene.E ∩ u.scene.A ⊆ u.scene.E := by
  rintro x ⟨cl, hx⟩
  have w := u.A_iff.mp hx
  refine ⟨w, ?_⟩
  rintro ⟨d, t⟩
  have t' := (h.temp_deck x d).cdAt.continuousAt.eventually (lt_mem_nhds t)
  obtain ⟨_, ⟨lt, k⟩, e⟩ := mem_closure_iff_nhds.mp cl _ (t'.and (h.near_L ⟨w, d⟩))
  exact (not_lt.mpr (k e)) lt

lemma no_return (c : u.X.h.Causal u.scene.A x y) :
    x ∈ u.scene.L → y ∈ u.scene.E → x = y := by
  refine (c.of_local (fun x y => x ∈ u.scene.A ∧
    (x ∈ u.scene.L → y ∈ u.scene.E → x = y)) ?_ ?_).2
  · intro x y z c d
    refine ⟨c.1, fun s t => ?_⟩
    rcases d.1 with k | k
    · obtain rfl := c.2 s k
      exact d.2 s t
    · obtain rfl := d.2 k t
      exact c.2 s t
  intro z hz
  by_cases zd : z ∈ u.foot.D
  · have t := (h.temp_deck z zd).eventually h.tab.good (mem_univ z)
    rw [nhdsWithin_univ] at t
    refine ⟨_, t.and (h.near_L ⟨u.A_iff.mp hz, zd⟩), fun _ _ d =>
      ⟨d.left_mem.1, fun s t => ?_⟩⟩
    by_contra ne
    exact (d.temporal_lt (h.tab.good.mono (subset_univ _)) (fun _ h => h.2.1) ne).not_ge
      ((d.right_mem.2.2 t).trans (h.t_nonneg s.2))
  · exact ⟨_, h.foot.closedD.isOpen_compl.mem_nhds zd, fun _ _ d =>
      ⟨d.left_mem.1, fun s => (d.left_mem.2 s.2).elim⟩⟩

lemma pastE : u.X.h.PastSet u.scene.A u.scene.E := by
  intro x y c e
  rcases c.left_mem with k | k
  · exact k
  rw [h.no_return c k e]
  exact e

lemma futureL : u.X.h.reverse.PastSet u.scene.A u.scene.L := by
  intro x y c l
  rcases c.left_mem with k | k
  · rw [← h.no_return c.of_reverse l k]
    exact l
  exact k

lemma acausalG : u.X.h.Acausal u.scene.A u.scene.G :=
  fun _ hx _ hy _ c d => h.no_return c hx.2 (h.pastE d hy.1)

end

/-!
## Retaining exactly before the edge

The dawn is exactly the interior of the early closed tile (away from
minus infinity). The rest of E0 consists of Scri and seam with late,
but not the edge. A path from the edge into E0 would have to stick to
the edge, by pastness of the interior together with non-return from late.
-/

section
variable [Lor.PathTheory] [Lor.PushAPI] [Finale.API]

lemma dawn_iff :
    x ∈ u.scene.dawn ↔ x ∈ u.arena ∧ x ∈ interior u.early := by
  constructor
  · rintro ⟨⟨⟨⟨e, r⟩, k⟩, l⟩, w⟩
    exact ⟨r, (h.interior_early r e).mpr (not_or.mpr
      ⟨ne_of_gt w, not_or.mpr ⟨fun t => l (h.top_seam t).2, k⟩⟩)⟩
  · rintro ⟨r, i⟩
    have e := interior_subset i
    obtain ⟨w, n⟩ := not_or.mp ((h.interior_early r e).mp i)
    obtain ⟨t, k⟩ := not_or.mp n
    exact ⟨⟨⟨⟨e, r⟩, k⟩, fun l => t (h.top_iff.mpr ⟨e, l.2⟩)⟩,
      (h.omega_early e).lt_of_ne (Ne.symm w)⟩

lemma open_dawn : IsOpen u.scene.dawn :=
  (show u.scene.dawn = u.arena ∩ interior u.early from Set.ext fun _ => h.dawn_iff) ▸
    (h.open_arena.inter isOpen_interior)

lemma past_dawn : u.X.h.PastSet u.arena u.scene.dawn := by
  intro x y c d
  exact h.dawn_iff.mpr ⟨c.left_mem, h.past_early.interior_of_pushUp h.arena_regular.toGoodOn
    h.open_arena h.arena_regular.pushUp c (h.dawn_iff.mp d).2⟩

lemma chron_dawn (c : u.X.h.Chron u.arena x y) (e : y ∈ u.early) : x ∈ u.scene.dawn :=
  h.dawn_iff.mpr ⟨c.left_mem, h.past_early.interior_of_chron h.arena_regular.toGoodOn
    h.open_arena c e⟩

lemma eq_edge : u.scene.CH = u.edge := by
  have cl : closure u.scene.E0 ⊆ u.early :=
    closure_minimal (fun _ k => k.1.1) h.closed_early
  ext x
  constructor
  · rintro ⟨⟨c, e⟩, n⟩
    by_contra k
    exact n ⟨⟨cl c, u.A_arena (.inl e)⟩, k⟩
  · intro k
    have e := h.edge_in k
    refine ⟨⟨?_, e⟩, fun p => p.2 k⟩
    have c := (h.arena_regular.toGoodOn.frequent_chron
      (h.open_arena.mem_nhds (u.A_arena (.inl e)))).2
    exact mem_closure_iff_frequently.mpr (c.mono fun _ r =>
      (h.chron_dawn r (h.edge_sub k)).1.1)

lemma past_E0 : u.X.h.PastSet u.scene.E u.scene.E0 := by
  intro x y c ye
  let D := {z | u.X.h.Causal u.scene.E x z ∧ u.X.h.Causal u.scene.E z y}
  have s : u.scene.E ⊆ u.arena := fun _ e => u.A_arena (.inl e)
  have k {z} (d : u.X.h.Causal u.scene.E z y) : z ∈ u.early :=
    h.past_early (d.mono s) ye.1.1
  refine ⟨⟨k c, s c.left_mem⟩, fun xe => ye.2 ?_⟩
  -- Throughout this diamond all points on the edge must avoid the
  -- interface (by no-return). Thus the edge is relatively clopen:
  -- a nearby non-edge point would itself belong to the dawn, and its
  -- whole past would too.
  have c' : u.X.h.Causal D x y := c.restrict fun _ l r => ⟨l, r⟩
  refine c'.of_local (fun z w => z ∈ u.edge → w ∈ u.edge) (fun f g hz => g (f hz)) ?_ xe
  intro z hz
  by_cases e : z ∈ u.edge
  · have n : z ∉ u.foot.D := by
      intro d
      have eq := h.no_return (hz.2.mono subset_union_left) ⟨hz.2.left_mem.1, d⟩ c.right_mem
      exact ye.2 (eq ▸ e)
    refine ⟨_, inter_mem (h.open_physical.mem_nhds (h.positive_edge e))
      (h.foot.closedD.isOpen_compl.mem_nhds n), fun _ w cw _ => ?_⟩
    obtain ⟨⟨l, r⟩, p, d⟩ := cw.right_mem
    by_contra hw
    have dawn : w ∈ u.scene.dawn :=
      ⟨⟨⟨⟨k r, s r.left_mem⟩, hw⟩, fun m => d m.2⟩, p⟩
    exact (h.past_dawn (l.mono s) dawn).1.1.2 xe
  · exact ⟨_, h.closed_edge.isOpen_compl.mem_nhds e, fun _ _ cw hw =>
      (cw.left_mem.2 hw).elim⟩

omit [Lor.PathTheory] [Lor.PushAPI] [Finale.API] in
lemma old_dawn (hx : x ∈ u.old) (r : x ∈ u.arena) (n : x ∉ u.edge) :
    x ∈ u.scene.dawn :=
  ⟨⟨⟨⟨.inl hx, r⟩, n⟩, fun l => disjoint_left.mp h.old_disjoint_D hx l.2⟩,
    h.old_arena hx r⟩

lemma nhdsE0 (hx : x ∈ u.scene.E0) : u.scene.E0 ∈ 𝓝[u.scene.E] x := by
  apply mem_nhdsWithin_iff_eventually.mpr
  by_cases o : x ∈ u.old
  · filter_upwards [h.open_dawn.mem_nhds (h.old_dawn o hx.1.2 hx.2)]
      with _ d _ using d.1.1
  have t : ∀ᶠ y in 𝓝 x, x ∈ u.foot.T → y ∈ u.scene.E → u.foot.t y ≤ 0 := by
    by_cases k : x ∈ u.foot.T
    · exact (h.near_L (h.top_seam k).2).mono fun _ f _ => f
    · exact Eventually.of_forall fun _ q => (k q).elim
  have s := h.foot.sides (Or.resolve_left hx.1.1 o)
  filter_upwards [s, t, h.closed_edge.isOpen_compl.mem_nhds hx.2] with y i k n e
  exact ⟨⟨.inr (i.mem.mpr ⟨h.omega_kept e.1,
    fun b => (o (h.old_inter_S.ge b).1).elim, fun b => k b e,
    fun c => (hx.2 (.inr c)).elim⟩), u.A_arena (.inl e)⟩, n⟩

end

/-!
## Placement of chambers and slabs in scene; completing deck
-/

lemma old_scene (hx : x ∈ u.old) (r : x ∈ u.arena) :
    x ∈ (u.scene.E \ u.scene.L) ∩ u.scene.W :=
  ⟨⟨h.early_in (.inl hx) r, fun l => disjoint_left.mp h.old_disjoint_D hx l.2⟩,
    h.old_arena hx r⟩

lemma chamber_arena : u.chamber ⊆ u.arena := h.positive_chamber.trans h.physical_arena
lemma stairs_arena : u.stairs ⊆ u.arena := h.positive_stairs.trans h.physical_arena

lemma chamber_scene (hx : x ∈ u.chamber) :
    x ∈ (u.scene.E \ u.scene.L) ∩ u.scene.W :=
  h.old_scene (u.chamber_sub hx) (h.chamber_arena hx)

lemma stairs_scene (hx : x ∈ u.stairs) :
    x ∈ (u.scene.E \ u.scene.L) ∩ u.scene.W :=
  h.old_scene (u.stairs_sub hx) (h.stairs_arena hx)

lemma quiet_dawn (hx : x ∈ u.quiet) (r : x ∈ u.arena) : x ∈ u.scene.dawn :=
  h.old_dawn (u.quiet_sub hx) r (h.quiet_no_edge hx)

lemma chamber_dawn (hx : x ∈ u.chamber) (e : x ∈ u.scene.E0) : x ∈ u.scene.dawn :=
  h.old_dawn (u.chamber_sub hx) (h.chamber_arena hx) e.2

omit h in
lemma E0_iff (hx : x ∈ u.early) (ha : x ∈ u.arena) :
    x ∈ u.scene.E0 ↔ x ∉ u.edge :=
  and_iff_right (show x ∈ u.early ∧ x ∉ u.minus from ⟨hx, ha⟩)

lemma panel_E0 (hp : p ∈ a.room) :
    u.seat.panel p ∈ u.scene.E0 ↔ p ∈ core a.trim.phys := by
  have c : u.seat.panel p ∈ u.chamber := ⟨_, hp, rfl⟩
  exact (E0_iff (.inl (u.chamber_sub c)) (h.chamber_arena c)).trans
    ((h.panel_edge hp).not.trans not_not)

lemma first_dawn : u.first ⊆ u.scene.dawn := by
  rintro _ ⟨p, hp, rfl⟩
  exact h.chamber_dawn (u.first_sub ⟨_, hp, rfl⟩)
    ((h.panel_E0 (i_core _ hp)).mpr (i_core _ hp))

lemma rear_E0 (hp : p ∈ a.trim.ann) :
    u.rear p ∈ u.scene.E0 ↔ a.c.h.gap p < 0 := by
  have c := u.second_sub ⟨_, hp, rfl⟩
  exact (E0_iff (.inl (u.chamber_sub c)) (h.chamber_arena c)).trans
    ((h.rear_edge hp).not.trans (lt_iff_le_and_ne.trans (and_iff_right hp.2)).symm)

lemma rear_dawn (hp : p ∈ a.trim.phys) : u.rear p ∈ u.scene.dawn :=
  let c := a.trim.phys_subset hp
  h.chamber_dawn (u.second_sub ⟨_, c, rfl⟩) ((h.rear_E0 c).mpr hp.2)

lemma future_E0 (hp : p ∈ a.b.late.K) :
    u.seat.future p ∈ u.scene.E0 ↔ a.b.h p < 0 := by
  have c : u.seat.future p ∈ u.stairs := ⟨_, hp, rfl⟩
  have le := (h.hearth.shape.late.label_h hp).1
  exact (E0_iff (.inl (u.stairs_sub c)) (h.stairs_arena c)).trans
    ((h.future_edge hp).not.trans (lt_iff_le_and_ne.trans (and_iff_right le)).symm)

lemma pp_pos (hp : p ∈ b.earlyP) (k : 0 < Kerr.x p) :
    u.foot.pp p ∈ u.physical := by
  change 0 < u.X.Ω _
  rw [h.foot.omegaP (h.pp_src hp)]
  exact div_pos k h.finale.R_pos

lemma pulseE (hp : p ∈ b.earlyP) (k : 0 < Kerr.x p) :
    u.foot.pp p ∈ u.scene.E ∩ u.scene.W :=
  ⟨h.early_in (.inr (h.pp_S hp)) (h.physical_arena (h.pp_pos hp k)), h.pp_pos hp k⟩

lemma pulse_E0 (hp : p ∈ b.earlyP) (k : 0 < Kerr.x p) :
    u.foot.pp p ∈ u.scene.E0 ↔ 0 < b.lag p :=
  (E0_iff (.inr (h.pp_S hp)) (h.physical_arena (h.pp_pos hp k))).trans
    ((h.pp_edge hp).not.trans (lt_iff_le_and_ne'.trans (and_iff_right hp.2.2.1)).symm)

lemma at_top (hp : p ∈ b.earlyP) (k : 0 < Kerr.x p) :
    u.foot.pp p ∈ u.scene.L ↔ b.toF p ∈ b.top := by
  constructor
  · intro l
    obtain ⟨q, hq, e⟩ := h.top_iff.mpr ⟨.inr (h.pp_S hp), l.2⟩
    rwa [((h.foot.overlap (h.pp_src hp) (h.src_deck hq.1)).mp e.symm).2]
  · intro t
    exact (h.top_seam ⟨_, t, ((h.foot.overlap (h.pp_src hp) (h.src_deck t.1)).mpr
      ⟨⟨k, hp.2.1.2⟩, rfl⟩).symm⟩).2

lemma isoI :
    (Lor.ofSlice a.c.gi).IsoEmb u.X.g 40 (interior iCoords) u.scene.dawn u.seat.panel := by
  obtain ⟨_, s, j⟩ := h.i_margin
  exact j.mono isOpen_interior (interior_subset.trans s)
    (fun _ hp => h.first_dawn ⟨_, interior_subset hp, rfl⟩)

lemma isoE [Lor.PathTheory] :
    (Lor.ofSlice a.c.repaired).IsoEmb u.X.g 40 (interior a.trim.phys) u.scene.dawn u.rear := by
  obtain ⟨_, s, j⟩ := h.e_margin
  exact j.mono isOpen_interior (interior_subset.trans (a.trim.phys_subset.trans s))
    (fun _ hp => h.rear_dawn (interior_subset hp))

lemma emit_i {d t} (ht : t ∈ u.scene.I d) : beacon.emit d t ∈ iCoords :=
  interior_subset ((h.live.emitter d).mem t ht)

lemma emit_mem {d t} (ht : t ∈ u.scene.I d) : u.scene.emit d t ∈ u.scene.dawn :=
  h.first_dawn ⟨_, h.emit_i ht, rfl⟩

variable [Lor.PathTheory] [Lor.PushAPI] [Finale.API]

lemma shape : u.scene.Shape where
  toGeometry := h.geometry
  closedE := h.closedE
  closedL := h.closedL
  pastE := h.pastE
  futureL := h.futureL
  acausalG := h.acausalG
  subE0 := h.subE0
  pastE0 := h.past_E0
  nhdsE0 _ := h.nhdsE0
  a_neg d := (h.live.emitter d).neg
  emit_mem _ _ := h.emit_mem

lemma deck : (u.deck m).Ok :=
  Finale.API.ok h.finale h.has_face h.shape h.late h.scri_eq h.scri_E0

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Input
