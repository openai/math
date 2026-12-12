import OAI.Geometry.Skein.CouponArray.InjectiveProjection
import OAI.Geometry.Skein.CouponArray.LocalRefinements
import OAI.Geometry.Skein.CouponArray.SlotContraction

/-!
Local disk covers and regular heights give common refinements of the marked cuts.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {P Q : Topology.Prism} {v : P → DiagramData} {p : P} {z : ℝ}

lemma near_slab {b : P × ℝ → Prop} (h : ∀ᶠ r in 𝓝 (p, z), b r) :
    ∀ᶠ e in 𝓝 (z, z), ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc e.1 e.2, b (q, t) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, u, V, w, r⟩ := mem_prod_iff.mp h
  obtain ⟨ε, d, s⟩ := Metric.mem_nhds_iff.mp w
  filter_upwards [
    (continuous_fst.tendsto (z, z)) (lt_mem_nhds (show z - ε < z by linarith)),
    (continuous_snd.tendsto (z,z)) (gt_mem_nhds (show z < z + ε by linarith))]
    with e l g
  filter_upwards [u] with q m t ht
  apply @r (q, t) ⟨m, s ?_⟩
  change t ∈ _
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [lt_of_lt_of_le l ht.1], by linarith [lt_of_le_of_lt ht.2 g]⟩

section

variable {S E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter S} {f : S → LittleDisk E} {x : S → E} {d : LittleDisk E} {y : E}

lemma near_core (a : Tendsto f l (𝓝 d)) (b : Tendsto x l (𝓝 y))
    (m : y ∈ d.openBall) :
    ∀ᶠ s in l, x s ∈ (f s).openBall :=
  (a.prodMk_nhds b) ((Continuity.core (Continuity.asScale.comp continuous_fst)
        continuous_snd).mem_nhds m)

lemma near_outer (a : Tendsto f l (𝓝 d)) (b : Tendsto x l (𝓝 y))
    (m : y ∉ d.closedBall) :
    ∀ᶠ s in l, x s ∉ (f s).closedBall :=
  (a.prodMk_nhds b) ((Continuity.body (Continuity.asScale.comp continuous_fst) continuous_snd
    ).isOpen_compl.mem_nhds m)

end

section
variable {f g : P → LittleDisk Diagram.Plane}

lemma near_entire (a : ContinuousAt f p) {b : P → Diagram.Plane → Prop}
    (h : ∀ y ∈ (f p).closedBall, ∀ᶠ r in 𝓝 (p, y), b r.1 r.2) :
    ∀ᶠ q in 𝓝 p, ∀ y ∈ (f q).closedBall, b q y := by
  have k : ∀ᶠ q in 𝓝 p, ∀ y ∈ GridResolution.closedDisk, y ∈ (f q).closedBall → b q y := by
    apply confine compact_court
    intro y _
    rw [← nhds_prod_eq]
    by_cases m : y ∈ (f p).closedBall
    · exact (h y m).mono fun _ g _ => g

    · exact (near_outer (a.tendsto.comp (continuous_fst.tendsto (p, y)))
        (continuous_snd.tendsto (p, y)) m).mono fun _ n i => (n i).elim
  exact k.mono fun q k y i => k y ((f q).fits_closedBall i) i

lemma near_apart (a : ContinuousAt f p) (b : ContinuousAt g p)
    (m : Disjoint (f p).closedBall (g p).closedBall) :
    ∀ᶠ q in 𝓝 p, Disjoint (f q).closedBall (g q).closedBall := by
  simp only [disjoint_left] at m ⊢
  have h := near_entire (b := fun q y => y ∉ (g q).closedBall) a fun y i =>
    near_outer (b.tendsto.comp (continuous_fst.tendsto (p, y)))
      (continuous_snd.tendsto (p, y)) (m i)
  exact h.mono fun _ k _ => k _

lemma near_nested (a : ContinuousAt f p) (b : ContinuousAt g p)
    (m : (f p).closedBall ⊆ (g p).openBall) :
    ∀ᶠ q in 𝓝 p, (f q).closedBall ⊆ (g q).openBall := by
  have h : ∀ᶠ q in 𝓝 p, ∀ y ∈ (f q).closedBall, y ∈ (g q).openBall :=
    near_entire a fun y i => near_core (b.tendsto.comp (continuous_fst.tendsto (p, y)))
      (continuous_snd.tendsto (p, y)) (m i)
  exact h.mono fun _ k _ => k _

end

def AvoidsSlotEndpoints (s : DiagramData) (z : ℝ) :=
  ∀ g ∈ s.slots, z ∈ g.box.strip.closedBall → z ∈ g.box.strip.openBall

lemma AvoidsSlotEndpoints.decision (m : AvoidsSlotEndpoints (v p) z)
    {f : P → Slot} (a : LocalSlot (DiagramData.slots ∘ v) p f)
    {S : Type} {l : Filter S} {g : S → P} {t : S → ℝ}
    (hg : Tendsto g l (𝓝 p)) (ht : Tendsto t l (𝓝 z)) :
    ∀ᶠ s in l, t s ∈ (f (g s)).box.strip.closedBall ↔ z ∈ (f p).box.strip.closedBall := by
  have k := (Continuity.strip.tendsto (f p).box).comp (a.continuous.tendsto.comp hg)
  by_cases w : z ∈ (f p).box.strip.closedBall
  · exact (near_core k ht (m _ a.mem w)).mono fun _ e =>
      iff_of_true (openBall_subset_closedBall e) w
  · exact (near_outer k ht w).mono fun _ e => iff_of_false e w

abbrev DiskPacking.pull (r : Q ⟶ P) : DiskPacking P → DiskPacking Q :=
  DisjointPlacements.map (PlacementFamily.shift (E := Diagram.Plane) r) (@id Unit)

abbrev DiskPacking.refinedBy : DiskPacking P → DiskPacking P → Prop :=
  DisjointPlacements.RefinedBy (fun _ _ => True)

variable {I J : Type}

structure RefiningDisk (atomic : Prop) (v : P → DiagramData) (p : P) (z : ℝ)
    (A : I → DiskPacking P) (d : P → LittleDisk Diagram.Plane) : Prop where
  continuous : ContinuousAt d p
  cuts : ∀ᶠ r in nearCuts p, (LittleDisk.plot Diagram.Plane).IsPlot (d ∘ r.arrow)
  nest (i) : ∃ b ∈ (A i).disks,
    ∀ᶠ q in 𝓝 p, (d q).closedBall ⊆ (b.get q).closedBall
  injectiveProjection : atomic → ∃ k, ∀ᶠ r in 𝓝 (p, z),
    InjectiveProjection k (v r.1).wire (d r.1).closedBall r.2

structure SliceCover (atomic : Prop) (v : P → DiagramData) (p : P) (z : ℝ)
    (A : I → DiskPacking P) (d : J → P → LittleDisk Diagram.Plane) : Prop where
  refiningDisk (j) : RefiningDisk atomic v p z A (d j)
  sep : Pairwise (fun j k => Disjoint (d j p).closedBall (d k p).closedBall)
  cover : ∀ y, (v p).wire (y, z) ≠ 0 → ∃ j, y ∈ (d j p).openBall
  owns : ∀ f, LocalSlot (DiagramData.slots ∘ v) p f → z ∈ (f p).box.strip.closedBall →
    ∃ j, ∀ᶠ q in 𝓝 p, d j q = (f q).box.disk

def HasSliceCover (atomic : Prop) (v : P → DiagramData) (p : P) (z : ℝ) (A : I → DiskPacking P) :=
  ∀ᶠ e in 𝓝 (z, z), ∀ᶠ r in nearCuts p, ∃ c : DiskPacking r.source,
    (∀ q, SlabCover atomic (v (r.arrow q)) (Icc e.1 e.2) (c.disksAt q)) ∧
    ∀ i, (DiskPacking.pull r.arrow (A i)).refinedBy c

namespace SliceCover

variable {atomic : Prop} {A : I → DiskPacking P} {d : J → P → LittleDisk Diagram.Plane}
variable (h : SliceCover atomic v p z A d)
include h

lemma near_cover (s : DiagramFamily v) :
    ∀ᶠ r in 𝓝 (p, z), ∀ y, (v r.1).wire (y, r.2) ≠ 0 →
      ∃ j, y ∈ (d j r.1).openBall := by
  apply DiagramFamily.near_plane (b := fun q x =>
    (v q).wire x ≠ 0 → ∃ j, x.1 ∈ (d j q).openBall)
  · intro y
    by_cases w : (v p).wire (y, z) = 0
    · exact (s.off w).mono fun _ k l => (l k).elim
    · obtain ⟨j, m⟩ := h.cover y w
      exact (near_core ((h.refiningDisk j).continuous.tendsto.comp
            (continuous_fst.tendsto (p, y, z)))
        (continuous_snd.fst.tendsto (p, y, z)) m).mono fun _ b _ => ⟨j, b⟩
  · exact fun q x l w => (w ((s.diagram q).side (x := x) l.le)).elim

lemma near_owns (s : DiagramFamily v) (m : AvoidsSlotEndpoints (v p) z) :
    ∀ᶠ r in 𝓝 (p, z), ∀ g ∈ (v r.1).slots,
      (r.2 ∈ g.box.strip.closedBall ↔ z ∈ g.box.strip.closedBall) ∧
      (r.2 ∈ g.box.strip.closedBall → ∃ j, d j r.1 = g.box.disk) := by
  have t := continuous_fst.tendsto (p, z)
  apply s.slotMembership.eventually_forall_slots t
  intro f a
  have o := m.decision a t (continuous_snd.tendsto (p, z))
  have e := m.decision a t tendsto_const_nhds
  by_cases w : z ∈ (f p).box.strip.closedBall
  · obtain ⟨j, c⟩ := h.owns f a w
    filter_upwards [o, e, t.eventually c]
    exact fun _ b k u => ⟨b.trans k.symm, fun _ => ⟨j, u⟩⟩
  · filter_upwards [o, e]
    exact fun _ b k => ⟨b.trans k.symm, fun i => (w (b.mp i)).elim⟩

variable [Finite J]

lemma near_slabCover (s : DiagramFamily v) (m : AvoidsSlotEndpoints (v p) z) :
    ∀ᶠ e in 𝓝 (z, z), ∀ᶠ q in 𝓝 p,
      SlabCover atomic (v q) (Icc e.1 e.2) (range fun j => d j q) := by
  have r (j) : ∃ k, ∀ᶠ r in 𝓝 (p, z), atomic →
      InjectiveProjection k (v r.1).wire (d j r.1).closedBall r.2 := by
    by_cases a : atomic
    · obtain ⟨k, b⟩ := (h.refiningDisk j).injectiveProjection a
      exact ⟨k, b.mono fun _ e _ => e⟩
    · exact ⟨0, .of_forall fun _ b => (a b).elim⟩
  choose k leg using r
  filter_upwards [near_slab (h.near_cover s), near_slab (h.near_owns s m),
    near_slab (eventually_all.mpr leg)] with e b c f
  filter_upwards [b, c, f] with q cover owner leg
  have included {g : Slot} (hg : g ∈ intersectingSlots (v q) (Icc e.1 e.2)) :
      z ∈ g.box.strip.closedBall :=
    let ⟨t, ht, it⟩ := hg.2
    (owner t ht g hg.1).1.mp it
  constructor
  · intro t ht y w
    obtain ⟨j, u⟩ := cover t ht y w
    exact ⟨_, mem_range_self j, u⟩
  · rintro g ⟨w, t, ht, it⟩
    exact (owner t ht g w).2 it

  · intro g hg a ha e
    apply s.slotMembership.sep hg.1 ha.1 (x := (g.box.disk.c, z))
      ⟨Homothety.center _, included hg⟩
    refine ⟨?_, included ha⟩
    change g.box.disk = a.box.disk at e
    rw [e]; exact Homothety.center _
  · intro g hg x hx
    exact ((s.diagram q).collar hg.1 (x := x)
      ⟨hx.1, (owner x.2 hx.2 g hg.1).1.mpr (included hg)⟩).self_of_nhds
  · rintro a _ ⟨j, rfl⟩
    exact ⟨k j, fun t ht => leg t ht j a⟩

lemma near_sep :
    ∀ᶠ q in 𝓝 p, Pairwise (fun j k => Disjoint (d j q).closedBall (d k q).closedBall) := by
  have h' : ∀ᶠ q in 𝓝 p, ∀ j k, j ≠ k → Disjoint (d j q).closedBall (d k q).closedBall :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => by
      by_cases e : j ≠ k
      · exact (near_apart (h.refiningDisk j).continuous (h.refiningDisk k).continuous
            (h.sep e)).mono fun _ r _ => r
      · exact .of_forall fun _ n => (e n).elim
  exact h'.mono fun _ e j k => e j k

lemma hasSliceCover [Finite I] (s : DiagramFamily v) (m : AvoidsSlotEndpoints (v p) z) :
    HasSliceCover atomic v p z A := by
  choose b belongs contains using fun j => (h.refiningDisk j).nest
  have sub := eventually_all.mpr fun j => eventually_all.mpr (contains j)
  filter_upwards [h.near_slabCover s m] with e he
  filter_upwards [nearCut he, nearCut h.near_sep, nearCut sub,
    eventually_all.mpr (fun j => (h.refiningDisk j).cuts)] with r hCover sep sub pp

  let peg (j) : PlacedLabel (Disk r.source) Unit := ⟨⟨_, pp j⟩, ()⟩
  let c : DiskPacking r.source :=
    ⟨range peg, finite_range _, by
      rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ ne
      exact Or.inl (fun q => sep q (fun x => ne (congrArg peg x)))⟩
  refine ⟨c, ?_, ?_⟩

  · intro q
    have eq : c.disksAt q = range fun j => d j (r.arrow q) := by
      ext a
      constructor
      · rintro ⟨_, ⟨j, hj⟩, rfl⟩
        exact ⟨j, congrArg (fun u => u.base.get q) hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨(peg j).base, ⟨j, rfl⟩, rfl⟩
    rw [eq]
    exact hCover q
  · rintro i _ ⟨j, rfl⟩
    exact ⟨_, ⟨⟨b j i, ()⟩, belongs j i, rfl⟩, footprint_dvd (fun q => sub q j i), trivial⟩

end SliceCover

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {P : Topology.Prism} {I : Type}
variable {atomic : Prop} {v : P → DiagramData} {p : P} {z : ℝ} {A : I → DiskPacking P}

lemma center_core (d : LittleDisk Diagram.Plane) : d.c ∈ d.openBall := by
  rw [Homothety.mem_openBall, sub_self, norm_zero]; exact d.pos

lemma exists_disk_eventually_eq (c : DiskPacking P) {d : P → LittleDisk Diagram.Plane} (b : ContinuousAt d p)
    (h : ∀ᶠ q in 𝓝 p, d q ∈ c.disksAt q) :
    ∃ a ∈ c.disks, ∀ᶠ q in 𝓝 p, d q = a.get q := by
  obtain ⟨a, ha, e⟩ := h.self_of_nhds
  change a.get p = _ at e
  refine ⟨a, ha, ?_⟩
  filter_upwards [h, near_core b.tendsto tendsto_const_nhds (center_core _),
    near_core ((Continuity.continuous_of_diskPlot a.pp).tendsto p) (tendsto_const_nhds (x := (d p).c))
      (by rw [e]; exact center_core _)]
    with q m l r
  exact by_contra fun ne =>
    disjoint_left.mp (c.disksAt_pairwise q m ⟨a, ha, rfl⟩ ne)
      (openBall_subset_closedBall l) (openBall_subset_closedBall r)

def LocalCovers (atomic : Prop) (v : P → DiagramData) (p : P) (z : ℝ) (A : I → DiskPacking P) :=
  ∀ i, ∀ᶠ q in 𝓝 p, SlabCover atomic (v q) {z} ((A i).disksAt q)

lemma slot_refiningDisk (s : DiagramFamily v) (m : AvoidsSlotEndpoints (v p) z)
    (par : LocalCovers atomic v p z A)
    (n : atomic → (v p).slots = ∅)
    {f} (h : LocalSlot (DiagramData.slots ∘ v) p f) (w : z ∈ (f p).box.strip.closedBall) :
    RefiningDisk atomic v p z A (fun q => (f q).box.disk) := by
  have c := (Continuity.disk.tendsto _).comp h.continuous.tendsto
  refine ⟨c, ?_, ?_, fun a => (show f p ∈ (∅ : Set Slot) from n a ▸ h.mem).elim⟩
  · filter_upwards [h.cuts s.slotMembership]
    exact fun _ k => (BoxPlacement.valid.mp k.box).1
  · intro i
    have g : ∀ᶠ q in 𝓝 p, (f q).box.disk ∈ (A i).disksAt q := by
      filter_upwards [par i, h.member, m.decision h tendsto_id tendsto_const_nhds]
      exact fun _ k b r => k.owns _ ⟨b, z, rfl, r.mpr w⟩
    obtain ⟨a, ha, t⟩ := exists_disk_eventually_eq _ c g
    exact ⟨a, ha, t.mono fun _ e => (congrArg (fun d => d.toHomothety.closedBall) e).subset⟩

lemma exists_subdisk {y : Diagram.Plane} (g : ‖y‖ < 1) {U : Set Diagram.Plane} (m : U ∈ 𝓝 y) :
    ∃ d : LittleDisk Diagram.Plane, y ∈ d.openBall ∧ d.closedBall ⊆ U := by
  obtain ⟨ε, h, s⟩ := Metric.mem_nhds_iff.mp m
  obtain ⟨r, r₀, r₁⟩ := exists_between (lt_min h (sub_pos.mpr g))
  obtain ⟨l, b⟩ := lt_min_iff.mp r₁
  let d : LittleDisk Plane := ⟨⟨y, r, r₀⟩, show ‖y‖ + r ≤ 1 by linarith⟩
  refine ⟨d, center_core _, fun w i => s ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact lt_of_le_of_lt ((Homothety.mem_closedBall ..).mp i) l

lemma DiagramFamily.exists_local_projection (s : DiagramFamily v) {y}
    (c : OutsideSlots (v p) (y, z)) :
    ∃ U ∈ 𝓝 y, ∃ k, ∀ᶠ r in 𝓝 (p, z), InjectiveProjection k (v r.1).wire U r.2 := by
  obtain ⟨k, g⟩ := s.has_regularProjection c
  have h : ∀ᶠ r in 𝓝 ((p, z), y, y),
      RegularProjection k (v r.1.1).wire (r.2.1, r.1.2) (r.2.2, r.1.2) :=
    ((continuous_fst.fst.prodMk ((continuous_snd.fst.prodMk continuous_fst.snd).prodMk
      (continuous_snd.snd.prodMk continuous_fst.snd))).tendsto ((p, z), y, y)).eventually
      (s.near_regularProjection c g)

  rw [nhds_prod_eq] at h
  obtain ⟨B, b, R, r, h⟩ := mem_prod_iff.mp h
  rw [nhds_prod_eq] at r
  obtain ⟨U, u, V, w, g⟩ := mem_prod_iff.mp r
  refine ⟨U ∩ V, inter_mem u w, k, ?_⟩
  filter_upwards [b] with q i
  exact injectiveProjection_iff.mpr fun x a y e => @h (q, x, y) ⟨i, g ⟨a.1, e.2⟩⟩

lemma wire_refiningDisk [Finite I] (s : DiagramFamily v)
    (par : LocalCovers atomic v p z A)
    {y} (w : (v p).wire (y, z) ≠ 0) (c : OutsideSlots (v p) (y, z))
    {V : Set Diagram.Plane} (g : V ∈ 𝓝 y) :
    ∃ d, RefiningDisk atomic v p z A (fun _ => d) ∧ y ∈ d.openBall ∧ d.closedBall ⊆ V := by
  have n : ‖y‖ < 1 :=
    lt_of_not_ge fun k => w ((s.diagram p).side (x := (y, z)) k)
  have parent (i) : ∃ b ∈ (A i).disks, y ∈ (b.get p).openBall := by
    obtain ⟨_, ⟨_, h, rfl⟩, e⟩ := (par i).self_of_nhds.cover z rfl y w
    exact ⟨_, h, e⟩
  choose b mem_disks inner using parent
  have h : ∀ᶠ x in 𝓝 y, ∀ i, x ∈ ((b i).get p).openBall :=
    eventually_all.mpr fun i => near_core tendsto_const_nhds tendsto_id (inner i)

  obtain ⟨U, u, k, leg⟩ := s.exists_local_projection c
  obtain ⟨d, m, r⟩ := exists_subdisk n (inter_mem h (inter_mem g u))
  refine ⟨d, ⟨continuousAt_const, ?_, ?_, fun _ => ⟨k, ?_⟩⟩, m,
    fun _ e => (r e).2.1⟩
  · exact .of_forall fun q => (PlacementFamily.stationary q.source d).pp
  · intro i
    refine ⟨b i, mem_disks i, ?_⟩
    filter_upwards [near_nested (f := fun _ => d) continuousAt_const
      ((Continuity.continuous_of_diskPlot (b i).pp).continuousAt (x := p)) (fun _ e => (r e).1 i)]
    exact fun _ s _ e => openBall_subset_closedBall (s e)
  · filter_upwards [leg] with _ e
    exact injectiveProjection_iff.mpr fun _ a _ b =>
      injectiveProjection_iff.mp e _ (r a).2.2 _ (r b).2.2

lemma AvoidsSlotEndpoints.wire (s : DiagramFamily v) (m : AvoidsSlotEndpoints (v p) z)
    {y} (w : (v p).wire (y, z) ≠ 0) : OutsideSlots (v p) (y, z) := by
  intro g hg i
  apply w
  refine ((s.diagram p).collar hg (x := (y, z)) i).self_of_nhds.trans ?_
  have h := m g hg i.2
  rw [Homothety.openBall_real] at h
  exact g.collarWires_gap h.1 h.2

lemma eventually_nearest {S : Set Diagram.Plane} (h : S.Finite) (i : S) :
    ∀ᶠ x in 𝓝 i.val, ∀ j : S, i ≠ j → dist x i.val < dist x j.val := by
  have : Finite S := h
  apply eventually_all.mpr
  intro j
  by_cases e : i = j
  · exact .of_forall fun _ n => (n e).elim
  · have g : dist i.val i.val < dist i.val j.val :=
      (dist_self _).trans_lt (dist_pos.mpr fun a => e (Subtype.ext a))
    filter_upwards [(isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).mem_nhds g]
    exact fun _ m _ => m

lemma AvoidsSlotEndpoints.hasSliceCover [Finite I] (m : AvoidsSlotEndpoints (v p) z)
    (s : DiagramFamily v) (n : atomic → (v p).slots = ∅)
    (fine : FiniteSlices (v p))
    (par : LocalCovers atomic v p z A) :
    HasSliceCover atomic v p z A := by
  let H := {g ∈ (v p).slots | z ∈ g.box.strip.closedBall}
  let S := {y | (v p).wire (y,z) ≠ 0}
  have : Finite H :=
    (s.slotMembership.finite p).subset (show H ⊆ _ from fun _ => And.left)
  have few : S.Finite := s.finite_support_slice fine z
  have : Finite S := few

  choose f follows atP using fun i : H => s.slotMembership.localSlot i.property.1
  have clear (i : S) := m.wire s i.property
  have away (i : S) : ∀ᶠ x in 𝓝 i.val, ∀ j : H, x ∉ j.val.box.disk.closedBall :=
    eventually_all.mpr fun j => near_outer tendsto_const_nhds tendsto_id
      (fun a => clear i j.val j.property.1 ⟨a, j.property.2⟩)

  choose d dent touch sub using fun i : S =>
    wire_refiningDisk s par i.property (clear i) (inter_mem (away i) (eventually_nearest few i))

  change ∀ i : S, ∀ ⦃x⦄, x ∈ (d i).closedBall →
    (∀ j : H, x ∉ j.val.box.disk.closedBall) ∧
    ∀ j : S, i ≠ j → dist x i.val < dist x j.val at sub

  let e (j : H) (q) := (f j q).box.disk
  have eq (j) : e j p = j.val.box.disk := congrArg (fun g => g.box.disk) (atP j)
  suffices b : SliceCover atomic v p z A (Sum.elim (fun i _ => d i) e) from b.hasSliceCover s m
  refine ⟨?_, ?_, fun y w => ⟨.inl ⟨y, w⟩, touch ⟨y, w⟩⟩, ?_⟩
  · rintro (i|j)
    · exact dent i
    · exact slot_refiningDisk s m par n (follows j) (by rw [atP]; exact j.property.2)
  · have dis (i : S) (j : H) : Disjoint (d i).closedBall (e j p).closedBall := by
      rw [eq, disjoint_left]
      intro x a
      exact (sub i a).1 j
    rintro (i|i) (j|j) ne
    · have n : i ≠ j := fun a => ne (congrArg _ a)
      rw [disjoint_left]
      intro x a b
      exact ((sub i a).2 j n).not_gt ((sub j b).2 i n.symm)
    · exact dis i j
    · exact (dis j i).symm
    change Disjoint (e i p).closedBall (e j p).closedBall
    rw [eq, eq, disjoint_left]
    intro x a b
    exact ne (congrArg Sum.inr (Subtype.ext (s.slotMembership.sep i.property.1 j.property.1
      (x := (x, z)) ⟨a, i.property.2⟩ ⟨b, j.property.2⟩)))

  · intro g a w
    let j : H := ⟨g p, a.mem, w⟩
    refine ⟨.inr j, ?_⟩
    filter_upwards [(follows j).stable a s.slotMembership]
    exact fun _ e => congrArg (fun k => k.box.disk) (e.mpr (atP j))

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {P Q : Topology.Prism} {m : ℕ} {I : Type}
variable {atomic : Prop} {z : ℝ}

lemma slabCover_subset {v : DiagramData} {D V} (s : SlabCover atomic v V D) {U} (e : U ⊆ V) :
    SlabCover atomic v U D := by
  have f : intersectingSlots v U ⊆ intersectingSlots v V := by
    rintro _ ⟨m, z, h, r⟩; exact ⟨m, z, e h, r⟩
  refine ⟨fun _ u => s.cover _ (e u), fun _ m => s.owns _ (f m), s.inj.mono f,
    fun _ m _ x => s.collarWires _ (f m) ⟨x.1, e x.2⟩, ?_⟩
  intro a d w
  obtain ⟨k, l⟩ := s.hasInjectiveProjection a d w
  exact ⟨k, fun _ u => l _ (e u)⟩

namespace RefinementProblem
variable {H : RefinementProblem m I} {p : H.parameters}

def pull (H : RefinementProblem m I) (f : Q ⟶ H.parameters) : RefinementProblem m I where
  parameters := Q
  columns i := H.columns i ∘ f
  partitions j := SlabPartition.pull f (H.partitions j)

structure AdmissiblePartitions (H : RefinementProblem m I) (atomic : Prop) : Prop where
  diagramFamily : H.IsFamily
  empty (i p) : atomic → (H.columns i p).slots = ∅
  finiteSlices (i p) : FiniteSlices (H.columns i p)
  admissibleOffCuts (i j) : ∃ pins, AdmissibleOffCuts atomic i (H.columns i) ⟨H.partitions j, pins⟩

def CollaredCut (H : RefinementProblem m I) (p : H.parameters) (z : ℝ) :=
  ∀ i, AvoidsSlots (H.columns i p) z ∧ VerticalSlice (H.columns i) p z

lemma CollaredCut.periphery (s : H.IsFamily) (g : H.CollaredCut p z) :
    ∀ᶠ e in 𝓝 (z, z), ∀ᶠ r in nearCuts p, (H.pull r.arrow).VerticalGap e.1 e.2 := by
  have h : ∀ᶠ x in 𝓝 (p, z), H.CollaredCut x.1 x.2 :=
    eventually_all.mpr fun i => ((s i).near_avoidsSlots (g i).1).and ((s i).near_verticalSlice (g i).2)
  filter_upwards [near_slab h] with e w
  filter_upwards [nearCut w] with r k t m
  refine ⟨fun i q =>
    let ⟨u, v⟩ := k q t m i
    ⟨u, VerticalSlice.regularHeight (s i) v u⟩,
    fun i q y => LocallyVertical.pull (t := DiagramData.wire ∘ H.columns i) (Continuity.prism r.arrow)
      ((k q t m i).2 y)⟩

namespace AdmissiblePartitions
variable (h : H.AdmissiblePartitions atomic)
include h

lemma sharedEndpoint {j} (g : ¬ H.CollaredCut p z) (gap : Gap (H.partitions j) p z) :
    SharedEndpoint (H.partitions j) z := by
  by_contra w
  apply g
  intro i

  obtain ⟨_, s⟩ := h.admissibleOffCuts i j
  exact ⟨s.avoidsSlots _ _ gap, s.verticalSlice _ _ gap fun m => w (s.cutsAreEndpoints z m)⟩

lemma regularCut {j} (t : SharedEndpoint (H.partitions j) z) : H.RegularCut z :=
  fun i q =>
    let ⟨_, s⟩ := h.admissibleOffCuts i j
    ⟨s.avoidsSlots _ _ (t.gap q), s.regularHeight _ _ (t.gap q)⟩

lemma exists_parent (g : ¬ H.CollaredCut p z) (j) :
    ∀ᶠ e in 𝓝 (z, z), (H.RegularCut z → e.1 = z ∨ z = e.2) →
      ∃ t ∈ (H.partitions j).labels, ∀ᶠ q in 𝓝 p, Icc e.1 e.2 ⊆ (t.base.get q).closedBall := by
  by_cases gap : Gap (H.partitions j) p z
  · have t := h.sharedEndpoint g gap
    have c := h.regularCut t
    obtain ⟨⟨a, A, u⟩, ⟨b, B, v⟩⟩ := t
    have r : ∀ᶠ x in 𝓝 (p, z), (a.base.get x.1).lo < x.2 ∧ x.2 < (b.base.get x.1).hi :=
      Eventually.and
        ((isOpen_lt (Continuity.lo.comp ((Continuity.range_scale _).comp continuous_fst))
          continuous_snd).mem_nhds ((a.base.get p).lo_lt_hi.trans_eq (u p)))
        ((isOpen_lt continuous_snd (Continuity.hi.comp ((Continuity.range_scale _).comp continuous_fst))
          ).mem_nhds ((v p).symm.trans_lt (b.base.get p).lo_lt_hi))
    filter_upwards [near_slab r] with e m w
    rcases w c with eq|eq

    · refine ⟨b, B, m.mono fun q k y l => ?_⟩
      rw [Homothety.closedBall_real, v]
      exact ⟨eq.ge.trans l.1, (k y l).2.le⟩
    · refine ⟨a, A, m.mono fun q k y l => ?_⟩
      rw [Homothety.closedBall_real, u]
      exact ⟨(k y l).1.le, l.2.trans eq.ge⟩
  · unfold Gap at gap; push Not at gap
    obtain ⟨a, A, k⟩ := gap
    have r : ∀ᶠ x in 𝓝 (p, z), x.2 ∈ (a.base.get x.1).openBall :=
      near_core (((Continuity.continuous_of_diskPlot a.base.pp).comp continuous_fst).tendsto _)
        (continuous_snd.tendsto _) k
    exact (near_slab r).mono fun _ m _ =>
      ⟨a, A, m.mono fun _ s _ l => openBall_subset_closedBall (s _ l)⟩

lemma payloads {J : Type} [Finite J] (A : J → ColumnPackings H.parameters m)
    (par : ∀ i, LocalCovers atomic (H.columns i) p z (fun j => A j i))
    (mid : ∀ i, AvoidsSlotEndpoints (H.columns i p) z) :
    ∀ᶠ e in 𝓝 (z, z), ∀ᶠ r in nearCuts p, ∃ n : ColumnPackings r.source m,
      (∀ i q, SlabCover atomic (H.columns i (r.arrow q)) (Icc e.1 e.2) ((n i).disksAt q)) ∧
      ∀ j, ColumnPackings.refinedBy (ColumnPackings.pull r.arrow (A j)) n := by
  have g (i) := (mid i).hasSliceCover (h.diagramFamily i) (h.empty i p) (h.finiteSlices i p) (par i)
  unfold HasSliceCover at g
  filter_upwards [eventually_all.mpr g] with e k
  filter_upwards [eventually_all.mpr k] with r b
  choose n s recv using b
  exact ⟨n, s, fun j i => recv i j⟩

lemma mesh [Finite I] (mid : ∀ i, AvoidsSlotEndpoints (H.columns i p) z) :
    ∀ᶠ e in 𝓝 (z, z), z ∈ Icc e.1 e.2 → (H.RegularCut z → e.1 = z ∨ z = e.2) →
      ∀ᶠ r in nearCuts p,
        (H.pull r.arrow).VerticalGap e.1 e.2 ∨
        (H.pull r.arrow).HasPacking atomic e.1 e.2 := by
  by_cases g : H.CollaredCut p z
  · exact (g.periphery h.diagramFamily).mono fun _ k _ _ => k.mono fun _ => Or.inl

  let S := {a ∈ ⋃ j, (H.partitions j).labels | ∀ᶠ q in 𝓝 p, z ∈ (a.base.get q).closedBall}
  have : Finite S :=
    (finite_iUnion fun j => (H.partitions j).finite).subset (show S ⊆ _ from fun _ => And.left)
  let A (a : S) := a.val.payload
  have par (i) : LocalCovers atomic (H.columns i) p z (fun a => A a i) := by
    intro a
    obtain ⟨j, w⟩ := mem_iUnion.mp a.property.1
    obtain ⟨_, b⟩ := h.admissibleOffCuts i j
    exact a.property.2.mono fun q r => slabCover_subset (b.coversSlabs q a.val w)
      (singleton_subset_iff.mpr r)

  filter_upwards [h.payloads A par mid, eventually_all.mpr (h.exists_parent g)]
    with e k l zmem c
  choose t included band using fun j => l j c
  have mem (j) : t j ∈ S :=
    ⟨mem_iUnion.mpr ⟨j, included j⟩, (band j).mono fun _ u => u zmem⟩

  filter_upwards [k, nearCut (eventually_all.mpr band)] with r a u
  obtain ⟨n, s, w⟩ := a
  exact Or.inr ⟨n, s, fun j =>
    ⟨PackedSlab.pull r.arrow (t j), ⟨_, included j, rfl⟩, fun q => u q j, w ⟨t j, mem j⟩⟩⟩

end AdmissiblePartitions
end RefinementProblem

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {m : ℕ} {I : Type} {atomic : Prop}

namespace RefinementProblem
variable (H : RefinementProblem m I)

def contractSlots (b : SlotContraction) : RefinementProblem m I where
  parameters := H.parameters
  columns i := b.contract ∘ H.columns i
  partitions := H.partitions

def restrictedContractions (p : H.parameters) : Filter (RefinementProblem m I) :=
  (nearCuts p).bind (fun r => SlotContraction.smallContractions.map (H.pull r.arrow).contractSlots)

structure AdmissibleAfterContraction (atomic : Prop) : Prop where
  diagramFamily : H.IsFamily
  empty (i p) : atomic → (H.columns i p).slots = ∅
  finiteSlices (i p) : FiniteSlices (H.columns i p)
  admissibleOffCuts : ∀ᶠ b in SlotContraction.smallContractions, ∀ i j, ∃ pins,
    AdmissibleOffCuts atomic i (b.contract ∘ H.columns i) ⟨H.partitions j, pins⟩

variable {H} {p : H.parameters} {x y z : ℝ}

lemma IsFamily.turn (s : H.IsFamily) (b : SlotContraction) :
    (H.contractSlots b).IsFamily :=
  fun i => SlotContraction.diagramFamily (SlotContraction.isPlot_const _ b) (s i)

lemma IsFamily.mul (s : H.IsFamily) (b d : SlotContraction) :
    H.contractSlots (b*d) = (H.contractSlots b).contractSlots d :=
  congrArg (fun v => RefinementProblem.mk H.parameters v H.partitions)
    (show (fun i => (b*d).contract ∘ H.columns i) = (fun i => d.contract ∘ b.contract ∘
          H.columns i) from
      funext fun i => funext fun p => b.contract_mul d ((s i).good p))

lemma IsFamily.pull (s : H.IsFamily) {Q : Topology.Prism} (r : Q ⟶ H.parameters) :
    (H.pull r).IsFamily :=
  fun i => (s i).pull _

lemma RegularCut.turn (s : H.IsFamily) (b : SlotContraction) (h : H.RegularCut z) :
    (H.contractSlots b).RegularCut z :=
  fun i q =>
    ⟨b.avoidsSlots (h i q).1, b.regularHeight ((s i).good q) (h i q).2⟩

lemma VerticalGap.turn (s : H.IsFamily) (b : SlotContraction) (h : H.VerticalGap x y) :
    (H.contractSlots b).VerticalGap x y :=
  fun z mz => ⟨(h z mz).1.turn s b, fun i q =>
    SlotContraction.verticalSlice (fun _ => b) (s i) ((h z mz).1 i q).1 ((h z mz).2 i q)⟩

lemma HasPacking.turn (s : H.IsFamily) (b : SlotContraction) (h : H.HasPacking atomic x y)
    (e : ∀ i q, atomic → (H.columns i q).slots = ∅) :
    (H.contractSlots b).HasPacking atomic x y :=
  let ⟨n, k, u⟩ := h
  ⟨n, fun i q => b.slabCover ((s i).good q) (e i q)
    (DisjointPlacements.disksAt_pairwise ..) (k i q), u⟩

lemma focus_by (s : H.IsFamily) (b : SlotContraction)
    {F : RefinementProblem m I → Prop}
    (k : ∀ᶠ r in nearCuts p, ∀ d, F (((H.contractSlots b).pull r.arrow).contractSlots d)) :
    ∀ᶠ K in H.restrictedContractions p, F K := by
  change ∀ᶠ r in nearCuts p, ∀ᶠ c in SlotContraction.smallContractions,
    F ((H.pull r.arrow).contractSlots c)
  filter_upwards [k] with r w
  refine ⟨b, fun d => ?_⟩
  change F ((H.pull r.arrow).contractSlots (b*d))
  rw [(s.pull r.arrow).mul]
  exact w d

lemma IsFamily.eventualCut (s : H.IsFamily) (b : SlotContraction)
    (k : ∀ i, AvoidsSlots ((H.contractSlots b).columns i p) z ∧ RegularHeight
        ((H.contractSlots b).columns i p) z) :
    EventualCut (H.restrictedContractions p) z := by
  have n :
      ∀ᶠ q in 𝓝 p, ∀ i, AvoidsSlots ((H.contractSlots b).columns i q) z ∧
        RegularHeight ((H.contractSlots b).columns i q) z :=
    eventually_all.mpr fun i =>
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        (((s.turn b i).near_avoidsSlots (k i).1).and ((s.turn b i).near_regularHeight (k i).2))
  apply focus_by s b
  filter_upwards [nearCut n]
  exact fun r w d =>
    RegularCut.turn ((s.turn b).pull r.arrow) d (fun i q => w q i)

lemma centered {v : DiagramData} (s : v.slots.Finite) (z : ℝ) :
    ∀ᶠ b in SlotContraction.smallContractions, AvoidsSlotEndpoints (b.contract v) z ∧
      (z ∉ (fun g => g.box.strip.c) '' v.slots → AvoidsSlots (b.contract v) z) := by
  have r : ∀ᶠ b in SlotContraction.smallContractions, ∀ g ∈ v.slots,
      z ∈ (b.slot g).box.strip.closedBall → z = g.box.strip.c :=
    (eventually_all_finite s).mpr fun g _ => by
      by_cases e : z = g.box.strip.c
      · exact .of_forall fun _ _ => e
      · exact (SlotContraction.miss _ e).mono fun _ n i => (n i).elim
  filter_upwards [r] with b k
  constructor
  · rintro _ ⟨g, m, rfl⟩ i
    change z ∈ (g.box.strip * b.interval).openBall
    rw [Homothety.mem_openBall, SlotContraction.center_mul, k g m i, sub_self, norm_zero]
    exact Homothety.pos _
  · rintro n _ ⟨g, m, rfl⟩ i
    exact n ⟨g, m, (k g m i).symm⟩

namespace AdmissibleAfterContraction

variable (h : H.AdmissibleAfterContraction atomic)
include h

lemma ready :
    ∀ᶠ b in SlotContraction.smallContractions, (H.contractSlots b).AdmissiblePartitions atomic :=
  h.admissibleOffCuts.mono fun b k =>
    ⟨h.diagramFamily.turn b, fun i q m => b.vacant (h.empty i q m),
      fun i q => b.finiteSlices ((h.diagramFamily i).good q) (h.finiteSlices i q), k⟩

lemma dense (p : H.parameters) (lt : x < y) :
    ∃ z ∈ Ioo x y, EventualCut (H.restrictedContractions p) z := by
  have g (i) := (h.diagramFamily i).slotMembership.finite p
  let V (i) := {z | ¬ RegularHeight (H.columns i p) z} ∪ ((fun g => g.box.strip.c) '' (H.columns i p).slots)
  have f : (⋃ i, V i).Finite :=
    finite_iUnion fun i => ((h.diagramFamily i).critical (h.finiteSlices i p)).union ((g i).image _)
  have k : ¬ (Ioo x y ⊆ ⋃ i, V i) :=
    fun s => (Set.Ioo_infinite lt) (f.subset s)
  obtain ⟨z, m, n⟩ := not_subset.mp k
  obtain ⟨b, r⟩ := (eventually_all.mpr fun i => centered (g i) z).exists
  refine ⟨z, m, h.diagramFamily.eventualCut b (fun i =>
    ⟨(r i).2 (fun u => n (mem_iUnion.mpr ⟨i, .inr u⟩)),
    b.regularHeight ((h.diagramFamily i).good p) (by_contra fun u => n (mem_iUnion.mpr ⟨i, .inl u⟩))⟩)⟩

lemma localRefinements [Finite I] (p : H.parameters) :
    LocalRefinements atomic (H.restrictedContractions p) where
  diagramFamily := focus_by h.diagramFamily 1
    (.of_forall fun r d => ((h.diagramFamily.turn 1).pull r.arrow).turn d)
  dense _ _ lt := h.dense p lt
  mesh z _ := by
    obtain ⟨b, t, k⟩ := (h.ready.and (eventually_all.mpr fun i =>
      centered ((h.diagramFamily i).slotMembership.finite p) z)).exists
    filter_upwards [t.mesh (H := H.contractSlots b) (p := p) (z := z) (fun i => (k i).1)] with e w m
    have a := w m.1 (fun c => m.2 (h.diagramFamily.eventualCut b (fun i => c i p)))
    apply focus_by h.diagramFamily b
    filter_upwards [a] with r u d
    exact u.elim
      (fun D => Or.inl (D.turn (t.diagramFamily.pull r.arrow) d))
      (fun D => Or.inr (D.turn (t.diagramFamily.pull r.arrow) d
        (fun i q => t.empty i (r.arrow q))))

lemma local_refinement [Finite I] (p : H.parameters) :
    ∀ᶠ r in nearCuts p, ∃ c,
      (∀ i, (ContractibleCriterion atomic).test i (H.columns i ∘ r.arrow) c) ∧
      ∀ j, (SlabPartition.pull r.arrow (H.partitions j)).refinedBy c.slabPartition := by
  have k : ∀ᶠ r in nearCuts p, ∀ᶠ b in SlotContraction.smallContractions,
      ((H.pull r.arrow).contractSlots b).Refined atomic :=
    (h.localRefinements p).eventually_refined
  filter_upwards [k] with r u
  obtain ⟨b, c, t, w⟩ := u.exists
  exact ⟨c, fun i => ⟨b, t i⟩, w⟩

end AdmissibleAfterContraction
end RefinementProblem

lemma ContractibleCriterion.tops {K : Type} {ν : K → BoundaryPair} (e : atomic → IsEmpty K) :
    (ContractibleCriterion atomic).HasCommonRefinements ν := by
  intro n P v pp f I _ c h p
  let H := RefinementProblem.mk P (fun i => diagramData (v i)) (fun j => (c j).slabPartition)
  have s : H.IsFamily := fun i => (tile_iff.mp (pp i)).1
  have r (i q) : atomic → (H.columns i q).slots = ∅ :=
    fun a => vacant (e a) (v i q)
  suffices k : H.AdmissibleAfterContraction atomic from k.local_refinement (H := H) p
  refine ⟨s, r, f, eventually_all.mpr (fun i => eventually_all.mpr fun j => ?_)⟩
  exact (eventually_admissible (s i) (r i) (h i j)).mono fun _ u => ⟨(c j).cuts, u⟩

lemma markedCriterion_works [Topology.PrismDescent.Descent] {K : Type} {ν : K → BoundaryPair}
    (e : atomic → IsEmpty K) :
    (MarkedCriterion atomic).Resolves ν :=
  (ContractibleCriterion.ofMarkedCriterion e).resolves.mpr
    (GridCriterion.HasCommonRefinements.resolves (ContractibleCriterion.tops e))

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
