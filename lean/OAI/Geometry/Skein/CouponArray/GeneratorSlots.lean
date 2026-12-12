import OAI.Geometry.Skein.CouponArray.BoxRestriction
import OAI.Geometry.Skein.CouponArray.GridGenerators

/-!
A generator slot determines the partition and boundary labels of a single strip.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein

open Diagram

namespace GeneratorSlot
variable {P : Topology.Prism} {K : Type} {ν : K → BoundaryPair}

def slot (c : K) (t : InteriorInterval) (ν : K → BoundaryPair) := t.slot (ν c)

lemma in_labels (c : K) (t : InteriorInterval) :
    slot c t ν ∈ (Generator.labeledDiagram ν c t).slotsOfLabel c := by
  change _ ∈ if _ then _ else _
  rw [ite_eq_left rfl]; rfl

lemma height (g : P → Slot) (m : SlotSetFamily (fun p => {g p})) :
    ∃ t : CouponArray.Inner P, ∀ p, t.val.get p = (g p).box.strip :=
  ⟨⟨⟨_, (BoxPlacement.valid.mp (slotSetFamily_single m).box).2⟩, fun p => (g p).safe⟩,
    fun _ => rfl⟩

lemma generator_track {m : ℕ} (k : K) (j : Fin m) (t : CouponArray.Inner P) (p) :
    cellDiagram (Generator.gridFamily ν k j t) (0, j) p = Generator.labeledDiagram ν k
      (InteriorInterval.get t p) :=
  Generator.labeledGrid_labeledDiagram ..

lemma full_unit {m : ℕ} (atomic : Prop) (v : P → LabeledDiagram ν)
    (scene : DiagramFamily (diagramData v)) (s : ColumnPackings P m) (i : Fin m) :
    Admissible atomic (diagramData v) (DisjointPlacements.singleton s) i ↔
      ∀ p, SlabCover atomic (diagramData v p) (1 : LittleDisk ℝ).closedBall ((s i).disksAt p) := by
  have endgap (p : P) (z : ℝ) (h : Gap (DisjointPlacements.singleton s) p z) :
      z ∉ Ioo (-1 : ℝ) 1 := by
    have e : z ∉ (1 : LittleDisk ℝ).openBall := h ⟨1, s⟩ rfl
    rwa [Homothety.openBall_real, LittleDisk.one_lo, LittleDisk.one_hi] at e
  constructor
  · exact fun h p => h.coversSlabs p ⟨1, s⟩ rfl
  · intro h
    refine ⟨?_, fun p z g => avoidsSlots_end _ (endgap p z g),
      fun p z g => scene.verticalSlice_end _ (endgap p z g)⟩
    rintro p r hr
    obtain rfl := (DisjointPlacements.mem_singleton ..).mp hr
    exact h p

lemma singleton_guest {v : LabeledDiagram ν}
    {atomic : Prop} (t : SlabCover atomic v.toDiagramData (1 : LittleDisk ℝ).closedBall {1})
    {g} (hg : g ∈ v.slots) :
    v.slots = {g} ∧ g.box.disk = 1 ∧
      EqOn v.wire g.collarWires (g.box.disk.closedBall ×ˢ (1 : LittleDisk ℝ).closedBall) := by
  have test y (hy : y ∈ v.slots) :
      y ∈ intersectingSlots v.toDiagramData (1 : LittleDisk ℝ).closedBall := by
    rw [intersectingSlots_one]; exact hy
  have e y (hy : y ∈ v.slots) : y.box.disk = 1 := t.owns _ (test y hy)
  refine ⟨Set.ext (fun _ => ?_), e g hg, t.collarWires _ (test _ hg)⟩
  constructor
  · exact fun hy => t.inj (test _ hy) (test _ hg) ((e _ hy).trans (e _ hg).symm)
  · rintro rfl; exact hg

lemma labels_eq {v w : LabeledDiagram ν} {g : Slot} {k : K}
    (a : v.slots = {g}) (b : w.slots = {g})
    (i : g ∈ v.slotsOfLabel k) (j : g ∈ w.slotsOfLabel k) : v.slotsOfLabel = w.slotsOfLabel := by
  funext l; apply Set.ext; intro r
  constructor
  · intro h
    obtain rfl : r = g := a.subset (v.sub l h)
    exact (v.label_unique i h) ▸ j
  · intro h
    obtain rfl : r = g := b.subset (w.sub l h)
    exact (w.label_unique j h) ▸ i

lemma identify {v : LabeledDiagram ν}
    {atomic : Prop} (test : SlabCover atomic v.toDiagramData (1 : LittleDisk ℝ).closedBall {1})
    {c : K} {g} (hg : g ∈ v.slotsOfLabel c)
    (t : InteriorInterval) (et : t.val = g.box.strip) :
    v = Generator.labeledDiagram ν c t := by
  obtain ⟨slotMembership, disk, e⟩ := singleton_guest test (v.sub _ hg)
  have key : slot c t ν = g :=
    Slot.ext (v.slot_boundary hg).symm (congrArg₂ BoxPlacement.mk disk.symm et)
  apply tile_ext
  · intro x hx
    rcases le_total 1 ‖x.1‖ with l|l
    · rw [v.side l, (Generator.labeledDiagram ν c t).side l]
    change v.wire x = (slot c t ν).collarWires x
    rw [key]
    refine e ⟨?_, (one_body.symm ▸ hx)⟩
    rw [disk, Homothety.mem_closedBall]
    change ‖x.1 - 0‖ ≤ 1
    rwa [sub_zero]
  · exact labels_eq slotMembership (by rw [← key]; rfl) hg (key ▸ in_labels ..)

lemma easy {atomic : Prop} {x : GridFamily ν P (1, 1)} {d : GridPartition P (1, 1)} {k : K}
    (allow : AdmissibleGrid atomic x d) (hwhole : GridPartition.IsWhole d)
    (charge : k ∈ (gridDiagram ν).charge x (0, 0)) : (generators ν).SingleCoupon k x := by
  obtain rfl := hwhole
  let v := cellDiagram x (0, 0)
  have scene : DiagramFamily (diagramData v) := thread_diagramFamily _ _
  have test (p) : SlabCover atomic (v p).toDiagramData (1 : LittleDisk ℝ).closedBall {1} := by
    rw [← DisjointPlacements.singleton_disksAt p]
    exact (full_unit _ _ scene (ColumnPackings.whole P 1) 0).mp (allow 0 0) p
  have ex (p) : ∃ g, g ∈ (v p).slotsOfLabel k :=
    ((v p).labels_mem k).mp (by rw [charge_get x (0, 0) p] at charge; exact charge)
  choose g hg using ex
  have e : (DiagramData.slots ∘ diagramData v) = fun p => {g p} :=
    funext fun p => (singleton_guest (test p) ((v p).sub k (hg p))).1
  obtain ⟨t, et⟩ := height g (e ▸ scene.slotMembership)
  refine ⟨0, t, singleRow_ext ?_⟩
  intro i p
  obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
  exact (generator_track ..).trans ((identify (test p) (hg p) _ (et p)).symm)

lemma isWhole_of_singleCoupon {atomic : Prop} {x : GridFamily ν P (1, 1)} {d : GridPartition P (1, 1)} {k : K}
    (allow : AdmissibleGrid atomic x d) (row : GridPartition.Row d)
      (easy : (generators ν).SingleCoupon k x) :
    GridPartition.IsWhole d := by
  obtain ⟨j, t, rfl⟩ := easy
  change d = GridPartition.whole _ _
  funext r
  obtain rfl : r = j := @Subsingleton.elim (Fin 1) _ _ _
  obtain ⟨s, hs⟩ := row r
  rw [hs]
  apply congrArg DisjointPlacements.singleton; funext i
  obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
  apply DisjointPlacements.singleton_of_one; intro p
  have a :
      Admissible atomic (cellData (Generator.gridFamily ν k r t) (0, r))
        (DisjointPlacements.singleton s) 0 :=
    hs ▸ allow 0 r
  have test := (full_unit _ _ (thread_diagramFamily _ _) _ _).mp a p
  apply test.owns (slot k (InteriorInterval.get t p) ν)
  rw [intersectingSlots_one]
  change _ ∈ (cellDiagram (Generator.gridFamily ν k r t) (0, r) p).slots
  rw [generator_track]; rfl

lemma unitDisk_covers {v : LabeledDiagram ν}
    (owns : ∀ g ∈ v.slots, g.box.disk = 1 ∧ v.wire = g.collarWires)
    (few : v.slots.Subsingleton) :
    SlabCover False v.toDiagramData (1 : LittleDisk ℝ).closedBall {1} := by
  constructor
  · intro z _ y w
    refine ⟨1, rfl, ?_⟩
    rw [Homothety.mem_openBall]
    change ‖y - 0‖ < 1
    rw [sub_zero]
    exact lt_of_not_ge fun l => w (v.side (x := (y, z)) l)
  · rw [intersectingSlots_one]
    exact fun _ h => (owns _ h).1
  · rw [intersectingSlots_one]
    exact fun _ h _ k _ => few h k
  · rw [intersectingSlots_one]
    exact fun _ h _ _ => congrFun (owns _ h).2 _
  · exact fun h => h.elim

lemma whole {n} (k : K) (j : Fin n) (t : CouponArray.Inner P) :
    AdmissibleGrid False ((generators ν).elementaryCoupon k j t) (GridPartition.whole _ _) := by
  intro i r
  obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
  apply (full_unit _ _ (thread_diagramFamily (Generator.gridFamily ν k j t) (0, r))
      (ColumnPackings.whole P 1) 0).mpr
  intro p
  change SlabCover False ((Generator.labeledGrid ν k j (InteriorInterval.get t p)).labeledDiagram
      (0, r)).toDiagramData _
    ((DisjointPlacements.singleton _).disksAt p)
  rw [DisjointPlacements.singleton_disksAt]
  by_cases e : r = j
  · subst r
    rw [Generator.labeledGrid_labeledDiagram]
    apply unitDisk_covers _ subsingleton_singleton
    rintro g hg
    obtain rfl : g = slot k (InteriorInterval.get t p) ν := hg
    exact ⟨rfl, rfl⟩
  · rw [Generator.labeledGrid, LabeledDiagram.placeInRow_vanishesOutside _ e]
    exact unitDisk_covers (fun _ h => h.elim) subsingleton_empty

end GeneratorSlot

variable {P : Topology.Prism} {K : Type} {ν : K → BoundaryPair} {m n l : ℕ}

namespace Rows

variable (g : VerticalBar (Height P) l n)

def composeRows (x : GridFamily ν P (m, l)) : GridFamily ν P (m, n) :=
  GridFamily.mapBar (.rows _ m g) x

def composePartition (b : GridPartition P (m, l)) : GridPartition P (m, n) :=
  GridPartition.mapBar (.rows _ m g) b

lemma stars (x : GridFamily ν P (m, l)) (i j p) :
    vertexConfig (composeRows g x) i j p = vertexConfig x i (g.vertex j) p :=
  (x.get p).rows_vertexLabel (g.eval p) i j

lemma labels (x : GridFamily ν P (m, l)) (i j p k a) :
    a ∈ (cellDiagram (composeRows g x) (i, j) p).slotsOfLabel k ↔
      ∃ u, ∃ h : g.hit u j, ∃ b ∈ (cellDiagram x (i, u) p).slotsOfLabel k,
        Slot.put (heightPlacement ((g.put h).get p)) b = a := by
  refine ((x.get p).rows_slotsOfLabel (g.eval p) i j k a).trans ?_
  apply exists_congr; intro u
  have e (h : g.hit u j) :
      (g.eval p).zone u = (g.put h).get p :=
    Incidence.mapAlgebra (f := (g.eval p).toIncidence) h
  constructor
  · rintro ⟨h, b, r, q⟩
    exact ⟨h, b, r, by rw [← e]; exact q⟩
  · rintro ⟨h, b, r, q⟩
    exact ⟨h, b, r, by rw [e h]; exact q⟩

lemma slotMembership (x : GridFamily ν P (m, l)) (i j p a) :
    a ∈ (cellDiagram (composeRows g x) (i, j) p).slots ↔
      ∃ u, ∃ h : g.hit u j, ∃ b ∈ (cellDiagram x (i, u) p).slots,
        Slot.put (heightPlacement ((g.put h).get p)) b = a := by
  rw [LabeledDiagram.mem_slots_iff]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨u, h, b, r, q⟩ := (labels ..).mp hk
    exact ⟨u, h, b, (LabeledDiagram.mem_slots_iff ..).mpr ⟨k, r⟩, q⟩
  · rintro ⟨u, h, b, hb, q⟩
    obtain ⟨k, r⟩ := (LabeledDiagram.mem_slots_iff ..).mp hb
    exact ⟨k, (labels ..).mpr ⟨u, h, b, r, q⟩⟩

lemma putStrip (d : LittleDisk ℝ) (b : Slot) :
    (Slot.put (heightPlacement d) b).box.strip = d * b.box.strip := rfl

end Rows

namespace GeneratorSlot

lemma split (g : VerticalBar (Height P) l n)
    (inj : Injective (Rows.composeRows g : GridFamily ν P (1, l) → _))
    {x : GridFamily ν P (1, l)} {k : K} (h : (generators ν).SingleCoupon k (Rows.composeRows g x)) :
    (generators ν).SingleCoupon k x := by
  obtain ⟨j, t, e⟩ := h
  let a (p : P) := slot k (InteriorInterval.get t p) ν
  have tr (p) : cellDiagram (Rows.composeRows g x) (0, j) p =
      Generator.labeledDiagram ν k (InteriorInterval.get t p) := e ▸ generator_track ..
  have slotMembership (p) : (cellDiagram (Rows.composeRows g x) (0, j) p).slots = {a p} := by
    rw [tr]; rfl
  have mem : a P.point ∈ (cellDiagram (Rows.composeRows g x) (0, j) P.point).slots := by
    rw [slotMembership]; rfl
  obtain ⟨u, h, b, hb, _⟩ := (Rows.slotMembership ..).mp mem
  let G (p : P) := (cellDiagram x (0, u) p).slots
  have m : SlotSetFamily G := (thread_diagramFamily _ _).slotMembership
  have fin (p) : (G p).Finite := WiredDiagram.finite _
  have ne (p) : (G p).Nonempty := by
    rw [← ncard_pos (fin p), m.card p P.point]
    exact (ncard_pos (fin _)).mpr ⟨b, hb⟩

  have put (p y) (hy : y ∈ G p) :
      Slot.put (heightPlacement ((g.put h).get p)) y = a p := by
    rw [← mem_singleton_iff, ← slotMembership]
    exact (Rows.slotMembership ..).mpr ⟨u, h, y, hy, rfl⟩
  choose b hb using ne
  have sing : G = fun p => {b p} := by
    funext p; apply Set.ext; intro y
    exact ⟨fun hy => Slot.put_inj _ ((put p y hy).trans (put p _ (hb p)).symm),
      by rintro rfl; exact hb p⟩

  obtain ⟨s, hs⟩ := height b (sing ▸ m)
  have eq : Inner.act (g.put h) s = t := by
    apply Subtype.ext; apply PlacementFamily.ext; intro p
    change _ * (s.val.get p) = _
    rw [hs, ← Rows.putStrip, put p _ (hb p)]
    rfl
  exact ⟨u, s, inj (((generators ν).rows g k u s j h).trans (by rw [eq]; exact e))⟩

end GeneratorSlot

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
