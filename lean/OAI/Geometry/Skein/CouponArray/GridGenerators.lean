import OAI.Geometry.Skein.CouponArray.LabeledGrids

/-!
Marking cells gives the generating labeled diagrams and is compatible with taking rows.
-/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open CouponArray

open TangleCategory
variable {k m n : ℕ} {T : OpenManifold k} {s : Set T.X} {K : Type} {ν : K → BoundaryPair}

namespace LabeledDiagram

def bare (ν : K → BoundaryPair) (w : WiredDiagram) (h : w.slots = ∅) : LabeledDiagram ν where
  toWiredDiagram := w
  slotsOfLabel _ := ∅
  mem_slots_iff := by simp [h]
  slot_boundary t := t.elim
  label_unique t := t.elim

lemma slotsOfLabel_empty (w : LabeledDiagram ν) (h : w.slots = ∅) (i) : w.slotsOfLabel i = ∅ :=
  subset_empty_iff.mp ((w.sub i).trans_eq h)

lemma bare_isFamily {v : T.X → LabeledDiagram ν}
    (e : ∀ p ∈ s, (v p).slots = ∅)
    (h : DiagramData.IsRegularFamily T s (fun p => (v p).toDiagramData)) :
    IsFamily T s v :=
  ⟨h, fun i => SlotFamily.empty.congr (fun _ hp => (v _).slotsOfLabel_empty (e _ hp) i)⟩

def vertical (ν : K → BoundaryPair) (c : DiskConfig) : LabeledDiagram ν :=
  bare ν (WiredDiagram.vertical c) rfl

lemma isFamily_vertical {c : T.X → DiskConfig} (h : DiskConfig.IsFamily T s c) :
    IsFamily T s (fun p => vertical ν (c p)) :=
  bare_isFamily (fun _ _ => rfl) (WiredDiagram.vertical_isRegularFamily h)

lemma eq_of_data {w v : LabeledDiagram ν} (b : w.bot = v.bot) (t : w.top = v.top)
    (d : w.delta = v.delta) (a : w.slotsOfLabel = v.slotsOfLabel) : w = v :=
  ext (WiredDiagram.ext (DiagramData.ext_delta b t d (by ext; rw [mem_slots_iff, mem_slots_iff, a]))) a

def rescaleHeight (d : LittleDisk ℝ) (v : LabeledDiagram ν) : LabeledDiagram ν where
  toDiagramData := v.toDiagramData.rescaleHeight d
  regularData := DiagramData.IsRegularFamily.rescaleHeight v.regularData (fun _ _ => Homothety.smoothFamilyAt_const _)
  slotsOfLabel i := Slot.put (heightPlacement d) '' v.slotsOfLabel i
  mem_slots_iff g := by
    constructor
    · rintro ⟨t, h, e⟩
      obtain ⟨i, a⟩ := (v.mem_slots_iff t).mp h
      exact ⟨i, _, a, e⟩
    · rintro ⟨i, t, a, e⟩
      exact ⟨t, v.sub i a, e⟩
  slot_boundary := by rintro _ _ ⟨g,h,rfl⟩; exact v.slot_boundary (g := g) h
  label_unique := by
    rintro _ _ _ ⟨_, h, rfl⟩ ⟨_, a, e⟩
    obtain rfl := Slot.put_inj _ e
    exact v.label_unique h a

end LabeledDiagram

lemma LabeledGrid.match_labeledDiagram {a} {v w : LabeledGrid ν a}
    (s : v.vertexLabel = w.vertexLabel)
    (d : ∀ i, (v.labeledDiagram i).delta = (w.labeledDiagram i).delta)

    (t : ∀ i, (v.labeledDiagram i).slotsOfLabel = (w.labeledDiagram i).slotsOfLabel) :
    v = w :=
  LabeledGrid.ext s (funext fun i => LabeledDiagram.eq_of_data (by rw [bot, bot, s]) (by rw [top, top, s]) (d i) (t i))

def rowsBar (w : ℕ) (f : VerticalBar.Pointwise m n) : PointwiseBar (w, m) (w, n) :=
  Bar.rows _ w f

lemma rows_boxPlacement (w) (f : VerticalBar.Pointwise m n) (i) :
    (rowsBar w f).rectangles i = heightPlacement (f.zone i.2) := by
  have e : (rowsBar w f).horizontal.zone i.1 = 1 :=
    Incidence.mapAlgebra (show (rowsBar w f).horizontal.hit i.1 i.1 from rfl)
  rw [Bar.rectangles, e]; rfl

lemma LabeledGrid.rows_wiredDiagram {w : ℕ} (v : LabeledGrid ν (w, m))
    (f : VerticalBar.Pointwise m n) (x r) :
    ((v.act (rowsBar w f)).labeledDiagram (x, r)).toWiredDiagram =
      f.intervalDiagram (v.diagramGrid.column x) r := by
  change ((rowsBar w f).mapGrid v.diagramGrid).diagram _ = _
  rw [Bar.mapGrid_diagram]
  change (HorizontalBar.id _ _).hor.juxtaposeDiagrams _ _ = _
  rw [HorizontalBar.hor_id, HorizontalPlacement.juxtaposeDiagrams_one]
  rfl

lemma LabeledGrid.rows_vertexLabel {w : ℕ} (v : LabeledGrid ν (w, m))
    (f : VerticalBar.Pointwise m n) (x r) :
    (v.act (rowsBar w f)).vertexLabel x r = v.vertexLabel x (f.vertex r) := by
  change (HorizontalBar.id _ _).hor.mark (fun i => v.vertexLabel i (f.vertex r)) x = _
  rw [HorizontalBar.hor_id, HorizontalPlacement.mark_one]

lemma LabeledGrid.rows_slotsOfLabel {w : ℕ} (v : LabeledGrid ν (w, m))
    (f : VerticalBar.Pointwise m n) (x r i g) :
    g ∈ ((v.act (rowsBar w f)).labeledDiagram (x, r)).slotsOfLabel i ↔
      ∃ j, f.hit j r ∧ g ∈ ((v.labeledDiagram (x, j)).rescaleHeight (f.zone j)).slotsOfLabel i := by
  constructor
  · rintro ⟨⟨y, j⟩, ⟨h, u⟩, t, a, e⟩
    obtain rfl : y = x := h
    rw [rows_boxPlacement] at e
    exact ⟨j, u, t, a, e⟩
  · rintro ⟨j, u, t, a, rfl⟩
    exact ⟨(x, j), ⟨rfl, u⟩, t, a, by rw [rows_boxPlacement]⟩

lemma LabeledGrid.rows_delta {w : ℕ} (v : LabeledGrid ν (w, m)) (f : VerticalBar.Pointwise m n)
    (x r) :
    ((v.act (rowsBar w f)).labeledDiagram (x, r)).delta =
      total (fun j => f.hit j r) (fun j => (heightPlacement (f.zone j)).productScale.push
          (v.labeledDiagram (x, j)).delta) := by
  rw [LabeledGrid.rows_wiredDiagram, VerticalBar.intervalDiagram_delta]; rfl

namespace LabeledDiagram

def placeInRow (i : Fin m) (v : LabeledDiagram ν) : LabeledGrid ν (1, m) where
  vertexLabel _ r := if r ≤ i.castSucc then v.bot else v.top
  labeledDiagram x := if x.2 = i then v else vertical ν (if x.2 < i then v.bot else v.top)
  bot x := by
    split
    · rw [‹x.2 = i›, ite_eq_left le_rfl]
    · exact if_congr
        ((lt_or_gt_of_ne (show x.2 ≠ i from ‹_›)).elim
          (fun h => iff_of_true h h.le) (fun h => iff_of_false h.not_gt h.not_ge)) rfl rfl

  top x := by
    split
    · rw [‹x.2 = i›, ite_eq_right (show ¬ i.succ ≤ i.castSucc from Nat.not_succ_le_self _)]
    · exact rfl

lemma placeInRow_labeledDiagram (v : LabeledDiagram ν) (i : Fin m) (x) :
    (v.placeInRow i).labeledDiagram (x, i) = v :=
  ite_eq_left rfl

lemma placeInRow_vanishesOutside (v : LabeledDiagram ν) {i j : Fin m} (ne : j ≠ i) (x) :
    (v.placeInRow i).labeledDiagram (x, j) = vertical ν (if j < i then v.bot else v.top) :=
  ite_eq_right ne

lemma placeInRow_delta (v : LabeledDiagram ν) {i j : Fin m} (ne : j ≠ i) (x) :
    ((v.placeInRow i).labeledDiagram (x, j)).delta = 0 := by
  rw [placeInRow_vanishesOutside _ ne, DiagramData.delta]
  exact sub_self _

lemma placeInRow_slotsOfLabel (v : LabeledDiagram ν) {i j : Fin m} (ne : j ≠ i) (x l) :
    ((v.placeInRow i).labeledDiagram (x, j)).slotsOfLabel l = ∅ := by
  rw [placeInRow_vanishesOutside _ ne]; rfl

lemma IsFamily.placeInRow {v : T.X → LabeledDiagram ν} (h : IsFamily T s v) (i : Fin m) :
    LabeledGrid.IsFamily T s (fun p => (v p).placeInRow i) := by
  constructor
  · intro x r
    unfold LabeledDiagram.placeInRow
    dsimp only
    split
    · exact h.isRegularFamily.bot
    · exact h.isRegularFamily.top
  · rintro ⟨x, j⟩
    obtain rfl|ne := eq_or_ne j i
    · exact h.congr (fun _ _ => placeInRow_labeledDiagram ..)
    · simp only [placeInRow_vanishesOutside _ ne]
      split
      · exact isFamily_vertical h.isRegularFamily.bot
      · exact isFamily_vertical h.isRegularFamily.top

lemma placeInRow_map (i : Fin m) :
    (plot ν).Map (LabeledGrid.plot ν (1, m)) (placeInRow i) :=
  fun h => LabeledGrid.ok_iff.mpr (IsFamily.placeInRow h i)

lemma cut_pre (f : VerticalBar.Pointwise m n) {i j} (h : f.hit i j) (r) :
    f.vertex r ≤ i.castSucc ↔ r ≤ j.castSucc :=
  let a := (f.uses ..).mp h
  ⟨fun x => not_lt.mp fun y => a.2.not_gt
    (lt_of_le_of_lt ((f.mono (show j.succ ≤ r from y)).trans x) (Nat.lt_succ_self _)),
    fun x => (f.mono x).trans a.1⟩

lemma placeInRow_rows (v : LabeledDiagram ν) (f : VerticalBar.Pointwise m n) {i j} (h : f.hit i j) :
    (v.placeInRow i).act (rowsBar 1 f) = (v.rescaleHeight (f.zone i)).placeInRow j := by
  apply LabeledGrid.match_labeledDiagram
  · funext x r
    rw [LabeledGrid.rows_vertexLabel]
    exact if_congr (cut_pre f h r) rfl rfl
  · rintro ⟨x, r⟩
    rw [LabeledGrid.rows_delta]
    obtain rfl|ne := eq_or_ne r j
    · rw [total_single (p := fun i => f.hit i r) h, placeInRow_labeledDiagram,
          placeInRow_labeledDiagram]
      · exact (DiagramData.rescaleHeight_delta ..).symm
      · intro l _ w; rw [placeInRow_delta _ w, map_zero]

    · rw [placeInRow_delta _ ne]
      exact total_zero fun l u => by
        rw [placeInRow_delta _ (fun (e : l = i) => ne (f.right_unique (e ▸ u) h)), map_zero]
  · rintro ⟨x, r⟩
    funext l
    ext g
    rw [LabeledGrid.rows_slotsOfLabel]
    constructor
    · rintro ⟨a, u, t⟩
      have e : a = i := by
        obtain ⟨_, t, _⟩ := t
        by_contra e
        rw [placeInRow_slotsOfLabel _ e] at t
        exact t
      subst a
      obtain rfl := f.right_unique u h
      rw [placeInRow_labeledDiagram] at *
      exact t
    · obtain rfl|ne := eq_or_ne r j
      · rw [placeInRow_labeledDiagram]
        exact fun t => ⟨i, h, by rwa [placeInRow_labeledDiagram]⟩
      · rw [placeInRow_slotsOfLabel _ ne]; simp

end LabeledDiagram

abbrev InteriorInterval := {d : LittleDisk ℝ // (heightPlacement d).Safe}

namespace InteriorInterval

variable (c : BoundaryPair) (d : InteriorInterval)

def slot : Slot := ⟨c, heightPlacement d.val, d.property⟩

def diagramData : DiagramData where
  bot := c.1
  top := c.2
  wire := (slot c d).collarWires
  slots := {slot c d}

def act (a : LittleDisk ℝ) (d : InteriorInterval) : InteriorInterval :=
  ⟨a*d.val, (heightPlacement.mul ..) ▸ (heightPlacement a).safe_mul _ d.property⟩

lemma slot_act (a) :
    slot c (act a d) = Slot.put (heightPlacement a) (slot c d) :=
  Slot.ext rfl (heightPlacement.mul ..)

lemma diagramData_act (a) :
    diagramData c (act a d) = DiagramData.rescaleHeight a (diagramData c d) := by
  refine DiagramData.ext rfl rfl ?_ ?_
  · simp [DiagramData.rescaleHeight, diagramData, slot_act, Slot.collarWires_put]
  · simp [DiagramData.rescaleHeight, diagramData, slot_act]

lemma low {x : BoxCoordinates} (hx : x.2 ≤ d.val.lo) :
    (diagramData c d).wire x = straight c.1.frame x := by
  rw [diagramData]
  simpa [slot, heightPlacement, DiskConfig.place_one] using (slot c d).collarWires_low hx

lemma high {x : BoxCoordinates} (hx : d.val.hi ≤ x.2) :
    (diagramData c d).wire x = straight c.2.frame x := by
  rw [diagramData]
  simpa [slot, heightPlacement, DiskConfig.place_one] using (slot c d).collarWires_high hx

lemma wire_eq_zero {x : BoxCoordinates} (a : straight c.1.frame x = 0)
    (b : straight c.2.frame x = 0) :
    (diagramData c d).wire x = 0 := by
  rcases le_or_gt x.2 d.val.lo with h|h
  · exact (low c d h).trans a
  rcases le_or_gt d.val.hi x.2 with r|r
  · exact (high c d r).trans b
  exact (slot c d).collarWires_gap h r

def plot : Topology.AffinePlot InteriorInterval := (LittleDisk.plot ℝ).induced Subtype.val

lemma isRegularFamily {d : T.X → InteriorInterval}
    (m : ∀ p ∈ s, Homothety.SmoothFamilyAt T (fun q => (d q).val.toHomothety) s p) :
    DiagramData.IsRegularFamily T s (fun q => diagramData c (d q)) := by
  have l := (WiredDiagram.vertical c.1).isRegularFamily (P := T) (s := s)
  have r := (WiredDiagram.vertical c.2).isRegularFamily (P := T) (s := s)
  have side (p) (hp : p ∈ s) (x : BoxCoordinates) (hx : 1 ≤ ‖x.1‖) :
      ∀ᶠ z in fiberNhds s (p, x), (diagramData c (d z.1)).wire z.2 = 0 :=
    ((l.side p hp x hx).and (r.side p hp x hx)).mono fun _ h => wire_eq_zero c _ h.1 h.2
  have ct (p) (hp : p ∈ s) (x : BoxCoordinates) (y : ℝ) :
      Tendsto (fun z => (d z.1).val.f y) (fiberNhds s (p, x)) (𝓝 ((d p).val.f y)) :=

    ((((m p hp).f (smoothAt_const (B := vec ℝ) y).smoothGermWithin).continuous hp).tendsto.comp (show Tendsto Prod.fst (fiberNhds s (p, x)) (𝓝[s] p) from
      continuousWithinAt_fst.tendsto_nhdsWithin (fun _ => id)))
  have zct (p : T.X) (x : BoxCoordinates) : Tendsto (fun z => z.2.2) (fiberNhds s (p, x)) (𝓝 x.2) :=
    continuousWithinAt_snd.snd
  have lo (p) (hp : p ∈ s) (x : BoxCoordinates) (h : x.2 < (d p).val.lo) :
      ∀ᶠ z in fiberNhds s (p, x), (diagramData c (d z.1)).wire z.2 = straight c.1.frame z.2 :=
    (Filter.Tendsto.eventually_lt (zct p x) (ct p hp x (-1)) h).mono fun _ a => low c _ a.le
  have hi (p) (hp : p ∈ s) (x : BoxCoordinates) (h : (d p).val.hi < x.2) :
      ∀ᶠ z in fiberNhds s (p, x), (diagramData c (d z.1)).wire z.2 = straight c.2.frame z.2 :=
    (Filter.Tendsto.eventually_lt (ct p hp x 1) (zct p x) h).mono fun _ a => high c _ a.le
  refine ⟨DiskConfig.isFamily_const _, DiskConfig.isFamily_const _, ?_, ?_, side,
    fun p hp x h => lo p hp x (h.trans_lt (d p).property.1),
    fun p hp x h => hi p hp x ((d p).property.2.trans_le h)⟩
  · exact ⟨Unit, fun _ q => slot c (d q), inferInstance,
      fun _ => ⟨fun _ _ _ _ => rfl, fun p hp => heightPlacement.isSmoothFamily (m p hp)⟩,
      fun _ _ => range_const, fun _ _ _ _ _ _ _ => rfl⟩
  · intro p hp x
    constructor

    · intro clear
      rcases lt_or_ge x.2 (d p).val.lo with h|h
      · exact ((l.regularAt p hp x).regular (fun _ e => e.elim)).congr
          ((lo p hp x h).mono fun _ => Eq.symm)
      rcases lt_or_ge (d p).val.hi x.2 with g|g
      · exact ((r.regularAt p hp x).regular (fun _ e => e.elim)).congr
          ((hi p hp x g).mono fun _ => Eq.symm)
      refine regularFamilyAt_zero.congr ((side p hp x ?_).mono fun _ => Eq.symm)
      refine not_lt.mp fun hy => clear (slot c (d p)) rfl ⟨?_, ?_⟩
      · refine ((1 : Homothety Diagram.Plane).mem_closedBall _).mpr ?_
        change ‖x.1 - 0‖ ≤ 1
        rw [sub_zero]; exact hy.le
      · exact (d p).val.closedBall_real ▸ (show x.2 ∈ Icc _ _ from ⟨h, g⟩)
    · refine Eventually.of_forall fun z a ha _ => ?_
      obtain rfl : a = slot c (d z.1) := ha
      rfl

def get {P : Topology.Prism} (t : Inner P) (p : P) : InteriorInterval := ⟨t.val.get p, t.property p⟩

lemma valid_get {P : Topology.Prism} (t : Inner P) : plot.IsPlot (get t) :=
  Topology.AffinePlot.IsPlot.induce P.cell t.val.pp

end InteriorInterval

namespace Generator

variable (ν : K → BoundaryPair) (i : K) (d : InteriorInterval)

def labeledDiagram : LabeledDiagram ν where
  toDiagramData := d.diagramData (ν i)
  regularData := InteriorInterval.isRegularFamily _ (fun _ _ => Homothety.smoothFamilyAt_const _)
  slotsOfLabel j := if j = i then {d.slot (ν i)} else ∅
  mem_slots_iff g := by
    constructor
    · intro h
      exact ⟨i, by rw [ite_eq_left rfl]; exact h⟩
    · rintro ⟨j, h⟩
      split at h
      · exact h
      · exact h.elim
  slot_boundary := by
    intro g j h; split at h
    · subst j
      obtain rfl := Set.mem_singleton_iff.mp h
      rfl
    · exact h.elim
  label_unique := by
    intro g j l h t
    split at h
    · split at t
      · subst j; subst l; rfl
      · exact t.elim
    · exact h.elim

lemma labeledDiagram_inj : Injective (labeledDiagram ν i) := by
  intro d e h
  have a := congrArg (fun v => v.slots) h
  change ({d.slot _} : Set Slot) = {e.slot _} at a
  rw [singleton_eq_singleton_iff] at a
  exact Subtype.ext (congrArg (fun g => g.box.strip) a)

lemma labeledDiagram_act (a) :
    labeledDiagram ν i (d.act a) = (labeledDiagram ν i d).rescaleHeight a := by
  refine LabeledDiagram.ext (WiredDiagram.ext (InteriorInterval.diagramData_act ..))
    (funext fun l => ?_)
  simp only [labeledDiagram, LabeledDiagram.rescaleHeight, InteriorInterval.slot_act]
  split <;> simp

lemma labeledDiagram_labels : (labeledDiagram ν i d).labels = {i} := by
  refine Multiset.ext.mpr fun j => ?_
  rw [LabeledDiagram.count]
  simp [labeledDiagram, Multiset.count_singleton]
  split <;> simp

lemma isFamily {d : T.X → InteriorInterval}
    (m : ∀ p ∈ s, Homothety.SmoothFamilyAt T (fun q => (d q).val.toHomothety) s p) :
    LabeledDiagram.IsFamily T s (fun p => labeledDiagram ν i (d p)) := by
  have h := InteriorInterval.isRegularFamily (ν i) m
  refine ⟨h, fun j => ?_⟩
  simp only [labeledDiagram]
  split
  · exact h.slotFamily
  · exact SlotFamily.empty

lemma labeledDiagram_map : InteriorInterval.plot.Map (LabeledDiagram.plot ν) (labeledDiagram ν i) :=
  fun h => isFamily ν i h

def labeledGrid (r : Fin m) (d : InteriorInterval) := (labeledDiagram ν i d).placeInRow r

lemma labeledGrid_labeledDiagram (r : Fin m) (d) :
    (labeledGrid ν i r d).labeledDiagram (0, r) = labeledDiagram ν i d :=
  LabeledDiagram.placeInRow_labeledDiagram ..

lemma labeledGrid_inj (r : Fin m) : Injective (labeledGrid ν i r) :=
  fun _ _ h => labeledDiagram_inj ν i
    (by rw [← labeledGrid_labeledDiagram _ _ r, h, labeledGrid_labeledDiagram])

lemma labeledGrid_rows (f : VerticalBar.Pointwise m n) {r l} (h : f.hit r l) (d) :
    (labeledGrid ν i r d).act (rowsBar 1 f) = labeledGrid ν i l (d.act (f.put h)) := by
  rw [labeledGrid, labeledGrid, LabeledDiagram.placeInRow_rows _ f h, Incidence.mapAlgebra h,
      labeledDiagram_act]

lemma labeledGrid_map (r : Fin m) :
    InteriorInterval.plot.Map (LabeledGrid.plot ν _) (labeledGrid ν i r) :=
  fun h => LabeledDiagram.placeInRow_map r (labeledDiagram_map ν i h)

def gridFamily {P : Topology.Prism} (r : Fin m) (t : Inner P) : GridFamily ν P (1, m) :=
  ⟨_, (InteriorInterval.valid_get t).map (Topology.AffinePlot.Map.piece (labeledGrid_map ν i r))⟩

end Generator

def generators (ν : K → BoundaryPair) : ElementaryCoupons (gridDiagram ν) where
  elementaryCoupon i := Generator.gridFamily ν i
  at_charge {P} _ i r t := by
    change ((Generator.labeledGrid ν i r (InteriorInterval.get t P.point)).labeledDiagram
        (0, r)).labels = _
    rw [Generator.labeledGrid_labeledDiagram, Generator.labeledDiagram_labels]
  off_charge {P} _ i r t j ne := by
    change ((Generator.labeledGrid ν i r (InteriorInterval.get t P.point)).labeledDiagram
        (0, j)).labels = _
    rw [Generator.labeledGrid, LabeledDiagram.placeInRow_vanishesOutside _ ne.symm,
        LabeledDiagram.labels_eq_zero_iff]
    rfl
  unique i r t u e :=
    Subtype.ext <| PlacementFamily.ext fun p => congrArg Subtype.val
      (show InteriorInterval.get t p = InteriorInterval.get u p from
        Generator.labeledGrid_inj ν i r (congrArg (fun z => z.get p) e))
  pull _ _ _ _ := rfl
  rows f i _ t _ h := GridFamily.eq fun p => Generator.labeledGrid_rows ν i (f.eval p) h (InteriorInterval.get t p)

end

end OAI.Geometry.Skein.CouponArray.Diagram
