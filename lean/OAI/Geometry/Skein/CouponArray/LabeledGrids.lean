import OAI.Geometry.Skein.CouponArray.PictureArrays

/-!
A grid of labeled tangles determines a diagram with the prescribed cell labels and collar germs.
-/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open CouponArray

variable {m n : ℕ} {T : OpenManifold m} {s : Set T.X}

lemma SlotFamily.fixed {w : Set Slot} (f : w.Finite)
    (h : ∀ g ∈ w, ∀ r ∈ w, ∀ x, x ∈ g.block → x ∈ r.block → g = r) :
    SlotFamily T s (fun _ => w) :=
  ⟨w, fun g _ => g, f, fun _ => Slot.isFamily_const _,
    fun _ _ => Subtype.range_val,
    fun _ _ _ _ _ a b => Subtype.ext (h _ (Subtype.property _) _ (Subtype.property _) _ a b)⟩

lemma WiredDiagram.finite (w : WiredDiagram) : w.slots.Finite :=
  w.regularData.slotFamily.finite (p := (0 : ℝ)) trivial

lemma WiredDiagram.sep (w : WiredDiagram) {g r} (hg : g ∈ w.slots) (hr : r ∈ w.slots)
    {x : BoxCoordinates} (a : x ∈ g.block) (b : x ∈ r.block) : g = r :=
  w.regularData.slotFamily.sep (p := (0 : ℝ)) trivial hg hr a b

lemma WiredDiagram.slotFamily_sub (w : WiredDiagram) {u : Set Slot} (h : u ⊆ w.slots) :
    SlotFamily T s (fun _ => u) :=
  .fixed (w.finite.subset h) fun _ a _ b _ => w.sep (h a) (h b)

lemma SlotFamily.card {w : T.X → Set Slot} (h : SlotFamily T s w) {p q} (a : p ∈ s) (b : q ∈ s) :
    (w p).ncard = (w q).ncard := by
  obtain ⟨I, g, _, _, e, d⟩ := h
  have k (x) (hx : x ∈ s) : (w x).ncard = Nat.card I := by
    rw [← e _ hx]

    exact ncard_range_of_injective fun i j l =>
      d x hx i j _ (BoxPlacement.center _) (by rw [← l]; exact BoxPlacement.center _)
  rw [k _ a, k _ b]

variable {K : Type}

structure LabeledDiagram (ν : K → BoundaryPair) extends WiredDiagram where
  slotsOfLabel : K → Set Slot
  mem_slots_iff (g) : g ∈ slots ↔ ∃ k, g ∈ slotsOfLabel k
  slot_boundary : ∀ {g k}, g ∈ slotsOfLabel k → g.boundaryPair = ν k
  label_unique : ∀ {g k l}, g ∈ slotsOfLabel k → g ∈ slotsOfLabel l → k = l

variable {ν : K → BoundaryPair}

namespace LabeledDiagram
variable (w : LabeledDiagram ν)

lemma ext {u v : LabeledDiagram ν} (p : u.toWiredDiagram = v.toWiredDiagram)
    (e : u.slotsOfLabel = v.slotsOfLabel) :
    u = v := by
  cases u; cases v; cases p; cases e; rfl

lemma sub (k) : w.slotsOfLabel k ⊆ w.slots := fun _ h => (w.mem_slots_iff _).mpr ⟨_, h⟩

lemma finite_slotsOfLabel (k) : (w.slotsOfLabel k).Finite := w.finite.subset (w.sub k)

def label (g : w.slots) : K := ((w.mem_slots_iff _).mp g.property).choose

lemma label_iff (g : w.slots) (k) : w.label g = k ↔ g.val ∈ w.slotsOfLabel k :=
  have h := ((w.mem_slots_iff _).mp g.property).choose_spec
  ⟨fun e => e ▸ h, fun a => w.label_unique h a⟩

def labels : Multiset K :=
  Finsupp.toMultiset (Finsupp.ofSupportFinite (fun k => (w.slotsOfLabel k).ncard) (by
    have : Finite w.slots := w.finite
    refine (finite_range w.label).subset fun k hk => ?_
    obtain ⟨g, h⟩ := (ncard_pos (w.finite_slotsOfLabel k)).mp (Nat.pos_of_ne_zero hk)

    exact ⟨⟨g, w.sub k h⟩, (w.label_iff _ _).mpr h⟩))

lemma count (k) : w.labels.count k = (w.slotsOfLabel k).ncard := by
  rw [labels, Finsupp.count_toMultiset]
  rfl

lemma labels_mem (k) : k ∈ w.labels ↔ (w.slotsOfLabel k).Nonempty := by
  rw [← Multiset.count_pos, count, ncard_pos (w.finite_slotsOfLabel k)]

lemma labels_eq_zero_iff : w.labels = 0 ↔ w.slots = ∅ := by
  simp [Multiset.eq_zero_iff_forall_notMem, labels_mem, eq_empty_iff_forall_notMem, mem_slots_iff,
    Set.not_nonempty_iff_eq_empty]
  exact forall_comm

structure IsFamily (T : OpenManifold m) (s : Set T.X) (v : T.X → LabeledDiagram ν) : Prop where
  isRegularFamily : DiagramData.IsRegularFamily T s (fun p => (v p).toDiagramData)
  slotsOfLabel (k) : SlotFamily T s (fun p => (v p).slotsOfLabel k)

lemma IsFamily.reparam {v : T.X → LabeledDiagram ν} (h : IsFamily T s v)
    {U : OpenManifold n} {t : Set U.X} {j : U.X → T.X}
    (hj : ∀ y ∈ t, SmoothGermWithin U T j t y) (i : MapsTo j t s) :
    IsFamily U t (v ∘ j) :=
  ⟨h.isRegularFamily.reparam hj i, fun k => (h.slotsOfLabel k).reparam hj i⟩

lemma IsFamily.congr {v z : T.X → LabeledDiagram ν} (h : IsFamily T s v) (e : EqOn z v s) :
    IsFamily T s z :=
  ⟨h.isRegularFamily.congr (fun _ hx => by rw [e hx]),
    fun k => (h.slotsOfLabel k).congr (fun _ hx => by rw [e hx])⟩

lemma isFamily_const : IsFamily T s (fun _ => w) :=
  ⟨w.toWiredDiagram.isRegularFamily, fun k => w.slotFamily_sub (w.sub k)⟩

def plot (ν : K → BoundaryPair) : Topology.AffinePlot (LabeledDiagram ν) where
  Admissible {E} _ _ _ {s} _ := IsFamily (vec E) s
  const _ w := w.isFamily_const
  pull h a i e := (h.reparam (fun x _ => (smoothAt_affine a x).smoothGermWithin) i).congr e

lemma labels_map : (plot ν).Map (Topology.AffinePlot.discrete _) labels :=
  @fun _ _ _ _ _ hs v h =>
    let ⟨p, hp⟩ := hs.nonempty
    ⟨(v p).labels, fun x hx => Multiset.ext.mpr fun k => by
      change (v x).labels.count k = _
      rw [count, count]
      exact (h.slotsOfLabel k).card hx hp⟩

end LabeledDiagram

variable {a b c : ArrayIdx}

structure LabeledGrid (ν : K → BoundaryPair) (a : ArrayIdx) where
  vertexLabel : Fin a.1 → Vertex a.2 → DiskConfig
  labeledDiagram : Cell a → LabeledDiagram ν
  bot (i) : (labeledDiagram i).bot = vertexLabel i.1 i.2.castSucc
  top (i) : (labeledDiagram i).top = vertexLabel i.1 i.2.succ

namespace LabeledGrid

variable (v : LabeledGrid ν a)

lemma ext {v w : LabeledGrid ν a} (s : v.vertexLabel = w.vertexLabel)
    (t : v.labeledDiagram = w.labeledDiagram) :
    v = w := by
  cases v; cases w; cases s; cases t; rfl

def diagramGrid : DiagramGrid a :=
  ⟨v.vertexLabel, fun i => (v.labeledDiagram i).toWiredDiagram, v.bot, v.top⟩

lemma same {v w : LabeledGrid ν a} (e : v.diagramGrid = w.diagramGrid)
    (h : ∀ i, (v.labeledDiagram i).slotsOfLabel = (w.labeledDiagram i).slotsOfLabel) : v = w :=
  ext (congrArg DiagramGrid.vertexLabel e) (funext fun i => LabeledDiagram.ext
    (congrFun (congrArg DiagramGrid.diagram e) i) (h i))

def plot (ν : K → BoundaryPair) (a : ArrayIdx) : Topology.AffinePlot (LabeledGrid ν a) :=
  (((DiskConfig.plot.batch _).batch _).induced vertexLabel).and
    (((LabeledDiagram.plot ν).batch _).induced labeledDiagram)

lemma valid_iff {P : Topology.Prism} {v : P → LabeledGrid ν a} :
    (plot ν a).IsPlot v ↔
      (∀ i r, DiskConfig.plot.IsPlot (fun p => (v p).vertexLabel i r)) ∧
      ∀ i, (LabeledDiagram.plot ν).IsPlot (fun p => (v p).labeledDiagram i) := by
  rw [plot, Topology.AffinePlot.isPlot_and_plot, Topology.AffinePlot.isPlot_induced_plot P.cell,
      Topology.AffinePlot.isPlot_induced_plot P.cell,
    Topology.AffinePlot.isPlot_batch_plot P.cell, Topology.AffinePlot.isPlot_batch_plot P.cell]
  exact and_congr_left fun _ => forall_congr' fun _ => Topology.AffinePlot.isPlot_batch_plot P.cell
    _

structure IsFamily (T : OpenManifold m) (s : Set T.X) (v : T.X → LabeledGrid ν a) : Prop where
  vertexLabel (i r) : DiskConfig.IsFamily T s (fun p => (v p).vertexLabel i r)
  labeledDiagram (i) : LabeledDiagram.IsFamily T s (fun p => (v p).labeledDiagram i)

lemma ok_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t : Set E} {ht : Topology.AffinePlot.Cell t}
      {v : E → LabeledGrid ν a} :
    (plot ν a).Admissible ht v ↔ IsFamily (vec E) t v :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.vertexLabel, h.labeledDiagram⟩⟩

lemma IsFamily.diagramGrid {v : T.X → LabeledGrid ν a} (h : IsFamily T s v) :
    DiagramGrid.IsFamily T s (fun p => (v p).diagramGrid) :=
  ⟨h.vertexLabel, fun i => (h.labeledDiagram i).isRegularFamily⟩

variable (f : PointwiseBar a b) (g : PointwiseBar b c)

def act : LabeledGrid ν b where
  vertexLabel := (f.mapGrid v.diagramGrid).vertexLabel
  labeledDiagram j := {
    toWiredDiagram := (f.mapGrid v.diagramGrid).diagram j
    slotsOfLabel k := f.mapSlots (fun i => (v.labeledDiagram i).slotsOfLabel k) j
    mem_slots_iff r := by
      rw [Bar.mapGrid_slots]
      constructor
      · rintro ⟨i, h, t, w, e⟩
        obtain ⟨_, u⟩ := ((v.labeledDiagram i).mem_slots_iff _).mp w
        exact ⟨_, i, h, t, u, e⟩
      · rintro ⟨k, i, h, t, w, e⟩
        exact ⟨_, h, _, (v.labeledDiagram i).sub k w, e⟩
    slot_boundary := by
      rintro _ k ⟨i, h, t, w, rfl⟩
      exact (v.labeledDiagram i).slot_boundary (g := t) w
    label_unique := by
      rintro _ _ _ ⟨i, h, t, u, rfl⟩ ⟨_, l, _, w, e⟩
      obtain ⟨rfl, rfl⟩ := f.put_inj h l e.symm
      exact (v.labeledDiagram i).label_unique u w
  }
  bot := (f.mapGrid v.diagramGrid).bot
  top := (f.mapGrid v.diagramGrid).top

lemma act_diagramGrid : (v.act f).diagramGrid = f.mapGrid v.diagramGrid := rfl

lemma act_slotsOfLabel (j k) :
    ((v.act f).labeledDiagram j).slotsOfLabel k = f.mapSlots
      (fun i => (v.labeledDiagram i).slotsOfLabel k) j := rfl

lemma act_seq : v.act (f.seq g) = (v.act f).act g :=
  same (f.seq_mapGrid ..) fun _ => funext fun _ => congrFun (f.mapSlots_seq ..) _

lemma act_id : v.act (.id ..) = v :=
  same (Bar.id_mapGrid _) fun _ => funext fun _ => congrFun (Bar.mapSlots_id _) _

lemma IsFamily.act {v : T.X → LabeledGrid ν a} (h : IsFamily T s v)
    {f : T.X → PointwiseBar a b} (hf : Bar.IsSmoothFamily T s f) :
    IsFamily T s (fun p => (v p).act (f p)) :=
  let r := hf.mapGrid h.diagramGrid
  ⟨r.vertexLabel, fun j => ⟨r.diagram j,
    fun k => hf.mapSlots (w := fun p i => ((v p).labeledDiagram i).slotsOfLabel k)
      (fun i => (h.labeledDiagram i).slotsOfLabel k) j⟩⟩

lemma act_map :
    ((plot ν a).prod (Bar.plot a b)).Map (plot ν b) (fun z => z.1.act z.2) :=
  fun h => ok_iff.mpr ((ok_iff.mp h.1).act (Bar.ok_iff.mp h.2))

private lemma union_count {I J : Type} (u : Finset I) (w : I → Set J)
    (h : ∀ i, (w i).Finite)
    (d : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (w i) (w j)) :
    (⋃ i ∈ u, w i).ncard = ∑ i ∈ u, (w i).ncard := by
  induction u using Finset.induction with
  | empty => simp
  | @insert i u hi ih =>
    have k (j) (hj : j ∈ u) : j ∈ insert i u := Finset.mem_insert_of_mem hj
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi,
      ncard_union_eq ?_ (h i) (show (⋃ i ∈ u, w i).Finite from u.finite_toSet.biUnion (fun j _ => h j)),
      ih (fun _ a _ b => d _ (k _ a) _ (k _ b))]
    simp only [disjoint_iUnion_right]
    exact fun j hj => d _ (Finset.mem_insert_self ..) _ (k j hj) (fun e => hi (e ▸ hj))

lemma act_labels (j) :
    ((v.act f).labeledDiagram j).labels = ∑ i ∈ Finset.univ.filter (f.hit · j),
      (v.labeledDiagram i).labels := by
  let u := Finset.univ.filter (f.hit · j)
  have mem (i) : i ∈ u ↔ f.hit i j := by simp [u]
  refine Multiset.ext.mpr fun k => ?_
  let w (i) := Slot.put (f.rectangles i) '' (v.labeledDiagram i).slotsOfLabel k
  have t : ((v.act f).labeledDiagram j).slotsOfLabel k = ⋃ i ∈ u, w i := by
    simp only [mem, act_slotsOfLabel, Bar.mapSlots_set]
    rfl
  have d (i) (hi : i ∈ u) (l) (hl : l ∈ u) (ne : i ≠ l) : Disjoint (w i) (w l) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, e⟩
    exact ne (f.put_inj ((mem i).mp hi) ((mem l).mp hl) e.symm).1
  have e :
      (∑ i ∈ u, (v.labeledDiagram i).labels).count k = ∑ i ∈ u,
        (v.labeledDiagram i).labels.count k :=
    Multiset.count_sum
  rw [LabeledDiagram.count, t, union_count u w
      (fun i => ((v.labeledDiagram i).finite_slotsOfLabel k).image _) d, e]
  exact Finset.sum_congr rfl fun i _ =>
    (ncard_image_of_injective _ (Slot.put_inj _)).trans ((v.labeledDiagram i).count k).symm

end LabeledGrid

abbrev GridFamily (ν : K → BoundaryPair) (P : Topology.Prism) (a : ArrayIdx) :=
  (LabeledGrid.plot ν a).Family P.s

namespace GridFamily
variable {P Q : Topology.Prism}
variable (x : GridFamily ν P a)

lemma eq {x y : GridFamily ν P a} (e : ∀ p, x.get p = y.get p) : x = y :=
  Topology.AffinePlot.Family.ext (funext e)

lemma vertexLabelIsPlot (i r) : DiskConfig.plot.IsPlot (fun p : P => (x.get p).vertexLabel i r) :=
  (LabeledGrid.valid_iff.mp x.piece).1 i r

lemma labeledDiagramIsPlot (i) :
    (LabeledDiagram.plot ν).IsPlot (fun p : P => (x.get p).labeledDiagram i) :=
  (LabeledGrid.valid_iff.mp x.piece).2 i

def pull (r : Q ⟶ P) (x : GridFamily ν P a) : GridFamily ν Q a :=
  ⟨_, Topology.AffinePlot.IsPlot.reindex x.piece (Topology.Prism.piecewiseLinear r)⟩

def mapBar (f : BarFamily P a b) (x : GridFamily ν P a) : GridFamily ν P b :=
  ⟨_, (Topology.AffinePlot.IsPlot.prod x.piece f.valid_eval).map
      (Topology.AffinePlot.Map.piece LabeledGrid.act_map)⟩

def labels (i : Cell a) := ((x.get P.point).labeledDiagram i).labels

lemma labels_get (i) (p : P) : x.labels i = ((x.get p).labeledDiagram i).labels :=
  ((x.labeledDiagramIsPlot i).map (Topology.AffinePlot.Map.piece
        LabeledDiagram.labels_map)).globally P.cell _ _

end GridFamily

def gridDiagram (ν : K → BoundaryPair) : ChargedArrays K where
  atP := GridFamily ν
  pull := GridFamily.pull
  act := GridFamily.mapBar
  pull_id _ := rfl
  pull_pull _ _ _ := rfl
  act_id x := GridFamily.eq fun p => (x.get p).act_id
  act_act g f x := GridFamily.eq fun p =>
    ((x.get p).act_seq (f.eval p) (g.eval p)).symm.trans
      (congrArg (x.get p).act (Bar.eval_seq ..).symm)
  pull_act _ _ _ := rfl
  charge := GridFamily.labels
  charge_pull r x := funext fun i => (x.labels_get i (r _)).symm
  charge_act f x j := (x.get _).act_labels (f.eval _) j

lemma charge_get {P : Topology.Prism} (x : GridFamily ν P a) (i) (p : P) :
    (gridDiagram ν).charge x i = ((x.get p).labeledDiagram i).labels :=
  x.labels_get ..

end

end OAI.Geometry.Skein.CouponArray.Diagram

/-! Local support and collars, including pointwise criterion for pictures. -/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory

lemma BoxPlacement.contains_iff (a : BoxPlacement) (x : BoxCoordinates) :
    a.productScale.f x ∈ a.body ↔ ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1 :=
  and_congr (a.disk.closedBall_f _) (a.strip.closedBall_f _)

lemma DiskConfig.regular_vertical (c : DiskConfig) (x : BoxCoordinates) :
    RegularFrameAt smoothBox (straight c.frame) x :=
  ((WiredDiagram.vertical c).regularData.regularAt (0 : ℝ) trivial x).regular
    (fun _ h => h.elim) |>.slice trivial

lemma flat_vanishesOutside {t : WireFrame} {x : BoxCoordinates} (h : RegularFrameAt smoothBox t x)
    (e : t x = 0) :
    ∀ᶠ y in 𝓝 x, t y = 0 :=
  (h.off (fun h => h e)).mono fun _ a => not_not.mp a

lemma Slot.verticalEnds_vanishesOutside (c : BoundaryPair) {x : BoxCoordinates}
    (e : verticalEnds c x = 0) :
    ∀ᶠ y in 𝓝 x, verticalEnds c y = 0 := by
  have l : ∀ᶠ y in 𝓝 x, y.2 ≤ -1 → straight c.1.frame y = 0 := by
    by_cases h : x.2 ≤ -1
    · rw [verticalEnds, ite_eq_left h] at e
      exact (flat_vanishesOutside (c.1.regular_vertical _) e).mono fun _ a _ => a

    · filter_upwards [continuousAt_snd.tendsto (lt_mem_nhds (not_le.mp h))]
      exact fun _ a b => (not_le.mpr a b).elim
  have r : ∀ᶠ y in 𝓝 x, 1 ≤ y.2 → straight c.2.frame y = 0 := by
    by_cases h : 1 ≤ x.2
    · rw [verticalEnds, ite_eq_right (by linarith), ite_eq_left h] at e
      exact (flat_vanishesOutside (c.2.regular_vertical _) e).mono fun _ a _ => a
    · filter_upwards [continuousAt_snd.tendsto (gt_mem_nhds (not_le.mp h))]
      exact fun _ a b => (not_le.mpr a b).elim
  filter_upwards [l, r] with y a b
  unfold verticalEnds
  split
  · exact a ‹_›
  split
  · exact b ‹_›
  · rfl

variable {k : ℕ} {T : OpenManifold k} {s : Set T.X} {p : T.X} {x : BoxCoordinates}

lemma Slot.IsFamily.collarWires_vanishesOutside {g : T.X → Slot} (h : IsFamily T s g)
    (hp : p ∈ s) (e : (g p).collarWires x = 0) :
    ∀ᶠ z in fiberNhds s (p, x), (g z.1).collarWires z.2 = 0 := by
  have ht := (((h.2 p hp).inv hp).fiber hp x).smoothGermWithin.continuous hp
  filter_upwards [self_mem_nhdsWithin,
    ht.tendsto.eventually (verticalEnds_vanishesOutside _ (((g p).box.productScale.push_eq_zero_iff).mp e))]
  intro z hz k
  rwa [collarWires, ProductScale.push_eq_zero_iff, h.1 z.1 hz p hp]

lemma tendsto_prodMk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {p : X} {y : Y} (hp : p ∈ s) :
    Tendsto (Prod.mk p) (𝓝 y) (fiberNhds s (p, y)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.prodMk_nhds tendsto_id, Eventually.of_forall fun _ => hp⟩

lemma SlotFamily.find {w : T.X → Set Slot} (h : SlotFamily T s w) (hp : p ∈ s)
    {g : Slot} (hg : g ∈ w p) :
    ∃ r, Slot.IsFamily T s r ∧ (∀ q ∈ s, r q ∈ w q) ∧ r p = g := by
  obtain ⟨_, _, _, u, e, _⟩ := h
  obtain ⟨i, rfl⟩ := (e p hp).symm.subset hg
  exact ⟨_, u i, fun _ h => (e _ h).subset ⟨i, rfl⟩, rfl⟩

variable {t : T.X → WireFrame} {w : T.X → Set Slot}

lemma RegularAt.germ (h : RegularAt T s t w p x) (hp : p ∈ s)
    {g : T.X → Slot} (r : Slot.IsFamily T s g) (hg : ∀ p ∈ s, g p ∈ w p)
    (hx : x ∈ (g p).block) :
    ∀ᶠ z in fiberNhds s (p, x), t z.1 z.2 = (g z.1).collarWires z.2 := by

  obtain ⟨y, rfl⟩ : ∃ y, (g p).box.productScale.f y = x := ⟨_, (g p).box.productScale.f_inv x⟩
  have hty := ((r.2 p hp).fiber hp y).smoothGermWithin.continuous hp
  let l (q) := (g q).box.productScale.f y
  have u : Tendsto (fun z => (z.1, y)) (fiberNhds s (p, l p)) (fiberNhds s (p, y)) :=
    (continuousWithinAt_fst.prodMk continuousWithinAt_const).tendsto_nhdsWithin (fun _ => id)
  have v : Tendsto (fun z => l z.1) (fiberNhds s (p, l p)) (𝓝 (l p)) := hty.tendsto.comp u
  have a :
      Tendsto (fun z => (z.1, l z.1, z.2)) (fiberNhds s (p, l p)) (fiberNhds s (p, l p, l p)) :=
    (continuousWithinAt_fst.prodMk
      (ContinuousWithinAt.prodMk v continuousWithinAt_snd)).tendsto_nhdsWithin (fun _ => id)
  filter_upwards [self_mem_nhdsWithin, a.eventually h.collar]
  exact fun z hz b => b _ (hg z.1 hz)
    ((BoxPlacement.contains_iff ..).mpr ((BoxPlacement.contains_iff ..).mp hx))

lemma RegularAt.vanishesOutside (h : RegularAt T s t w p x) (hp : p ∈ s) (r : SlotFamily T s w)
    (e : t p x = 0) :
    ∀ᶠ z in fiberNhds s (p, x), t z.1 z.2 = 0 := by
  by_cases k : SlotFamily.Clear (w p) x
  · exact ((h.regular k).off hp (fun a => a e)).mono fun _ u => not_not.mp u
  unfold SlotFamily.Clear at k
  push Not at k
  obtain ⟨_, m, a⟩ := k
  obtain ⟨_, l, b, rfl⟩ := r.find hp m

  have d := h.germ hp l b a
  exact (d.and (l.collarWires_vanishesOutside hp ((d.self_of_nhdsWithin hp).symm.trans e))).mono
    fun _ c => c.1.trans c.2

namespace WiredDiagram

lemma regular (v : WiredDiagram) (h : SlotFamily.Clear v.slots x) :
    RegularFrameAt smoothBox v.wire x :=
  ((v.regularData.regularAt (0 : ℝ) trivial x).regular h).slice trivial

lemma collar (v : WiredDiagram) {g} (hg : g ∈ v.slots) (hx : x ∈ g.block) :
    v.wire =ᶠ[𝓝 x] g.collarWires :=
  (tendsto_prodMk (mem_univ (0 : ℝ))).eventually ((v.regularData.regularAt (0 : ℝ) trivial x).germ
      trivial
    g.isFamily_const (fun _ _ => hg) hx)

end WiredDiagram

end

end OAI.Geometry.Skein.CouponArray.Diagram
