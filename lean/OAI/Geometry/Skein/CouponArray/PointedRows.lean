import OAI.Geometry.Skein.CouponArray.GeneratorFamilies

/-!
A marked row is recovered from its pointed cells by right Kan extension.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG
open CouponArray Category
open ArrayFamily

namespace PointedRows

variable {K : Type} {I : FiniteIndex} {σ : I ↪ K} {X : ChargedArrays K} {Y : ArraySystem}
  {H : Decoration}
variable {P Q R : Topology.Prism}

structure PointedRow where
  length : ℕ
  marked : Fin length

abbrev PointedRow.shape (x : PointedRow) : ArrayIdx := (1, x.length)

def PointedRow.cell (x : PointedRow) : Cell x.shape := (0, x.marked)

structure RowMap (P : Topology.Prism) (x y : PointedRow) where
  heightMap : VerticalBar (Height P) x.length y.length
  hit : heightMap.hit x.marked y.marked

variable {x y : PointedRow}

lemma RowMap.ext {f g : RowMap P x y} (e : f.heightMap = g.heightMap) : f = g := by
  cases f; cases g; cases e; rfl

def RowMap.bar (f : RowMap P x y) : BarFamily P x.shape y.shape := rows 1 f.heightMap

def rowCategory : OperationCategory where
  Color := PointedRow
  Op := RowMap
  id _ _ := ⟨.id .., rfl⟩
  seq f g := ⟨f.heightMap.seq g.heightMap, _, f.hit, g.hit⟩
  id_seq f := RowMap.ext (VerticalBar.id_seq f.heightMap)
  seq_id f := RowMap.ext (VerticalBar.seq_id f.heightMap)
  seq_seq f g h := RowMap.ext (VerticalBar.assoc f.heightMap g.heightMap h.heightMap)
  pull r f := ⟨f.heightMap.pull r, f.hit⟩
  pull_id _ _ := rfl
  pull_seq _ _ _ := rfl
  id_pull _ := rfl
  pull_pull _ _ _ := rfl

lemma RowMap.seq_bar {z} (f : RowMap P x y) (g : RowMap P y z) :
    f.bar.seq g.bar = RowMap.bar (rowCategory.seq f g) :=
  Bar.ext (HorizontalBar.id_seq _) rfl

def operationCategory (I : FiniteIndex) : OperationCategory where
  Color := I → PointedRow
  Op P a b := ∀ i, RowMap P (a i) (b i)
  id _ _ _ := rowCategory.id _ _
  seq f g i := rowCategory.seq (f i) (g i)
  id_seq _ := funext fun _ => rowCategory.id_seq _
  seq_id _ := funext fun _ => rowCategory.seq_id _
  seq_seq _ _ _ := funext fun _ => rowCategory.seq_seq ..
  pull r f i := rowCategory.pull r (f i)
  pull_id _ _ := rfl
  pull_seq _ _ _ := rfl
  id_pull _ := rfl
  pull_pull _ _ _ := rfl

def shapes (d : I → PointedRow) : ArrayFamily := ⟨I, fun i => (d i).shape⟩

def change (I : FiniteIndex) (H : Decoration) :
    (operationCategory I).Change (LabeledGrids.operationCategory I H) where
  recolor d := (⟨shapes d, fun i => ⟨i, (d i).cell⟩⟩ : LabeledGrids.LabeledShapes I)
  act {P a b} f := ⟨⟨fun i => ⟨i, .plain H (f i).bar⟩⟩, ArrayMap.linear_of_injective (fun _ _ h => h),
    fun i => ⟨(a i).cell, ⟨rfl, (f i).hit⟩, rfl⟩⟩
  id _ _ := rfl
  seq {P a b c} f g := by
    apply LabeledGrids.ShapeMap.ext
    refine ArrayMap.ext fun i => ?_
    change (⟨i, .plain H (RowMap.bar (rowCategory.seq (f i) (g i)))⟩ : Component H P (shapes a)
        (c i).shape) =
      ⟨i, (DecoratedBar.plain H (f i).bar).seq (DecoratedBar.plain H (g i).bar)⟩
    rw [DecoratedBar.plain_seq, RowMap.seq_bar]
  pull _ _ := rfl

variable (b : ElementaryCoupons X) (u : Y ⟶ X.toArraySystem)

def GeneratorRow (k : K) (P : Topology.Prism) (x : PointedRow) :=
  {v : Y.atP P x.shape // ∃ t, b.elementaryCoupon k x.marked t = u.on v}

def singleAction (k : K) : ActionSystem rowCategory where
  State := GeneratorRow b u k
  act r f v := ⟨Y.act f.bar (Y.pull r v.val), by
    obtain ⟨t, e⟩ := v.property
    rw [u.act, u.pull, ← e, b.pull]
    exact ⟨_, (b.rows _ _ _ _ _ f.hit).symm⟩⟩
  unit v := Subtype.ext (by
    change Y.act (.id ..) (Y.pull (𝟙 _) _) = _
    rw [Y.act_id, Y.pull_id])
  assoc _ _ _ _ _ := Subtype.ext (by
    change Y.act _ (Y.pull _ (Y.act _ _)) = Y.act (RowMap.bar _) _
    erw [Y.pull_act, Y.pull_pull, Y.act_act, ← RowMap.seq_bar]
    rfl)

def actionSystem (σ : I ↪ K) : ActionSystem (operationCategory I) where
  State P d := ∀ i, GeneratorRow b u (σ i) P (d i)
  act r f v i := (singleAction b u _).act r (f i) (v i)
  unit _ := funext fun _ => (singleAction ..).unit _
  assoc _ _ _ _ _ := funext fun _ => (singleAction ..).assoc ..

abbrev ElementOp (σ : I ↪ K) := Element (actionSystem b u σ)

lemma position (σ : I ↪ K) (d : I → PointedRow) (x : (actionSystem b u σ).State P d) :
    LabeledGrids.PrescribedLabels σ (A := shapes d) (fun i => ⟨i, (d i).cell⟩)
      (LabeledGrids.cellLabels (X.via u) (fun i => (x i).val)) := by

  constructor
  · refine (LabeledGrids.allLabels_eq _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, e⟩ := (x i).property
    change X.total (u.on (x i).val) = _
    rw [← e, b.total]
  · intro i
    obtain ⟨t, e⟩ := (x i).property
    change σ i ∈ X.charge (u.on (x i).val) (0, _)
    rw [← e, b.at_charge]; simp

def compare (σ : I ↪ K) (H : Decoration) :
    ActionMap (change I H) (actionSystem b u σ) (LabeledGrids.actionSystem σ H (X.via u)) where
  mapState x := ⟨fun i => (x i).val, fun _ => 1, position b u _ _ x⟩
  natural _ _ _ := LabeledGrids.LabeledFamily.ext rfl (funext (fun _ => (one_mul _).symm))

local notation "Δo" => SimplexCategoryᵒᵖ
variable {G : Δo ⥤ ArraySystem} (z : G ⟶ (const _).obj X.toArraySystem)

def transport (σ : I ↪ K) {Y Z : ArraySystem} {u : Y ⟶ X.toArraySystem} {v : Z ⟶ X.toArraySystem}
    (w : Y ⟶ Z)
    (a : ∀ {P x} (l : Y.atP P x), v.on (w.on l) = u.on l) :
    ActionMap (operationCategory I).ident (actionSystem b u σ) (actionSystem b v σ) where
  mapState l i := ⟨w.on (l i).val, by rw [a]; exact (l i).property⟩
  natural _ _ _ := funext fun _ => Subtype.ext (by
    change w.on (Y.act _ _) = _
    rw [w.act, w.pull]
    rfl)

def flags (σ : I ↪ K) : Resolution (actionSystem b (𝟙 _) σ) where
  level k := actionSystem b (z.app k) σ
  face f := transport b _ (G.map f) (ArraySystem.compatible z f)
  aug _ := transport b _ (z.app _) (fun _ => rfl)
  id _ := funext fun _ => Subtype.ext (by
    change (G.map (𝟙 _)).on _ = _
    rw [G.map_id]; rfl)
  comp _ _ _ := funext fun _ => Subtype.ext (by
    change (G.map _).on _ = _
    rw [G.map_comp]; rfl)
  comm f _ := funext fun _ => Subtype.ext (ArraySystem.compatible z f _)

def compareFlags (σ : I ↪ K) (H : Decoration) :
    (flags b z σ).Lift (LabeledGrids.flags z σ H) (compare b (𝟙 _) σ H) where
  level k := compare b (z.app k) σ H
  face _ _ := rfl
  aug _ := rfl

structure GeneratorCondition (L : GridSplitting Y) : Prop where
  easy {P : Topology.Prism} (l : Y.atP P (1, 1)) (k : K) :
    L.GeneratingRow l → k ∈ X.charge (u.on l) unitCell →
      b.SingleCoupon k (u.on l)
  split {P : Topology.Prism} {n m : ℕ} (g : VerticalBar (Height P) n m)
      (l : Y.atP P (1, n)) (k : K) :
    g.Full → L.Row l →
    b.SingleCoupon k (X.act (rows 1 g) (u.on l)) →
      b.SingleCoupon k (u.on l)
  generatingRow_of_singleCoupon {P : Topology.Prism} (l : Y.atP P (1, 1)) (k : K) :
    L.Row l → b.SingleCoupon k (u.on l) → L.GeneratingRow l

lemma kind (W : CouponGrid b) (k : Δo) :
    GeneratorCondition b (W.aug.app k) (W.form k) :=
  ⟨W.singleCoupon k, W.split k, W.generatingRow_of_singleCoupon k⟩

variable {b u} {k : K} {L : GridSplitting Y}

lemma GeneratorRow.easy (l : GeneratorRow b u k P x) : b.SingleCoupon k (u.on l.val) :=
  ⟨x.marked, l.property⟩

lemma GeneratorRow.labels_markedCell (l : GeneratorRow b u k P x) :
    (X.via u).charge l.val x.cell = {k} := by
  obtain ⟨t, e⟩ := l.property
  change X.charge (u.on l.val) (0, x.marked) = _
  rw [← e, b.at_charge]

lemma GeneratorRow.hits (l : GeneratorRow b u k P x) (r : GeneratorRow b u k Q y) (w : Q ⟶ P)
    (g : BarFamily Q x.shape y.shape) (e : Y.act g (Y.pull w l.val) = r.val) :
    g.vertical.hit x.marked y.marked := by
  have h : k ∈ (X.via u).charge
      ((X.via u).act g ((X.via u).pull w l.val)) y.cell := by
    erw [e, GeneratorRow.labels_markedCell r]
    simp
  rw [(X.via u).charge_sweep, (X.via u).charge_pull] at h
  obtain ⟨i, a, hi⟩ := Multiset.mem_sum.mp h
  have t : i = x.cell := by
    by_contra ne
    obtain ⟨t, h⟩ := l.property
    change k ∈ X.charge (u.on l.val) i at hi
    rw [← h, b.charge_eq_zero k _ _ i ne] at hi
    simp at hi
  subst i
  classical
  exact (Finset.mem_filter.mp a).2.2

lemma GeneratorCondition.singletons (a : GeneratorCondition b u L) {P} (l : Y.atP P (1, 1)) (k : K)
    (p : L.GeneratingRow l) (h : k ∈ (X.via u).charge l unitCell) :
    (X.via u).charge l unitCell = {k} := by
  obtain ⟨i, t, e⟩ := a.easy l k p h
  obtain rfl : i = 0 := Subsingleton.elim ..
  change X.charge (u.on l) (0, 0) = _
  rw [← e, b.at_charge]

lemma GeneratorCondition.core (a : GeneratorCondition b u L) (r : GeneratorRow b u k P y) :
    ∃ (x : PointedRow) (l : GeneratorRow b u k P x) (f : RowMap P x y),
      (row L).Core r.val l.val f.bar := by
  obtain ⟨n, t, v, h, w, e⟩ := L.vertical r.val
  have q := rows_core L v t w h
  change Y.act (rows 1 t) _ = r.val at e
  have s : b.SingleCoupon k (X.act (rows 1 t) (u.on v)) := by
    erw [← u.act, e]
    exact r.easy
  obtain ⟨i, j, o⟩ := a.split t v k h w s
  let l : GeneratorRow b u k P ⟨n, i⟩ := ⟨v, j, o⟩
  refine ⟨_, l, ⟨t, GeneratorRow.hits l r (𝟙 _) (rows 1 t) ?_⟩, ?_⟩
  · rw [Y.pull_id]; exact e
  · rw [e] at q
    exact q

lemma factor {l : GeneratorRow b u k P x} {r : GeneratorRow b u k P y} {f : RowMap P x y}
    (h : (row L).Core r.val l.val f.bar) {d : PointedRow} (n : GeneratorRow b u k Q d)
    (hn : L.Row n.val) (s : P ⟶ Q) (v : RowMap P d y)
    (e : Y.act v.bar (Y.pull s n.val) = r.val) :
    ∃! g : RowMap P d x, rowCategory.seq g f = v ∧
      Y.act g.bar (Y.pull s n.val) = l.val := by
  obtain ⟨p, ⟨w, c⟩, u⟩ := h.2.2.2 _ v.bar (L.row_pull _ _ hn) e
  let g : RowMap P d x := ⟨p.vertical, n.hits l s p c⟩
  have t : p = g.bar :=
    Bar.ext (p.horizontal.seq_id.symm.trans (congrArg Bar.horizontal w)) rfl
  refine ⟨g, ⟨RowMap.ext (congrArg Bar.vertical w), t ▸ c⟩, ?_⟩
  rintro g' ⟨eq, r⟩
  have e' := u g'.bar ⟨(RowMap.seq_bar g' f).trans (congrArg RowMap.bar eq), r⟩
  exact RowMap.ext (congrArg Bar.vertical e')

def allRow (L : GridSplitting Y) : ObjectProperty (ElementOp b u σ) :=
  fun x => ∀ i, L.Row (x.state i).val

lemma act_pull_row {x y : ElementOp b u σ} (f : x ⟶ y) (i) :
    Y.act (f.operation i).bar (Y.pull f.base (x.state i).val) = (y.state i).val :=
  congrArg (fun t => (t i).val) f.act_eq

lemma isRightKan_row (a : GeneratorCondition b u L) (F : ElementOp b u σ ⥤ SmallSSet) :
    IsRightKan (allRow L) F := by
  apply (IsRightKan.all (fun _ => True) (fun _ => trivial) F).coreflect (fun _ _ => trivial)
  intro y _
  choose d st v h using fun i => a.core (y.state i)
  let x : ElementOp b u σ := ⟨y.prism, d, st⟩
  let p : x ⟶ y := ⟨𝟙 _, v, funext fun i => Subtype.ext (by
    change Y.act _ (Y.pull (𝟙 _) _) = _
    rw [Y.pull_id]; exact (h i).2.2.1)⟩
  refine ⟨x, fun i => (h i).1, p, ?_⟩
  intro z hz f
  choose g e eq using fun i =>
    factor (h i) _ (hz i) f.base (f.operation i) (act_pull_row f i)
  refine ⟨⟨f.base, g, funext fun i => Subtype.ext (e i).2⟩,
    Element.ext (id_comp _) (funext fun i => (e i).1), ?_⟩
  intro r t
  have b : r.base = f.base := (id_comp r.base).symm.trans (congrArg (fun k => k.base) t)
  refine Element.ext b (funext fun i => eq i _ ⟨congrArg (fun k => k.operation i) t, ?_⟩)
  erw [← b]
  exact act_pull_row r i

def start : PointedRow := ⟨1, 0⟩

def RowMap.pick (P : Topology.Prism) (x : PointedRow) : RowMap P x start :=
  ⟨.one _ x.marked, rfl⟩

def gather (a : GeneratorCondition b u L) (σ : I ↪ K) :
    LabeledGrids.GeneratorFamily (X := X.via u) σ L ⥤ ElementOp b u σ where
  obj x := ⟨x.P, fun _ => start, fun i => ⟨x.grids i, by
    obtain ⟨j, t, e⟩ := a.easy (x.grids i) _ (x.generatingRow i) (show σ i ∈ _ from
      (x.charge i).symm ▸ Multiset.mem_singleton.mpr rfl)
    obtain rfl : j = 0 := Subsingleton.elim ..
    exact ⟨_, e⟩⟩⟩
  map f := ⟨f.val, fun _ => rowCategory.id _ _, funext fun i => Subtype.ext
    ((Y.act_id _).trans (congrFun f.property i))⟩
  map_id _ := Element.ext rfl rfl
  map_comp _ _ := Element.ext rfl (funext fun _ => (rowCategory.id_seq _).symm)

lemma gather_pick (a : GeneratorCondition b u L) {x : ElementOp b u σ}
    (hx : allRow L x) {y : LabeledGrids.GeneratorFamily (X := X.via u) σ L} (f : x ⟶ (gather a σ).obj y)
    (i : I) :
    f.operation i = RowMap.pick _ _ := by
  have h := row_vt L _ (f.operation i).bar
    (L.row_pull _ _ (hx i)) (by erw [act_pull_row f]; exact L.generatingRow_isRow _ (y.generatingRow i))
  exact RowMap.ext (h.is_one (f.operation i).hit)

theorem compare_test (a : GeneratorCondition b u L) {F : LabeledGrids.LabeledElements σ H
      (X.via u) ⥤ SmallSSet}
    (h : LabeledGrids.InvertsSelections F) :
    PreservesHolim (compare b u σ H).elementMap F := by
  refine (PreservesHolim.then_iff (u := gather a σ) ?_).mp
    (LabeledGrids.GeneratorFamily.rightKan_generatorFamilies (X := X.via u) (G := L) a.singletons h)
  refine (isRightKan_row a _).via _ (fun y i => L.generatingRow_isRow _ (y.generatingRow i)) ?_
  intro x hx
  let p (i) := RowMap.pick x.prism (x.color i)
  let solos (i) : GeneratorRow b u (σ i) x.prism start :=
    (singleAction b u _).act (𝟙 _) (p i) (x.state i)
  have pkt (i) : L.GeneratingRow (solos i).val := by
    apply a.generatingRow_of_singleCoupon _ _ _ (solos i).easy
    exact L.row_act (p i).bar _ ⟨_, rfl⟩ (L.row_pull _ _ (hx i))
  let z : LabeledGrids.GeneratorFamily (X := X.via u) σ L :=
    ⟨x.prism, fun i => (solos i).val, pkt, fun i => (solos i).labels_markedCell⟩
  let t : x ⟶ (gather a σ).obj z := ⟨𝟙 _, p, rfl⟩
  refine ⟨z, t, h ((compare ..).elementMap.map t)
    (fun _ => ⟨⟨.id, ⟨_, rfl⟩⟩, fun _ _ _ => rfl⟩), ?_⟩

  intro y f
  have w : (X.via u).pullArrays f.base z.grids = y.grids := by
    funext i
    have e := act_pull_row f i
    rw [gather_pick a hx f i] at e
    change Y.pull _ (Y.act _ (Y.pull (𝟙 _) _)) = _
    rw [Y.pull_id, Y.pull_act]
    exact e
  refine ⟨⟨f.base, w⟩, Element.ext (comp_id _) (funext fun i =>
    (gather_pick a hx _ i).trans (gather_pick a hx f i).symm), ?_⟩
  intro g e
  exact Subtype.ext ((comp_id _).symm.trans (congrArg (fun k => k.base) e))

end PointedRows

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon
