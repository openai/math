import OAI.Geometry.Skein.CouponArray.CouponCriterion
import OAI.Geometry.Skein.CouponArray.OrderedPlacements

/-!
Ordered subdivisions of the cylinder pull back with their row and column labels.
-/

/-! Abstract flag resolution and splitting from the geometry. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function _root_.CategoryTheory Opposite OAI.CategoryTheory.DG CouponArray

abbrev PrismPresheaf := Topology.Prismᵒᵖ ⥤ Type

structure RefinementSystem (X D : PrismPresheaf) where
  rel {P : Topology.Prism} : D.obj (op P) → D.obj (op P) → Prop
  refl {P : Topology.Prism} (d : D.obj (op P)) : rel d d
  trans {P : Topology.Prism} {d e f : D.obj (op P)} : rel d e → rel e f → rel d f
  rel_pull {P Q : Topology.Prism} (r : Q ⟶ P) {d e} :
    rel d e → rel (D.map r.op d) (D.map r.op e)

  test {P : Topology.Prism} : X.obj (op P) → D.obj (op P) → Prop
  test_pull {P Q : Topology.Prism} (r : Q ⟶ P) {x d} :
    test x d → test (X.map r.op x) (D.map r.op d)

variable {P Q : Topology.Prism}

namespace RefinementSystem

variable {X D : PrismPresheaf} (b : RefinementSystem X D)

structure Flag (P : Topology.Prism) (n : ℕ) where
  x : X.obj (op P)
  tag : Fin (n+1) → D.obj (op P)
  valid (i) : b.test x (tag i)
  mono {i j} : i ≤ j → b.rel (tag i) (tag j)

namespace Flag
variable {b} {n : ℕ}

lemma ext {s t : b.Flag P n} (x : s.x = t.x) (e : s.tag = t.tag) :
    s = t := by
  cases s; cases t; cases x; cases e; rfl

def pull (s : b.Flag P n) (r : Q ⟶ P) : b.Flag Q n :=
  ⟨X.map r.op s.x, fun i => D.map r.op (s.tag i),
   fun i => b.test_pull r (s.valid i), fun h => b.rel_pull r (s.mono h)⟩

lemma pull_id (s : b.Flag P n) : s.pull (𝟙 _) = s :=
  ext (ConcreteCategory.congr_hom (X.map_id _) _) (funext fun _ =>
    ConcreteCategory.congr_hom (D.map_id _) _)

lemma pull_comp {R : Topology.Prism} (s : b.Flag P n) (r : Q ⟶ P) (t : R ⟶ Q) :
    s.pull (t ≫ r) = (s.pull r).pull t :=
  ext (ConcreteCategory.congr_hom (X.map_comp ..) _) (funext fun _ =>
    ConcreteCategory.congr_hom (D.map_comp ..) _)

def sub {m l : SimplexCategory} (s : b.Flag P l.len) (f : m ⟶ l) :
    b.Flag P m.len :=
  ⟨s.x, fun i => s.tag (f i), fun _ => s.valid _, fun h => s.mono (f.toOrderHom.monotone h)⟩

end Flag

def diag : SmallSSet where
  obj n := b.Flag (Topology.Prism.simplexFunctor.obj n.unop) n.unop.len
  map f := ↾fun s => (s.sub f.unop).pull (Topology.Prism.simplexFunctor.map f.unop)
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change s.pull (Topology.Prism.simplexFunctor.map (𝟙 _)) = s
    rw [Topology.Prism.simplexFunctor.map_id, Flag.pull_id]
  map_comp {l m n} f g := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change (s.sub (g.unop ≫ f.unop)).pull (Topology.Prism.simplexFunctor.map (g.unop ≫ f.unop)) = _
    rw [Topology.Prism.simplexFunctor.map_comp, Flag.pull_comp]; rfl

def aug : b.diag ⟶ Topology.Prism.simplexFunctor.op ⋙ X where
  app _ := ↾Flag.x
  naturality _ _ _ := rfl

def Resolves := WeakEq b.aug

end RefinementSystem

inductive Slices {P : Topology.Prism} : {a b : ArrayIdx} → BarFamily P a b → Prop
| rows {m n l} (g : VerticalBar (Height P) l n) (h : g.Full) : Slices (.rows _ m g)
| cols {n l} (g : HorizontalBar (Disk P) l n) (h : g.Full) : Slices (.columns _ g 1)

structure OrderedGrids (D : ArraySystem) extends GridSplitting D where
  rel {P a} : D.atP P a → D.atP P a → Prop
  refl {P a} (d : D.atP P a) : rel d d
  trans {P a} {d e k : D.atP P a} : rel d e → rel e k → rel d k
  rel_pull {P Q a} (r : Q ⟶ P) {d e : D.atP P a} :
    rel d e → rel (D.pull r d) (D.pull r e)
  rel_mapBar {P a b} (f : BarFamily P a b) {d e} :
    rel d e → rel (D.act f d) (D.act f e)
  inj {P a b} {f : BarFamily P a b} : Slices f → Injective (D.act f)
  reflect {P a b} {f : BarFamily P a b} : Slices f →
    ∀ {d e}, rel (D.act f d) (D.act f e) → rel d e
  lift {P a b} {f : BarFamily P a b} : Slices f →
    ∀ {d e}, rel (D.act f d) e → e ∈ range (D.act f)

structure GridCompatibility {D : ArraySystem} (R : OrderedGrids D) (X : ArraySystem) where
  test {P a} : X.atP P a → D.atP P a → Prop
  test_pull {P Q a} (r : Q ⟶ P) {x : X.atP P a} {d} :
    test x d → test (X.pull r x) (D.pull r d)
  test_mapBar {P a b} (f : BarFamily P a b) {x d} :
    test x d → test (X.act f x) (D.act f d)
  inj {P a b} {f : BarFamily P a b} : Slices f → Injective (X.act f)
  reflect {P a b} {f : BarFamily P a b} : Slices f →
    ∀ {x d}, test (X.act f x) (D.act f d) → test x d

  vertical {P m n l} (g : VerticalBar (Height P) l n) (h : g.Full) {x d} :
    R.Row d → test x (D.act (.rows _ m g) d) →
      x ∈ range (X.act (.rows _ m g))
  horizontal {P n l} (g : HorizontalBar (Disk P) l n) (h : g.Full) {x d} :
    R.GeneratingRow d → test x (D.act (.columns _ g 1) d) →
      x ∈ range (X.act (.columns _ g 1))

namespace GridCompatibility

variable {D X : ArraySystem} {R : OrderedGrids D} (W : GridCompatibility R X)

def refinementSystem (a : ArrayIdx) : RefinementSystem (X.piece a) (D.piece a) where
  rel := R.rel
  refl := R.refl
  trans := R.trans
  rel_pull := R.rel_pull
  test := W.test
  test_pull := W.test_pull

abbrev Flag (P : Topology.Prism) (a : ArrayIdx) (k : ℕ) := (W.refinementSystem a).Flag P k

def flagLevel (k : ℕ) : ArraySystem where
  atP P a := W.Flag P a k
  pull r s := s.pull r
  act f s :=
    ⟨X.act f s.x, fun i => D.act f (s.tag i),
     fun i => W.test_mapBar f (s.valid i), fun h => R.rel_mapBar f (s.mono h)⟩
  pull_id s := s.pull_id
  pull_pull _ _ s := (s.pull_comp ..).symm
  act_id _ := RefinementSystem.Flag.ext (X.act_id _) (funext fun _ => D.act_id _)
  act_act _ _ _ := RefinementSystem.Flag.ext (X.act_act ..) (funext fun _ => D.act_act ..)
  pull_act _ _ _ := RefinementSystem.Flag.ext (X.pull_act ..) (funext fun _ => D.pull_act ..)

def flags : SimplexCategoryᵒᵖ ⥤ ArraySystem where
  obj n := W.flagLevel n.unop.len
  map f := {
    «on» := fun s => s.sub f.unop
    pull := fun _ _ => rfl
    act := fun _ _ => rfl
  }
  map_id _ := rfl
  map_comp _ _ := rfl

def aug : W.flags ⟶ (CategoryTheory.Functor.const _).obj X where
  app _ := { «on» := RefinementSystem.Flag.x, pull := fun _ _ => rfl, act := fun _ _ => rfl }
  naturality _ _ _ := rfl

variable {a b : ArrayIdx} {k : ℕ}

lemma flagLevel_inj {f : BarFamily P a b} (h : Slices f) :
    Injective ((W.flagLevel k).act f) :=
  fun _ _ e => RefinementSystem.Flag.ext (W.inj h (congrArg RefinementSystem.Flag.x e))
    (funext fun i => R.inj h (congrFun (congrArg RefinementSystem.Flag.tag e) i))

lemma flagLevel_lift {f : BarFamily P a b} (h : Slices f)
    (s : W.Flag P b k) {d} (e : D.act f d = s.tag 0)
    (h' : s.x ∈ range (X.act f)) :
    ∃ t : W.Flag P a k, t.tag 0 = d ∧ (W.flagLevel k).act f t = s := by
  obtain ⟨x, hx⟩ := h'
  have r (i) : R.rel (D.act f d) (s.tag i) :=
    e.symm ▸ s.mono (Fin.zero_le i)
  choose l hl using fun i => R.lift h (r i)

  have v (i) : W.test x (l i) :=
    W.reflect h (by rw [hx, hl]; exact s.valid i)
  have m {i j} (g : i ≤ j) : R.rel (l i) (l j) :=
    R.reflect h (by rw [hl, hl]; exact s.mono g)
  exact ⟨⟨x, l, v, m⟩, R.inj h ((hl 0).trans e.symm), RefinementSystem.Flag.ext hx (funext hl)⟩

def form (k : ℕ) : GridSplitting (W.flagLevel k) where
  Row s := R.Row (s.tag 0)
  GeneratingRow s := R.GeneratingRow (s.tag 0)
  generatingRow_isRow _ := R.generatingRow_isRow _
  row_pull r s := R.row_pull r (s.tag 0)
  generatingRow_pull r s := R.generatingRow_pull r (s.tag 0)
  row_act f s := R.row_act f (s.tag 0)
  generatingRow_pick u s := R.generatingRow_pick u (s.tag 0)
  vertical s := by
    obtain ⟨l, g, d, h, u, e⟩ := R.vertical (s.tag 0)
    obtain ⟨t, ht, eq⟩ := W.flagLevel_lift (.rows g h) s e
      (W.vertical g h u (by rw [e]; exact s.valid 0))
    exact ⟨l, g, t, h, ht.symm ▸ u, eq⟩
  length g g' s t h h' u u' e :=
    R.length g g' (s.tag 0) (t.tag 0) h h' u u'
      (congrFun (congrArg RefinementSystem.Flag.tag e) 0)
  vertical_unique g g' s t h h' u u' e := by
    obtain ⟨rfl, _⟩ := R.vertical_unique g g' (s.tag 0) (t.tag 0) h h' u u'
      (congrFun (congrArg RefinementSystem.Flag.tag e) 0)
    exact ⟨rfl, W.flagLevel_inj (.rows g h) e⟩
  horizontal s r := by
    obtain ⟨l, g, d, h, u, e⟩ := R.horizontal (s.tag 0) r
    obtain ⟨t, ht, eq⟩ := W.flagLevel_lift (.cols g h) s e
      (W.horizontal g h u (by rw [e]; exact s.valid 0))
    exact ⟨l, g, t, h, ht.symm ▸ u, eq⟩

  permutation {P _ _ _} g g' s t h h' u u' e := by
    obtain ⟨v, q, _⟩ := R.permutation g g' (s.tag 0) (t.tag 0) h h' u u'
      (congrFun (congrArg RefinementSystem.Flag.tag e) 0)
    refine ⟨v, q, W.flagLevel_inj (.cols g' h') ?_⟩
    have z : (Bar.columns (Height P) (HorizontalBar.pick _ v.toEmbedding) 1).seq
        (.columns _ g' 1) = .columns _ g 1 := Bar.ext q (VerticalBar.seq_id _)
    rw [ArraySystem.act_act, z, e]

def grid (h : ∀ a, (W.refinementSystem a).Resolves) : CouponArray.GridResolution X where
  F := W.flags
  aug := W.aug
  form k := W.form k.unop.len
  resolves a := h a

end GridCompatibility

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks CouponArray Set Function _root_.CategoryTheory
open scoped Classical

abbrev DiskPacking (P : Topology.Prism) := DisjointPlacements (Disk P) Unit

abbrev ColumnPackings (P : Topology.Prism) := GridResolution.PlacementFamily (Disk P) Unit

abbrev PackedSlab (P : Topology.Prism) (m : ℕ) := PlacedLabel (Height P) (ColumnPackings P m)

abbrev SlabPartition (P : Topology.Prism) (m : ℕ) :=
  DisjointPlacements (Height P) (ColumnPackings P m)

abbrev GridPartition (P : Topology.Prism) (a : ArrayIdx) :=
  GridResolution.PlacementFamily (Height P) (ColumnPackings P a.1) a.2

variable {a b c : ArrayIdx} {P Q R : Topology.Prism} {l m n : ℕ}

namespace ColumnPackings

abbrev refinedBy : ColumnPackings P m → ColumnPackings P m → Prop :=
  PlacementFamily.RefinedBy (fun _ _ => True)

def pull (r : Q ⟶ P) (x : ColumnPackings P m) : ColumnPackings Q m :=
  DisjointPlacements.map (PlacementFamily.shift r) id ∘ x

def mapBar (c : HorizontalBar (Disk P) m n) : ColumnPackings P m → ColumnPackings P n :=
  PlacementFamily.scatter (separated_columnFibers c) id

lemma mapBar_id : mapBar (HorizontalBar.id (Disk P) m) = id := funext (PlacementFamily.scatter_id _ rfl)

lemma mapBar_seq (c : HorizontalBar (Disk P) l m) (d : HorizontalBar (Disk P) m n) :
    mapBar d ∘ mapBar c = mapBar (c.seq d) :=
  funext (PlacementFamily.scatter_seq (separated_columnFibers c) (separated_columnFibers d) _ id id
      rfl)

lemma pull_id : @pull P P m (𝟙 _) = id :=
  funext fun _ => funext fun _ => DisjointPlacements.map_id rfl rfl _

lemma pull_pull (r : Q ⟶ P) (s : R ⟶ Q) :
    @pull _ _ m s ∘ pull r = pull (s ≫ r) :=
  funext fun _ => funext fun _ => DisjointPlacements.map_comp _ _ id id rfl rfl _

lemma pull_mapBar (c : HorizontalBar (Disk P) m n) (r : Q ⟶ P) (x : ColumnPackings P m) :
    pull r (mapBar c x) = mapBar (c.pull r) (pull r x) :=
  PlacementFamily.map_scatter _ (separated_columnFibers c) _ id id id id (fun _ => rfl) _

lemma inj {c : HorizontalBar (Disk P) m n} (h : c.Full) : Injective (mapBar c) :=
  PlacementFamily.scatter_inj _ h injective_id

lemma lift {c : HorizontalBar (Disk P) m n} (h : c.Full) (x y)
    (e : refinedBy (mapBar c x) y) : y ∈ range (mapBar c) :=
  PlacementFamily.scatter_lift _ h injective_id (fun _ _ _ => ⟨_, rfl⟩) e

def whole (P : Topology.Prism) (m : ℕ) : ColumnPackings P m :=
  fun _ => DisjointPlacements.singleton ()

lemma singleton_iff (x : ColumnPackings P m) : PlacementFamily.Singleton x ↔ x = whole P m := by
  constructor
  · intro h; funext i
    obtain ⟨_, e⟩ := h i
    exact e
  · rintro rfl; exact fun _ => ⟨_, rfl⟩

lemma pick (u : Fin n ↪ Fin m) (x : ColumnPackings P m) :
    mapBar (.pick _ u) x = x ∘ u := by
  funext j; apply DisjointPlacements.ext; intro z
  constructor
  · rintro ⟨i, h, y, hy, rfl⟩
    change i = u j at h; subst i
    have e : PlacedLabel.advance 1 id y = y := PlacedLabel.ext (one_mul _) rfl
    exact e.symm ▸ hy
  · exact fun hz => ⟨_, rfl, z, hz, PlacedLabel.ext (one_mul _) rfl⟩

end ColumnPackings

namespace GridPartition

def pull (r : Q ⟶ P) (x : GridPartition P a) : GridPartition Q a :=
  DisjointPlacements.map (PlacementFamily.shift r) (ColumnPackings.pull r) ∘ x

def mapBar (f : BarFamily P a b) : GridPartition P a → GridPartition P b :=
  PlacementFamily.scatter (separated_rowFibers f.vertical) (ColumnPackings.mapBar f.horizontal)

def bars : ArraySystem where
  atP := GridPartition
  pull := pull
  act := mapBar
  pull_id _ := funext fun _ => DisjointPlacements.map_id rfl ColumnPackings.pull_id _
  pull_pull _ _ _ := funext fun _ => DisjointPlacements.map_comp _ _ _ _ rfl (ColumnPackings.pull_pull ..) _
  act_id _ := PlacementFamily.scatter_id _ ColumnPackings.mapBar_id _
  act_act g f _ :=
    PlacementFamily.scatter_seq (separated_rowFibers f.vertical) (separated_rowFibers g.vertical) _ _ _ (ColumnPackings.mapBar_seq ..) _
  pull_act _ f _ := PlacementFamily.map_scatter _ (separated_rowFibers f.vertical) _ _ _ _ _ (ColumnPackings.pull_mapBar _ _) _

abbrev refinedBy : GridPartition P a → GridPartition P a → Prop :=
  PlacementFamily.RefinedBy ColumnPackings.refinedBy

lemma inj {f : BarFamily P a b} (h : f.Full) : Injective (mapBar f) :=
  PlacementFamily.scatter_inj _ h.2 (ColumnPackings.inj h.1)

lemma slices_full {f : BarFamily P a b} (h : Slices f) : f.Full := by
  cases h with
  | rows _ h => exact ⟨fun _ => ⟨_,rfl⟩,h⟩
  | cols _ h => exact ⟨h,fun _ => ⟨_,rfl⟩⟩

def Row (x : GridPartition P a) := PlacementFamily.Singleton x

def whole (P : Topology.Prism) (a : ArrayIdx) : GridPartition P a :=
  fun _ => DisjointPlacements.singleton (ColumnPackings.whole _ _)

lemma whole_refinedBy (x : GridPartition P a) : refinedBy (whole P a) x :=
  fun _ _ _ => ⟨⟨1, ColumnPackings.whole _ _⟩, rfl, one_dvd _, fun _ _ _ => ⟨⟨1, ()⟩, rfl,
        one_dvd _, trivial⟩⟩

def IsWhole (x : GridPartition P a) := x = whole P a

lemma row_whole : Row (whole P a) := fun _ => ⟨_, rfl⟩

lemma whole_pull (r : Q ⟶ P) : pull r (whole P a) = whole Q a := by
  funext j
  change DisjointPlacements.map _ _ (DisjointPlacements.singleton _) = _
  rw [DisjointPlacements.map_singleton]
  exact congrArg DisjointPlacements.singleton (funext fun _ => DisjointPlacements.map_singleton ..)

lemma rows_mapBar (g : VerticalBar (Height P) l n) :
    mapBar (.rows _ m g) = PlacementFamily.scatter (separated_rowFibers g) id :=
  congrArg _ ColumnPackings.mapBar_id

lemma mapBar_one (f : BarFamily P a b) (x : GridPartition P a) (i j)
    (hf : ∀ i', f.vertical.hit i' j ↔ i' = i)
    (ho : ∀ h : f.vertical.hit i j, f.vertical.put h = 1)
    (p) (hx : x i = DisjointPlacements.singleton p) :
    mapBar f x j = DisjointPlacements.singleton (ColumnPackings.mapBar f.horizontal p) := by
  apply DisjointPlacements.ext; intro y
  rw [DisjointPlacements.mem_singleton]
  constructor
  · rintro ⟨i', h, z, hz, rfl⟩
    obtain rfl : i' = i := (hf _).mp h
    rw [hx, DisjointPlacements.mem_singleton] at hz
    subst z
    rw [ho]
    exact PlacedLabel.ext (mul_one _) rfl
  · rintro rfl
    refine ⟨i, (hf _).mpr rfl, ⟨1, p⟩, by rw [hx]; rfl, ?_⟩
    rw [ho]; exact PlacedLabel.ext (mul_one _) rfl

lemma row_mapBar (f : BarFamily P a b) (x : GridPartition P a)
    (hf : f.vertical.Inert) (hx : Row x) : Row (mapBar f x) := by
  rcases f with ⟨c, v⟩
  change v.Inert at hf
  obtain ⟨d, rfl⟩ := hf
  intro j
  obtain ⟨p, hp⟩ := hx (d.index j)
  exact ⟨_, mapBar_one _ _ _ _ (fun _ => Iff.rfl) (fun _ => rfl) p hp⟩

lemma cols_whole (g : HorizontalBar (Disk P) l n) (j : Fin m) :
    mapBar (.columns _ g m) (whole P _) j =
      DisjointPlacements.singleton (ColumnPackings.mapBar g (ColumnPackings.whole _ _)) :=
  mapBar_one (.columns _ g m) (whole P _) j j (fun _ => Iff.rfl) (fun _ => rfl) _ rfl

lemma cols_pick (u : Fin n ↪ Fin l) :
    mapBar (.columns _ (.pick _ u) m) (whole P _) = whole P _ := by
  funext j
  rw [cols_whole, ColumnPackings.pick]
  rfl

lemma horizontal {x : GridPartition P (n, 1)} (hx : Row x) :
    ∃ (l : ℕ) (g : HorizontalBar (Disk P) l n), g.Full ∧
      mapBar (.columns _ g 1) (whole P _) = x := by
  obtain ⟨p, hp⟩ := hx 0
  obtain ⟨l, g, h, _, s, e⟩ := PlacementFamily.chord p
  obtain rfl := (ColumnPackings.singleton_iff _).mp s
  refine ⟨l, g, h, ?_⟩
  funext j
  obtain rfl : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
  rw [cols_whole, hp]
  exact congrArg DisjointPlacements.singleton e

lemma perm {g : HorizontalBar (Disk P) m n} {g' : HorizontalBar (Disk P) l n}
    (h : g.Full) (h' : g'.Full)
    (e : mapBar (.columns _ g 1) (whole P _) = mapBar (.columns _ g' 1) (whole P _)) :
    ∃ u : Fin l ≃ Fin m, (HorizontalBar.pick _ u.toEmbedding).seq g' = g := by
  have e' := congrFun e 0
  rw [cols_whole, cols_whole] at e'
  exact PlacementFamily.chord_perm h h' ((ColumnPackings.singleton_iff _).mpr rfl)
    ((ColumnPackings.singleton_iff _).mpr rfl)
    (DisjointPlacements.singleton_inj e')

lemma rows_unique {g g' : VerticalBar (Height P) l n} (h : g.Full) (h' : g'.Full)
    {x y : GridPartition P (m, l)} (hx : Row x) (hy : Row y)
    (e : mapBar (.rows _ m g) x = mapBar (.rows _ m g') y) : g = g' ∧ x = y := by
  have z := e
  rw [rows_mapBar, rows_mapBar] at z
  obtain rfl := PlacementFamily.singletonFactorization_unique h h' hx hy z
  exact ⟨rfl, inj (slices_full (.rows g h)) e⟩

def form : GridSplitting bars where
  Row := Row
  GeneratingRow := IsWhole
  generatingRow_isRow _ := by rintro rfl; exact row_whole
  row_pull r x h i := by
    obtain ⟨p, hp⟩ := h i
    exact ⟨_, (congrArg _ hp).trans (DisjointPlacements.map_singleton ..)⟩
  generatingRow_pull r _ := by rintro rfl; exact whole_pull r
  row_act := row_mapBar
  generatingRow_pick u _ := by rintro rfl; exact cols_pick u
  vertical y := by
    obtain ⟨l, g, h, x, s, e⟩ := PlacementFamily.exists_singletonFactorization y
    exact ⟨l, g, x, h, s, (congrFun (rows_mapBar g) x).trans e⟩
  length g g' x y h h' hx hy e :=
    PlacementFamily.singletonFactorization_length h h' hx hy
      ((congrFun (rows_mapBar g) x).symm.trans (e.trans (congrFun (rows_mapBar g') y)))
  vertical_unique _ _ _ _ h h' hx hy := rows_unique h h' hx hy
  horizontal _ hx := by
    obtain ⟨l, g, h, e⟩ := horizontal hx
    exact ⟨l, g, whole _ _, h, rfl, e⟩
  permutation _ _ _ _ h h' := by
    rintro rfl rfl e
    obtain ⟨u, hu⟩ := perm h h' e
    exact ⟨u, hu, cols_pick _⟩

open DisjointPlacements.RefinedBy in
def orderedGrids : OrderedGrids bars where
  toGridSplitting := form
  rel := refinedBy
  refl _ _ := refl (fun _ _ => refl (fun _ => trivial) _) _
  trans h k i := trans
    (fun _ _ _ r s j => trans (fun _ _ _ _ _ => trivial) (r j) (s j))
    (h i) (k i)
  rel_pull r _ _ h i := map (h i) (PlacementFamily.shift r)
    (fun _ _ e j => map (e j) (PlacementFamily.shift r) (fun _ _ _ => trivial))
  rel_mapBar f _ _ h := PlacementFamily.refinedBy_scatter (separated_rowFibers f.vertical) (p := ColumnPackings.mapBar f.horizontal) (r := ColumnPackings.refinedBy) (t := ColumnPackings.refinedBy)
    (fun _ _ e => PlacementFamily.refinedBy_scatter (separated_columnFibers f.horizontal) (fun _ _ _ => trivial) e) h
  inj h := inj (slices_full h)
  reflect {_ _ _ f} h _ _ e := PlacementFamily.scatter_reflect (separated_rowFibers f.vertical) (slices_full h).2
    (p := ColumnPackings.mapBar f.horizontal) (r := ColumnPackings.refinedBy) (t := ColumnPackings.refinedBy)
    (fun _ _ k => PlacementFamily.scatter_reflect (separated_columnFibers f.horizontal) (slices_full h).1
      (fun _ _ _ => trivial) k) e
  lift {_ _ _ f} h _ _ e := PlacementFamily.scatter_lift (separated_rowFibers f.vertical) (slices_full h).2
    (ColumnPackings.inj (slices_full h).1) (ColumnPackings.lift (slices_full h).1) e

end GridPartition

namespace DisjointPlacements

/-! `GeneratingRow` disks and pointwise values. -/

def disks (x : DiskPacking P) : Set (Disk P) := {d | ⟨d,()⟩ ∈ x.labels}

lemma disks_finite (x : DiskPacking P) : x.disks.Finite :=
  x.finite.preimage (show Injective (fun d : Disk P => PlacedLabel.mk d ()) from
    fun _ _ e => congrArg PlacedLabel.base e).injOn

private lemma disks_aux {M : Type} [Monoid M] [Separation M]
    (x : DisjointPlacements M Unit) (h : ∀ a b : M, SeparatePlacements a b → away a b) :
    ({i | ⟨i,()⟩ ∈ x.labels} : Set M).Pairwise away :=
  fun _ a _ b ne => h _ _ (x.sep a b (fun e => ne (congrArg PlacedLabel.base e)))

lemma disks_away (x : DiskPacking P) : x.disks.Pairwise away :=
  disks_aux x (fun _ _ => PlacementFamily.disk_distant)

def disksAt (x : DiskPacking P) (p : P) : Set (LittleDisk Plane) :=
  (fun d => d.get p) '' x.disks

lemma disksAt_pairwise (x : DiskPacking P) (p : P) :
    (x.disksAt p).Pairwise (fun d d' => Disjoint d.closedBall d'.closedBall) := by
  rintro _ ⟨_, h, rfl⟩ _ ⟨_, k, rfl⟩ ne
  exact x.disks_away h k (fun e => ne (by rw [e])) p

lemma singleton_disksAt (p : P) : (singleton () : DiskPacking P).disksAt p = {1} := by
  have e : (singleton () : DiskPacking P).disks = {1} :=
    Set.ext (fun _ => ⟨fun h => congrArg PlacedLabel.base h, by rintro rfl; rfl⟩)
  rw [disksAt, e, image_singleton]; rfl

lemma singleton_of_one {x : DiskPacking P} (h : ∀ p, 1 ∈ x.disksAt p) :
    x = singleton () := by
  have unit (d) (hd : d ∈ x.disks) : d = 1 := by
    apply PlacementFamily.ext; intro p
    change d.get p = 1
    by_contra ne
    have dis := x.disksAt_pairwise p ⟨d, hd, rfl⟩ (h p) ne
    have mem : (d.get p).c ∈ (d.get p).closedBall := by
      rw [Homothety.mem_closedBall, sub_self, norm_zero]; exact (d.get p).pos.le
    exact disjoint_left.mp dis mem (by
      have sub := LittleDisk.nest_closedBall 1 (d.get p)
      rw [one_mul] at sub; exact sub mem)
  obtain ⟨d, hd, _⟩ := h P.point
  obtain rfl := unit d hd
  apply DisjointPlacements.ext
  rintro ⟨d, _⟩
  rw [mem_singleton]
  exact ⟨fun h => PlacedLabel.ext (unit d h) rfl, by rintro e; rw [e]; exact hd⟩

end DisjointPlacements

lemma ColumnPackings.pull_disksAt (x : ColumnPackings P m) (i) (r : Q ⟶ P) (q : Q) :
    (ColumnPackings.pull r x i).disksAt q = (x i).disksAt (r q) := by
  apply Set.ext; intro d
  constructor
  · rintro ⟨_, ⟨⟨a, _⟩, ha, e⟩, rfl⟩
    obtain rfl := congrArg PlacedLabel.base e
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.pull r, ⟨⟨a, ()⟩, ha, rfl⟩, rfl⟩

lemma ColumnPackings.mapBar_disksAt (x : ColumnPackings P m) (c : HorizontalBar (Disk P) m n) (j)
    (p : P) (d) :
    d ∈ (ColumnPackings.mapBar c x j).disksAt p ↔
      ∃ i, ∃ u : c.hit i j, ∃ a ∈ (x i).disksAt p, (c.put u).get p * a = d := by
  constructor
  · rintro ⟨b, ⟨i, u, ⟨a, _⟩, ha, e⟩, rfl⟩
    have hb : c.put u * a = b := congrArg PlacedLabel.base e
    subst b
    exact ⟨i, u, _, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨i, u, _, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨c.put u * a, ⟨i, u, ⟨a, ()⟩, ha, rfl⟩, rfl⟩

namespace PackedSlab

def pull (r : Q ⟶ P) (s : PackedSlab P m) : PackedSlab Q m :=
  s.map (PlacementFamily.shift r) (ColumnPackings.pull r)

def columns (c : HorizontalBar (Disk P) m n) (s : PackedSlab P m) : PackedSlab P n :=
  ⟨s.base, ColumnPackings.mapBar c s.payload⟩

def shiftHeight (h : Height P) (s : PackedSlab P m) : PackedSlab P m :=
  s.advance h id

end PackedSlab

def SlabPartition.pull (r : Q ⟶ P) (x : SlabPartition P m) : SlabPartition Q m :=
  x.map (PlacementFamily.shift r) (ColumnPackings.pull r)

lemma SlabPartition.pull_labels (r : Q ⟶ P) (x : SlabPartition P m) :
    (SlabPartition.pull r x).labels = PackedSlab.pull r '' x.labels := rfl

namespace GridPartition

lemma cols_labels (x : GridPartition P (m, l)) (c : HorizontalBar (Disk P) m n) (j) :
    (mapBar (.columns _ c l) x j).labels = PackedSlab.columns c '' (x j).labels := by
  apply Set.ext; intro s
  constructor
  · rintro ⟨i, u, r, hr, rfl⟩
    obtain rfl : i = j := u
    exact ⟨r, hr, PlacedLabel.ext (one_mul _).symm rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨j, rfl, r, hr, PlacedLabel.ext (one_mul _) rfl⟩

lemma rows_labels (x : GridPartition P (m, l)) (g : VerticalBar (Height P) l n) (j) (s) :
    s ∈ (mapBar (.rows _ m g) x j).labels ↔
      ∃ i, ∃ u : g.hit i j, ∃ r ∈ (x i).labels, PackedSlab.shiftHeight (g.put u) r = s := by
  rw [rows_mapBar]; rfl

end GridPartition

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
