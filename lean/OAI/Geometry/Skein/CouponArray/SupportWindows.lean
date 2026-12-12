import OAI.Geometry.Skein.CouponArray.ArrayMaps

/-!
Restricting a decorated array map to its rectangular support gives an extraction window compatible
with prism pullback.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

variable {H : Decoration} {P Q : Topology.Prism} {a b c : ArrayIdx}

namespace DecoratedBar

lemma decorationAt_eq {u v : DecoratedBar H P a b} (e : u = v)
    {i j} (p : u.bar.hit i j) (q : v.bar.hit i j) :
    u.decorationAt p = v.decorationAt q := by cases e; rfl

lemma cancel_before (v : DecoratedBar H P b c) (hv : v.bar.Full)
    {u w : DecoratedBar H P a b} (e : u.seq v = w.seq v) (k : u.bar = w.bar) :
    u = w := by
  refine ext k ?_
  intro i j p q
  obtain ⟨l, r⟩ := hv.hits j
  exact mul_left_cancel
    (((decorationAt_seq u v p r).symm.trans (decorationAt_eq e _ _)).trans (decorationAt_seq w v q r))

lemma cancel (v : DecoratedBar H P a b) (hv : v.bar.Inert)
    {u w : DecoratedBar H P b c} (e : v.seq u = v.seq w) :
    u = w := by
  refine ext (hv.cancel (congrArg bar e)) ?_
  intro j k p q
  obtain ⟨i, r, _⟩ := hv.left j
  exact mul_right_cancel
    (((decorationAt_seq v u r p).symm.trans (decorationAt_eq e _ _)).trans (decorationAt_seq v w r q))

lemma factor_before (v : DecoratedBar H P b c) (hv : v.bar.Full)
    (u : DecoratedBar H P a c) (f : BarFamily P a b) (e : f.seq v.bar = u.bar) :
    ∃ w : DecoratedBar H P a b, w.bar = f ∧ w.seq v = u := by
  choose k r using hv.hits
  have h {i j} (p : f.hit i j) : u.bar.hit i (k j) :=
    e ▸ (Bar.seq_hit ..).mpr ⟨j, p, r j⟩
  let w : DecoratedBar H P a b :=
    ⟨f, fun {_ j} p => (v.decorationAt (r j))⁻¹ * u.decorationAt (h p)⟩
  refine ⟨w, rfl, ext e ?_⟩
  intro i l p q
  obtain ⟨j, s, t⟩ := (w.bar.seq_hit v.bar ..).mp p
  obtain rfl := v.bar.right t (r j)
  rw [decorationAt_seq w v s t]
  exact mul_inv_cancel_left ..

lemma factor_after (v : DecoratedBar H P a b) (hv : v.bar.Inert)
    (u : DecoratedBar H P a c) (g : BarFamily P b c) (e : v.bar.seq g = u.bar) :
    ∃ w : DecoratedBar H P b c, w.bar = g ∧ v.seq w = u := by
  choose i r using fun j => (hv.left j).exists
  have h {j k} (p : g.hit j k) : u.bar.hit (i j) k :=
    e ▸ (Bar.seq_hit ..).mpr ⟨j, r j, p⟩
  let w : DecoratedBar H P b c :=
    ⟨g, fun {j _} p => u.decorationAt (h p) * (v.decorationAt (r j))⁻¹⟩
  refine ⟨w, rfl, ext e ?_⟩
  intro l k p q
  obtain ⟨j, s, t⟩ := (v.bar.seq_hit w.bar ..).mp p
  obtain rfl := (hv.left j).unique s (r j)
  rw [decorationAt_seq v w s t]
  exact inv_mul_cancel_right ..

end DecoratedBar

variable {A B : ArrayFamily}

def Component.tailBy (v : Component H P A b) (w : DecoratedBar H P b c) :
    Component H P A c :=
  ⟨_, v.decoratedBar.seq w⟩

def ArrayMap.precompose (f : ArrayMap H P A B) (v : Component H P B b) :
    Component H P A b :=
  (f.part v.src).tailBy v.decoratedBar

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

variable {H : Decoration} {P Q : Topology.Prism}
variable {a b c d : ArrayIdx} {A B C D : ArrayFamily}

namespace Bar.Inert

lemma constant {f : BarFamily P a b} (hf : f.Inert)
    (r s : Q ⟶ P) : f.pull r = f.pull s := by
  rcases f with ⟨_, _⟩
  obtain ⟨⟨e, p⟩, ⟨v, q⟩⟩ := hf
  cases p; cases q; rfl

lemma via {f : BarFamily Q a b} (hf : f.Inert) (r : Q ⟶ P) :
    ∃ g : BarFamily P a b, g.Inert ∧ g.pull r = f :=
  ⟨_, hf.pull (Topology.Prism.const P Q.point), hf.constant (r ≫ Topology.Prism.const P Q.point)
      (𝟙 _)⟩

lemma eq_of_pull {f g : BarFamily P a b} (hf : f.Inert) (hg : g.Inert)
    (r : Q ⟶ P) (e : f.pull r = g.pull r) : f = g :=
  let s := Topology.Prism.const P Q.point
  (hf.constant (𝟙 _) (s ≫ r)).trans ((congrArg (fun z => z.pull s) e).trans
    (hg.constant (s ≫ r) (𝟙 _)))

end Bar.Inert

namespace Bar

lemma trim_over (r : Q ⟶ P) (f : BarFamily Q a b) :
    ∃ (c : ArrayIdx) (p : BarFamily P a c) (g : BarFamily Q c b),
      p.Inert ∧ g.Full ∧ (p.pull r).seq g = f := by
  obtain ⟨_, p, g, i, h, t⟩ := f.trim
  obtain ⟨p', i', rfl⟩ := i.via r
  exact ⟨_, p', g, i', h, t⟩

lemma refine_over (r : Q ⟶ P)
    {p : BarFamily P a b} {g : BarFamily Q b d} (hp : p.Inert) (hg : g.Full)
    {q : BarFamily P a c} {f : BarFamily Q c d} (hq : q.Inert)
    (e : (q.pull r).seq f = (p.pull r).seq g) :
    ∃ t : BarFamily P c b, t.Inert ∧ q.seq t = p := by
  obtain ⟨_, i, h⟩ := refine_trim (hp.pull r) hg (hq.pull r) e
  obtain ⟨t, j, rfl⟩ := i.via r
  exact ⟨t, j, (hq.seq j).eq_of_pull hp r h⟩

end Bar

namespace DecoratedBar

lemma trim (r : Q ⟶ P) (v : DecoratedBar H Q a b) :
    ∃ (c : ArrayIdx) (p : DecoratedBar H P a c) (g : DecoratedBar H Q c b),
      p.Select ∧ g.bar.Full ∧ (p.pull r).seq g = v := by
  obtain ⟨_, p, g, i, h, t⟩ := v.bar.trim_over r
  obtain ⟨w, rfl, u⟩ := ((plain H p).pull r).factor_after (i.pull _) v g t
  exact ⟨_, plain H p, w, ⟨i, fun _ _ _ => rfl⟩, h, u⟩

lemma refine_trim (r : Q ⟶ P)
    {p : DecoratedBar H P a b} {g : DecoratedBar H Q b d} (hp : p.Select) (hg : g.bar.Full)
    {q : DecoratedBar H P a c} {f : DecoratedBar H Q c d} (hq : q.Select)
    (e : (q.pull r).seq f = (p.pull r).seq g) :
    ∃ t : DecoratedBar H P c b, t.Select ∧ q.seq t = p ∧ (t.pull r).seq g = f := by
  obtain ⟨t, i, h⟩ := Bar.refine_over r hp.1 hg hq.1 (congrArg bar e)
  have k : (plain H t).Select := ⟨i, fun _ _ _ => rfl⟩
  have v := (hq.seq k).2.ext hp.2 h
  refine ⟨_, k, v, (q.pull r).cancel (hq.pull r).1 ?_⟩
  rw [← DecoratedBar.assoc, ← DecoratedBar.pull_seq, v, ← e]

end DecoratedBar

def Component.pull (p : Component H P A b) (r : Q ⟶ P) : Component H Q A b :=
  ⟨_, p.decoratedBar.pull r⟩

lemma Component.refine_trim (r : Q ⟶ P)
    {p : Component H P A b} {g : DecoratedBar H Q b d} (hp : p.decoratedBar.Select)
      (hg : g.bar.Full)
    {q : ArrayMap H P A C} {f : Component H Q C d} (hq : q.Select)
    (e : (q.pull r).precompose f = (p.pull r).tailBy g) :
    ∃! t : Component H P C b,
      t.decoratedBar.Select ∧ q.precompose t = p ∧ (t.pull r).tailBy g = f := by
  rcases p with ⟨i, p⟩
  rcases f with ⟨j, f⟩
  obtain rfl : i = q.src j := congrArg src e.symm
  have ew : ((q.decoratedBar j).pull r).seq f = (p.pull r).seq g := by
    change Component.mk _ _ = Component.mk _ _ at e
    injection e
  obtain ⟨t, h, v, w⟩ := DecoratedBar.refine_trim r hp hg (hq j) ew
  refine ⟨⟨j, t⟩, ⟨h, congrArg _ v, congrArg _ w⟩, ?_⟩
  rintro ⟨m, t'⟩ ⟨_, v', w'⟩
  obtain rfl : m = j := congrArg src w'
  have v2 : (q.decoratedBar _).seq t' = p := by
    change Component.mk _ _ = _ at v'; injection v'
  exact congrArg _ ((q.decoratedBar _).cancel (hq _).1 (v2.trans v.symm))

def ArrayMap.domain (q : ArrayMap H P A B) : Set A.Cells := {i | ∃ j, q.hit i j}

lemma ArrayMap.domain_seq (p : ArrayMap H P A B) {q : ArrayMap H P B C} (hq : q.Exhaust) :
    (p.seq q).domain = p.domain := by
  ext i
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨j, a, _⟩ := (ArrayMap.seq_hit ..).mp h
    exact ⟨j, a⟩
  · rintro ⟨j, a⟩
    obtain ⟨k, h⟩ := hq j
    exact ⟨k, (ArrayMap.seq_hit ..).mpr ⟨j, a, h⟩⟩

structure Window (H : Decoration) (P : Topology.Prism) {A : ArrayFamily} (M R : Set A.Cells) where
  arrayFamily : ArrayFamily
  arrayMap : ArrayMap H P A arrayFamily
  linear : arrayMap.Linear
  select : arrayMap.Select
  lo : R ⊆ arrayMap.domain
  hi : arrayMap.domain ⊆ M

namespace Window

variable {M R : Set A.Cells}

structure Hom (x y : Window H P M R) where
  arrayMap : ArrayMap H P x.arrayFamily y.arrayFamily
  select : arrayMap.Select
  comm : x.arrayMap.seq arrayMap = y.arrayMap

variable {x y : Window H P M R}

lemma Hom.ext {f g : Hom x y} (e : f.arrayMap = g.arrayMap) : f = g := by
  cases f; cases g; cases e; rfl

lemma Hom.linear (f : Hom x y) : f.arrayMap.Linear :=
  x.select.cancel (by rw [f.comm]; exact y.linear)

instance : SmallCategory (Window H P M R) where
  Hom := Hom
  id _ := ⟨.id .., .id, ArrayMap.seq_id _⟩
  comp f g := ⟨_, f.select.seq g.select, by rw [← ArrayMap.assoc, f.comm, g.comm]⟩
  id_comp _ := Hom.ext (ArrayMap.id_seq _)
  comp_id _ := Hom.ext (ArrayMap.seq_id _)
  assoc _ _ _ := Hom.ext (ArrayMap.assoc ..)

lemma trim (r : Q ⟶ P)
    (f : ArrayMap H Q A D) (l : f.Linear) (lo : R ⊆ f.domain) (hi : f.domain ⊆ M) :
    ∃ (x : Window H P M R) (g : ArrayMap H Q x.arrayFamily D),
      g.Linear ∧ (x.arrayMap.pull r).seq g = f ∧
      ∀ (y : Window H P M R) (h : ArrayMap H Q y.arrayFamily D), (y.arrayMap.pull r).seq h = f →
        ∃! t : y ⟶ x, (t.arrayMap.pull r).seq g = h := by
  choose b w v s full e using fun j => (f.decoratedBar j).trim r
  let B : ArrayFamily := ⟨D.idx, b⟩
  let p : ArrayMap H P A B := ⟨fun j => ⟨_, w j⟩⟩
  let g : ArrayMap H Q B D := ⟨fun j => ⟨j, v j⟩⟩
  have sel : p.Select := s
  have seq : (p.pull r).seq g = f := ArrayMap.ext fun j => congrArg _ (e j)
  have exhaust : g.Exhaust := by
    rintro ⟨j, i⟩
    obtain ⟨k, a⟩ := (full j).hits i
    exact ⟨⟨j, k⟩, i, a, rfl⟩

  have dom : f.domain = p.domain := by rw [← seq]; exact ArrayMap.domain_seq _ exhaust
  rw [dom] at lo hi
  rw [← seq] at l
  let x : Window H P M R := ⟨B, p, exhaust.cancel l, sel, lo, hi⟩
  refine ⟨x, g, (sel.pull r).cancel l, seq, ?_⟩
  intro y h a
  choose t c u using fun j =>
    Component.refine_trim r (p := p.part j) (sel j) (full j) y.select (f := h.part j)
      (congrArg (fun z => z.part j) (a.trans seq.symm))
  refine ⟨⟨⟨t⟩, fun j => (c j).1, ArrayMap.ext fun j => (c j).2.1⟩,
    ArrayMap.ext (fun j => (c j).2.2), ?_⟩
  intro k eq
  exact Hom.ext (ArrayMap.ext fun j => u j _ ⟨k.select j,
    congrArg (fun z => z.part j) k.comm, congrArg (fun z => z.part j) eq⟩)

open ArrayFamily

lemma hit (f : x ⟶ y) {i k} (p : y.arrayMap.hit i k)
    {j} (q : x.arrayMap.hit i j) :
    f.arrayMap.hit j k := by
  rw [← f.comm, ArrayMap.seq_hit] at p
  obtain ⟨j', q', t⟩ := p
  exact x.linear q' q ▸ t

lemma sub (f : x ⟶ y) : y.arrayMap.domain ⊆ x.arrayMap.domain := by
  rintro _ ⟨_, p⟩
  rw [← f.comm, ArrayMap.seq_hit] at p
  obtain ⟨_, h, _⟩ := p
  exact ⟨_, h⟩

lemma exhaust (f : x ⟶ y) (e : x.arrayMap.domain ⊆ y.arrayMap.domain) :
    f.arrayMap.Exhaust := by
  intro j
  obtain ⟨i, h, _⟩ := x.select.left j
  obtain ⟨k, p⟩ := e ⟨j, h⟩
  exact ⟨k, hit f p h⟩

/-- The possible sets of extracted cells, reverse-inclusion order. -/
structure SelectedCells {A : ArrayFamily} (M R : Set A.Cells) where
  set : Set A.Cells
  lo : R ⊆ set
  hi : set ⊆ M

instance : Preorder (SelectedCells M R) where
  le x y := y.set ⊆ x.set
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ a b := b.trans a

def foot (x : Window H P M R) : SelectedCells M R :=
  ⟨x.arrayMap.domain, x.lo, x.hi⟩

def all (h : R ⊆ M) : SelectedCells M R :=
  ⟨M, h, Set.Subset.rfl⟩

variable (H P)

def SelectedCells.selectedCells (a : SelectedCells M R) : FiniteIndex :=
  (A.idx.cells A.dim).sub a.set

def SelectedCells.out (a : SelectedCells M R) : a.selectedCells → A.Cells :=
  fun i => i.val

lemma SelectedCells.domain (a : SelectedCells M R) :
    (ArrayMap.selectCells H P a.out).domain = a.set := by
  ext i
  constructor
  · rintro ⟨j, p⟩
    rw [(ArrayMap.pins_hit ..).mp p]
    exact j.1.property
  · exact fun h => ⟨⟨⟨i, h⟩, unitCell⟩, (ArrayMap.pins_hit ..).mpr rfl⟩

def bandOf (a : SelectedCells M R) : Window H P M R :=
  ⟨band a.selectedCells, .selectCells H P a.out, ArrayMap.linear_pins a.out Subtype.val_injective,
      ArrayMap.select_pins _,
    (a.domain H P).symm ▸ a.lo, (a.domain H P).symm ▸ a.hi⟩

variable {H P}

lemma pin_id {I : FiniteIndex} :
    ArrayMap.selectCells H P (I := I) (fun j => (⟨j, unitCell⟩ : (band I).Cells)) = .id .. :=
  ArrayMap.ext fun _ => congrArg (Component.mk _) (congrArg (DecoratedBar.plain _)
    (Bar.ext (HorizontalBar.Inert.end_one ⟨_, rfl⟩) (VerticalBar.Inert.end_eq ⟨_, rfl⟩)))

lemma factor (a : SelectedCells M R) (e : x.foot ≤ a) :
    Nonempty (x ⟶ bandOf H P a) := by
  choose j p using fun i : a.selectedCells => (e i.property)
  exact ⟨⟨_, ArrayMap.select_pins _, x.select.pins _ j p⟩⟩

lemma le_foot {a : SelectedCells M R} (f : x ⟶ bandOf H P a) : x.foot ≤ a :=
  Set.Subset.trans (a.domain H P).symm.subset (sub f)

lemma unique {a : SelectedCells M R} (f g : x ⟶ bandOf H P a) : f = g := by
  choose j p using fun i : a.selectedCells => (le_foot f i.property)
  have e (k : x ⟶ bandOf H P a) : k.arrayMap = ArrayMap.selectCells H P j := by
    erw [← k.arrayMap.seq_id, ← pin_id]
    exact k.select.pins _ _ (fun i => hit k ((ArrayMap.pins_hit ..).mpr rfl) (p i))
  exact Hom.ext ((e f).trans (e g).symm)

def bands (H : Decoration) (P : Topology.Prism) {A : ArrayFamily} (M R : Set A.Cells) :
    SelectedCells M R ⥤ Window H P M R where
  obj := bandOf H P
  map {a b} f := (factor (x := bandOf H P a) b (Set.Subset.trans f.le (a.domain H P).symm.subset)).some
  map_id _ := unique ..
  map_comp _ _ := unique ..

end Window

end

end OAI.Geometry.Skein.CouponArray
