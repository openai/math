import OAI.CategoryTheory.DG.Displayed
import OAI.CategoryTheory.DG.InvolutionData.EquivariantObjects

/-!
Discrete labels on objects transport uniquely in both directions along weak equivalences.
-/

/-!
## Discrete labels

Labels on objects with a property, transported uniquely (both ways) along weak equivalences
between objects with that property.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u v' u' w k
variable {C : Type u} [Category.{v} C] [Relative C]
variable {D : Type u'} [Category.{v'} D] [Relative D]

/-- A local system of labels. -/
structure MarkingSystem (P : ObjectProperty C) where
  Tag (x : C) (hx : P x) : Type w
  Preserved {x y : C} (f : x ⟶ y) {hx : P x} {hy : P y} (a : Tag x hx) (b : Tag y hy) : Prop
  id_tag {x hx} (a : Tag x hx) : Preserved (𝟙 _) a a
  comp_tag {x y z hx hy hz} {f : x ⟶ y} {g : y ⟶ z}
    {a : Tag x hx} {b : Tag y hy} {c : Tag z hz} :
    WeakEq f → WeakEq g → Preserved f a b → Preserved g b c → Preserved (f ≫ g) a c
  src {x y hy} {f : x ⟶ y} (w : WeakEq f) (b : Tag y hy) (hx : P x) :
    ∃! a : Tag x hx, Preserved f a b

  tgt {x y hx} {f : x ⟶ y} (w : WeakEq f) (a : Tag x hx) (hy : P y) :
    ∃! b : Tag y hy, Preserved f a b

namespace MarkingSystem

variable {P : ObjectProperty C} {Q : ObjectProperty D}
variable (L : MarkingSystem P)

section
variable {x y z : C} {hx : P x} {hy : P y} {hz : P z}
variable {a : L.Tag x hx} {b : L.Tag y hy} {c : L.Tag z hz}
variable {f : x ⟶ y} {g : y ⟶ z}

lemma src_unique {a' : L.Tag x hx}
    (w : WeakEq f) (h : L.Preserved f a b) (h' : L.Preserved f a' b) : a = a' :=
  (L.src w b hx).unique h h'

lemma tgt_unique {b' : L.Tag y hy}
    (w : WeakEq f) (h : L.Preserved f a b) (h' : L.Preserved f a b') : b = b' :=
  (L.tgt w a hy).unique h h'

lemma right_tag (w : WeakEq f) (v : WeakEq g) (h : L.Preserved f a b)
    (k : L.Preserved (f ≫ g) a c) : L.Preserved g b c := by
  obtain ⟨c', t, -⟩ := L.tgt v b hz
  rwa [L.tgt_unique (w.comp v) k (L.comp_tag w v h t)]

lemma left_tag (w : WeakEq f) (v : WeakEq g) (h : L.Preserved g b c)
    (k : L.Preserved (f ≫ g) a c) : L.Preserved f a b := by
  obtain ⟨a', t, -⟩ := L.src w b hx
  rwa [L.src_unique (w.comp v) k (L.comp_tag w v t h)]

end

/-- The underlying displayed category. -/
def displayed : Displayed (FullSubcat P) where
  Obj x := L.Tag x.val x.prop
  Hom f a b := PLift (L.Preserved f.val a b)
  id' a e := ⟨by rw [e]; exact L.id_tag _⟩
  comp' p q e := ⟨by rw [← e]; exact L.comp_tag (FullSubcat.Hom.prop _) (FullSubcat.Hom.prop _) p.down q.down⟩
  id_comp' _ _ := Subsingleton.elim ..
  comp_id' _ _ := Subsingleton.elim ..
  assoc' _ _ _ _ _ _ _ := Subsingleton.elim ..

instance {x y : FullSubcat P} (f : x ⟶ y) (a b) : Subsingleton (L.displayed.Hom f a b) :=
  inferInstanceAs (Subsingleton (PLift (L.Preserved f.val a b)))

lemma flat : L.displayed.GroupoidalBifibration where
  src f a :=
    let ⟨_, h, _⟩ := L.tgt f.prop a (FullSubcat.prop _)
    ⟨_, ⟨⟨h⟩⟩⟩
  tgt f b :=
    let ⟨_, h, _⟩ := L.src f.prop b (FullSubcat.prop _)
    ⟨_, ⟨⟨h⟩⟩⟩
  pre {_ _ _ f g _ _ _ _} p e := by
    cases e
    exact ⟨fun _ _ _ => Subsingleton.elim ..,
      fun q => ⟨⟨L.right_tag f.prop g.prop p.down q.down⟩, Subsingleton.elim ..⟩⟩
  post {_ _ _ f g _ _ _ _} p e := by
    cases e
    exact ⟨fun _ _ _ => Subsingleton.elim ..,
      fun q => ⟨⟨L.left_tag f.prop g.prop p.down q.down⟩, Subsingleton.elim ..⟩⟩

/-- The space of labelled solutions. -/
abbrev Space := L.displayed.Total

theorem hom_ext {L : MarkingSystem P} {x y : L.Space} {f g : x ⟶ y}
    (e : f.base.val = g.base.val) : f = g := by
  cases f; cases g; cases FullSubcat.hom_ext e; congr; apply Subsingleton.elim

abbrev forget : L.Space ⥤ C := L.displayed.fst ⋙ FullSubcat.forget _

instance : L.forget.Faithful where
  map_injective e := hom_ext e

instance [LocallySmall.{k} C] : LocallySmall.{k} L.Space :=
  locallySmall_of_faithful L.forget

def pullback (F : D ⥤ C) (d : Homotopical F) (h : ∀ x, Q x → P (F.obj x)) :
    MarkingSystem Q where
  Tag x hx := L.Tag (F.obj x) (h x hx)
  Preserved f := L.Preserved (F.map f)
  id_tag a := by rw [F.map_id]; exact L.id_tag _
  comp_tag w v p q := by rw [F.map_comp]; exact L.comp_tag (d w) (d v) p q
  src w b hx := L.src (d w) b (h _ hx)
  tgt w a hy := L.tgt (d w) a (h _ hy)

lemma displayed_pullback (F : D ⥤ C) (d : Homotopical F) (h : ∀ x, Q x → P (F.obj x)) :
    (L.pullback F d h).displayed = L.displayed.pull (FullSubcat.map F d h) := rfl

lemma hushed_pullback (F : D ⥤ C) (d : Homotopical F) (h : ∀ x, Q x → P (F.obj x))
    (z : ZigzagEquivalence (FullSubcat.map F d h)) :
    DiagramConnected (L.pullback F d h).Space ↔ DiagramConnected L.Space := by
  unfold Space
  rw [displayed_pullback]
  exact (L.flat.zigzagEquivalence z).diagramConnected

/-- An action on labels over a weak involution. -/
structure Involution (t : InvolutionData C) (h : ∀ {x}, P x → P (t.R.obj x)) where
  turn {x hx} (a : L.Tag x hx) : L.Tag (t.R.obj x) (h hx)
  pres_turn {x y hx hy} {f : x ⟶ y} {a : L.Tag x hx} {b : L.Tag y hy} :
    WeakEq f → L.Preserved f a b → L.Preserved (t.R.map f) (turn a) (turn b)
  step_turn {x hx} (a : L.Tag x hx) : L.Preserved (t.step x) a (turn (turn a))

namespace Involution
variable {L} {t : InvolutionData C} {h : ∀ {x}, P x → P (t.R.obj x)}
variable (z : L.Involution t @h) (d : Homotopical t.R)

def act : L.Space ⥤ L.Space where
  obj x := ⟨⟨t.R.obj x.base.val, h x.base.prop⟩, z.turn x.val⟩
  map f := ⟨⟨_, d f.base.prop⟩, ⟨z.pres_turn f.base.prop f.val.down⟩⟩
  map_id _ := hom_ext (t.R.map_id _)
  map_comp _ _ := hom_ext (t.R.map_comp _ _)

/-- The induced involution on the space. -/
def twice : InvolutionData L.Space where
  R := z.act d
  step x := ⟨⟨t.step _, WeakEq.iso _⟩, ⟨z.step_turn x.val⟩⟩
  iso x := L.flat.iso _ ((FullSubcat.isIso_iff _).mpr (t.iso x.base.val))
  natural _ := hom_ext (t.natural _)
  map_step _ := hom_ext (t.map_step _)

include d in

lemma square_iff {x x' y y' : C} {hx : P x} {hx' : P x'}
    {hy : P y} {hy' : P y'} {a : L.Tag x hx} {a' : L.Tag x' hx'}
    {b : L.Tag y hy} {b' : L.Tag y' hy'}
    {p : x ⟶ t.R.obj x'} {q : y ⟶ t.R.obj y'}
    {f : x ⟶ y} {f' : x' ⟶ y'}
    (wp : WeakEq p) (w : WeakEq f) (w' : WeakEq f')
    (e : L.Preserved f a b) (e' : L.Preserved f' a' b')
    (r : f ≫ q = p ≫ t.R.map f') :
    L.Preserved p a (z.turn a') ↔ L.Preserved q b (z.turn b') := by
  have wq : WeakEq q := w.right.mp (by rw [r]; exact wp.comp (d w'))
  constructor
  · intro k
    refine L.right_tag w wq e ?_
    rw [r]; exact L.comp_tag wp (d w') k (z.pres_turn w' e')
  · intro k
    refine L.left_tag wp (d w') (z.pres_turn w' e') ?_
    rw [← r]; exact L.comp_tag w wq e k

end Involution
end MarkingSystem

end

end OAI.CategoryTheory.DG
