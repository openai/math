module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Album
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Lading

/-! # Using assembled invoices to zigzag on the clippings -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball

open DG _root_.CategoryTheory Filter

set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications PIT Supply Lab Emporium

variable {I S K : Type} {U : UFrame I} {M : Machine (Σ _ : I, S)}
  {N : Machine (Σ _ : (Σ _ : I, S), K)}
  {D : Clippings U M (fun i => Sigma.mk i)}
  {A : Clippings U N (stack (S := S) (K := K))}

variable (D A) in
structure Pathway (Ω : Checklist D A) where
  honors : Honors Sigma.fst D.flat A.flat
  rows : ∀ᶠ i in U.f, Honors Sigma.fst (D.row i) (A.row i)
  bridge : Bridge M N
  assembly : Assembles D A bridge Ω

variable (D) in
structure Pebble where
  v : Sparse D.flat
  w : I → Col → ℚ
  eligible : D.Eligible (v.val.root M) w

abbrev Pebble.clip (p : Pebble D) : D.Clip := ⟨_,p.v.property,p.w,p.eligible⟩

variable (D) in
structure Pins where
  V : Type
  pebble : V → Pebble D

namespace Pins

abbrev grove (p : Pins D) : Grove M :=
  ⟨D.flat,p.V,fun x => (p.pebble x).v.val.root M⟩

def clip (p : Pins D) : p.grove.graph.Map D.grove.graph :=
  ⟨fun x => (p.pebble x).clip, fun e => e⟩

def sparse (p : Pins D) : p.grove.graph.Map (Cart.sparse D.flat).graph :=
  ⟨fun x => (p.pebble x).v, fun e => e⟩

end Pins


namespace Pathway

variable {Ω : Checklist D A} (R : Pathway D A Ω) {p : Pins D}

abbrev dest (x : Pebble D) : A.Clip :=
  ⟨_,R.honors x.v,x.w,by
    filter_upwards [R.rows,x.eligible] with i h k
    exact h ⟨select x.v.val i (x.w i),k⟩⟩

variable {x y : p.grove.graph.Obj}

abbrev sale (e : p.grove.graph.edge x y) :=
  (R.assembly (p.pebble x).eligible (p.pebble y).eligible (p.sparse.map e)).choose

lemma good (e : p.grove.graph.edge x y) : (R.sale e).Good R.bridge :=
  (R.assembly (p.pebble x).eligible (p.pebble y).eligible (p.sparse.map e)).choose_spec.1

lemma adapted (e : p.grove.graph.edge x y) :
    Adapted D A Ω (R.sale e) (p.pebble x).w (p.pebble y).w :=
  (R.assembly (p.pebble x).eligible (p.pebble y).eligible (p.sparse.map e)).choose_spec.2

abbrev left (e : p.grove.graph.edge x y) : Pebble D :=
  ⟨_,_,(R.adapted e).x'⟩
abbrev mid (e : p.grove.graph.edge x y) : Pebble D :=
  ⟨_,_,(R.adapted e).z⟩
abbrev right (e : p.grove.graph.edge x y) : Pebble D :=
  ⟨_,_,(R.adapted e).y'⟩

abbrev trail (e : p.grove.graph.edge x y) :
    Trail A.grove.graph (R.dest (p.pebble x)) (R.dest (p.pebble y)) :=
  .zag (x' := R.dest (R.left e)) (z := R.dest (R.mid e)) (y' := R.dest (R.right e))
    (R.sale e).i (R.sale e).a (R.sale e).b (R.sale e).j

variable (p)

def walk : Walk p.grove.graph A.grove.graph where
  obj x := R.dest (p.pebble x)
  path e := R.trail e

def lading : Lading Sigma.fst A.flat p.sparse where
  sale e := R.sale e

lemma walks :
    (R.walk p).post A.erase = (R.lading p).walk R.honors := rfl

lemma valid : (R.lading p).Good R.bridge := fun e => R.good e

variable {G H : Graph} {m : G.Map H}
  {C : Type} [SmallCategory C]
  {Y : (A.flat.grove.graph.box H).Rep C}

lemma thru {X : (p.grove.graph.box G).Rep C} :
    ((R.walk p).box m).Follows X (Y.pre (A.erase.box (.id _))) ↔
      (((R.lading p).walk R.honors).box m).Follows X Y := by
  rw [← Walk.follows_post, Walk.box_post, R.walks]
  rfl

lemma snare {C' : Type} [SmallCategory C'] (F : C ⥤ C')
    [F.ReflectsIsomorphisms]
    {X} (a : Account R.bridge R.honors m X Y)
    (h : ∃ z, ((R.walk p).box m).Follows z ((Y.pre (A.erase.box (.id _))).post F)) :
    ((R.walk p).box m).Follows (X.pre (p.sparse.box (.id _))) (Y.pre (A.erase.box (.id _))) := by
  obtain ⟨_,h⟩ := h
  refine (R.thru p).mpr (Lading.follows (R.valid p) ?_ a)
  intro x y e d
  obtain ⟨l,r⟩ := Lading.paid ((R.thru (Y := Y.post F) (m := m) p).mp h) e d
  exact ⟨@Functor.ReflectsIsomorphisms.reflects _ _ _ _ F _ _ _ _ l,
    @Functor.ReflectsIsomorphisms.reflects _ _ _ _ F _ _ _ _ r⟩

end Pathway

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Snowball
