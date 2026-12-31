module

public import OAI.NumberTheory.Langlands.BUP.Moor

/-! An object sampled in every row; an arrow sampled in almost every row. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

open CategoryTheory DG Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {A : DGCat.{0}}
  {X Y Z : A.Obj} {x y z : ∀ i, (C i).Obj}

structure Zip (F : A ⟶ K.cat) (X : A.Obj) (x : ∀ i, (C i).Obj) where
  keel : K.pre.Obj
  wet i : (K.eval i).h.obj keel ≅ x i
  dry : K.q.h.obj keel ≅ F.obj X

variable {F : A ⟶ K.cat}

def Zip.Follows (a : Zip F X x) (b : Zip F Y y)
    (f : X ⟶ Y) (g : ∀ i, x i ⟶ y i) : Prop :=
  ∃ rod : a.keel ⟶ b.keel,
    K.q.h.map rod ≫ b.dry.hom = a.dry.hom ≫ F.h.map f ∧
    ∀ᶠ i in U.f, (K.eval i).h.map rod ≫ (b.wet i).hom = (a.wet i).hom ≫ g i

private lemma comp_aux {D E : Type} [Category D] [Category E] (P : D ⥤ E)
    {r s t : D} {x y z : E}
    {a : P.obj r ⟶ x} {b : P.obj s ⟶ y} {c : P.obj t ⟶ z}
    {f : r ⟶ s} {g : s ⟶ t} {e : x ⟶ y} {d : y ⟶ z}
    (h : P.map f ≫ b = a ≫ e) (k : P.map g ≫ c = b ≫ d) :
    P.map (f ≫ g) ≫ c = a ≫ e ≫ d := by
  rw [P.map_comp, Category.assoc, k, ← Category.assoc, h, Category.assoc]

lemma Zip.Follows.comp {a : Zip F X x} {b : Zip F Y y} {c : Zip F Z z}
    {f f' g g'} (h : a.Follows b f g) (k : b.Follows c f' g') :
    a.Follows c (f ≫ f') (fun i => g i ≫ g' i) := by
  obtain ⟨u,d,w⟩ := h
  obtain ⟨v,d',w'⟩ := k
  refine ⟨u ≫ v, ?_, (w.and w').mono fun _ hh => comp_aux _ hh.1 hh.2⟩
  rw [F.h.map_comp]
  exact comp_aux _ d d'

variable {p q : I → Prop} {s : ∀ i, p i → (C i).Obj} {t : ∀ i, q i → (C i).Obj}

abbrev zip (F : A ⟶ K.cat) (a : K.Moor p s (F.obj X)) (h : ∀ i, p i) :
    Zip F X (fun i => s i (h i)) :=
  ⟨a.keel, fun i => a.wet i _, a.dry⟩

lemma follows {a : K.Moor p s (F.obj X)} {b : K.Moor q t (F.obj Y)} {h k f g}
    (r : a.Haul b (F.h.map f))
    (e : ∀ᶠ i in U.f, r.sees i (h i) (k i) = g i) :
    (zip F a h).Follows (zip F b k) f g :=
  ⟨_, r.eq, e.mono fun i hi => by rw [← hi]; exact r.sq i _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash
