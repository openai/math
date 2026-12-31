module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Throw

/-!
# Transport offers along comparisons and boosters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand Hall

variable {I : Type} {S X : Pier} {Y : Venue I}
variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Z : Type}
variable {s : Z → K → S.A.Obj} {x : Z → K → X.A.Obj}
variable {e : Leg S X} {f g : Leg X Y.toPier}
  {κ : I → Hue V s S.η} {τ : I → Hue V x X.η}


def Offered (τ : I → Hue V x X.η) (f : Leg X Y.toPier) : Prop :=
  ∃ u : Hue V x (Y.j.comp f.a), Offer τ f u

lemma Offered.carry {g : Leg S Y.toPier} (y : Y.Fits) (o : Offered κ g)
    (a : Z → K → Brand Y.A.Obj) (b : Z → K → Brand Y.O.Obj)
    (fit : ∀ z A, Fits (a z A) (f.a.ob (x z A)) (g.a.ob (s z A)))
    (comm : ∀ z A, vertex (x z A) f.tag * b z A =
      push Y.η (a z A) * vertex (s z A) g.tag)
    (pin : ∀ i z A B (h : V.arr A B), Across (b z A) (b z B)
      (f.o.h.map ((τ i).act z h)) (g.o.h.map ((κ i).act z h))) :
    Offered τ f := by
  obtain ⟨u,o⟩ := o
  choose v hv using fun z A B (h : V.arr A B) =>
    ((fit z A).push Y.j).source ((fit z B).push Y.j) (u.act z h)
  refine ⟨⟨v⟩,?_⟩
  intro i z A B h
  have eq D : vertex (x z D) (link f i) =
      push (Y.u i) (push Y.j (a z D)) * vertex (s z D) (link g i) *
        (push Y.d (b z D))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, link,link]
    simp only [map_mul,vertex_pre,vertex_post]
    rw [mul_assoc, ← map_mul, comm, map_mul, ← mul_assoc, ← push_comp,
      ← naturality (y i) (fit z D)]
    simp [push_comp,mul_assoc]
  rw [eq,eq]
  exact (((hv z A B h).push _).trans (o i z h)).trans ((pin i z A B h).push _).symm

section
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false
lemma Offered.compare (y : Y.Fits) (o : Offered τ g) {a b}
    (c : f.Compares g a b) : Offered τ f :=
  o.carry y (fun z A => vertex (x z A) a) (fun z A => vertex (X.η.ob (x z A)) b)
    (fun _ _ => c.left.vertex _)
    (fun z A => by
      have := congrArg (vertex (x z A)) c.square
      rwa [map_mul, map_mul, vertex_pre, vertex_post] at this)
    (fun _ _ _ _ _ => vertex_natural c.right _)

end
set_option backward.isDefEq.lazyProjDelta false

abbrev same (x : Z → K → X.A.Obj) (a : Z → K → Brand X.A.Obj) :
    Throw V Z x := ⟨id,fun _ => id,fun _ _ _ => id,a⟩

lemma Offered.cross (y : Y.Fits) (o : Offered κ (f.comp e)) (fit : f.Fits)
    {a} (d : (same x a).Lands κ e τ) : Offered τ f := by
  refine o.carry y (fun z A => (push f.a (a z A))⁻¹)
    (fun z A => (push f.o ((same (V := V) x a).path s e z A))⁻¹) ?_ ?_ ?_
  · intro z A
    exact ((d.fits z A).push f.a).symm
  · intro z A
    have w : Fits (a z A) (e.a.ob (s z A)) (x z A) := d.fits z A
    simp only [Throw.path, Leg.comp, map_mul, vertex_pre, vertex_post,
      map_inv, mul_inv_rev, inv_inv]
    rw [← push_comp, ← push_comp, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
    exact naturality fit w
  · intro i z A B h
    rw [show (f.comp e).o = f.o.comp e.o from rfl, DGCat.Obj.comp_h_map]
    exact ((d.pin i z h).push f.o).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
