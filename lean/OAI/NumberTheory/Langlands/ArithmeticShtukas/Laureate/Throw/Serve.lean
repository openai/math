module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Throw

/-!
# Transporting actions gives offers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand Hall

variable {I : Type} {X : Pier} {Y : Venue I}
variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Z Z' : Type}
variable {x : Z → K → X.A.Obj} {y : Z' → K → Y.A.Obj}
variable {f : Leg X Y.toPier} {κ : I → Hue V x X.η} {τ : I → Hue V y Y.η}

namespace Throw

/-- Acting through destination cells. -/
def Carries (d : Throw V Z y) (u : Hue V x (Y.j.comp f.a)) (v : Hue V y Y.j) : Prop :=
  ∀ z ⦃A B⦄ (h : V.arr A B),
    Across (push Y.j (d.hop z A)) (push Y.j (d.hop z B))
      (u.act z h) (v.act (d.dest z) (d.send z h))

variable {d : Throw V Z y} {v : Hue V y Y.j}

lemma Lands.serve (l : d.Lands κ f τ) (n : Nods v τ) :
    ∃ u : Hue V x (Y.j.comp f.a), Offer κ f u ∧ d.Carries (f := f) u v := by
  choose s g using fun z A B (h : V.arr A B) =>
    ((l.fits z A).push Y.j).source ((l.fits z B).push Y.j) (v.act (d.dest z) (d.send z h))
  refine ⟨⟨s⟩, ?_, fun z => g z⟩
  intro i z A B h
  have e (D) : vertex (x z D) (link f i) =
      (push (Y.u i) (push Y.j (d.hop z D)) * vertex (d.obj z D) (Y.bond i)) *
      (push Y.d (d.path x f z D))⁻¹ := by
    rw [← push_comp,naturality (n i).fits (l.fits z D),link,path]
    simp [mul_assoc,push_comp,vertex_pre,vertex_post]
  rw [e,e]
  exact (((g z _ _ h).push _).trans ((n i).across _ _)).trans ((l.pin i z h).push Y.d).symm

end Throw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
