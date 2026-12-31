module

public import OAI.NumberTheory.Langlands.AG.Canopy

/-!
# Abrupt turn into a product
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace Canopy

def cleave (A : Type) [CommRing A] (ι : Type) :
    (Option ι → A) ≃ₗ[A] (ι → A) × A :=
  (LinearEquiv.piOptionEquivProd A).trans (.prodComm ..)


variable {ι : Type} [Finite ι] {G : GD X} {s : EStamp G}
    (d : Canopy s (Option ι))

lemma turn (x : X A) (u) :
    cleave A ι (d.coords.spar.app x u) = (d.east.app x u,d.north.app x u) := rfl

variable {M : Type} [AddCommGroup M] [Module A M]

lemma horn (x : X A) (j : (ι → A) →ₗ[A] M) (r : M →ₗ[A] (ι → A))
    (h : ∀ u, r (j (d.east.app x u)) = d.east.app x u) :
    LeftSplit ((j.comp (d.east.appL x)).prod (d.north.appL x)) := by
  refine (d.coords.spar_split x).of_post ((cleave A ι).symm.toLinearMap.comp
    (r.prodMap LinearMap.id)) fun u => ?_
  exact (cleave A ι).symm_apply_eq.mpr (Prod.ext (h _) rfl)


lemma straight (x : X A) (j : (ι → A) →ₗ[A] M) (r : M →ₗ[A] (ι → A))
    (h : ∀ u, r (j (d.east.app x u)) = d.east.app x u)
    (e : ∀ u, d.north.app x u = 0) :
    LeftSplit (j.comp (d.east.appL x)) :=
  (d.horn x j r h).of_post (LinearMap.inl ..) (fun u => Prod.ext rfl (e u).symm)

end OAI.NumberTheory.Langlands.AG.Canopy
