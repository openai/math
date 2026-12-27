module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianProjective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny

/-!
# Products and morphisms over extensions

`X ⟶ Y` is just `X.Hom Y`; see `Abelian.Points` in
[Euler](../StatementsAbelianEuler.lean)
and [Projective](../StatementsAbelianProjective.lean).
The additive group structure on morphisms
is pointwise.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points

open CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B X Y : Points R}

/-- Pointwise product. -/
@[instance_reducible] def prod (A B : Points R) : Points R where
  pt f := A.pt f × B.pt f
  map i h := (A.map i h).prodMap (B.map i h)

@[instance_reducible] def prodFst (A B : Points R) : A.prod B ⟶ A where
  app _ := .fst _ _
  naturality _ _ _ := rfl

@[instance_reducible] def prodSnd (A B : Points R) : A.prod B ⟶ B where
  app _ := .snd _ _
  naturality _ _ _ := rfl

@[instance_reducible] def prodLift (u : X ⟶ A) (v : X ⟶ B) : X ⟶ A.prod B where
  app f := (u.app f).prod (v.app f)
  naturality i h x := Prod.ext (u.naturality i h x) (v.naturality i h x)

@[instance_reducible] def prodMap (u : X ⟶ A) (v : Y ⟶ B) : X.prod Y ⟶ A.prod B :=
  prodLift (prodFst _ _ ≫ u) (prodSnd _ _ ≫ v)

/-- Base change of a morphism. -/
@[instance_reducible] def Hom.bc (u : A ⟶ B) (f : R →+* S) :
    A.bc f ⟶ B.bc f where
  app i := u.app (i.comp f)
  naturality i _ x := u.naturality i _ x

variable {f : R →+* S} {g : R →+* T}

/-- Transported base change along S → T. In particular, if S = T
and the map is a Galois automorphism, we can view this as the
conjugate in the Hom group over S. -/
def Hom.bcMap (u : A.bc f ⟶ B.bc f) (i : S →+* T) (h : i.comp f = g) :
    A.bc g ⟶ B.bc g :=
  h ▸ (u.bc i : A.bc (i.comp f) ⟶ B.bc (i.comp f))

/-- Evaluating on S-points. -/
abbrev Hom.onBase (u : A.bc f ⟶ B.bc f) : A.pt f →+ B.pt f :=
  u.app (.id S)

abbrev HomOver (A B : Points R) (S : Type) [CommRing S] [Algebra R S] :=
  A.bc (algebraMap R S) ⟶ B.bc (algebraMap R S)

variable [Algebra R S] [Algebra R T]

def Hom.mapOver (u : A.HomOver B S) (i : S →ₐ[R] T) : A.HomOver B T :=
  u.bcMap _ i.comp_algebraMap

abbrev Hom.gal (u : A.HomOver B S) (σ : S ≃ₐ[R] S) : A.HomOver B S :=
  u.mapOver σ.toAlgHom

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points
