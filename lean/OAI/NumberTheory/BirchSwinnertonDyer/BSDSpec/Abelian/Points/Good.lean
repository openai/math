module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic

/-!
# Good reduction

Good reduction at a finite prime means the existence of an abelian
scheme extending the abelian variety, over the integers in the completion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points
set_option autoImplicit false
open AlgebraicGeometry

/-- Extends over a local ring with smooth proper model and
abelian special fibre. -/
def Extends {F : Type} [Field F] (A : Points F)
    (R : Type) [CommRing R] [IsLocalRing R] [Algebra R F] : Prop :=
  ∃ (X : Points R) (m : X.Model), Smooth m.obj.hom ∧ IsProper m.obj.hom ∧
    (X.bc (IsLocalRing.residue R)).IsAV ∧
    ∃ η : (X.bc (algebraMap R F)).Hom A,
      ∀ {S : Type} [CommRing S] (f : F →+* S), Function.Bijective (η.app f)

variable {K : Type} [Field K] [NumberField K]

def Good (A : Points K) (v : FinitePrime K) : Prop :=
  ∃ L : FiniteLocal v, (A.over L.F).Extends (integers L.F)

/-- Good reduction at all primes away from S. -/
def GoodOutside (A : Points K) (S : Finset Nat.Primes) : Prop :=
  ∀ v : FinitePrime K, (∀ p ∈ S, ¬ p.val ∣ q v) → A.Good v

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points
