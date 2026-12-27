module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler

/-!
# Isogeny conditions

Used for abelian varieties.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

namespace Points

variable {R K : Type} [CommRing R] [Field K]

/-- Point-wise product (used for finite products). -/
@[instance_reducible]
def pi {ι : Type} (A : ι → Points R) : Points R where
  pt f := ∀ i, (A i).pt f
  map j h := AddMonoidHom.pi (fun i => ((A i).map j h).comp (Pi.evalAddMonoidHom _ i))

/-- Invertible up to an integer. -/
def Hom.IsIsogeny {A B : Points R} (f : A.Hom B) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ g : B.Hom A,
    (∀ {S : Type} [CommRing S] (i : R →+* S) (x : A.pt i),
      g.app i (f.app i x) = n • x) ∧
    (∀ {S : Type} [CommRing S] (i : R →+* S) (x : B.pt i),
      f.app i (g.app i x) = n • x)

def Isogenous (A B : Points R) : Prop := ∃ f : A.Hom B, f.IsIsogeny

/-- Isogenous over an algebraic closure. -/
def GeomIsogenous (A B : Points K) : Prop :=
  (A.bc (algebraMap K (AlgebraicClosure K))).Isogenous
    (B.bc (algebraMap K (AlgebraicClosure K)))

end Points

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
