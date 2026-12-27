module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Package


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Gauss

variable {ι : Type}

/-- A preliminary jet system. One wire, every axis and its levels:
together on any finite selection the prescribed section laws.
See also `JetPackage` for the one-family-at-a-time data. -/
structure JetSystem (u : Factorial) (P : ι → Pencil) (a : ι → ℚ) where
  C : TensorCat.{0}
  gaussian : Gaussian C
  W : Wire C
  J : W.Jets P
  lengths : W.HasLengths 1
  compat : Wire.JetsCompat J
  displays {κ : Type} [Finite κ] (f : κ ↪ ι) (p : Pole) :
    W.Displays (P ∘ f) p (fun i => J p (f i)) u (a ∘ f) 1
  sharp : W.square.IsSharp 1

def JetSystem.package {u : Factorial} {P : ι → Pencil} {a : ι → ℚ}
    (s : JetSystem u P a) {κ : Type} [Finite κ] (f : κ ↪ ι) :
    JetPackage.{0} u (P ∘ f) (a ∘ f) where
  C := s.C
  gaussian := s.gaussian
  W := s.W
  J p i := s.J p (f i)
  lengths := s.lengths
  compat h i := s.compat h (f i)
  displays := s.displays f
  sharp := s.sharp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
