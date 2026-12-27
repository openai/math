module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Canonical

/-!
# Rigidity at the archimedean Laurent streams

Consider two calibrations. Same inputs including menu,
lookout, chamber, dock; same Scene. Compare the chronicles
by their isomorphism (see `Laurent.Canonical`). Thus
the calibrations induce comparison isos of the taped
reductions.

At the arch Laurent streams these are induced by a
**single literal integral matrix**, lower triangular.

We don't assert growth bounds on the matrix, or
uniqueness of Y or other Laurent streams.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Laurent Thermo
set_option autoImplicit false

namespace Arch

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}

abbrev Mat (X Y : Reel C D) :=
  ∀ (i : X.ι) (j : Y.ι), (X.slot i).Map (Y.slot j)

variable {X Y : Reel C D}

/-- Lower triangular matrix inducing the given tape maps. -/
structure Integral (f : ∀ p n, X.tape p n ⟶ Y.tape p n) (g : Mat X Y) : Prop where
  lower (i j) : Y.d j < X.d i → (g i j).arch = 0
  literal (p n) (k : ℤ) {U} (x : U ⟶ X.tape p n) (j)
    (hx : ∀ i, X.d i < k → x ≫ X.read p n i = 0) :
    ∃ s : Finset X.ι,
      (∀ i, i ∈ s ↔ X.d i ∈ Set.Icc k (Y.d j)) ∧
      x ≫ f p n ≫ Y.read p n j =
        ∑ i ∈ s, x ≫ X.read p n i ≫ (g i j).red p n

variable {M : Menu} {S : Finset Nat.Primes}
  {N : Lookout L} {s : Scene M S}
  {A B : Chronicle N.rig s.W} {I J : Inventory M S C D s.W.V}
  {h : Entry N s A I}

def compare (hh : Fits N s A I h)
    (h' : Entry N s B J) (f : Chronicle.Maps A B)
    (U a) (ha : N.fits a) (r r') (p n) :
    (I.L U a r s.arch).tape p n ⟶ (J.L U a r' s.arch).tape p n :=
  have := hh.iso U a ha r s.arch p n
  inv (h.enter U a ha r s.arch p n) ≫ f _ _ _ _ ≫ h'.enter U a ha r' s.arch p n

end Arch

def ArchUnique : Prop :=
  ∀ {P} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
    {M S} {N : Lookout L} {s : Scene M S}
    {A B : Chronicle N.rig s.W} {I J : Inventory M S C D s.W.V}
    {h : Entry N s A I} {h' : Entry N s B J}
    (hh : Fits N s A I h),
    Fits N s B J h' → A.Rules → B.Rules →
    ∀ f : Chronicle.Maps A B, Chronicle.Compares f →
    ∀ U a ha r r', ∃! g, Arch.Integral (Arch.compare hh h' f U a ha r r') g

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
