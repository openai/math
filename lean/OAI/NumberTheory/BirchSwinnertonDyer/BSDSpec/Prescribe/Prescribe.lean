module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Cassels


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Prescribe

open BSDSpec.Abelian CategoryTheory

abbrev SubfieldOfQbar := IntermediateField ℚ (AlgebraicClosure ℚ)

abbrev Sha (A : Points ℚ) (C : Completions ℚ) := Sel A C ⊤

/-- Splits on restriction, i.e. a representative can be chosen trivial there. -/
def Splits {A : Points ℚ} {C : Completions ℚ} (x : Sha A C) (K : SubfieldOfQbar) : Prop :=
  ∃ z h, Sel.shaCl z h = x ∧ ∀ σ ∈ K.fixingSubgroup, z σ = 0

/-- The period divides all splitting degrees, and there is a splitting subfield
of L attaining that degree. -/
structure Optimal (L : SubfieldOfQbar)
    {A : Points ℚ} {C : Completions ℚ} (x : Sha A C) : Prop where
  lower (K : SubfieldOfQbar) [FiniteDimensional ℚ K] :
    Splits x K → addOrderOf x ∣ Module.finrank ℚ K
  attained : ∃ K : SubfieldOfQbar, K ≤ L ∧
    Module.finrank ℚ K = addOrderOf x ∧ Splits x K

abbrev Pair (G : Type) [AddCommGroup G] := G →+ G →+ AddCircle (1 : ℚ)

variable {G : Type} [AddCommGroup G]

def Nonsingular (b : Pair G) : Prop := Function.Injective b

/-- An orthogonal summand for the indicated CT pairing; both orthogonalities
are explicit. -/
def Orthogonal (L : SubfieldOfQbar) {A : Points ℚ} (P : BiLine A A) (b : Pair G) : Prop :=
  ∀ C : Completions ℚ,
    ∃ (c : Pair (Sha A C)) (i : G →+ Sha A C) (r : Sha A C →+ G),
      P.IsPairing C c ∧
      Function.LeftInverse r i ∧
      (∀ x, Optimal L (i x)) ∧
      (∀ x y, c (i x) (i y) = b x y) ∧
      (∀ x z, c (i x) z = b x (r z)) ∧
      (∀ z y, c z (i y) = b (r z) y)

/-- A direct summand; the right argument of the pairing gets a second map j.
Pairing against j gives the retraction (we specify a nonsingular b). -/
def Direct (L : SubfieldOfQbar) {A : Points ℚ} (P : BiLine A A) (b : Pair G) : Prop :=
  ∀ C : Completions ℚ,
    ∃ (c : Pair (Sha A C)) (i j : G →+ Sha A C) (r : Sha A C →+ G),
      P.IsPairing C c ∧
      Function.LeftInverse r i ∧
      (∀ x, Optimal L (i x) ∧ Optimal L (j x)) ∧
      (∀ x y, c (i x) (j y) = b x y) ∧
      (∀ z y, c z (j y) = b (r z) y)

/-- All three prescriptions for the given group and extension. -/
structure Prescriptions (G : Type) [AddCommGroup G] (L : SubfieldOfQbar) : Prop where
  group :
    ∃ (A : Points ℚ) (P : BiLine A A), A.IsAV ∧ P.IsDuality ∧
      ∃ b : Pair G, Nonsingular b ∧ Direct L P b
  symmetric (odd : Odd (Nat.card G)) (b : Pair G)
      (hb : ∀ x y, b x y = b y x) (hn : Nonsingular b) :
    ∃ (A : Points ℚ) (P : BiLine A A), A.IsAV ∧ P.IsDuality ∧
      P.IsAdjoint P.flip (𝟙 A) (-(𝟙 A)) ∧  -- skew
      Orthogonal L P b
  alternating (b : Pair G) (hb : ∀ x, b x x = 0) (hn : Nonsingular b) :
    ∃ (A : Points ℚ) (P : BiLine A A), A.IsAV ∧ P.IsDuality ∧
      P.IsPolarization (𝟙 A) ∧
      Orthogonal L P b

def Theorem : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G]
    (L : SubfieldOfQbar) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [IsCyclic (L ≃ₐ[ℚ] L)],
    Module.finrank ℚ L = AddMonoid.exponent G → Prescriptions G L

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Prescribe
