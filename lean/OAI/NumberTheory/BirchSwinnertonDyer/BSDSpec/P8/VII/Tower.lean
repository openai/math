module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.StatementsDensity


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII

/-- The set 𝒫. -/
def spots : Set Nat.Primes :=
  {p | p.val % 8 = 1 ∧ Irreducible (quintic (ZMod p.val))}

/-- F∞. -/
def tower : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ((fun p => Real.sqrt p.val) '' spots)

/-- We allow abstract number fields isomorphic to subfields. -/
def InTower (F : Type) [Field F] : Prop :=
  Nonempty (F →+* tower)

structure Story : Prop where
  density : HasPrimeDensity spots (1/20)
  first (p : Nat.Primes) : p.val ≤ 97 → (p ∈ spots ↔ p.val = 41 ∨ p.val = 97)
  galois {F : Type} [Field F] [NumberField F] [Algebra ℚ F] :
    InTower F → IsGalois ℚ F ∧ ∀ g : Gal(F/ℚ), g ^ 2 = 1
  layers (m : ℕ) :
    ∃ (F : Type) (_inst : Field F) (_nf : NumberField F),
      InTower F ∧ Module.finrank ℚ F = 2 ^ m
  demo :
    ∃ (F : Type) (_inst : Field F) (_nf : NumberField F),
      InTower F ∧ Module.finrank ℚ F = 2 ∧ ∃ t : F, t ^ 2 = 41

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII
