module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Residue
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.GeneratorRank
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard
open scoped Alphabet

@[implicit_reducible] def Wire.rank [M : World] (A : Wire) : ★ ℕ := ☆(AddGroup.rank A.X)

class SmallKit (M : World) : Prop extends ExactWireKit M where
  rank_prod (A B : Wire) : (A.prod B).rank = A.rank + B.rank
  rank_inj {A B : Wire} {f : Hom A B} : f.Inj → A.rank ≤ B.rank
  rank_surj {A B : Wire} {f : Hom A B} : f.Surj → B.rank ≤ A.rank

theorem SmallKit.event : ∀ᵂ M, SmallKit M := by
  eventually M =>
  refine' { toExactWireKit := ‡ExactWireKit.event, .. }
  · transfer; exact fun A B => CyclicCoordinates.rank_prod A.X B.X
  · transfer
    exact fun {A B f} h => AddGroup.rank_le_of_surjective _ ((A.surjective_tr B f).mpr h)
  · transfer
    exact fun {A B f} h => CyclicCoordinates.rank_le _ ((A.injective_tr B f).mpr h)

variable [M : World] [Arith M]

def Wire.Small (ρ : ★ ℝ) (A : Wire) := A.Narrow ρ ∧ Standard A.rank

variable {A B : Wire} {ρ : ★ ℝ} {f : Hom A B}

lemma Wire.Small.narrow (h : A.Small ρ) : A.Narrow ρ := h.1
lemma Wire.Small.standard (h : A.Small ρ) : Standard A.rank := h.2

variable [SmallKit M]

lemma Wire.Small.prod (a : A.Small ρ) (b : B.Small ρ) : (A.prod B).Small ρ :=
  ⟨a.1.prod b.1,(SmallKit.rank_prod A B).symm ▸ a.2.add b.2⟩

lemma Hom.Inj.small (h : f.Inj) (hρ : 0 ≤ ρ) (b : B.Small ρ) : A.Small ρ :=
  ⟨h.narrow hρ b.1,b.2.of_le (SmallKit.rank_inj h)⟩

lemma Hom.Surj.small (h : f.Surj) (hρ : 0 ≤ ρ) (a : A.Small ρ) : B.Small ρ :=
  ⟨h.narrow hρ a.1,a.2.of_le (SmallKit.rank_surj h)⟩

theorem DropSpec.small (p : DropSpec A B) (hρ : 0 ≤ ρ) (a : A.Small ρ) : B.Small ρ :=
  p.inj.small hρ (p.surj.small hρ a)

end OAI.AlgebraicGeometry.ZilberPink.Grid
