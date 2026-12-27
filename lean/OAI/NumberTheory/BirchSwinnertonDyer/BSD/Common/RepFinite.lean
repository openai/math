module

public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import Mathlib.RepresentationTheory.Character

/-!
# Bundled finite-dimensional representations

An elementary bundle; for example, we can work with families `ι → FiniteRep k G`
or construct a `FiniteRep` without committing to its underlying space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-- A finite-dimensional representation. Compare Mathlib's categorical `FDRep`. -/
structure FiniteRep (k G : Type) [Field k] [Monoid G] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [finite : FiniteDimensional k carrier]
  ρ : Representation k G carrier

namespace FiniteRep

variable {k G H : Type} [Field k]

section Monoid

variable [Monoid G] [Monoid H]

instance : CoeSort (FiniteRep k G) Type := ⟨carrier⟩

attribute [instance] addCommGroup module finite

/-- Convenience constructor. -/
abbrev of {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) : FiniteRep k G where
  carrier := V
  ρ := ρ

variable (U V : FiniteRep k G)

/-- Dimension. -/
abbrev dim : ℕ := Module.finrank k U

/-- Character. -/
abbrev character : G → k := U.ρ.character

/-- Direct sum of two representations. -/
abbrev prod : FiniteRep k G := of (U.ρ.prod V.ρ)

/-- Finite direct sum. -/
abbrev pi {ι : Type} [Finite ι] (V : ι → FiniteRep k G) : FiniteRep k G :=
  of (Representation.pi (fun i => (V i).ρ))

/-- Tensor product. -/
abbrev tprod : FiniteRep k G := of (U.ρ.tprod V.ρ)

/-- Pullback representation. -/
abbrev pull (φ : H →* G) : FiniteRep k H := of (U.ρ.pull φ)

end Monoid

variable [Group G] (U : FiniteRep k G)

/-- Dual representation. -/
abbrev dual : FiniteRep k G := of U.ρ.dual

/-- Dimension of invariants. -/
abbrev invDim : ℕ := Module.finrank k U.ρ.invariants


end FiniteRep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
