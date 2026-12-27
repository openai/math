module
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.KrullDimension

/-!
# Closed points of finite type schemes over ℤ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
open CategoryTheory AlgebraicGeometry

variable {X : Scheme.{0}}

/-- Finite type over ℤ, not necessarily separated. -/
class FiniteTypeZ (X : Scheme.{0}) : Prop where
  loc : LocallyOfFiniteType (specZIsTerminal.from X)
  qc : QuasiCompact (specZIsTerminal.from X)

/-- Krull dimension (for nonempty schemes finite type over ℤ). -/
def dim (X : Scheme.{0}) : ℕ :=
  ((topologicalKrullDim X).unbotD 0).toNat

/-- Closed points. -/
abbrev CP (X : Scheme.{0}) : Type := closedPoints X

/-- Residue cardinality at a closed point (for schemes finite type over ℤ). -/
def CP.q (x : CP X) : ℕ := Nat.card (X.residueField x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
