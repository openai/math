module

public import Mathlib.Topology.Algebra.Group.Matrix
public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs
public import OAI.NumberTheory.Langlands.PlacesCompletion

/-!
# Families on local GL(n)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- A place-indexed family of classes of irreducible unitary representations of local GL(n).

For dot notation use this abbreviation when possible; the intended use is with
automorphic data and their relatives (hence "Auto"). No assumptions of automorphy
or even restrictedness are built into this type. -/
abbrev AutoFamily (F : Type) [Field F] [NumberField F] (n : ℕ) :=
  ∀ v : Place F, HilbDual (MGL n v.Comp)

end OAI.NumberTheory.Langlands
