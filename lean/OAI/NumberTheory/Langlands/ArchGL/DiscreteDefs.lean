module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs
public import OAI.NumberTheory.Langlands.HilbRepDefs
public import Mathlib.Topology.Instances.Matrix

/-!
# Real discrete series

We specify the discrete series as the irreducible unitary representation with a given coefficient:
the standard holomorphic discrete series coefficient. A coherent-vectors construction and
irreducibility are proved separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open scoped InnerProductSpace

/-- Holomorphic discrete series matrix coefficient (weight `m ≥ 2`).
`Real.sqrt` automatically gives the required 0 on the other component. -/
def discreteCoeff (m : ℕ) (g : MGL 2 ℝ) : ℂ :=
  ((2 * (Real.sqrt (MGL.det g) : ℂ)) /
    (g 0 0 + g 1 1 + Complex.I * ((g 1 0 : ℂ) - g 0 1))) ^ m

/-- Discrete series specification. By irreducibility the vector is cyclic, so the coefficient
determines the representation up to isometric equivalence. -/
def IsDiscrete (m : ℕ) (π : HilbRep (MGL 2 ℝ)) : Prop :=
  π.Unitary ∧ π.Irred ∧ discreteCoeff m ∈ π.diagonal

open Classical in
/-- The discrete series (unitary representation of GL₂(ℝ)), `m ≥ 2`.
The fallback is only for definitions; existence in this range is proved separately. -/
def discrete (m : ℕ) : HilbRep (MGL 2 ℝ) :=
  if h : ∃ π, IsDiscrete m π then h.choose
  else { V := ℂ, ρ := 1, continuous_ρ := fun _ => continuous_const }

end OAI.NumberTheory.Langlands.ArchGL
