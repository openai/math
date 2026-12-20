module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Level
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.GroupTheory.Torsion

/-!
# Surface Brauer finiteness interface for A
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

class SurfaceBr : Prop where
  finite {k : Type} [Field k] [Finite k]
    {Y : Scheme.{0}} (s : Y ⟶ Sp k) [Smooth s] [IsProjective s]
    (dim : Order.krullDim Y ≤ 2) (ℓ : ℕ) [Fact ℓ.Prime] (h : (ℓ : k) ≠ 0) :
    Finite (AddCommGroup.primaryComponent (br Y) ℓ)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
