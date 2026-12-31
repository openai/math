module

public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Beam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Invertible

/-!
# Curve finiteness prerequisite for projective-line dévissage
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

/-- Constructibility and vanishing on the projective line. -/
class LynBeam : Prop where
  line {X : Spc} [IsScheme X] {ℓ n : ℕ} [Fact ℓ.Prime] (inv : InvertibleOn X ℓ)
    {A : Sh etale (Lyn X)} (k : A.Killed (ℓ^n)) (h : A.Constructible) :
    A.Beam (Lyn.π X) 2

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
