module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BirchSwinnertonDyer
public import Mathlib.GroupTheory.Torsion

public section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Kato–Trihan: if one primary part of Sha is finite then BSD. -/
class KatoTrihan : Prop where
  bsd (B : Base) (A : AGp (Sp B.K)) (av : A.AbVar)
    (one : ∃ ℓ : ℕ, ℓ.Prime ∧ Finite (AddCommGroup.primaryComponent (B.Sha A) ℓ)) :
      BSD.Claim B A

end OAI.AlgebraicGeometry.FunctionFieldBSD
