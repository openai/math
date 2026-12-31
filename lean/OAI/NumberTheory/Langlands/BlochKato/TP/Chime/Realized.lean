module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime
public import OAI.NumberTheory.Langlands.LevelHeight

/-! # Marker list realized at all sufficiently high Lie levels -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Chime

open ArithmeticIntersections ED WireSys

variable [Division] {B : Base} [B.R.NeutralTensor] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B)
  {d : Type} [Fintype d]

def Realized (χ : Chime T.K d) : Prop :=
  ∃ q₀ : LieQuotient T.K, χ.Lesser q₀ ∧ ∀ q ≥ q₀,
    ∃ v, (χ.push q).Implements ((T.motion q).heightRep B.heightScalar true) v

end OAI.NumberTheory.Langlands.BlochKato.TP.Chime
