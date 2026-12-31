module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Center.Encore
public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime.Realized
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Center: producing coherent joint data for Chime
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Center

open ArithmeticGeometry.Langlands

open ArithmeticIntersections FundamentalCurve ED

def API [Serre.Available.{0}] [Division] [TorsionData] [HaveLevelContact] : Prop :=
  ∀ {B : Base} [B.Valid] {T : Tower B} [T.Valid] {R : Rates T.K}
    (L : LAND.Region), T.EdgeCosts R → L.Closed → L B.R.G →
      ∀ {d : Type} [Fintype d] (χ : Chime T.K d), χ.Realized T → χ.Sound → Encore L R χ

end OAI.NumberTheory.Langlands.BlochKato.TP.Center
