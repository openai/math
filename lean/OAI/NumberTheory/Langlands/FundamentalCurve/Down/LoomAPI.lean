module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Diorama.Bazaar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceTensor

/-! Black box for setting up the loom after marker and salary analysis. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle ED Var Mirror ArithmeticIntersections Arith
set_option autoImplicit false

def pigment (G : Ac.{0}) [Space G] : Pigment G :=
  fun a X => Space.scalar X a

class LoomAPI [Division] [TorsionData] [Code.Phases]
    [Serre.Available.{0}] : Prop where
  loom
    {I : Type} {U : UFrame I} [U.CI] {R : Arith} [R.Full]
    [Space (Raw U R)] [SpaceTensor (Raw U R)]
    -- Diorama
    {M : ModeAlg} {X : Spindle.Clear U R}
    {Λ : Type} [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    {τ : BaseToll Λ}
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    [LengthComplete C] [Space C] [SpaceTensor C]
    {I' : Type} {V : UFrame I'} [V.CI] {x : I' → C}
    {a : Diorama M Λ x (amber U R X)} (ha : a.Valid V τ)
    -- Marker geometry
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    [LengthComplete N] [Space N] [SpaceTensor N]
    (stamped : (a.show τ).Stamped N)
    (clear : ∀ {w c K}, a.s.reg w c K →
      ClearCut ((Spindle.compare X w c).hom.push K)) :
    ∃ c y, ∃ (b : Atlas M Λ X), Loom a.s (pigment _) c y b

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
