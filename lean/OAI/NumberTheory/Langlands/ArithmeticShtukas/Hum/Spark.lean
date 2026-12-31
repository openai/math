module

public import OAI.NumberTheory.Langlands.Rack.Mark
public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
A way for the measured input to be calibrated by heat moves. With
a marked pad it is close to heating a mark with small activation debt.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
open Rack
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C} {Ω : Type*}

/-- The measured input in heat coordinates. `d` is physical duration,
`e` heat residual per duration. The deficit
`rate * d i - busemann _ (y i)` should be in `[0,e² d i]`. -/
def Glows (J : JensenTest Ω) (g : Gens S Ω) (d : Ω → ℝ) (e : ℝ)
    (x : Ω → S A) : Prop :=
  ∃ (ξ : Tits (S A)) (rate : ℝ) (y : Ω → S A), Mark J S g y ∧
    (∀ i, rate * d i - ξ.busemann 0 (y i) ∈ Set.Icc 0 (e ^ 2 * d i)) ∧
    (∀ i, dist (ξ.ray (y i) (2 * d i)) (x i) ≤ e * d i)

/-- A calibrated lift by a marked pad on the left. -/
def Spark (J : JensenTest Ω) (g : Gens S Ω) (d : Ω → ℝ) (e : ℝ)
    (x : Ω → S A) : Prop :=
  ∃ (R : Row C) (p : Ω → S R), Mark J S g p ∧
    Glows J g d e (fun i => S.mul (p i) (x i))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
