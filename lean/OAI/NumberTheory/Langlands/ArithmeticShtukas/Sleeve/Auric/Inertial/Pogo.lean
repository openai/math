module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Cinching
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Whirl

/-!
# Three-component slot booster specification
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial

open LatticeModifications Emission Reservoir _root_.CategoryTheory DG
open scoped Water CloudYears

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {A : ι → Cloud}
    {U : UFrame ι} [∀ i, QLinear (A i).C]
variable {x : Auric K S A U} (X : x.Inertial)

abbrev ribbon (w) (a : (⟨A⟩ : River ι).thread U) : (x.port w).C ⟶ (x.port w).C :=
  DMap.mk ((X.ship.actor w).actor a)

/-- Booster specification, given fee hypotheses only. -/
structure Hopping : Prop where
  tack {d w : Width} : X.Balanced → d ≤ w →
    X.Whirls X (x.tack d w) (d.val / w.val)
  ribbon (w a) :
    (∀ v, X.fee w ((X.ribbon w a).obj v) = Bench.Thread.wt a * X.fee w v) →
    0 < Bench.Thread.wt a → X.Whirls X (X.ribbon w a) (Bench.Thread.wt a)
  shrink {a ν} : x.Slots a ν → ∀ Y : (x.cinch a).Inertial, ∀ w,
    (∀ v, Y.fee w ((x.shrink a ν w).obj v) = X.fee w v) →
      X.Whirls Y (x.shrink a ν w) 1
