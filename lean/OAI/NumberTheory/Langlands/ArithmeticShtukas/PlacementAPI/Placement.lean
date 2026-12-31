module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Scope
public import OAI.NumberTheory.Langlands.SatakeEq.Motion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.CyclesAt

/-!
# Every placement can use a donor

At every sufficiently good finite place, every placement in the full tower
has the same image, at a prescribed Lie level, as the correct full-round
power of some donor Frobenius avoiding any specified finite set.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open FundamentalCurve SatakeEq

variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.NeutralTensor]
  (T : Tower B) [Stabilizers T.K]

class PlacementAPI : Prop where
  lifts {F : Type} [Field F] [NumberField F]
    (g : Config F) (P : PlaceTower) (S : Finset Nat.Primes) :
    HasLifts (motionPlacements T.K g.ι) (fun v f =>
      ∃ (d : Donor T.K) (_ : d.p ∉ S) (h : d.p ∉ g.S₀),
        ZF.subtype T.K g.ι f = d.F ^ (g.cyclesAt d g.σ₀) ∧
        v = (g.scope P d h).v.1.restrict g.σ₀.toRingHom)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
