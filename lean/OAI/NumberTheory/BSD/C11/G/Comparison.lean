module

public import OAI.NumberTheory.BSD.C11.G.PlaneDegree

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Plane

variable {β : Set.Ioc (0 : ℝ) 1} {X Y : Type*} [RankLat X] [RankLat Y]

/-- Every regular cut of X can be compared with one in Y, allowing
for two omitted parts with strong slope penalties at A. -/
structure Comparison (flip : Bool) (K : ℝ) (D : PlaneDegree β X) (E : PlaneDegree β Y) :
    Prop where
  mass : total X = total Y
  dm : D.dm ⊤ = 0
  compare (l : X) (hl : D.reg l) : ∃ (m : Y) (u v : X), E.reg m ∧ D.reg u ∧ D.reg v ∧
    len m = len l - len u + (total X - len v) ∧
    (D.pp (A flip)).d u ≤ -K * len u ∧
    (D.pp (A flip)).d v ≤ -K * (total X - len v) ∧
    (D.pp (A flip)).d l - (D.pp (A flip)).d u - (D.pp (A flip)).d v ≤
      (E.pp (A flip)).d m ∧
    (D.pp (B flip)).d l - (D.pp (B flip)).d u - (D.pp (B flip)).d v +
      (E.pp (B flip)).d ⊤ ≤ (E.pp (B flip)).d m

end OAI.NumberTheory.BSD.C11.G
