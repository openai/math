module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Watches.Watch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Focus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.KeepsOpt

/-! # Optimizer criterion on active wires -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter
open scoped Ac

namespace Tower.Active

/-- Arbitrarily large widths support observations paying the expected Euler
value (up to an arbitrarily small error) of the target. -/
def Tall {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {X : B.R.N}
    (e : T.Active y) (A : T.Atlas) [A.Valid] (U : Sb (e.F.bundle X).obj) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ w in atTop, ∃ (hw : 0 ≤ w) (F : Filter (Profile T.K)),
    F.NeBot ∧ F ≤ A.label.source.focusing w 1 ∧
      ∃ p, e.Watches A F hw U p ∧ A.tape.mult * e.R.chi w U.obj ≤ rk p + ε

end Tower.Active

class CriterionAPI : Prop where
  /-- Optimizer retention on a modified wire. -/
  keeps
    {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y : J} {X : B.R.N}
    {e : T.Active y} [e.Valid] {A : T.Atlas} [A.Valid]
    {L : Form (e.F.bundle X).gen} :
    L ≤ (e.F.bundle X).form →
    e.Tall A ((e.F.bundle X).shadow L) →
    L.rep.KeepsOpt (Set.range (e.cut (X := X)))

end OAI.NumberTheory.Langlands.FundamentalCurve
