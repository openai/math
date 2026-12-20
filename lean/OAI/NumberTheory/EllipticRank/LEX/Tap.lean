module

public import OAI.NumberTheory.EllipticRank.LEX.Price

/-! Short notations for taps and incremental price comparison. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

/-- A tap on x at depth d. -/
abbrev tap {A : Type} (x : E.Ω → A) (d : ℝ := 0) : Exact E.Ω := Test.exact d x

/-- May append X when holding Y for this fee. -/
def Trace.May (τ : E.Trace) (X Y : Exact E.Ω) (fee : ℝ := 0) : Prop :=
  ∀ v, τ.Discount v (widen (Y + X)) (widen Y) fee

end Env
end OAI.NumberTheory.EllipticRank.LEX
