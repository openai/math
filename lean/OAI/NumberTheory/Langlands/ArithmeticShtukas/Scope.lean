module

public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.PlaceTower
public import OAI.NumberTheory.Langlands.Evaluators
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup
public import OAI.NumberTheory.Langlands.Geometry

/-!
# The scope of a donor

Transport P4 labels to actual P5 donors at arithmetic evaluations (at
the scope's place/embedding). When an embedding compatible with the
sector map along a place tower is needed, take the split field from that
tower. The action on labels then agrees with the motion action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Algebra.Langlands LatticeModifications

open FundamentalCurve

variable {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.NeutralTensor]
  (T : Tower B) {F : Type} [Field F] [NumberField F] (g : Config F) (P : PlaceTower)

variable {T} in
/-- Scope pinned by an evaluation. Actual horizontal calculations use
the sector place, embedded via the chosen tower. -/
def Config.scope (d : Donor T.K) (h : d.p ∉ g.S₀) : g.setup.Scope d.p :=
  let v : AbovePrime g.split d.p :=
    ⟨B.sector d.p d.eval g.split, B.p_sector ..⟩
  { v := v
    τ := P.cast g.split v
    norm := P.norm_cast g.split v
    large := (g.good h).large
    level := (g.good h).level
    cap_ok := FieldSetup.Scope.one_le_log _ (g.good h).large
    discF := (g.good h).discF
    discE := (g.good h).discE }

/-- The two Frobenius actions coincide. -/
class ScopeAPI : Prop where
  theta {F : Type} [Field F] [NumberField F]
    (g : Config F) (P : PlaceTower) (d : Donor T.K) (h : d.p ∉ g.S₀) :
    (g.scope P d h).theta = g.frob d.F

variable {T} [ScopeAPI T] (d : Donor T.K) (h : d.p ∉ g.S₀)

theorem Config.scope_theta : (g.scope P d h).theta = g.frob d.F :=
  ScopeAPI.theta ..

theorem Config.scope_perm : (g.scope P d h).perm = g.perm d.F :=
  congrArg (algPerm F) (g.scope_theta P d h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
