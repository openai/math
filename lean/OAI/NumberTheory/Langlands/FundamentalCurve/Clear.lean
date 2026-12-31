module

public import OAI.NumberTheory.Langlands.SlotsStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Clarity

Meaning of the conclusion of Paper 2 fc:orb:clarity for a horizontal stage `S`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

namespace HStage

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S : HStage R W)

/-- The neutral wires in the stage. -/
abbrev wires : TFun W.N S.H.C := S.F.seq S.H.objT

/-- Data of a universal specialization at `x` taking values in the neutral wires. -/
structure Specialization (x : Point S.H) where
  F : TFun S.H.C W.N
  rightExact : F.toAF.RightExact
  len_eq (Y) : len W.N (F Y) = x Y
  /-- Identity on the starting neutrals. -/
  id : TI (S.wires.seq F) (TFun.id W.N)
  /-- Every other representative factors by its restriction to the wires,
  canonically: the isomorphism extending `id` is unique. -/
  factor (P : PointFunctor S.H) (h : P.point = x) :
    ∃! e : TI (F.seq (S.wires.seq P.F)) P.F,
      ∀ X, (e.app (S.wires X)).hom = P.F.map (S.wires.map (id.app X).hom)

/-- Clarity of a point: cuts specialize to clear cuts on wires, and there is a universal
specialization. -/
structure Clear (x : Point S.H) : Prop where
  at_wire (X) : x.ClearAt (S.F.bundle X)
  specialization : Nonempty (S.Specialization x)

end HStage

open Filter Topology

/-- Clear specialization, extended by continuity from rational cuts. (For visible input,
on neutral bundle where the point is clear.) -/
def Point.clearSp' {R : Arith} (x : Point R) (A : R.Bundle) (u : A.Cut) : A.Cut :=
  have : Nonempty A.Cut := ⟨⊥⟩
  limUnder (𝓝[{v | A.Rational v}] u) (x.clearSp A)

namespace HStage

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S : HStage R W)

/-- Wire specialization: applies to ambient cuts which are on the stage, descended cut
visible. Output in the ambient arithmetic on the same wire. -/
def wsp (x : Point S.H) {X : W.N} (u : (W.ofN X).Cut) : (W.ofN X).Cut :=
  S.realize.cut (x.clearSp' _ (S.descend u))

end HStage

end OAI.NumberTheory.Langlands.FundamentalCurve
