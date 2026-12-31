module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.AF.Covers

/-!
# Viewing families as neutral wires on a domain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith}

open Classical in
/-- Neutral version and comparison. -/
def asNData (A : R.Bundle) : Σ X : R.N, Mor (R.nObj X) A.obj :=
  if h : A.Neutral then ⟨h.inN, aid A.obj⟩ else ⟨0, 0⟩

/-- Neutral wire, with dummy off domain. -/
def asN (A : R.Bundle) : R.N := A.asNData.1

/-- Comparison from neutral version. -/
def fromN (A : R.Bundle) : Mor (R.nObj A.asN) A.obj := A.asNData.2

/-- Lift an arrow when possible. -/
def asNMap (A B : R.Bundle) (u : Mor A.obj B.obj) : Mor A.asN B.asN :=
  R.nObj.liftArrow A.fromN B.fromN u

variable {A B : R.Bundle}

theorem Neutral.fromN_isIso (h : A.Neutral) : A.fromN.IsIso := by
  unfold fromN asN
  rw [asNData, dite_eq_left h]
  exact Mor.IsIso.aid _

theorem Neutral.covers_asNMap (h : A.Neutral) (h' : B.Neutral)
    (u : Mor A.obj B.obj) :
    R.nObj.Covers A.fromN B.fromN (A.asNMap B u) u := by
  let v := h'.fromN_isIso.iso
  apply AF.Liftable.covers
  let f := A.fromN ≫ₐ u ≫ₐ v.inv
  refine ⟨f, h.fromN_isIso, h'.fromN_isIso, ?_⟩
  change f ≫ₐ v.hom = _
  simp [f]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
