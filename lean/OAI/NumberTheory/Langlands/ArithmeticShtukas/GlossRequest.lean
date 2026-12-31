module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PrivateEdition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Portable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw

/-!
# Requesting particular joint editions

See P4, start.
Here the very P1 starting options of JointStock. Intended for
*invoking* world deployment: at any such request you can have
actual world deployments, supporting even specific marking
provenance. Not characterizing all suitable P1 starts.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith Mixed BX Suite

variable [HaveSun]

/-- Conditions as in JointStock (nonnegativity of C is separate). -/
def JointGloss {B : Base} [B.Valid] {P : PlaceTower} {C u}
    (D : Edition B P C u) (x : Raw B P) : Prop :=
  D.Valid ∧ (∀ o, (D.ordinary o).Plus) ∧ x.Valid ∧
  x.physical = D.physical.system ∧ x.archive = D.archive ∧
  Marking.Joint (x.marking ⊔ editionMark D)

/-- A global choice of budget and basis; any requested association of qualifying
editions with given base and placing tower. -/
structure GlossRequest where
  C : GField → ℝ
  nonneg : ∀ F, 0 ≤ C F
  u : BX.Basis
  want {B : Base} [B.Valid] {P : PlaceTower} : Edition B P C u → Raw B P → Prop
  ask (B : Base) [B.Valid] (P : PlaceTower) :
    ∃ (D : Edition B P C u) (x : Raw B P), JointGloss D x ∧ want D x

end OAI.NumberTheory.Langlands.ArithmeticShtukas
