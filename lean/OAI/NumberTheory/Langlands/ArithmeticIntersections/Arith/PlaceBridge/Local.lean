module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Junction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample.Reaches
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys

/-! # Local-system transport

Both integrated and sampled transport; the latter uses
specified representatives (typically good sections).
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
open Filter

variable [HaveSys] {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
    {A : ∀ i, Row (R i).B} {B : Row S.B}
    (br : PlaceBridge p v w)
    (q : RowBridge p A B)

/-- Convergence at the integrated place. -/
def Loc (x : ∀ i, (v i).system (A i)) (y : w.system B) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (a b : ℝ) (X : ∀ i, Sb ((v i).reduce a b (A i).bdl.obj)),
      a ≤ b ∧
      (∀ᶠ i in U.f, dist (x i) ((v i).grow a b (A i).bdl (X i)).pt < ε) ∧
      dist y (w.grow a b B.bdl (br.win q a b X)).pt < ε

/-- Convergence both at integrated place and at evaluations. -/
structure Placed (x : ∀ i, (v i).system (A i)) (y : w.system B) : Prop where
  loc : br.Loc q x y
  reaches {e : w.Eval} (s : br.Sample e) :
    s.Reaches q (fun j => (v j.1).sections.rep (x j.1) j.2) (w.sections.rep y e)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
