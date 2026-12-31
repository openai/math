module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow

/-!
# Pairing twists through passages (interface)

For Paper 1; in particular for passing
ordinary data through arithmetic limits (`amb:persistence`).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter


variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

namespace Passage

/-- The twist lines are bridged, preserving their generic identifications. -/
@[expose]
def PairTwist (p : Passage U R S) (D : ∀ i, (R i).Twist) (E : S.Twist) : Prop :=
  ∃ b : Bridge p (fun i ↦ (D i).form.rep) E.form.rep, p.unit.GenMor b (fun _ ↦ aid _) (aid _)

class PairTwistRules (p : Passage U R S) : Prop where
  uniq {D E E'} (h : p.PairTwist D E) (h' : p.PairTwist D E') : E = E'
  congr {D D' E} (h : p.PairTwist D E) (eq : ∀ᶠ i in U.f, D i = D' i) :
    p.PairTwist D' E
  mono {D D' E E'} (h : p.PairTwist D E) (h' : p.PairTwist D' E')
      (ord : ∀ᶠ i in U.f, D i ≤ D' i) : E ≤ E'
  degree {D E} (h : p.PairTwist D E) :
    Tendsto (fun i ↦ (D i).deg) U.f (𝓝 E.deg)
  zero : p.PairTwist (fun _ ↦ 0) 0
  add {D D' E E'} (h : p.PairTwist D E) (h' : p.PairTwist D' E') :
    p.PairTwist (fun i ↦ D i + D' i) (E + E')
  neg {D E} (h : p.PairTwist D E) :
    p.PairTwist (fun i ↦ -D i) (-E)
  twist {D E} (h : p.PairTwist D E) {A B} (b : Bridge p A B) :
    ∃ b' : Bridge p (fun i ↦ (A i).twist (D i)) (B.twist E),
      b.GenMor b' (fun _ ↦ aid _) (aid _)
  /-- Transfer of budgeted arrows; in particular their existence. -/
  budget {D E} (h : p.PairTwist D E) {A B A' B'} (b : Bridge p A B) (b' : Bridge p A' B')
      (f : ∀ i, Mor (A i).gen (A' i).gen)
      (hf : ∀ᶠ i in U.f, (A i).Budget (A' i) (f i) (D i)) :
    ∃ g, b.GenMor b' f g ∧ B.Budget B' g E
  path {v w} (br : PlaceBridge p v w) (a : ℝ) :
    p.PairTwist (fun i ↦ (v i).twist a) (w.twist a)
  exists_effective {D : ∀ i, (R i).Twist} (eff : ∀ᶠ i in U.f, 0 ≤ D i)
      (bd : ∃ c : ℝ, ∀ᶠ i in U.f, (D i).deg ≤ c) :
    ∃ E, p.PairTwist D E

namespace PairTwist
export PairTwistRules (uniq congr mono degree zero add neg twist budget path exists_effective)
end PairTwist
end Passage

class PairTwistAPI : Prop where
  rules {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} (p : Passage U R S) :
    p.PairTwistRules

attribute [instance] PairTwistAPI.rules

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
