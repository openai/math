module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScales

/-!
# Exact spectator descent

Retained-cut and balanced-form descent through arbitrary positive-rank
neutral spectator. Cf. P1 uni:v-lattice, P2 fc:O7:descent.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class DescentAPI : Prop where
  cuts {R : Arith} (h : R.DescentScope) : R.DescendsCuts
  forms {R : Arith} (h : R.DescentScope) : R.DescendsForms
  scales {R : Arith} (h : R.DescentScope) : R.FormScales
  rational {R : Arith} (h : R.DescentScope)
      (A H : R.Bundle) (neutral : H.Neutral) (p : 0 < H.rank)
      (U : (A.tensor H).Cut) (e : ReplicaCut (P := A.gen) (H := H.gen) U)
      (r : (A.tensor H).Rational U) :
      ∃ V : A.Cut, (tRight H.gen).sub V = U ∧ A.Rational V

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
