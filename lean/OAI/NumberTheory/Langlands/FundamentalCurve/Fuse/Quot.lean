module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample

/-!
# A thin fusion quotient

Raw definition of `Q`. Sheet: on A-slot X, take jet of the
kernel of evaluating B on a (think tiny) box D, then quotient.
Tensor order: coefficient B first.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

variable (A B : Tape P L)

public abbrev sheet (X : Box L) (u v : ℝ) :=
  (B.T v).tensor (A.S X u)

open Classical in
def unitLabel : A.Label Unit :=
  ⟨fun _ _ s => if () ∈ s then ⊤ else ⊥⟩

def membrane (D X : Box L) (u v : ℝ) : (sheet A B X u v).Cut :=
  Jet.slotJet (unitLabel A) (PrimeMotion.trivial P Unit Set.univ).sample X u
    (B.T v) (B.evG D v).ker

def isQuot (S : R.Bundle) (K : S.Cut) (q : Σ T : R.Bundle, Mor S.obj T.obj) :=
  q.2.Epic ∧ (S.map q.1 q.2).ker = K

open Classical in
def chooseQuot (S : R.Bundle) (K : S.Cut) : Σ T : R.Bundle, Mor S.obj T.obj :=
  if h : ∃ q, isQuot S K q then h.choose else ⟨S, aid _⟩


/-- Thin fusion quotient, X-slot; used when `D.mass < v`. -/
public def Q (D X : Box L) (u v : ℝ) : R.Bundle :=
  (chooseQuot (sheet A B X u v) (membrane A B D X u v)).1

/-- Quotient map. -/
public def q (D X : Box L) (u v : ℝ) :
    Mor ((B.T v).obj ⊗ₒ (A.S X u).obj) (Q A B D X u v).obj :=
  (chooseQuot (sheet A B X u v) (membrane A B D X u v)).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
