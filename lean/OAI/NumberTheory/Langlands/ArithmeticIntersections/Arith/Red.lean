module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.AT.MarkAT
public import OAI.NumberTheory.Langlands.Trial

/-!
# PP trials on a window

A trial on a window takes as inputs generic predicates (which it specializes)
and ages (which it implements as markers). Any PP term in these inputs is allowed.
Use of base wires other than bundles: supply an additive functor to bundles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {v : Place R}

/-- Depth-`t` marker: image of the window ending `t₊` earlier. -/
def Place.redMark (v : Place R) (a b t : ℝ) : (v.redPP a b).Mark :=
  (v.slideAT a (b - max t 0) a b).rangeMark

universe u w

variable {C : Ac} {V : C → Type u} {I : Type w} {X : C}

/-- Run a PP trial on a window. -/
def Specialization.trial (s : Specialization v) (a b : ℝ)
    (F : AF C R.B) (t : PPTrial V I X) (x : ∀ {Y}, V Y → Sb (R.gen (F Y))) (age : I → ℝ) :
    (v.redPP a b).pred (F X) :=
  t.read (S := (v.redPP a b).toRawPP.pull F)
    (fun i => s.ppSp a b (x i))
    (fun i => v.redMark a b (age i) _)

/-- Evaluated length of a trial on the window of duration `d`. -/
def Place.Eval.trialLen (e : v.Eval) (s : Specialization v) (d : ℝ)
    (F : AF C R.B) (t : PPTrial V I X) (x : ∀ {Y}, V Y → Sb (R.gen (F Y))) (age : I → ℝ) :
    ℝ :=
  e.len (Sb.obj (s.trial (-d) 0 F t x age))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
