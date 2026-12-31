module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap

/-!
# Tangent distance at an evaluation

Paper 2, `fc:M:stabilizer`. Window comparisons are normalized (so divide
`Δ_d` of the manuscript by the duration). Use positive durations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : R.Place}
variable (e : v.Eval) (s : Specialization v) (C : R.Bundle)

/-- Directed window gap per unit duration. -/
def winGap (d : ℝ) (Y Z : C.Cut) : ℝ :=
  e.gap (s.sp (-d) 0 C Y) (s.sp (-d) 0 C Z) / d

/-- Window distance per unit duration. -/
def winDist (d : ℝ) (Y Z : C.Cut) : ℝ :=
  e.winGap s C d Y Z + e.winGap s C d Z Y

/-- Directed tangent gap. -/
def tanGap (Y Z : C.Cut) : ℝ :=
  ⨅ d : Set.Ioi (0 : ℝ), e.winGap s C d Y Z

/-- Tangent distance. -/
def tanDist (Y Z : C.Cut) : ℝ :=
  e.tanGap s C Y Z + e.tanGap s C Z Y

theorem winDist_eq (d : ℝ) (Y Z : C.Cut) :
    e.winDist s C d Y Z = e.dx (s.sp (-d) 0 C Y) (s.sp (-d) 0 C Z) / d :=
  (add_div ..).symm

theorem winDist_comm (d : ℝ) (Y Z : C.Cut) :
    e.winDist s C d Y Z = e.winDist s C d Z Y := add_comm _ _

theorem tanDist_comm (Y Z : C.Cut) :
    e.tanDist s C Y Z = e.tanDist s C Z Y := add_comm _ _

@[simp] theorem winGap_zero (Y Z : C.Cut) : e.winGap s C 0 Y Z = 0 := div_zero _

@[simp] theorem winDist_zero (Y Z : C.Cut) : e.winDist s C 0 Y Z = 0 := by
  simp [winDist]

theorem continuous_winGap (d : ℝ) (Y Z : C.Cut) :
    Continuous (fun e : v.Eval => e.winGap s C d Y Z) :=
  (continuous_gap ..).div_const d

theorem continuous_winDist (d : ℝ) (Y Z : C.Cut) :
    Continuous (fun e : v.Eval => e.winDist s C d Y Z) :=
  (continuous_winGap ..).add (continuous_winGap ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
