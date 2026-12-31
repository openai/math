module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-!
# Slope bounds and inclusive truncation at coherent objects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

/-- Degree net of price per rank. -/
def net (R : Arith) (t : ℝ) (X : R.C) : ℝ :=
  R.deg X - t * R.rk X

def SlopeGE (t : ℝ) (X : R.C) : Prop :=
  ∀ ⦃Y⦄ ⦃f : Mor X Y⦄, f.Epic → 0 ≤ R.net t Y

def SlopeLE (t : ℝ) (X : R.C) : Prop :=
  ∀ ⦃Y⦄ ⦃f : Mor Y X⦄, f.Monic → R.net t Y ≤ 0

def SlopeLT (t : ℝ) (X : R.C) : Prop :=
  ∀ ⦃Y⦄ ⦃f : Mor Y X⦄, f.Monic → ¬ IsZeroA Y → R.net t Y < 0

/-- Inclusive high truncation. Requires coherence for properties. -/
def trunc (R : Arith) (t : ℝ) (X : R.C) : Sb X :=
  open Classical in
  if h : ∃ U : Sb X, SlopeGE t U.obj ∧ SlopeLT t U.quot then h.choose else ⊥

/-- Maximum net degree of subobjects (in coherent arithmetic). -/
def call (R : Arith) (t : ℝ) (X : R.C) :=
  R.net t (R.trunc t X).obj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
