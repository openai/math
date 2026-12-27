module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs
public import Mathlib.MeasureTheory.Group.Convolution


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
open SharedCat MeasureTheory _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory

variable {A : Arith} {X : A.C}

/-- Euler characteristic at width `b`. -/
def chi (X : A.C) (b : ℝ) := deg X + b * mass X

/-- Euler characteristic for rational cuts. -/
def cutChi (P : Cut X) (b : ℝ) := cutDeg P + b * size P

/-- Max Euler characteristic on the cut interval `[L,U]`, *without subtracting*
the Euler characteristic at `L`. For rational `L`. -/
def betweenH (L U : Cut X) (b : ℝ) : ℝ :=
  sSup {v | ∃ P : Cut X, Rational P ∧ L ≤ P ∧ P ≤ U ∧ v = cutChi P b}

/-- Max Euler characteristic in a (possibly irrational) cut. -/
def Hcut (P : Cut X) (b : ℝ) : ℝ :=
  betweenH ⊥ P b

/-- Max Euler characteristic in a coherent object. -/
def H0 (X : A.C) (b : ℝ) : ℝ :=
  Hcut (⊤ : Cut X) b

/-- Excess over Euler characteristic. -/
def H1 (X : A.C) (b : ℝ) : ℝ :=
  H0 X b - chi X b

/-- Greatest optimizer in an interval of rational lower endpoint, at slope `s`
(i.e., width `-s`). -/
def betweenGE (L U : Cut X) (s : ℝ) : Cut X :=
  sSup {P : Cut X | Rational P ∧ L ≤ P ∧ P ≤ U ∧ cutChi P (-s) = betweenH L U (-s)}

/-- Least optimizer in an interval of rational lower endpoint. -/
def betweenGT (L U : Cut X) (s : ℝ) : Cut X :=
  sInf {P : Cut X | Rational P ∧ L ≤ P ∧ P ≤ U ∧ cutChi P (-s) = betweenH L U (-s)}

/-- Inclusive HN cut, at slope `s`. -/
def geCut (X : A.C) (s : ℝ) : Cut X := betweenGE ⊥ ⊤ s

/-- Exclusive HN cut. -/
def gtCut (X : A.C) (s : ℝ) : Cut X := betweenGT ⊥ ⊤ s

/-- Inclusive HN subobject. -/
def geSub (X : A.C) (s : ℝ) := sat (geCut X s)

/-- Exclusive HN subobject. -/
def gtSub (X : A.C) (s : ℝ) := sat (gtCut X s)

/-- Slopes at least `s`, i.e. all quotients have nonnegative Euler characteristic
at width `-s`. -/
def SlopesGE (X : A.C) (s : ℝ) : Prop := H1 X (-s) = 0

/-- Slopes at most `s` (in particular no torsion), i.e. all subobjects have
nonpositive Euler characteristic at width `-s`. -/
def SlopesLE (X : A.C) (s : ℝ) : Prop := H0 X (-s) = 0

/-- Slopes strictly greater than `s`. -/
def SlopesGT (X : A.C) (s : ℝ) : Prop := gtSub X s = ⊤

/-- Slopes strictly less than `s` (in particular no torsion). -/
def SlopesLT (X : A.C) (s : ℝ) : Prop := geSub X s = ⊥

/-- Semistability of slope `s`. -/
structure Semistable (X : A.C) (s : ℝ) : Prop where
  le : SlopesLE X s
  ge : SlopesGE X s

open scoped Classical

/-- The slope measure, characterized by the length function of the inclusive
HN cuts. -/
def sigma (X : A.C) : Measure ℝ :=
  if h : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ s : ℝ, μ.real (Set.Ici s) = size (geCut X s)
  then h.choose else 0

instance (X : A.C) : IsFiniteMeasure (sigma X) := by
  unfold sigma
  split
  · rename_i h
    exact h.choose_spec.1
  infer_instance

class TensorSlope (A : Arith) : Prop where
  sigma_tensor (X Y : A.C) [Bundle X] [Bundle Y] :
    sigma (X ⊗ Y) = sigma X ∗ sigma Y

export TensorSlope (sigma_tensor)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
