module

public import OAI.NumberTheory.Langlands.IndepPair
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.Probability.Langlands.ProbabilityDefs
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Degree assumptions on an external tensor product

See Paper 1 on slopes and grids.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Probability.Langlands

open MeasureTheory

variable {L M N : Type*}
    [CompleteLattice L] [Ranked L]
    [CompleteLattice M] [Ranked M]
    [CompleteLattice N] [Ranked N]

/-- Upper bound on the joint profit by the convolution. -/
def Degree.CallUpper (D : Degree L) (E : Degree M) (H : Degree N) : Prop :=
  ∀ t, H.profit t ≤ callPayoff (D.hn.law ∗ E.hn.law) t

namespace IndepPair

variable (P : IndepPair L M N)
  (D : Degree L) (E : Degree M) (H : Degree N)

/-- Degree rule on external products of finite-degree cuts. -/
def RectRule : Prop :=
  ∀ a b, D a ≠ ⊥ → E b ≠ ⊥ →
    H (P.rect a b) = D a * ↑(rk b) + E b * ↑(rk a)

/-- Lower bound on degrees of cylinders on the left. -/
def LeftLower : Prop :=
  ∀ a, D a ≠ ⊥ → D a * ↑(rk (⊤ : M)) + E ⊤ * ↑(rk a) ≤ H (P.left a)

/-- List of cylinder tilts, left then right. -/
def cylinders (J : CutTilt L) (K : CutTilt M) : CutTilt N :=
  J.refMap P.left ++ K.refMap P.right


variable [CutOK L] [CutOK M] [CutOK N]

/-- Call upper bound with two given lists of reference cuts. Only *separate*
tilts on the product, i.e. sum of the cylinder tilts. -/
def TiltUpper (J : CutTilt L) (K : CutTilt M) : Prop :=
  Degree.CallUpper (D + J.degree) (E + K.degree) (H + (P.cylinders J K).degree)

/-- Hypotheses for the reverse grid argument: lower bounds for cylinder
degrees and upper bounds for joint profits with finite cut tilts, separately
on the two axes. -/
structure Reverse : Prop where
  left : P.LeftLower D E H
  right : P.swap.LeftLower E D H
  upper : ∀ J K, CutTilt.Uses J (fun a => D a ≠ ⊥) → CutTilt.Uses K (fun b => E b ≠ ⊥) →
    P.TiltUpper D E H J K

end IndepPair
end OAI.NumberTheory.Langlands
