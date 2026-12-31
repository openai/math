module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs

/-!
# Ambient categories

As in Definition `amb:ambient`. We separate condition (1) at a designated place
(`Specialization.Good`) from condition (2), independent of any places.
`Ambient` includes all the conditions *except* (1); use good specializations
at places as well to fully match the manuscript.

We use `TensorList` to specify the product tilt, by saying how strict levels
are computed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory
open scoped Ac

variable {R : Arith} [Coherent R]

/-- Degree plus bonuses of flags. Use on L¹ flags, e.g. finite flags. -/
def Bundle.tilt (A : R.Bundle) (fs : List (Score A.Cut)) : Degree A.Cut :=
  A.degree + (fs.map Score.degree).sum

@[simp] theorem Bundle.tilt_nil (A : R.Bundle) : A.tilt [] = A.degree := by
  simp [Bundle.tilt]

variable {P Q : R.G}

/-- External product of two flags, characterized by strict levels. -/
def TensorScore (F : Score (Sb P)) (G : Score (Sb Q)) (H : Score (Sb (P ⊗ₒ Q))) : Prop :=
  ∀ t : ℝ, H.gt t = ⨆ a : ℝ, ⨆ b : ℝ, ⨆ (_ : t < a + b), (F.ge a).tensor (G.ge b)

/-- List of external products. -/
inductive TensorList :
    List (Score (Sb P)) → List (Score (Sb Q)) → List (Score (Sb (P ⊗ₒ Q))) → Prop where
  | nil : TensorList [] [] []
  | cons {F G H fs gs hs} (e : TensorScore F G H) (l : TensorList fs gs hs) :
    TensorList (F :: fs) (G :: gs) (H :: hs)

/-- Condition (2) of Definition `amb:ambient`. -/
def TiltConvolution (R : Arith) [Coherent R] : Prop :=
  ∀ (A B : R.Bundle) {fs : List (Score A.Cut)} {gs : List (Score B.Cut)}
    {hs : List (Score (A.tensor B).Cut)},
    TensorList fs gs hs → (∀ F ∈ fs, F.FiniteStep) → (∀ G ∈ gs, G.FiniteStep) →
    ((A.tensor B).tilt hs).hn.law = (A.tilt fs).hn.law ∗ (B.tilt gs).hn.law

/-- Includes the untilted convolution law separately for convenience. -/
class Ambient (R : Arith) : Prop extends Compatible R, Complete R where
  tiltConvolution : TiltConvolution R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
