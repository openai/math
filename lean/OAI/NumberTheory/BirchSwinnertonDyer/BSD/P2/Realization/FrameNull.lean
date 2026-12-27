module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.PairInputs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameRect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Extension

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Integral null frame

Apply the pair-input extension theorem. To each pair in each finite
test one applies sharpness of the corresponding pair in the realization.
-/

namespace BSD.P2.Realization

open Rect

variable (R : Realization) [R.World]

lemma pairInputs (m : TestIndex) :
    PairInputs R.frameRect (R.tests.eval m) := by
  exact (R.sharpInputs m).pair

theorem exists_frameNull :
    ∃ V : Scalar (NullLayout ℝ Seam R.ref) R.plot R.palette,
      Nonempty ((V.restrict rect_le_null).Eqv R.frameRect) ∧
      NullLaw V ∧ ∀ m, NullOutputs R.frameRect V (R.tests.eval m) :=
  extend_pair R.frameRect R.rectLaw (by simpa using R.b_pos) R.tests_sound R.pairInputs

def frameNull : Scalar (NullLayout ℝ Seam R.ref) R.plot R.palette :=
  R.exists_frameNull.choose

def nullRect : (R.frameNull.restrict rect_le_null).Eqv R.frameRect :=
  Classical.choice R.exists_frameNull.choose_spec.1

theorem nullLaw : NullLaw R.frameNull :=
  R.exists_frameNull.choose_spec.2.1

theorem nullOutputs (m : TestIndex) :
    NullOutputs R.frameRect R.frameNull (R.tests.eval m) :=
  R.exists_frameNull.choose_spec.2.2 m

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
