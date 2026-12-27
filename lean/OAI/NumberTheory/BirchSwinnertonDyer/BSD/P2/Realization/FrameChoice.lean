module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.PairInputs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameBasics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FrameNull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar.Widen

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Choice of the wide frame
-/

namespace BSD.P2.Realization

variable (R : Realization) [R.World]

abbrev frameGreen :=
  R.frameNull.restrict (wideNull_le_null R.ref_nn)

/-- Input for widening. -/
theorem nullData : R.frameGreen.NullData R.tests ⊥ := by
  exact Rect.nullData R.nullLaw R.nullOutputs R.sharpInputs R.ref_nn

theorem exists_frame :
    ∃ F : R.FrameType, Nonempty ((F.restrict (wideNull_le_wide R.ref_nn)).Eqv R.frameGreen)
      ∧ F.GoodFrame := by
  exact (Scalar.widen _ R.ref_pos R.tests_sound R.nullData).imp fun _ h => ⟨h.1,h.2.1⟩

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
