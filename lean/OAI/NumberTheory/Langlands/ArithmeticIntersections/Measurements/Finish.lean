module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Colength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Mosaic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Interpolate

/-!
# Depth test laws
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Page

theorem testAPI [VerticalSystem] [VerticalSystem.Law] [DigitLaws] [ProfileAPI] :
    TestAPI where
  localScene := {
    test_le_iff _ := local_iff
    colength _ := fun hx => colength_balls hx
    vert_test _ := fun hr hf _ _ _ => vert _ _ _ _ hr hf
    blend_test _ := fun hr hf _ _ => fun _ _ ht => fun hg h => by
      subst_vars; exact blend _ _ _ _ hr hf hg h
    test_mosaic _ := mosaic _
  }
  window := {
    accepts_test _ := necessary
    colength _ := fun hx => window_colength hx
    profile_le _ := fun hx => fun g h a => persist hx g h a
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
