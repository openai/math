module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Face
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.FaceG
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.FaceW
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Stability
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PadAPI.Pad
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.CostsAPI.Costs
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Efficiency
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

/-!
# Stability (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open Jet ArithmeticIntersections Arith

public theorem FaceAPI.proved : FaceAPI := by
  have := PadAPI.proved
  have := CostsAPI.proved
  exact {
    generic ha hb D := (PadAPI.pad ha).face (PadAPI.pad hb) D
    window ha hb D p _ _ hab := (PadAPI.pad ha).faceW (PadAPI.pad hb) hab
  }

public theorem StabilityAPI.proved : StabilityAPI := by
  have := PadAPI.proved
  have := CostsAPI.proved
  have := TapeMap.tapeAPI
  have := SplitAPI.proved
  exact {
    tight ha hb D X u U h _ hv :=
      le_antisymm ((PadAPI.pad ha).upper (PadAPI.pad hb) hv h)
        (((PadAPI.pad ha).expands (PadAPI.pad hb) X u hv).expand U)
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
