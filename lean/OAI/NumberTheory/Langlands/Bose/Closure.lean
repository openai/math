module

public import OAI.NumberTheory.Langlands.Bose.ReadAPI
public import OAI.NumberTheory.Langlands.Bose.Chord
public import OAI.NumberTheory.Langlands.Bose.FreshWindowAPI.FreshWindow
public import OAI.NumberTheory.Langlands.Tensor.SheetClosure
public import OAI.NumberTheory.Langlands.Bose.NuClosure
import OAI.NumberTheory.Langlands.Bose.FreshProof
import OAI.NumberTheory.Langlands.Bose.ChordProof
import OAI.NumberTheory.Langlands.Bose.ReadProof
import OAI.NumberTheory.Langlands.Bose.FreshWindowProof
import OAI.NumberTheory.Langlands.Tensor.Closure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure

/-!
# Closure for Paper VII

Reexports the narrower closure modules for sheets and measures; adds
the mask and freshness APIs.
-/

public section
namespace OAI.NumberTheory.Langlands.Bose

theorem freshAPI : FreshAPI := by
  exact @fresh_of_reduction Tensor.reductionAPI

theorem chordAPI : ChordAPI := by
  exact provedChord

theorem readAPI : ReadAPI := by
  exact @readAPI_of_sheet Tensor.sheetAPI

theorem freshWindowAPI : FreshWindowAPI := by
  exact @freshWindow_of chordAPI Tensor.sheetAPI Tensor.widthAPI Tensor.scoreAPI

end OAI.NumberTheory.Langlands.Bose
