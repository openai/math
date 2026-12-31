module

public import OAI.NumberTheory.Langlands.DG.Quot
public import OAI.NumberTheory.Langlands.DG.Kan
public import OAI.NumberTheory.Langlands.DG.Range
public import OAI.NumberTheory.Langlands.DG.Shuffle
public import OAI.NumberTheory.Langlands.DG.VertexLin
public import OAI.NumberTheory.Langlands.DG.Strictify
import OAI.NumberTheory.Langlands.DG.MoritaProof
import OAI.NumberTheory.Langlands.DG.RoofProof
import OAI.NumberTheory.Langlands.DG.KanProof
import OAI.NumberTheory.Langlands.DG.RangeProof
import OAI.NumberTheory.Langlands.DG.StrictifyProof
import OAI.NumberTheory.Langlands.DG.VertexProof
import OAI.NumberTheory.Langlands.DG.ShuffleProof

/-!
# Activation of deferred DG laws

Complete. Do not import outside thin closure modules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

theorem moritaLaw : MoritaLaw := by
  exact moritaLawProof

theorem roofLaw : RoofLaw := by
  exact roofLawProof

theorem kanLaw : KanLaw := by
  exact kanLawProof

theorem rangeLaw : RangeLaw := by
  exact rangeLawProof

theorem strictifyLaw : StrictifyLaw := by
  exact strictifyLawProof

theorem vertexLaw : VertexLaw := by
  exact vertexLawProof

theorem shuffleLaw : ShuffleLaw := by
  exact shuffleLawProof

end OAI.NumberTheory.Langlands.DG
