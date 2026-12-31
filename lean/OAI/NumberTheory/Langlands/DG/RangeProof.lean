module

public import OAI.NumberTheory.Langlands.DG.Range
import OAI.NumberTheory.Langlands.DG.Ran.Emb
import OAI.NumberTheory.Langlands.DG.Ran.Iso
import OAI.NumberTheory.Langlands.DG.Straight.Bia
import OAI.NumberTheory.Langlands.DG.DGShrink

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

private theorem range_small {C D : DGCat.{0}} (F : Enh C D) : Ran.Good F := by
  apply Ran.reflect F D.J_qff
  obtain ⟨T,⟨e⟩⟩ := Straight.bia ((D.J.post C.bar).obj F)
  exact Ran.iso e (Ran.strict T)

private theorem range_proof {C : DGCat.{0}} {D : DGCat} [Stable D] (F : Enh C D) :
    Ran.Good F := by
  obtain ⟨_,_,G,_,j,rfl⟩ := Diag.factor_small F
  exact Ran.preserve G j (range_small G)

theorem rangeLawProof : RangeLaw where
  post r _ _ _ w := (range_proof _).post r w
  lift r z _ _ w := (range_proof _).lift r z w

end OAI.NumberTheory.Langlands.DG
