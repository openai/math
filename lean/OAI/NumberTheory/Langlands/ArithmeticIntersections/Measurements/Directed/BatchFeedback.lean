module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Feedback
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Batch
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Batching feedback witnesses
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

variable {C : Ac.{0}} [Tensor C]
variable (A B Z : Ports C) {s : Shape}
  {f : s.pos → Mor (A.obj ⊗ₒ Z.obj) (B.obj ⊗ₒ Z.obj)}
  {g : s.pos → Mor A.obj B.obj}

theorem FeedbackAt.batch {M : s.pos → C}
    (h : ∀ i, FeedbackAt (M i) Z.obj (f i) (g i)) :
    FeedbackAt (s.eval M) (Z.pow s).obj
      (batch (A ⊗ₚ Z) (B ⊗ₚ Z) s f) (batch A B s g) := by
  induction s with
  | one =>
    have := (FeedbackAt.trivialLoop (aid (tUnit C))).ports A.zipEmpty.inv B.zipEmpty.hom Z.zipEmpty
    rw [tMap_aid, Mor.aid_seq, Mor.aid_seq] at this
    rw [batch_empty, batch_empty, Ports.zipEmpty_pair, Ports.zipEmpty_pair]
    simp only [IsoA.trans_hom, IsoA.trans_inv, Mor.seq_assoc, IsoA.inv_hom_seq]
    exact this
  | leaf =>
    rw [batch_single, batch_single, Ports.zipLeaf_pair, Ports.zipLeaf_pair]
    exact (h ()).ports A.zipLeaf.inv B.zipLeaf.hom Z.zipLeaf
  | pair s t ih jh =>
    have := ((ih fun i => h (.inl i)).tensor (jh fun i => h (.inr i))).ports
      (A.zip s t).inv (B.zip s t).hom (Z.zip s t)
    simp only [Mor.seq_assoc] at this
    rw [batch_pair, batch_pair, Ports.zip_pair, Ports.zip_pair]
    simp only [IsoA.trans_hom, IsoA.trans_inv, Mor.seq_assoc]
    exact this

theorem Feedback.batch (h : ∀ i, Feedback Z.obj (f i) (g i)) :
    Feedback (Z.pow s).obj (batch (A ⊗ₚ Z) (B ⊗ₚ Z) s f) (batch A B s g) := by
  choose M hM using fun i => feedback_iff.mp (h i)
  exact (FeedbackAt.batch A B Z hM).feedback

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
