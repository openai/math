module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Batch
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Batches preserve structural operations

Batching is strictly symmetric monoidal in powered ports.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA

variable {C : Ac.{0}} [Tensor C]

variable (A B : Ports C)

/-- Batch isomorphisms into an isomorphism of powered ports. -/
def batchIso (s : Shape) (f : s.pos → IsoA A.obj B.obj) :
    IsoA (A.pow s).obj (B.pow s).obj where
  hom := batch A B s (fun i => (f i).hom)
  inv := batch B A s (fun i => (f i).inv)
  hom_inv := by simp [← batch_seq, batch_aid]
  inv_hom := by simp [← batch_seq, batch_aid]

theorem batchIso_refl (s : Shape) :
    batchIso A A s (fun _ => .refl _) = .refl _ := IsoA.ext (batch_aid A s)

theorem batchIso_symm (s : Shape) (f : s.pos → IsoA A.obj B.obj) :
    batchIso B A s (fun i => (f i).symm) = (batchIso A B s f).symm := rfl

theorem batchIso_trans (X : Ports C) (s : Shape)
    (f : s.pos → IsoA A.obj B.obj) (g : s.pos → IsoA B.obj X.obj) :
    batchIso A X s (fun i => (f i).trans (g i)) =
      (batchIso A B s f).trans (batchIso B X s g) :=
  IsoA.ext (batch_seq A B X s (fun i => (f i).hom) (fun i => (g i).hom))

theorem batchIso_tensor (X Y : Ports C) (s : Shape)
    (f : s.pos → IsoA A.obj B.obj) (g : s.pos → IsoA X.obj Y.obj) :
    batchIso (A ⊗ₚ X) (B ⊗ₚ Y) s (fun i => f i ⊗ᵢₐ g i) =
      batchIso A B s f ⊗ᵢₐ batchIso X Y s g :=
  IsoA.ext (batch_tensor A B X Y s (fun i => (f i).hom) (fun i => (g i).hom))

theorem batchIso_pair (s t : Shape) (f : (s.pair t).pos → IsoA A.obj B.obj) :
    batchIso A B (s.pair t) f =
      (A.zip s t).symm ≫ᵢₐ
      batchIso A B s (fun i => f (.inl i)) ⊗ᵢₐ batchIso A B t (fun i => f (.inr i)) ≫ᵢₐ
      B.zip s t :=
  IsoA.ext (batch_pair A B s t (fun i => (f i).hom))

theorem batch_assoc (A B X : Ports C) (s : Shape) :
    batch ((A ⊗ₚ B) ⊗ₚ X) (A ⊗ₚ B ⊗ₚ X) s
      (fun _ => (tAssoc A.obj B.obj X.obj).hom) =
      (tAssoc (A.pow s).obj (B.pow s).obj (X.pow s).obj).hom := by
  induction s with
  | one =>
    rw [batch_empty, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zipEmpty_pair]
    strings
  | leaf =>
    rw [batch_single, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zipLeaf_pair]
    strings
  | pair s t ih jh =>
    rw [batch_pair, ih, jh, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zip_pair]
    unfold tInterchange
    strings

theorem batchIso_assoc (A B X : Ports C) (s : Shape) :
    batchIso ((A ⊗ₚ B) ⊗ₚ X) (A ⊗ₚ B ⊗ₚ X) s
      (fun _ => tAssoc A.obj B.obj X.obj) =
      tAssoc (A.pow s).obj (B.pow s).obj (X.pow s).obj :=
  IsoA.ext (batch_assoc A B X s)

theorem batch_braid (A B : Ports C) (s : Shape) :
    batch (A ⊗ₚ B) (B ⊗ₚ A) s
      (fun _ => (tBraid A.obj B.obj).hom) =
      (tBraid (A.pow s).obj (B.pow s).obj).hom := by
  induction s with
  | one =>
    rw [batch_empty, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zipEmpty_pair]
    strings
  | leaf =>
    rw [batch_single, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zipLeaf_pair]
    strings
  | pair s t ih jh =>
    rw [batch_pair, ih, jh, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zip_pair]
    unfold tInterchange
    strings

theorem batchIso_braid (A B : Ports C) (s : Shape) :
    batchIso (A ⊗ₚ B) (B ⊗ₚ A) s
      (fun _ => tBraid A.obj B.obj) =
      tBraid (A.pow s).obj (B.pow s).obj :=
  IsoA.ext (batch_braid A B s)

theorem batch_lunit (A : Ports C) (s : Shape) :
    batch (.one ⊗ₚ A) A s
      (fun _ => (tLUnit A.obj).hom) =
      (tLUnit (A.pow s).obj).hom := by
  induction s with
  | one =>
    rw [batch_empty, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zipEmpty_pair, Ports.zipEmpty_one]
    strings
  | leaf =>
    rw [batch_single, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zipLeaf_pair, Ports.zipLeaf_one]
    strings
  | pair s t ih jh =>
    rw [batch_pair, ih, jh, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zip_pair, Ports.zip_one]
    unfold tInterchange
    strings

theorem batchIso_lunit (A : Ports C) (s : Shape) :
    batchIso (.one ⊗ₚ A) A s
      (fun _ => tLUnit A.obj) =
      tLUnit (A.pow s).obj :=
  IsoA.ext (batch_lunit A s)

theorem batch_runit (A : Ports C) (s : Shape) :
    batch (A ⊗ₚ .one) A s
      (fun _ => (tRUnit A.obj).hom) =
      (tRUnit (A.pow s).obj).hom := by
  induction s with
  | one =>
    rw [batch_empty, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zipEmpty_pair, Ports.zipEmpty_one]
    strings
  | leaf =>
    rw [batch_single, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zipLeaf_pair, Ports.zipLeaf_one]
    strings
  | pair s t ih jh =>
    rw [batch_pair, ih, jh, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zip_pair, Ports.zip_one]
    unfold tInterchange
    strings

theorem batchIso_runit (A : Ports C) (s : Shape) :
    batchIso (A ⊗ₚ .one) A s
      (fun _ => tRUnit A.obj) =
      tRUnit (A.pow s).obj :=
  IsoA.ext (batch_runit A s)

theorem batch_inter (A B X Y : Ports C) (s : Shape) :
    batch ((A ⊗ₚ B) ⊗ₚ X ⊗ₚ Y) ((A ⊗ₚ X) ⊗ₚ B ⊗ₚ Y) s
      (fun _ => (tInterchange A.obj B.obj X.obj Y.obj).hom) =
      (tInterchange (A.pow s).obj (B.pow s).obj (X.pow s).obj (Y.pow s).obj).hom := by
  induction s with
  | one =>
    rw [batch_empty, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zipEmpty_pair]
    unfold tInterchange
    strings
  | leaf =>
    rw [batch_single, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zipLeaf_pair]
    unfold tInterchange
    strings
  | pair s t ih jh =>
    rw [batch_pair, ih, jh, eq_comm, ← IsoA.hom_seq_eq_iff]
    simp only [Ports.zip_pair]
    unfold tInterchange
    strings

theorem batchIso_inter (A B X Y : Ports C) (s : Shape) :
    batchIso ((A ⊗ₚ B) ⊗ₚ X ⊗ₚ Y) ((A ⊗ₚ X) ⊗ₚ B ⊗ₚ Y) s
      (fun _ => tInterchange A.obj B.obj X.obj Y.obj) =
      tInterchange (A.pow s).obj (B.pow s).obj (X.pow s).obj (Y.pow s).obj :=
  IsoA.ext (batch_inter A B X Y s)

theorem Rewire.batch {A B : Ports C} {e} (h : Rewire A B e) (s : Shape) :
    Rewire (A.pow s) (B.pow s) (batchIso A B s fun _ => e) := by
  induction h with
  | refl =>
    rw [batchIso_refl]
    exact .refl _
  | symm _ ih => exact ih.symm
  | @trans A B X _ _ _ _ ih jh =>
    rw [batchIso_trans A B X]
    exact ih.trans jh
  | tensor _ _ ih jh =>
    rw [batchIso_tensor]
    exact ih.tensor jh
  | assoc A B X =>
    rw [batchIso_assoc]
    exact .assoc (A.pow s) (B.pow s) (X.pow s)
  | braid A B =>
    rw [batchIso_braid]
    exact .braid (A.pow s) (B.pow s)
  | lunit A =>
    rw [batchIso_lunit]
    exact .lunit (A.pow s)
  | runit A =>
    rw [batchIso_runit]
    exact .runit (A.pow s)

/-- Structural input isomorphisms may vary over the batch. -/
theorem StructuralIso.batch {s : Shape} {f : s.pos → IsoA A.obj B.obj}
    (hf : ∀ i, StructuralIso (f i)) :
    StructuralIso (batchIso A B s f) := by
  induction s with
  | one =>
    have h : batchIso A B .one f = A.zipEmpty.symm.trans B.zipEmpty :=
      IsoA.ext (batch_empty A B (fun i => (f i).hom))
    rw [h]
    exact A.fuses_zipEmpty.structural.symm.trans B.fuses_zipEmpty.structural
  | leaf =>
    rw [show batchIso A B .leaf f = A.zipLeaf.symm ≫ᵢₐ f () ≫ᵢₐ B.zipLeaf from IsoA.ext rfl]
    exact A.fuses_zipLeaf.structural.symm.trans ((hf ()).trans B.fuses_zipLeaf.structural)
  | pair s t ih jh =>
    rw [batchIso_pair]
    exact (A.fuses_zip s t).structural.symm.trans
      (((ih fun i => hf (.inl i)).tensor (jh fun i => hf (.inr i))).trans
        (B.fuses_zip s t).structural)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
