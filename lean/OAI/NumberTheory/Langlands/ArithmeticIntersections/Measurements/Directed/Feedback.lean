module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Ports
public import OAI.NumberTheory.Langlands.ShapeBatch
public import Mathlib.Algebra.BigOperators.Finprod
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Manipulating directed connections

These lemmas are purely categorical. None asserts permissibility of the
resulting closed circuit.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D] {X X' Y Y' Z Z' M N : C}
variable {f : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)} {g : Mor X Y}

theorem opened.slide (p : Mor X (M ⊗ₒ Z)) (q : Mor (N ⊗ₒ Z) Y) (i : Mor M N) :
    opened (p ≫ₐ i ▷ₐ Z) q = opened p (i ▷ₐ Z ≫ₐ q) := by
  unfold opened
  strings

theorem opened.add_left (p p' : Mor X (M ⊗ₒ Z)) (q : Mor (M ⊗ₒ Z) Y) :
    opened (p + p') q = opened p q + opened p' q := by
  unfold opened
  rw [add_tMap, Mor.add_seq]

theorem opened.add_right (p : Mor X (M ⊗ₒ Z)) (q q' : Mor (M ⊗ₒ Z) Y) :
    opened p (q + q') = opened p q + opened p q' := by
  simp only [opened, add_tMap, Mor.seq_add]

/-- `Feedback` with prescribed through-memory. -/
def FeedbackAt (M Z : C) (f : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)) (g : Mor X Y) : Prop :=
  ∃ (p : Mor X (M ⊗ₒ Z)) (q : Mor (M ⊗ₒ Z) Y), f = opened p q ∧ g = p ≫ₐ q

theorem feedback_iff : Feedback Z f g ↔ ∃ M, FeedbackAt M Z f g := Iff.rfl

namespace FeedbackAt

theorem feedback (h : FeedbackAt M Z f g) : Feedback Z f g :=
  feedback_iff.mpr ⟨M, h⟩

theorem memory (h : FeedbackAt M Z f g) {i : Mor M N} {r : Mor N M}
    (e : i ≫ₐ r = aid M) : FeedbackAt N Z f g := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  have t : i ▷ₐ Z ≫ₐ r ▷ₐ Z ≫ₐ q = q := by
    rw [← Mor.seq_assoc, ← wr_seq, e, tMap_aid, Mor.aid_seq]
  exact ⟨p ≫ₐ i ▷ₐ Z, r ▷ₐ Z ≫ₐ q, by rw [opened.slide, t], by rw [Mor.seq_assoc, t]⟩

theorem memoryIso (h : FeedbackAt M Z f g) (e : IsoA M N) : FeedbackAt N Z f g :=
  h.memory e.hom_inv

theorem zero : FeedbackAt M Z 0 (0 : Mor X Y) :=
  ⟨0, 0, by simp [opened], by simp⟩

private theorem wr_seq_seq (i : Mor M N) (r : Mor N X) (q : Mor (X ⊗ₒ Z) Y) :
    i ▷ₐ Z ≫ₐ r ▷ₐ Z ≫ₐ q = (i ≫ₐ r) ▷ₐ Z ≫ₐ q := by rw [wr_seq, Mor.seq_assoc]

theorem add {f' : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)} {g' : Mor X Y}
    (h : FeedbackAt M Z f g) (h' : FeedbackAt N Z f' g') :
    FeedbackAt (bip M N) Z (f + f') (g + g') := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  obtain ⟨p', q', rfl, rfl⟩ := h'
  let s : Mor (bip M N ⊗ₒ Z) Y := bip.fst ▷ₐ Z ≫ₐ q + bip.snd ▷ₐ Z ≫ₐ q'
  have t : bip.inl ▷ₐ Z ≫ₐ s = q := by simp [s, Mor.seq_add, wr_seq_seq]
  have t' : bip.inr ▷ₐ Z ≫ₐ s = q' := by simp [s, Mor.seq_add, wr_seq_seq]
  refine ⟨p ≫ₐ bip.inl ▷ₐ Z + p' ≫ₐ bip.inr ▷ₐ Z, s, ?_, ?_⟩
  · rw [opened.add_left, opened.slide p, opened.slide p', t, t']
  · rw [Mor.add_seq, Mor.seq_assoc p, Mor.seq_assoc p', t, t']

theorem pre (h : FeedbackAt M Z f g) (u : Mor X' X) :
    FeedbackAt M Z (u ▷ₐ Z ≫ₐ f) (u ≫ₐ g) := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  exact ⟨u ≫ₐ p, q, by simp [opened, wr_seq], by simp⟩

theorem post (h : FeedbackAt M Z f g) (u : Mor Y Y') :
    FeedbackAt M Z (f ≫ₐ u ▷ₐ Z) (g ≫ₐ u) := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  exact ⟨p, q ≫ₐ u, by simp [opened, wr_seq], by simp⟩

theorem ports (h : FeedbackAt M Z f g) (u : Mor X' X) (v : Mor Y Y') (e : IsoA Z Z') :
    FeedbackAt M Z' (u ⊗ₐ e.inv ≫ₐ f ≫ₐ v ⊗ₐ e.hom) (u ≫ₐ g ≫ₐ v) := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  refine ⟨u ≫ₐ p ≫ₐ M ◁ₐ e.hom, M ◁ₐ e.inv ≫ₐ q ≫ₐ v, ?_, ?_⟩
  · unfold opened
    strings
  · simp only [Mor.seq_assoc]
    rw [← Mor.seq_assoc (M ◁ₐ _), ← wl_seq, e.hom_inv, tMap_aid, Mor.aid_seq]

theorem loop (h : FeedbackAt M Z f g) (e : IsoA Z Z') :
    FeedbackAt M Z' (X ◁ₐ e.inv ≫ₐ f ≫ₐ Y ◁ₐ e.hom) g := by
  simpa using h.ports (aid X) (aid Y) e

theorem tensor {f' : Mor (X' ⊗ₒ Z') (Y' ⊗ₒ Z')} {g' : Mor X' Y'}
    (h : FeedbackAt M Z f g) (h' : FeedbackAt N Z' f' g') :
    FeedbackAt (M ⊗ₒ N) (Z ⊗ₒ Z')
      ((tInterchange X X' Z Z').hom ≫ₐ f ⊗ₐ f' ≫ₐ (tInterchange Y Y' Z Z').inv)
      (g ⊗ₐ g') := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  obtain ⟨p', q', rfl, rfl⟩ := h'
  refine ⟨p ⊗ₐ p' ≫ₐ (tInterchange M N Z Z').inv,
    (tInterchange M N Z Z').hom ≫ₐ q ⊗ₐ q', ?_, ?_⟩
  · unfold opened tInterchange
    strings
  · simp [tMap_seq]

theorem tensorLeft (h : FeedbackAt M Z f g) (u : Mor X' Y') :
    FeedbackAt (X' ⊗ₒ M) Z ((tAssoc X' X Z).hom ≫ₐ u ⊗ₐ f ≫ₐ (tAssoc Y' Y Z).inv)
      (u ⊗ₐ g) := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  refine ⟨X' ◁ₐ p ≫ₐ (tAssoc X' M Z).inv, (tAssoc X' M Z).hom ≫ₐ u ⊗ₐ q, ?_, ?_⟩
  · unfold opened
    strings
  · simp [tMap_seq_tMap]

theorem seq (u : Mor X Z) (v : Mor Z Y) :
    FeedbackAt (tUnit C) Z (u ⊗ₐ v ≫ₐ (tBraid Z Y).hom) (u ≫ₐ v) := by
  refine ⟨u ≫ₐ (tLUnit Z).inv, (tLUnit Z).hom ≫ₐ v, ?_, by simp⟩
  unfold opened
  strings

theorem trivialLoop (u : Mor X Y) :
    FeedbackAt X (tUnit C) (u ▷ₐ tUnit C) u := by
  refine ⟨(tRUnit X).inv, (tRUnit X).hom ≫ₐ u, ?_, by simp⟩
  unfold opened
  strings

theorem map (h : FeedbackAt M Z f g) (F : TFun C D) :
    FeedbackAt (F M) (F Z) ((F.mul X Z).hom ≫ₐ F.map f ≫ₐ (F.mul Y Z).inv)
      (F.map g) := by
  obtain ⟨p, q, rfl, rfl⟩ := h
  refine ⟨F.map p ≫ₐ (F.mul M Z).inv, (F.mul M Z).hom ≫ₐ F.map q, ?_, ?_⟩
  · unfold opened
    strings [F]
  · simp [F.map_seq]

end FeedbackAt

namespace Feedback

theorem zero : Feedback Z 0 (0 : Mor X Y) :=
  (FeedbackAt.zero (M := Z)).feedback

theorem add {f' : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)} {g' : Mor X Y}
    (h : Feedback Z f g) (h' : Feedback Z f' g') :
    Feedback Z (f + f') (g + g') := by
  obtain ⟨_, h₀⟩ := feedback_iff.mp h
  obtain ⟨_, h₁⟩ := feedback_iff.mp h'
  exact (FeedbackAt.add h₀ h₁).feedback

theorem pre (h : Feedback Z f g) (u : Mor X' X) :
    Feedback Z (u ▷ₐ Z ≫ₐ f) (u ≫ₐ g) := by
  obtain ⟨_, h₀⟩ := feedback_iff.mp h
  exact (FeedbackAt.pre h₀ u).feedback

theorem post (h : Feedback Z f g) (u : Mor Y Y') :
    Feedback Z (f ≫ₐ u ▷ₐ Z) (g ≫ₐ u) := by
  obtain ⟨_, h₀⟩ := feedback_iff.mp h
  exact (FeedbackAt.post h₀ u).feedback

theorem ports (h : Feedback Z f g) (u : Mor X' X) (v : Mor Y Y') (e : IsoA Z Z') :
    Feedback Z' (u ⊗ₐ e.inv ≫ₐ f ≫ₐ v ⊗ₐ e.hom) (u ≫ₐ g ≫ₐ v) := by
  obtain ⟨_, h₀⟩ := feedback_iff.mp h
  exact (FeedbackAt.ports h₀ u v e).feedback

theorem loop (h : Feedback Z f g) (e : IsoA Z Z') :
    Feedback Z' (X ◁ₐ e.inv ≫ₐ f ≫ₐ Y ◁ₐ e.hom) g := by
  obtain ⟨_, h₀⟩ := feedback_iff.mp h
  exact (FeedbackAt.loop h₀ e).feedback

theorem tensor {f' : Mor (X' ⊗ₒ Z') (Y' ⊗ₒ Z')} {g' : Mor X' Y'}
    (h : Feedback Z f g) (h' : Feedback Z' f' g') :
    Feedback (Z ⊗ₒ Z')
      ((tInterchange X X' Z Z').hom ≫ₐ f ⊗ₐ f' ≫ₐ (tInterchange Y Y' Z Z').inv)
      (g ⊗ₐ g') := by
  obtain ⟨_, h₀⟩ := feedback_iff.mp h
  obtain ⟨_, h₁⟩ := feedback_iff.mp h'
  exact (FeedbackAt.tensor h₀ h₁).feedback

theorem tensorLeft (h : Feedback Z f g) (u : Mor X' Y') :
    Feedback Z ((tAssoc X' X Z).hom ≫ₐ u ⊗ₐ f ≫ₐ (tAssoc Y' Y Z).inv)
      (u ⊗ₐ g) := by
  obtain ⟨_, h₀⟩ := feedback_iff.mp h
  exact (FeedbackAt.tensorLeft h₀ u).feedback

theorem seq (u : Mor X Z) (v : Mor Z Y) :
    Feedback Z (u ⊗ₐ v ≫ₐ (tBraid Z Y).hom) (u ≫ₐ v) :=
  (FeedbackAt.seq u v).feedback

theorem trivialLoop (u : Mor X Y) :
    Feedback (tUnit C) (u ▷ₐ tUnit C) u :=
  (FeedbackAt.trivialLoop u).feedback

theorem map (h : Feedback Z f g) (F : TFun C D) :
    Feedback (F Z) ((F.mul X Z).hom ≫ₐ F.map f ≫ₐ (F.mul Y Z).inv)
      (F.map g) := by
  obtain ⟨_, h₀⟩ := feedback_iff.mp h
  exact (FeedbackAt.map h₀ F).feedback

variable {ι : Type*} {F : ι → Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)} {G : ι → Mor X Y}

theorem sum (s : Finset ι) (h : ∀ i ∈ s, Feedback Z (F i) (G i)) :
    Feedback Z (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem finsum [Finite ι] (h : ∀ i, Feedback Z (F i) (G i)) :
    Feedback Z (∑ᶠ i, F i) (∑ᶠ i, G i) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact sum _ fun i _ => h i

end Feedback

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
