module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo

/-!
# Comparing thermal tags of two readings
-/

public section

open Real

namespace OAI.NumberTheory.Langlands

/-- An ambiguity cost bound by the log size of a carry alphabet. -/
lemma FinLaw.condEntropy_le_of_code {X A B Z : Type*} [Finite X] [Finite Z]
    (p : FinLaw X) (a : X → A) (b : X → B) (code : X → Z)
    (h : ∀ x y, b x = b y → code x = code y → a x = a y) :
    p.condEntropy a b ≤ log (Nat.card Z) := by
  have g : p.Refines (fun x => (code x,b x)) a := by
    intro x _ y _ e
    exact h x y (Prod.mk.inj e).2 (Prod.mk.inj e).1
  rw [condEntropy, sub_le_iff_le_add]
  refine (g.pair (p.refines_right _ _)).entropy_le.trans ?_
  rw [p.entropy_pair]
  gcongr
  exact (p.condEntropy_le code b).trans (p.entropy_le_log_card _)

namespace GaloisReciprocity.Climate.Valid

open EN

variable {A B D : Alphabet} {S : Static} {C : Climate S} (h : C.Valid)
include h

lemma dist_tag_compl (p : Piece D A) (q : Piece D B) (t : ℝ) :
    dist (C.tag p.port t) (C.tag q.port t) =
      dist (C.tag p.compl.port (-t)) (C.tag q.compl.port (-t)) := by
  rw [h.tag_via_compl p, h.tag_via_compl q]
  rw [add_comm (C.thermal ..), add_comm (C.thermal ..), h.tag_eq, h.tag_eq,
    ← h.embed_warm, ← h.embed_warm, h.dist_embed, h.dist_embed, dist_warm]

lemma dist_tag_left {X Y : Alphabet} (f : (A.prod X).Gate D) (g : (B.prod Y).Gate D) (t : ℝ) :
    dist (C.tag ((Port.left _ _).trans f.port) t)
         (C.tag ((Port.left _ _).trans g.port) t) =
    dist (C.tag ((Port.right _ _).trans f.port) (-t))
         (C.tag ((Port.right _ _).trans g.port) (-t)) :=
  h.dist_tag_compl ((Piece.fst _ _).pull f.symm) ((Piece.fst _ _).pull g.symm) t

/-- Hot tags of two ports compared by conditional entropies. -/
lemma dist_tag_le [ReadingComparisonResults] (p : Port A D) (q : Port B D) {t : ℝ} (ht : 0 ≤ t) :
    dist (C.tag p t) (C.tag q t) ≤
      t * (√((FinLaw.unif D).condEntropy p.get q.get) +
        √((FinLaw.unif D).condEntropy q.get p.get)) := by
  have := h.cone
  rw [h.tag_eq, h.tag_eq, h.dist_embed, ← dilate_tag _ _ ht,
    ← dilate_tag _ _ ht, dist_dilate _ _ ht]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [← show (p.piece : D → A) = p.get from funext (Port.piece_apply p),
      ← show (q.piece : D → B) = q.get from funext (Port.piece_apply q)]
  simpa only [one_mul] using EN.dist_tag_le h.hasRate p.piece q.piece

end GaloisReciprocity.Climate.Valid
end OAI.NumberTheory.Langlands
