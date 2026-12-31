module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Twins.Double
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Stable marker state on duplicated center

A cable swap acts as index permutation on the sewed strip;
it preserves stack since each stack block is contained in one cable.
The framed center covariance is diagonal. Hence an exact symmetry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Probability.Langlands

open _root_.MeasureTheory Filter Cal Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

namespace Spindle

section
variable {M : Type} (p : Set M)

def twirl : M ⊕ M → M ⊕ M
  | .inl i => if i ∈ p then .inr i else .inl i
  | .inr i => if i ∈ p then .inl i else .inr i

lemma invol (x) : twirl p (twirl p x) = x := by
  rcases x with i|i <;> by_cases hz : i ∈ p <;> simp [twirl,hz]

def perm : M ⊕ M ≃ M ⊕ M :=
  ⟨twirl p,twirl p,invol p,invol p⟩

lemma perm_point [Fintype M] (Q : Point M) (d : M → ℂ) (q : Q.val = diagonal d) :
    (Q.prod Q).reindex (perm p) = Q.prod Q := by
  let f := Sum.elim d d
  have a : (Q.prod Q).val = diagonal f := by
    rw [Q.val_prod,q]
    ext (i|i) (j|j) <;> simp [diagonal_apply,f]
  apply Point.ext
  rw [Point.val_reindex,a]
  ext i j
  simp only [reindex_apply, submatrix_apply,diagonal_apply,EmbeddingLike.apply_eq_iff_eq]
  split
  · rcases i with i|i <;> by_cases hz : i ∈ p <;> simp [perm,twirl,hz,f]
  · rfl

variable {κ : Type} {E : κ → Type}

def Aligned (S : Stack E M) : Prop :=
  ∀ a ∈ S, (∀ i, a.emb i ∈ p) ∨ (∀ i, a.emb i ∉ p)

lemma perm_stack (S : Stack E M) (al : Aligned p S) :
    (S.sum S).reindex (perm p) = S.sum S := by
  let e := (perm p).toEmbedding
  have h (b) (hb : b ∈ S.sum S) : b.push e ∈ S.sum S := by
    rcases hb with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · rcases al a ha with m|m
      · exact .inr ⟨a,ha,congrArg (Cal.Block.mk a.kind)
          (Function.Embedding.ext fun i => (ite_eq_left (m i)).symm)⟩
      · exact .inl ⟨a,ha,congrArg (Cal.Block.mk a.kind)
          (Function.Embedding.ext fun i => (ite_eq_right (m i)).symm)⟩
    · rcases al a ha with m|m
      · exact .inl ⟨a,ha,congrArg (Cal.Block.mk a.kind)
          (Function.Embedding.ext fun i => (ite_eq_left (m i)).symm)⟩
      · exact .inr ⟨a,ha,congrArg (Cal.Block.mk a.kind)
          (Function.Embedding.ext fun i => (ite_eq_right (m i)).symm)⟩
  apply Cal.Stack.ext
  intro b
  constructor
  · rintro ⟨a,ha,rfl⟩; exact h a ha
  · exact fun hb => ⟨_, h b hb, congrArg (Cal.Block.mk b.kind)
      (Function.Embedding.ext fun i => invol p (b.emb i))⟩

variable [Fintype M] {D : Type} [CommRing D] [Finite D] {G : Geo finiteKit}

lemma invariant (C : Shuttle E D G) (S : Stack E M) (Q : Point M)
    (al : Aligned p S) (d : M → ℂ) (q : Q.val = diagonal d) :
    push (((Strip.sew D M M).trans (Strip.reindex D (perm p))).trans (Strip.sew D M M).symm)
      (C S Q ⊗ₑ C S Q) = C S Q ⊗ₑ C S Q := by
  rw [push_trans,push_trans,← C.split,← C.reindex,
    perm_stack p S al, perm_point p Q d q,C.split,push_symm_push]

end

end Spindle

open Spindle

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] [NeZero n]
  {r : Roll K} {R : Theater B.C r}
  {F : Env H W R}

lemma Env.Sound.stable (h : F.Sound) (i) : Twins.Stable (F.center i 0) := by
  intro c
  let p : Set (ReelIx n T) := {x | x.1 = c}
  have al : Aligned p H.panel.stack := by
    rintro _ ⟨_,⟨a,_,_,rfl⟩,rfl⟩
    by_cases e : a = c
    · exact .inl fun _ => e
    · exact .inr fun _ => e
  let sew := Strip.sew (B.D.W (W.k i)) (ReelIx n T) (ReelIx n T)
  have sh : Twins.send B (W.k i) {c} =
      (sew.trans (Strip.reindex _ (perm p))).trans sew.symm := by
    refine Gate.ext fun x => Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · change Twins.side _ _ _ j = Sum.elim _ _ (twirl p (.inl j))
      by_cases hz : j.1 = c <;> simp [twirl,p,hz]
    · change Twins.side _ _ _ j = Sum.elim _ _ (twirl p (.inr j))
      by_cases hz : j.1 = c <;> simp [twirl,p,hz]
  rw [sh,Env.center]
  refine invariant p _ _ _ al (fun i => H.volume i * (star (H.volume i : ℂ))) ?_
  rw [Env.point,neg_zero, Cov.exp_zero, Point.val_smul,Point.val_one,h.F,mul_one]
  simp only [Hall.panel,diagonal_conjTranspose,diagonal_mul_diagonal]
  congr
  exact Subsingleton.elim ..

end OAI.NumberTheory.Langlands.BlochKato.SW
