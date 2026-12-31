module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Prepared
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.MatBD.MatBound

/-!
# Closure of array bounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Matrix Blk
open scoped Classical
variable {F : Type} [Field F] {R C R' C' : ℕ+ → Type} {B B' : Type}

namespace MatBD
variable {r : GrowthRate}
  {M : ∀ K, Matrix (R K) (C K) F}

lemma eye_bd : MatBD r (fun K => (eye : Matrix (R K) (R K) F)) := .one

lemma lane (hm : MatBD r M) (e : B ≃ B') :
    MatBD r (fun K => Blk.lane e (M K)) :=
  hm.mono fun K i j => by
    rw [lane_apply]
    split
    · exact .inr ⟨_,_,rfl⟩
    · exact .inl rfl

lemma stamp (hm : MatBD r M) (e : ∀ K, B × R K ≃ R' K) (f : ∀ K, B × C K ≃ C' K) :
    MatBD r (fun K => Blk.stamp (e K) (f K) (M K)) :=
  (eye_bd.kronecker hm).reindex e f

lemma blocks (hm : MatBD r M) {N : ∀ K, Matrix (R' K) (C' K) F} (hn : MatBD r N) :
    MatBD r (fun K => fromBlocks (M K) 0 0 (N K)) :=
  hm.either hn (by
    rintro K (i|i) (j|j)
    · exact .inr (.inl ⟨i,j,rfl⟩)
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (.inr ⟨i,j,rfl⟩))

lemma cols (hm : MatBD r M) {N : ∀ K, Matrix (R K) (C' K) F} (hn : MatBD r N) :
    MatBD r (fun K => fromCols (M K) (N K)) :=
  hm.either hn (by
    rintro K i (j|j)
    · exact .inr (.inl ⟨i,j,rfl⟩)
    · exact .inr (.inr ⟨i,j,rfl⟩))

lemma rows (hm : MatBD r M) {N : ∀ K, Matrix (R' K) (C K) F} (hn : MatBD r N) :
    MatBD r (fun K => fromRows (M K) (N K)) :=
  hm.either hn (by
    rintro K (i|i) j
    · exact .inr (.inl ⟨i,j,rfl⟩)
    · exact .inr (.inr ⟨i,j,rfl⟩))

end MatBD

namespace Prepared

variable [∀ K, Fintype (C K)] [∀ K, Fintype (C' K)]
  {r r' : GrowthRate} {X : ∀ K, Tri F (R K) B (C K)}

lemma of_bd (h : Prepared r X) (hm : MatBD r' (fun K => (X K).mat)) : Prepared r' X :=
  ⟨h.size,hm,h.score,h.split⟩

lemma fast (h : Prepared r X) : Prepared .fast X := h.of_bd h.bd.fast

lemma full (h : Prepared r X) (K) : (X K).Full := by
  obtain ⟨_,_,hm⟩ := h.split
  exact ⟨_,hm K⟩

lemma split_eye (h : Prepared r X) :
    ∃ M : ∀ K, Matrix (C K) (R K × B) F,
      MatBD .fast M ∧ ∀ K, (X K).mat * M K = eye := by
  simp only [eye_eq]
  exact h.split

lemma of_eye (size : SizeBD C) (bd : MatBD r (fun K => (X K).mat))
    (score : ∃ d : ℝ, ∀ K j, |(X K).score j| ≤ d)
    (split : ∃ M : ∀ K, Matrix (C K) (R K × B) F,
      MatBD .fast M ∧ ∀ K, (X K).mat * M K = eye) :
    Prepared r X :=
  ⟨size,bd,score,by simpa only [eye_eq] using split⟩

lemma const [NumberField F] {I J : Type} [Fintype I] [Fintype J] [Fintype B]
    {x : Tri F I B J} (hx : x.Full) : Prepared r (fun _ => x) :=
  of_eye (.const _) (.const _) (by
    obtain ⟨d,hd⟩ := (Set.finite_range (fun j => |x.score j|)).bddAbove
    exact ⟨d, fun _ j => hd ⟨j,rfl⟩⟩)
    (by obtain ⟨M,h⟩ := hx.split; exact ⟨_,.const M,fun _ => h⟩)

lemma base [∀ K, Fintype (R K)] [Fintype B] (size : SizeBD R) :
    Prepared r (fun K => Tri.base F (R K) B) := by
  refine of_eye (size.prod (.const _)) ?_ ?_ ⟨_,.eye_bd,?_⟩
  · simp only [base_mat]; exact .eye_bd
  · exact ⟨0, by simp [Tri.base]⟩
  · simp [base_mat]

lemma bump (h : Prepared r X) (f : ∀ K, C K → ℝ)
    (hf : ∃ d, ∀ K j, |f K j| ≤ d) :
    Prepared r (fun K => (X K).bump (f K)) := by
  obtain ⟨x,hx⟩ := h.score
  obtain ⟨d,hd⟩ := hf
  exact ⟨h.size, h.bd,
    ⟨x+d, fun K j => (abs_add_le ..).trans (add_le_add (hx K j) (hd K j))⟩, h.split⟩

lemma shift (h : Prepared r X) (d : ℝ) :
    Prepared r (fun K => (X K).shift d) := h.bump _ ⟨_, fun _ _ => le_rfl⟩

lemma reindex (h : Prepared r X)
    (e : ∀ K, R K ≃ R' K) (b : B ≃ B') (c : ∀ K, C K ≃ C' K) :
    Prepared r (fun K => (X K).reindex (e K) b (c K)) := by
  refine of_eye (h.size.equiv c) (h.bd.reindex (fun K => (e K).prodCongr b) c) ?_ ?_
  · exact h.score.imp (fun _ hd K _ => hd K _)
  · obtain ⟨_,m,hm⟩ := h.split_eye
    exact ⟨_,m.reindex _ _, fun K => split_reindex (hm K) ..⟩

lemma cat (h : Prepared r X) {Y : ∀ K, Tri F (R K) B (C' K)} (k : Prepared r Y) :
    Prepared r (fun K => (X K).cat (Y K)) := by
  refine of_eye (h.size.sum k.size) ?_ ?_ ?_
  · simp only [cat_mat]; exact h.bd.cols k.bd
  · obtain ⟨x,hx⟩ := h.score
    obtain ⟨y,hy⟩ := k.score
    refine ⟨max x y, ?_⟩
    rintro K (j|j)
    · exact (hx K j).trans (le_max_left ..)
    · exact (hy K j).trans (le_max_right ..)
  · obtain ⟨_,m,hm⟩ := h.split_eye
    exact ⟨_,m.rows .zero, fun K => split_cat (hm K) _⟩

lemma pair (h : Prepared r X) {Y : ∀ K, Tri F (R' K) B (C' K)} (k : Prepared r Y) :
    Prepared r (fun K => (X K).pair (Y K)) := by
  refine of_eye (h.size.sum k.size) ?_ ?_ ?_
  · simp only [pair_mat]; exact (h.bd.blocks k.bd).reindex _ _
  · obtain ⟨x,hx⟩ := h.score
    obtain ⟨y,hy⟩ := k.score
    refine ⟨max x y, ?_⟩
    rintro K (j|j)
    · exact (hx K j).trans (le_max_left ..)
    · exact (hy K j).trans (le_max_right ..)
  · obtain ⟨_,m,hm⟩ := h.split_eye
    obtain ⟨_,n,hn⟩ := k.split_eye
    exact ⟨_, (m.blocks n).reindex _ _, fun K => split_pair (hm K) (hn K)⟩

lemma prod (h : Prepared r X) {Y : ∀ K, Tri F (R' K) B' (C' K)} (k : Prepared r Y) :
    Prepared r (fun K => (X K).prod (Y K)) := by
  refine of_eye (h.size.prod k.size) ?_ ?_ ?_
  · simp only [prod_mat]; exact (h.bd.kronecker k.bd).reindex _ _
  · obtain ⟨x,hx⟩ := h.score
    obtain ⟨y,hy⟩ := k.score
    exact ⟨x+y, fun K j => (abs_add_le ..).trans (add_le_add (hx K j.1) (hy K j.2))⟩
  · obtain ⟨_,m,hm⟩ := h.split_eye
    obtain ⟨_,n,hn⟩ := k.split_eye
    exact ⟨_, (m.kronecker n).reindex _ _, fun K => split_prod (hm K) (hn K)⟩

lemma copies (h : Prepared r X) {S : Type} [Fintype S] (e : S → B ≃ B') :
    Prepared r (fun K => (X K).copies e) := by
  refine of_eye ((SizeBD.const _).prod h.size) ?_ ?_ ?_
  · simp only [copies_mat]; exact h.bd.stamp _ _
  · exact h.score.imp (fun _ hd K j => hd K j.2)
  · obtain ⟨_,m,hm⟩ := h.split_eye
    exact ⟨_, m.stamp _ _, fun K => split_copies (hm K) _⟩

lemma send (h : Prepared r X) [∀ K, Fintype (R K)] [Fintype B]
    (e : B ≃ B') (size : SizeBD R)
    {P : ∀ K, Matrix (R' K) (R K) F} {Q : ∀ K, Matrix (R K) (R' K) F}
    (p : MatBD r P) (q : MatBD .fast Q) (pq : ∀ K, P K * Q K = eye) :
    Prepared r (fun K => (X K).send e (P K)) := by
  refine of_eye h.size ?_ h.score ?_
  · simp only [send_mat]
    exact (p.lane e).mul h.bd (size.prod (.const _))
  · obtain ⟨_,m,hm⟩ := h.split_eye
    exact ⟨_, m.mul (q.lane e.symm) (size.prod (.const _)), fun K => split_send (hm K) e (pq K)⟩

end Prepared
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
