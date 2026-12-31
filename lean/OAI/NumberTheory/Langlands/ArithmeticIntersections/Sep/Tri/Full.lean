module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BlocksTri

/-!
# Arrays whose columns span
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Tri

open Blk

open scoped Classical
open Matrix
variable {F R B C R' B' C' S : Type} [Field F]

/-- Columns span all pairs (row, bath label). -/
def Full [Fintype C] (X : Tri F R B C) : Prop :=
  ∃ M : Matrix C (R × B) F, X.mat * M = 1

namespace Full

variable [Fintype C] [Fintype C'] {X : Tri F R B C}

lemma split (h : X.Full) :
    ∃ M : Matrix C (R × B) F, X.mat * M = eye := by rw [eye_eq]; exact h

lemma of_split {M : Matrix C (R × B) F} (h : X.mat * M = eye) : X.Full :=
  ⟨M,h.trans eye_eq⟩

lemma iff [DecidableEq (R × B)] :
    X.Full ↔ ∃ M : Matrix C (R × B) F, X.mat * M = 1 := by
  rw [← eye_eq]
  exact ⟨split, fun ⟨_,h⟩ => of_split h⟩

lemma sound [Fintype B] [Nonempty R] [Nonempty B] (h : X.Full) : X.Sound := by
  obtain ⟨M,h⟩ := h
  exact .of_full M h

lemma base (F R B : Type) [Field F] [Fintype R] [Fintype B] : (Tri.base F R B).Full :=
  ⟨1, by rw [Matrix.mul_one, base_mat, eye_eq]⟩

lemma bump (h : X.Full) (f : C → ℝ) : (X.bump f).Full := h

lemma shift (h : X.Full) (d : ℝ) : (X.shift d).Full := h

lemma reindex (h : X.Full) (r : R ≃ R') (b : B ≃ B') (c : C ≃ C') :
    (X.reindex r b c).Full := by
  obtain ⟨_,h⟩ := h.split
  exact of_split (split_reindex h r b c)

lemma cat (h : X.Full) (Y : Tri F R B C') :
    (X.cat Y).Full := by
  obtain ⟨_,h⟩ := h.split
  exact of_split (split_cat h Y)

lemma cat_right (h : X.Full) (Y : Tri F R B C') :
    (Y.cat X).Full := by
  obtain ⟨M,h⟩ := h.split
  exact of_split (M := fromRows 0 M)
    (by rw [cat_mat, fromCols_mul_fromRows, h, Matrix.mul_zero, zero_add])

lemma pair {Y : Tri F R' B C'} (h : X.Full) (k : Y.Full) :
    (X.pair Y).Full := by
  obtain ⟨_,h⟩ := h.split
  obtain ⟨_,k⟩ := k.split
  exact of_split (split_pair h k)

lemma prod {Y : Tri F R' B' C'} (h : X.Full) (k : Y.Full) :
    (X.prod Y).Full := by
  obtain ⟨_,h⟩ := h.split
  obtain ⟨_,k⟩ := k.split
  exact of_split (split_prod h k)

lemma copies [Fintype S] (h : X.Full) (e : S → B ≃ B') :
    (X.copies e).Full := by
  obtain ⟨_,h⟩ := h.split
  exact of_split (split_copies h e)

lemma reps (h : X.Full) (S : Type) [Fintype S] :
    (X.reps S).Full := h.copies _

lemma send [Fintype R] [Fintype B] [DecidableEq R']
    (h : X.Full) (e : B ≃ B') {P : Matrix R' R F} {Q : Matrix R R' F} (pq : P * Q = 1) :
    (X.send e P).Full := by
  obtain ⟨_,h⟩ := h.split
  exact of_split (split_send h e (pq.trans eye_eq.symm))

lemma row [Fintype R] [Fintype B] [DecidableEq R']
    (h : X.Full) {P : Matrix R' R F} {Q : Matrix R R' F} (pq : P * Q = 1) :
    (X.row P).Full :=
  h.send (.refl _) pq

lemma col (h : X.Full) {Y : Tri F R B C'} {M : Matrix C' C F}
    (he : X.mat = Y.mat * M) : Y.Full := by
  obtain ⟨N,hN⟩ := h
  exact ⟨M * N, by rw [← Matrix.mul_assoc, ← he,hN]⟩

lemma map (h : X.Full) {L : Type} [Field L] (f : F →+* L) : (X.map f).Full := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M.map f, ?_⟩
  change X.mat.map f * M.map f = _
  ext; rw [← f.map_matrix_mul, hM]
  simp [one_apply]

lemma pow (h : X.Full) (I : Type) [Fintype I] [DecidableEq I] :
    (X.pow I).Full := by
  obtain ⟨M,hM⟩ := h
  refine ⟨Matrix.of fun c p => ∏ i, M (c i) (p.1 i,p.2 i), ?_⟩
  ext ⟨r,b⟩ ⟨s,d⟩
  calc
    _ = ∏ i, (X.mat * M) (r i,b i) (s i,d i) := by
      simp only [Matrix.mul_apply, Fintype.prod_sum, of_apply, Tri.pow,
        Finset.prod_mul_distrib]
    _ = _ := by
      simp only [hM, one_apply]
      split_ifs with he
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        simp
      · obtain ⟨i,hi⟩ : ∃ i, (r i,b i) ≠ (s i,d i) := by
          by_contra! hall
          exact he (Prod.ext
            (funext fun i => (Prod.mk.inj (hall i)).1)
            (funext fun i => (Prod.mk.inj (hall i)).2))
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end Full
end Tri
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
