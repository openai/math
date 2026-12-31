module

public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.AbelRat
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# External tensor product with a rational matrix
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BiproData

open scoped Ac

variable {C : Ac} [QLinear C] {X Y : C}
variable {ι : Type*} {κ : Type*}
variable [Finite ι] [Finite κ]
variable (P : BiproData (fun _ : ι => X)) (Q : BiproData (fun _ : κ => Y))

/-- Pairing a rational matrix with a morphism, in arbitrary biproduct coordinates. -/
def mat (M : Matrix κ ι ℚ) (f : Mor X Y) : Mor P.obj Q.obj :=
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  ∑ i, P.proj i ≫ₐ ∑ j, (M j i • f) ≫ₐ Q.incl j

lemma mat_spec (M : Matrix κ ι ℚ) (f : Mor X Y) (j i) :
    P.incl i ≫ₐ P.mat Q M f ≫ₐ Q.proj j = M j i • f := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  unfold mat
  rw [← Mor.seq_assoc, Mor.seq_sum, Finset.sum_eq_single i]
  · rw [← Mor.seq_assoc (P.incl i), P.diag, Mor.aid_seq, Mor.sum_seq, Finset.sum_eq_single j]
    · rw [Mor.seq_assoc, Q.diag, Mor.seq_aid]
    · intro k _ h
      rw [Mor.seq_assoc, Q.off h, Mor.seq_zero]
    · simp
  · intro k _ h
    rw [← Mor.seq_assoc, P.off (Ne.symm h), Mor.zero_seq]
  · simp

lemma mat_eq_sum [Fintype ι] [Fintype κ] (M : Matrix κ ι ℚ) (f : Mor X Y) :
    P.mat Q M f = ∑ i, P.proj i ≫ₐ ∑ j, (M j i • f) ≫ₐ Q.incl j := by
  unfold mat
  rw [Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›,
    Subsingleton.elim (Fintype.ofFinite κ) ‹Fintype κ›]

lemma eq_mat_iff (a : Mor P.obj Q.obj) (M : Matrix κ ι ℚ) (f : Mor X Y) :
    a = P.mat Q M f ↔ ∀ j i, P.incl i ≫ₐ a ≫ₐ Q.proj j = M j i • f := by
  refine ⟨?_, fun h => Q.ext_in fun j => P.ext_out fun i => ?_⟩
  · rintro rfl; exact mat_spec P Q M f
  · rw [mat_spec, h]

@[simp] theorem mat_id [DecidableEq ι] : P.mat P 1 (aid X) = aid _ := by
  symm
  rw [eq_mat_iff]
  intro j i
  rcases eq_or_ne j i with rfl|h
  · simp [P.diag]
  · simp [P.off (Ne.symm h), h]

@[simp] theorem mat_add (M N : Matrix κ ι ℚ) (f : Mor X Y) :
    P.mat Q (M + N) f = P.mat Q M f + P.mat Q N f := by
  symm
  rw [eq_mat_iff]
  intro j i
  simp [Mor.add_seq, Mor.seq_add, mat_spec, add_smul]

lemma mat_sum {T : Type*} (s : Finset T) (M : T → Matrix κ ι ℚ) (f : Mor X Y) :
    P.mat Q (∑ i ∈ s, M i) f = ∑ i ∈ s, P.mat Q (M i) f :=
  map_sum (AddMonoidHom.mk' (P.mat Q · f) (mat_add P Q · · f)) M s

variable {Z : C} {μ : Type*} [Fintype μ] (R : BiproData (fun _ : μ => Z))

theorem mat_mul (M : Matrix κ μ ℚ) (N : Matrix μ ι ℚ)
    (f : Mor X Z) (g : Mor Z Y) :
    P.mat Q (M * N) (f ≫ₐ g) = P.mat R N f ≫ₐ R.mat Q M g := by
  symm
  rw [eq_mat_iff]
  intro j i
  rw [Mor.seq_assoc, ← Mor.aid_seq (R.mat _ _ _ ≫ₐ _), ← R.total, Mor.sum_seq,
    Mor.seq_sum, Mor.seq_sum, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Mor.seq_assoc (R.proj k), mat_spec, ← Mor.seq_assoc (P.mat ..),
    ← Mor.seq_assoc, mat_spec, Mor.seq_qsmul, Mor.qsmul_seq, mul_smul]

end OAI.NumberTheory.Langlands.BiproData
