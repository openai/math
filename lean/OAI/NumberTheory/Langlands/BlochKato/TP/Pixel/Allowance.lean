module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RowQP
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch

/-!
# Pixel: allowance for estimates

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


open Studio Scale Filter

/-- Allowances for bounding batch costs, ordered by enlargement. -/
structure Allowance where
  amount : ℕ → ℝ
  one_le (n) : 1 ≤ amount n
  qp : QP' amount

variable {I : ℕ → Type}

namespace Allowance

instance : CoeFun Allowance (fun _ => ℕ → ℝ) := ⟨amount⟩
instance : Inhabited Allowance := ⟨⟨_,fun _ => le_rfl,qp_one⟩⟩

lemma pos (A : Allowance) (n) : 0 < A n := zero_lt_one.trans_le (A.one_le n)

instance : Preorder Allowance := Preorder.lift amount

instance : IsDirectedOrder Allowance where
  directed A B :=
    ⟨⟨_,fun n => (A.one_le n).trans (le_add_of_nonneg_right (B.pos n).le),
      QP'.add A.qp B.qp⟩,
    fun n => le_add_of_nonneg_right (B.pos n).le,
    fun n => le_add_of_nonneg_left (A.pos n).le⟩

lemma rows (A : Allowance) : RowQP (I := I) (fun n _ => A n) := .uniform A.qp

end Allowance

lemma allow {f : RowSeq I ℝ} (h : RowQP f) :
    ∀ᶠ A : Allowance in atTop, ∀ᶠ n in uf.f, ∀ i, f n i ≤ A n := by
  obtain ⟨c,q,o,u⟩ := h.bound
  filter_upwards [eventually_ge_atTop (Allowance.mk c o q)] with A a

  filter_upwards [u] with n un i
  exact (le_abs_self _).trans ((un i).trans (a n))

lemma allow_uniform {f : ℕ → ℝ} (h : QP' f) :
    ∀ᶠ A : Allowance in atTop, ∀ᶠ n in uf.f, f n ≤ A n := by
  simpa using allow (RowQP.uniform (I := fun _ => Unit) h)

lemma allow_const (c : ℝ) :
    ∀ᶠ A : Allowance in atTop, ∀ᶠ n in uf.f, c ≤ A n := by
  simpa using allow (RowQP.const (I := fun _ => Unit) c)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
