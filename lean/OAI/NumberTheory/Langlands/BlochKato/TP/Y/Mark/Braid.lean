module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Mark
import Mathlib.Tactic.Linarith

/-!
# Triangle chain adding extra marks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Mark

variable {U N : Type} [CompleteLattice N] {J : Type}

/-- Triangulate with each additional mark. -/
def braid (X : Mark U N) (T : J → Mark U N) : List J → Mark U N
  | [] => X
  | j :: l => (T j).triM (braid X T l)

namespace Valid

variable [Preorder U] {W : U → N} {X : Mark U N} {T : J → Mark U N}
variable (hx : Valid W X) (ht : ∀ j, Valid W (T j))

include hx ht

lemma braid_valid (l : List J) : Valid W (braid X T l) := by
  induction l with
  | nil => exact hx
  | cons j _ ih => exact (ht j).triangle ih

lemma le_braid (l : List J) : X ≤ braid X T l := by
  induction l with
  | nil => exact le_rfl
  | cons j _ ih => exact ih.trans ((ht j).inr (hx.braid_valid ht _))

lemma le_braid_of_mem {l : List J} {j} (h : j ∈ l) : T j ≤ braid X T l := by
  induction l with
  | nil => simp at h
  | cons i _ ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact (ht j).inl (hx.braid_valid ht _)
    · exact (ih h).trans ((ht i).inr (hx.braid_valid ht _))

end Valid

/-- Upper bound by sum of additional small-positive-depth kernels and
the base layer down to slightly smaller depth. -/
lemma braid_bound (X : Mark U N) (T : J → Mark U N) (D : Set U) (l : List J)
    {r s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hr : s + l.length * δ < r)
    {B : N} (hx : ∀ t, s < t → X.far D t ≤ B)
    (ht : ∀ j, (T j).far D δ ≤ B) :
    (braid X T l).far D r ≤ B := by
  induction l generalizing r with
  | nil => exact hx r (by simpa using hr)
  | cons j l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hr
    obtain ⟨t, h, h'⟩ := exists_between (show s + l.length * δ < r - δ by linarith)
    have h0 := (add_nonneg hs (mul_nonneg (Nat.cast_nonneg _) hδ)).trans h.le
    exact (far_split _ _ D hδ h0 (lt_sub_iff_add_lt'.mp h')).trans
      (sup_le (ht j) (ih h))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Mark
