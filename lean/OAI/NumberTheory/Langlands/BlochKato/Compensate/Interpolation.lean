module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Interpolation lemma for the compensated price

A submodular function on the ternary box is determined by certain boundary
values if they admit a sparse decomposition. Used for SW D6 (P9), also the
route to F0.6 of P8.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.Compensate

open Function

/-- Three states: empty (0), actual (1), scalar cap (2). -/
abbrev Config (ι : Type*) := ι → Fin 3

variable {ι : Type*} [DecidableEq ι]

/-- Diminishing differences across coordinates. -/
def DR (F : Config ι → ℝ) : Prop :=
  ∀ {x y : Config ι} {i} {t : Fin 3}, y ≤ x → y i = x i → x i ≤ t →
    F (update x i t) - F x ≤ F (update y i t) - F y

/-- Vanishing mixed differences across non-edges. Only used to drop a
non-neighbor. -/
def Sparse (G : ι → ι → Prop) (F : Config ι → ℝ) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ¬G i j → ∀ x t,
    F (update x i t) - F x = F (update (update x j 0) i t) - F (update x j 0)

/-- Every actual marker interacts with every other nonempty coordinate. -/
def Core (G : ι → ι → Prop) (x : Config ι) : Prop :=
  ∀ i j, i ≠ j → x i = 1 → x j ≠ 0 → G i j

section
variable [Fintype ι]

private def wt (t : Fin 3) : ℕ := if t = 0 then 0 else if t = 2 then 1 else 2

private def size (x : Config ι) := ∑ i, wt (x i)

private lemma size_update (x : Config ι) (i) {t} (h : wt t < wt (x i)) :
    size (update x i t) < size x := by
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · by_cases hj : j = i
    · subst j; rw [update_self]; exact h.le
    · rw [update_of_ne hj]
  · rw [update_self]; exact h

/-- Use induction in the number of actual markers plus the number of nonempty
coordinates. The latter contribution allows us to use even a noninteracting
pair whose second coordinate is only a scalar cap; useful for basing
the horizontal-axis case only on prices of the horizontal input *in isolation*. -/
lemma interpolate {F T : Config ι → ℝ} {G}
    (hdr : DR F) (ht : Sparse G T) (hcore : ∀ x, Core G x → F x = T x)
    (x) : F x = T x := by
  induction x using (measure (@size ι _)).wf.induction with
  | h x ih =>
    by_cases h : Core G x
    · exact hcore x h
    unfold Core at h
    push Not at h
    obtain ⟨i,j,hij,hi,hj,hG⟩ := h
    let y := update x j 0
    have hy : y ≤ x := fun k => by
      unfold y
      by_cases hk : k = j
      · subst k; rw [update_self]; exact Fin.zero_le _
      · rw [update_of_ne hk]

    have hyi : y i = x i := update_of_ne hij _ _
    have sy : size y < size x := size_update x j (by simp [wt,hj]; split <;> decide)
    have ie := ih y sy
    apply le_antisymm
    · have hle : update y i 0 ≤ update x i 0 := fun k => by
        by_cases hk : k = i
        · subst k; rw [update_self, update_self]
        · rw [update_of_ne hk, update_of_ne hk]; exact hy k
      have hu := hdr (i := i) (t := x i) hle (by rw [update_self, update_self])
        (by rw [update_self]; exact Fin.zero_le _)
      have hyy : update y i (x i) = y := by rw [← hyi, update_eq_self]
      rw [update_idem, update_eq_self, update_idem, hyy, ie,
        ih _ (size_update x i (by rw [hi]; decide)),
        ih _ (lt_trans (size_update y i (by rw [hyi,hi]; decide)) sy)] at hu
      unfold y at hu
      linarith only [hu,ht hij hG x 0]
    · have hu := hdr (t := 2) hy hyi (by rw [hi]; decide)
      rw [ie, ih _ (size_update x i (by rw [hi]; decide)),
        ih _ (lt_trans (size_update y i (by rw [hyi,hi]; decide)) sy)] at hu
      unfold y at hu
      linarith only [hu,ht hij hG x 2]

end

end OAI.NumberTheory.Langlands.BlochKato.Compensate
