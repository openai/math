module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed
import Mathlib.Order.Filter.Finite

/-!
# Cofinal unary schedules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score

open Lens Filter

variable {P S B : Type}
  [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]
  [AddCommGroup B] [Lattice B]
variable (s : Score (Twist P S)) (t : Bed P S B)

/-- A recurrent schedule of disjoint marks cofinal in width per axis. -/
structure Loud : Prop where
  recurs : s.Recurs
  labels (n : ℕ) : ∃ i p q, p ⊓ q = 0 ∧ s.l n = mark i p ∧ s.r n = mark i q
  strong (i : ℕ) (b : B) : ∃ n, b ≤ t.shift (s.l n) i ∧ b ≤ t.shift (s.r n) i

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

variable {s t}

lemma Loud.cost (h : s.Loud t) {d} (hd : s.Can d) :
    0 ≤ d ∧ d.2 = 0 := by
  induction hd with
  | zero => simp
  | l i =>
    obtain ⟨_,_,_,hpq,hl,-⟩ := h.labels i
    rw [hl]; exact ⟨mark_nonneg.mpr (hpq ▸ inf_le_left), rfl⟩
  | r i =>
    obtain ⟨_,_,_,hpq,-,hr⟩ := h.labels i
    rw [hr]; exact ⟨mark_nonneg.mpr (hpq ▸ inf_le_right), rfl⟩
  | add _ _ ha hb => exact ⟨add_nonneg ha.1 hb.1, by simp [ha.2,hb.2]⟩

lemma Loud.dominates (h : s.Loud t) (n : ℕ) :
    ∀ᶠ d in s.late, s.l n ≤ d ∨ s.r n ≤ d := by
  have ll (k) := (h.cost (.l k)).1
  have rr (k) := (h.cost (.r k)).1
  rw [late_iff]
  refine ⟨n+1, fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base =>
    intro i; cases i <;> rename_i i <;> rw [bill] <;> have a := (h.cost (s.can_bill i)).1
    · exact .inl (le_add_of_nonneg_left a)
    · exact .inr (le_add_of_nonneg_left a)
    · rw [← add_assoc]; exact .inr (le_add_of_nonneg_left (add_nonneg a (ll n)))
  | succ k hk ih =>
    have step {x : Twist P S} (hx : 0 ≤ x) (i : Dot k) :
        s.l n ≤ s.bill i + x ∨ s.r n ≤ s.bill i + x :=
      Or.imp (·.trans (le_add_of_nonneg_right hx)) (·.trans (le_add_of_nonneg_right hx)) (ih i)
    rintro (i|i|i) <;> rw [bill]
    · exact step (ll k) _
    · exact step (rr k) _
    · exact step (add_nonneg (ll k) (rr k)) _

variable [IsOrderedAddMonoid B]

lemma Loud.late_axis (h : s.Loud t) (ok : t.OK) (i : ℕ) (b : B) :
    ∀ᶠ d in s.late, b ≤ t.shift d i := by
  obtain ⟨n,hl,hr⟩ := h.strong i b
  filter_upwards [h.dominates n] with d hd
  exact hd.elim (fun a => hl.trans (ok.shift_mono a i)) (fun a => hr.trans (ok.shift_mono a i))

lemma Loud.late_shift (h : s.Loud t) (ok : t.OK) (v : ℕ →₀ B) :
    ∀ᶠ d in s.late, v ≤ t.shift d := by
  have hi : ∀ᶠ d in s.late, ∀ i ∈ v.support, v i ≤ t.shift d i :=
    (eventually_all_finset _).mpr (fun _ _ => h.late_axis ok _ _)
  filter_upwards [s.late_can, hi] with d hd hi
  intro i
  by_cases hj : i ∈ v.support
  · exact hi i hj
  rw [Finsupp.notMem_support_iff.mp hj]
  simpa using ok.shift_mono (h.cost hd).1 i

lemma Loud.late_wide (h : s.Loud t) (ok : t.OK) (d : Twist P S) :
    ∀ᶠ u in s.late, t.Wide (d+u) := by
  obtain ⟨v,_,g⟩ := ok.hot_after d
  filter_upwards [s.late_can, h.late_shift ok v] with u hu hv
  refine g _ (by simp [(h.cost hu).2]) (fun i => ?_)
  rw [t.w_add]
  exact add_le_add le_rfl (hv i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score
