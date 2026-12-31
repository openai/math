module

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Cooling

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Shows
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Image and gap estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

section
variable {L : Type*} [Lattice L] [Ranked L] {x y z w : L}

theorem gap_sub (h : y ≤ x) : gap x y = rk x - rk y := by
  rw [gap, inf_eq_right.mpr h]

theorem gap_add (x y z : L) : gap x (y ⊔ z) + gap y z = gap (x ⊔ y) z := by
  rw [gap_eq, gap_eq y, gap_eq, sup_assoc]
  exact sub_add_sub_cancel ..

theorem gap_le (h : x ≤ y ⊔ z) : gap x z ≤ gap y z := by
  apply (gap_mono_left h z).trans
  rw [gap_eq, gap_eq, sup_assoc, sup_idem]

theorem gap_rest (hy : y ≤ x) :
    gap x (z ⊔ y) = gap x z - gap y z := by
  rw [sup_comm, eq_sub_iff_add_eq, gap_add, sup_eq_left.mpr hy]

theorem pull_down (hy : y ≤ x) (hw : y ≤ w) (sp : z ≤ x ⊔ w)
    (ge : gap x y ≤ gap z w) : x ⊓ w ≤ y := by
  apply ge_of_eq
  apply eq_of_le_of_rk_ge (le_inf hy hw)
  have := ge.trans (gap_le sp)
  rwa [gap_sub hy, gap, sub_le_sub_iff_left] at this

end

section
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] {x y : L}

theorem gap_detect {ι : Type*} [Fintype ι] {f : ι → L}
    (detect : ∀ z, z ≤ x → (∀ i, z ≤ f i) → z ≤ y) :
    gap x y ≤ ∑ i, gap x (f i) := by
  classical
  have aux (s : Finset ι) : ∃ z, z ≤ x ∧ (∀ i ∈ s, z ≤ f i) ∧
      gap x z ≤ ∑ i ∈ s, gap x (f i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, le_rfl, by simp⟩
    | @insert i s h ih =>
      obtain ⟨z,l,all,c⟩ := ih
      rw [Finset.sum_insert h]
      refine ⟨_, inf_le_right.trans l, fun j hj => ?_,
        (gap_inf ..).trans (add_le_add le_rfl c)⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_left
      exact inf_le_right.trans (all _ hj)
  obtain ⟨z,l,all,c⟩ := aux Finset.univ
  exact (gap_anti_right (detect z l (fun i => all i (Finset.mem_univ _))) x).trans c

end

variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {x y d : L}

theorem gap_full (h : Disjoint x d) : gap x d = rk x := by
  rw [gap,h.eq_bot,Valley.zero,sub_zero]

theorem Term.compare_abs {ι : Type*} (p : Term ι) {u v : ι → L} {c : ι → ℝ}
    (dx : Disjoint x d) (dy : Disjoint y d)
    (hx : ∀ i ∈ p.vars, u i ≤ x)
    (hy : ∀ i ∈ p.vars, v i ≤ y)
    (h : ∀ i ∈ p.vars, rk (u i) = rk (v i) ∧ gap (u i ⊔ v i) d ≤ rk (u i) + c i) :
    |rk (p.eval u) - rk (p.eval v)| ≤ p.charge c := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · apply p.compare dx.symm dy.symm hx hy
    intro i hi
    obtain ⟨eq,le⟩ := h i hi
    rw [← gap_add, gap_full (dy.mono_left (hy i hi)), eq] at le
    linarith
  · apply p.compare dy.symm dx.symm hy hx
    intro i hi
    have le := (h i hi).2
    rw [sup_comm, ← gap_add, gap_full (dx.mono_left (hx i hi))] at le
    linarith

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
