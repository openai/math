module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Order.SupIndep
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Rank and distance of finite independent sums
-/

public section

open OAI.NumberTheory.Langlands
open _root_.Finset

variable {α ι : Type*} [Lattice α] [OrderBot α] [Ranked α]
  {s : Finset ι} {f g h : ι → α}

namespace OAI.NumberTheory.Langlands.Finset

theorem rk_sup_sub_le (s : Finset ι) (f : ι → α) :
    rk (s.sup f) - rk (⊥ : α) ≤ ∑ i ∈ s, (rk (f i) - rk (⊥ : α)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sup_insert, sum_insert hi]
    linarith [rk_sup_add_rk_inf (f i) (s.sup f),
      show rk (⊥ : α) ≤ rk (f i ⊓ s.sup f) from rk_mono bot_le]

theorem SupIndep.rk_sup_sub (hf : s.SupIndep f) :
    rk (s.sup f) - rk (⊥ : α) = ∑ i ∈ s, (rk (f i) - rk (⊥ : α)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sup_insert, sum_insert hi, ← ih (hf.subset (subset_insert ..))]
    have hd : Disjoint (f i) (s.sup f) := hf (subset_insert ..) (mem_insert_self ..) hi
    have h := rk_sup_add_rk_inf (f i) (s.sup f)
    rw [hd.eq_bot] at h
    linarith

theorem SupIndep.rk_sup (hf : s.SupIndep f) (h₀ : rk (⊥ : α) = 0) :
    rk (s.sup f) = ∑ i ∈ s, rk (f i) := by
  simpa only [h₀, sub_zero] using hf.rk_sup_sub

theorem supIndep_of_sum_le_rk_sup_sub
    (h : ∑ i ∈ s, (rk (f i) - rk (⊥ : α)) ≤ rk (s.sup f) - rk (⊥ : α)) :
    s.SupIndep f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact supIndep_empty _
  | @insert i s hi ih =>
    rw [sup_insert, sum_insert hi] at h
    have h₁ := rk_sup_add_rk_inf (f i) (s.sup f)
    refine (ih ?_).insert ?_
    · linarith [show rk (⊥ : α) ≤ rk (f i ⊓ s.sup f) from rk_mono bot_le]
    · rw [disjoint_iff]
      symm
      exact eq_of_le_of_rk_ge bot_le (by linarith [s.rk_sup_sub_le f])

theorem supIndep_of_sum_le_rk_sup (h₀ : rk (⊥ : α) = 0)
    (h : ∑ i ∈ s, rk (f i) ≤ rk (s.sup f)) : s.SupIndep f :=
  supIndep_of_sum_le_rk_sup_sub (by simpa only [h₀, sub_zero])

/-- Intersection of two sums inside a direct sum. -/
theorem SupIndep.inf_sup_sup (hf : s.SupIndep f) (hg : ∀ i ∈ s, g i ≤ f i)
    (hh : ∀ i ∈ s, h i ≤ f i) :
    (s.sup g) ⊓ (s.sup h) = s.sup (fun i ↦ g i ⊓ h i) := by
  symm
  refine eq_of_le_of_rk_ge (Finset.sup_le fun i hi ↦ inf_le_inf (le_sup hi) (le_sup hi)) ?_
  let w := fun a : α ↦ rk a - rk (⊥ : α)
  have hw (x y : α) : w (x ⊓ y) = (w x + w y) - w (x ⊔ y) := by
    unfold w
    linarith [rk_sup_add_rk_inf x y]
  suffices w ((s.sup g) ⊓ (s.sup h)) = w (s.sup fun i ↦ g i ⊓ h i) from
    (sub_left_inj.mp this).le
  have hsum {k : ι → α} (hk : ∀ i ∈ s, k i ≤ f i) : w (s.sup k) = ∑ i ∈ s, w (k i) :=
    (hf.antitone_fun hk).rk_sup_sub
  rw [hw, ← sup_sup, hsum hg, hsum hh,
    hsum (k := g ⊔ h) (fun i hi ↦ _root_.sup_le (hg i hi) (hh i hi)),
    hsum (k := fun i ↦ g i ⊓ h i) (fun i hi ↦ inf_le_left.trans (hg i hi)),
    ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ (hw (g i) (h i)).symm

theorem SupIndep.rdist_sup (hf : s.SupIndep f) (hg : ∀ i ∈ s, g i ≤ f i)
    (hh : ∀ i ∈ s, h i ≤ f i) :
    rdist (s.sup g) (s.sup h) = ∑ i ∈ s, rdist (g i) (h i) := by
  rw [rdist_eq, ← sup_sup, hf.inf_sup_sup hg hh,
    ← sub_sub_sub_cancel_right _ _ (rk (⊥ : α))]
  have hs : s.SupIndep (g ⊔ h) := hf.antitone_fun fun i hi ↦ _root_.sup_le (hg i hi) (hh i hi)
  have hi : s.SupIndep (fun i ↦ g i ⊓ h i) := hf.antitone_fun fun i hi ↦ inf_le_left.trans (hg i hi)
  rw [hs.rk_sup_sub, hi.rk_sup_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sub_sub_sub_cancel_right, rdist_eq]
  rfl

theorem SupIndep.sup_inter [DecidableEq ι] (hf : s.SupIndep f)
    {u v : Finset ι} (hu : u ⊆ s) (hv : v ⊆ s) :
    (u ∩ v).sup f = (u.sup f) ⊓ (v.sup f) := by
  refine eq_of_le_of_rk_ge (le_inf (sup_mono inter_subset_left) (sup_mono inter_subset_right)) ?_
  have h := sum_union_inter (s₁ := u) (s₂ := v) (f := fun i ↦ rk (f i) - rk (⊥ : α))
  rw [← (hf.subset (union_subset hu hv)).rk_sup_sub,
    ← (hf.subset (inter_subset_left.trans hu)).rk_sup_sub,
    ← (hf.subset hu).rk_sup_sub, ← (hf.subset hv).rk_sup_sub, sup_union] at h
  linarith [rk_sup_add_rk_inf (u.sup f) (v.sup f)]

end OAI.NumberTheory.Langlands.Finset
