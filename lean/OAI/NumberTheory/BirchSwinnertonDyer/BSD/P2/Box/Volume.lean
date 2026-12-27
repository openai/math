module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bridge
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Normalized volume on boxes

Calibrated rank, finite additivity, bounds in terms of presentation sizes.
-/

namespace BSD.P2.Box

variable {I P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}

variable [Positive r]

def ratio (r p : P) : ℝ := max (mass p) 0 / mass r

lemma ratio_nonneg (r : P) [Positive r] (p : P) : 0 ≤ ratio r p :=
  div_nonneg (le_max_right _ _) (ref_pos r).le

@[simp] lemma ratio_ref : ratio r r = 1 := by
  rw [ratio, max_eq_left (ref_pos r).le, div_self (ref_pos r).ne']

lemma ratio_mono : Monotone (ratio r) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (max_le_max (OrderHomClass.monotone mass h) le_rfl) (ref_pos r).le

omit [Positive r] in
lemma ratio_le_count (p : P) : ratio r p ≤ count r p := by
  rcases le_total 0 (mass p : ℝ) with h|h
  · rw [ratio,max_eq_left h]; exact Nat.le_ceil _
  · rw [ratio,max_eq_right h,zero_div]; exact Nat.cast_nonneg _

/-- Product of positive widths relative to reference width. -/
def volume (D : Box I r) : ℝ := ∏ᶠ i, ratio r (D i)

lemma volume_eq (D : Box I r) (S : Finset I) (h : D.live ⊆ (S : Set I)) :
    D.volume = ∏ i ∈ S, ratio r (D i) := by
  rw [volume, finprod_eq_prod_of_mulSupport_subset]
  exact fun _ hi => h (fun e => hi (by simp [e]))

@[simp] lemma volume_base : (base : Box I r).volume = 1 := by simp [volume]

lemma volume_nonneg (D : Box I r) : 0 ≤ D.volume := by
  rw [volume_eq D D.finite_live.toFinset (by simp)]
  exact Finset.prod_nonneg fun _ _ => ratio_nonneg ..

lemma volume_mono : Monotone (volume (I := I) (r := r)) := by
  intro D E h
  let S := (D.finite_live.union E.finite_live).toFinset
  rw [volume_eq D S (by simp [S]),volume_eq E S (by simp [S])]
  exact Finset.prod_le_prod₀ (fun _ _ => ratio_nonneg ..) fun _ _ => ratio_mono (h _)

lemma volume_le_card (D : Box I r) : D.volume ≤ Fintype.card D.Index := by
  rw [volume_eq D D.finite_live.toFinset (by simp),
      Index.card D D.finite_live.toFinset (by simp), Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => ratio_nonneg ..) fun _ _ => ratio_le_count _

lemma volume_one_axis (D E : Box I r) (i : I) (h : ∀ j, j ≠ i → D j = E j) :
    D.volume = ratio r (D i) * (E.update i r).volume := by
  classical
  let F := E.update i r
  let S := (D.finite_live.union F.finite_live).toFinset
  let T := S.erase i
  have hi : i ∉ T := Finset.notMem_erase _ _
  have hu : D.live ∪ F.live ⊆ ((insert i T : Finset I) : Set I) := by
    intro j hj
    by_cases e : j = i
    · simp [e]
    · simpa [T,S,e] using hj
  rw [volume_eq D _ (Set.subset_union_left.trans hu), volume_eq (E.update i r) _
        (Set.subset_union_right.trans hu), Finset.prod_insert hi, Finset.prod_insert hi,
      update_self, ratio_ref, one_mul]
  refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
  have e : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [h j e,update_of_ne _ e]

lemma volume_update (D : Box I r) (i : I) (p : P) :
    (D.update i p).volume = ratio r p * (D.update i r).volume := by
  rw [volume_one_axis _ D i (fun _ hj => update_of_ne _ hj _),update_self]

@[simp] lemma volume_single (i : I) (p : P) :
    (single i p : Box I r).volume = ratio r p := by
  rw [single,volume_update, show update (base : Box I r) i r = base from single_ref i,
      volume_base,mul_one]

lemma volume_zero (D : Box I r) (i : I) (h : mass (D i) ≤ (0 : ℝ)) : D.volume = 0 := by
  rw [volume_one_axis D D i (fun _ _ => rfl), ratio, max_eq_right h, zero_div, zero_mul]

lemma volume_pos (D : Box I r) : 0 < D.volume ↔ ∀ i, (0 : ℝ) < mass (D i) := by
  constructor
  · exact fun h i => lt_of_not_ge fun hi => h.ne' (volume_zero D i hi)
  · intro h
    rw [volume_eq D D.finite_live.toFinset (by simp)]
    exact Finset.prod_pos fun i _ => div_pos ((h i).trans_le (le_max_left _ _)) (ref_pos r)

lemma UnarySplit.nonneg_left {p q z : P} (h : UnarySplit p q z) :
    (0 : ℝ) ≤ mass q := h.zero ▸ OrderHomClass.monotone mass inf_le_left

omit [Positive r] in
lemma UnarySplit.ratio [IsOrderedAddMonoid P] {p q z : P} (h : UnarySplit p q z) :
    Box.ratio r p = Box.ratio r q + Box.ratio r z := by
  rw [Box.ratio,Box.ratio,Box.ratio, h.mass_eq, max_eq_left h.nonneg_left,
      max_eq_left h.symm.nonneg_left,
      max_eq_left (add_nonneg h.nonneg_left h.symm.nonneg_left), add_div]

lemma Split.volume [IsOrderedAddMonoid P] {i} {D E F : Box I r} (h : Split i D E F) :
    D.volume = E.volume + F.volume := by
  rw [volume_one_axis D D i (fun _ _ => rfl), volume_one_axis E D i h.left_off,
      volume_one_axis F D i h.right_off, h.unary.ratio, add_mul]

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
