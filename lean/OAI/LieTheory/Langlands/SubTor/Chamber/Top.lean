module

public import OAI.LieTheory.Langlands.SubTor.Weights
public import OAI.LieTheory.Langlands.RootAPI

/-!
# Properties of leading weights
-/

@[expose] public section

noncomputable section

open Function Module
open scoped RealInnerProductSpace
open Complex (I)
open Classical

universe u

namespace OAI.LieTheory.Langlands.SubTor.Chamber

open NumberTheory.Langlands

variable {G : Type u} [Group G] [TopologicalSpace G] {T : SubTor G}

variable {C : T.Chamber} {x y : URep.Class G} {m n : T.h}

lemma RootLE.add_weights {m' n' : T.h} (hm : C.RootLE m' m) (hn : C.RootLE n' n) :
    C.RootLE (m' + n') (m + n) := by
  unfold RootLE
  rw [show _ - _ = m - m' + (n - n') by abel]
  exact add_mem hm hn

variable [IsCompactLie G]

section Tensor

variable [TorusTheory.For G]

lemma IsHighest.mem_X (h : C.IsHighest x m) : m ∈ T.X :=
  T.mem_X_of_mem_weights x h.1

lemma IsHighest.mul (hm : C.IsHighest x m) (hn : C.IsHighest y n) :
    C.IsHighest (x * y) (m + n) := by
  refine ⟨(T.mem_weights_mul x y).mpr ⟨m, hm.1, n, hn.1, rfl⟩, ?_⟩
  intro p hp
  obtain ⟨_, ha, _, hb, rfl⟩ := (T.mem_weights_mul x y).mp hp
  exact (hm.2 _ ha).add_weights (hn.2 _ hb)

lemma IsHighest.count_mul (hm : C.IsHighest x m) (hn : C.IsHighest y n) :
    (T.weights (x * y)).count (m + n) = (T.weights x).count m * (T.weights y).count n := by
  rw [T.weights_mul, Multiset.count_bind, Finset.sum_multiset_map_count,
    Finset.sum_eq_single m]
  · rw [Multiset.count_map_eq_count' (m + ·) _ (add_right_injective _), smul_eq_mul]
  · intro a ha hne
    rw [smul_eq_mul, mul_eq_zero]; right; apply Multiset.count_eq_zero.mpr
    rintro h
    obtain ⟨b, hb, he⟩ := Multiset.mem_map.mp h
    apply hne
    apply (hm.2 _ (Multiset.mem_toFinset.mp ha)).antisymm
    have he' : a - m = n - b := by rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
    unfold RootLE
    rw [he']
    exact hn.2 _ hb
  · exact fun h ↦ (h (Multiset.mem_toFinset.mpr hm.1)).elim

lemma IsTopWeight.mul (hm : C.IsTopWeight x m) (hn : C.IsTopWeight y n) :
    C.IsTopWeight (x * y) (m + n) :=
  ⟨by rw [hm.isHighest.count_mul hn.isHighest, hm.1, hn.1, mul_one],
   (hm.isHighest.mul hn.isHighest).2⟩

lemma isTopWeight_one (C : T.Chamber) : C.IsTopWeight 1 0 := by
  simp [IsTopWeight, RootLE.refl]

lemma IsTopWeight.pow (hm : C.IsTopWeight x m) (n : ℕ) :
    C.IsTopWeight (x ^ n) (n • m) := by
  induction n with
  | zero => simpa using C.isTopWeight_one
  | succ n ih => simpa only [pow_succ, succ_nsmul] using ih.mul hm

lemma isTopWeight_prod {ι : Type*} (s : Finset ι) (xs : ι → URep.Class G) (ms : ι → T.h)
    (h : ∀ i ∈ s, C.IsTopWeight (xs i) (ms i)) :
    C.IsTopWeight (∏ i ∈ s, xs i) (∑ i ∈ s, ms i) := by
  induction s using Finset.induction with
  | empty => simpa using C.isTopWeight_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Tensor

variable [ConnectedSpace G] [RootGeometry.{u}]

lemma dominant_of_maximal_weight (C : T.Chamber) (hT : T.IsMax) (hm : m ∈ T.weights x)
    (h : ∀ n ∈ T.weights x, C.RootLE m n → m = n) : C.Dominant m := by
  obtain ⟨w, hw⟩ := C.exists_w_dominant hT m
  have hw' := (T.w_mem_weights x w).mpr hm
  have hle : C.RootLE m (w.val m) := by
    have he : (w⁻¹).val (w.val m) = m := w.val.symm_apply_apply m
    nth_rw 1 [← he]
    exact C.rootLE_w hT hw (T.mem_X_of_mem_weights x hw') w⁻¹
  rwa [h _ hw' hle]

lemma IsHighest.dominant (h : C.IsHighest x m) (hT : T.IsMax) : C.Dominant m :=
  C.dominant_of_maximal_weight hT h.1 fun n hn hle ↦ hle.antisymm (h.2 n hn)

omit [IsCompactLie G] [ConnectedSpace G] [RootGeometry.{u}] in
lemma RootLE.norm_lt_of_dominant (hm : C.RootLE m n) (hd : C.Dominant m)
    (hne : m ≠ n) : ‖m‖ < ‖n‖ := by
  have h := hm.coneLE m hd
  rw [real_inner_self_eq_norm_sq] at h
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  rw [norm_sub_sq_real] at hp
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

lemma IsHighest.norm_lt_or_exists_w (h : C.IsHighest x m) (hT : T.IsMax)
    (hn : n ∈ T.weights x) : ‖n‖ < ‖m‖ ∨ ∃ w : T.W, w.val m = n := by
  obtain ⟨w, hw⟩ := C.exists_w_dominant hT n
  by_cases he : w.val n = m
  · subst m
    exact Or.inr ⟨w⁻¹, w.val.symm_apply_apply n⟩
  left
  rw [← w.val.norm_map n]
  exact (h.2 _ ((T.w_mem_weights x w).mpr hn)).norm_lt_of_dominant hw he

lemma IsHighest.norm_le (h : C.IsHighest x m) (hT : T.IsMax) (hn : n ∈ T.weights x) :
    ‖n‖ ≤ ‖m‖ := by
  rcases h.norm_lt_or_exists_w hT hn with h' | ⟨w, rfl⟩
  · exact h'.le
  · rw [w.val.norm_map]

lemma IsHighest.mem_convexHull (h : C.IsHighest x m) (hT : T.IsMax)
    (hn : n ∈ T.weights x) :
    n ∈ convexHull ℝ (Set.range fun w : T.W ↦ w.val m) := by
  by_contra hh
  let r := Set.range fun w : T.W ↦ w.val m
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ r) ((Set.finite_range _).isCompact_convexHull ℝ).isClosed hh
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ T.h).surjective f
  obtain ⟨w, hw⟩ := C.exists_w_dominant hT v
  have hlt : ⟪v, w.val.symm m⟫ < ⟪v, n⟫ :=
    lt_trans (hf _ (subset_convexHull ℝ r ⟨w⁻¹, rfl⟩)) hu
  rw [← w.val.inner_map_map, w.val.apply_symm_apply,
    ← w.val.inner_map_map v n, ← real_inner_comm _ m,
    ← real_inner_comm _ (w.val n)] at hlt
  exact hlt.not_ge ((h.2 _ ((T.w_mem_weights x w).mpr hn)).coneLE _ hw)

end OAI.LieTheory.Langlands.SubTor.Chamber
