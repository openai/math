module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-! Metric continuity of multi-profile operations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace MP

open Langlands

variable {ι : Type*} (f g h : MP G ι)

theorem dist_mono {f g f' g' : MP G ι} (h : ∀ i, dist (f i) (g i) ≤ dist (f' i) (g' i)) :
    dist f g ≤ dist f' g' := by
  classical
  let s := (f.support ∪ g.support) ∪ (f'.support ∪ g'.support)
  rw [dist_eq_sum (s := s) (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left),
    dist_eq_sum (s := s) (Finset.subset_union_left.trans Finset.subset_union_right)
      (Finset.subset_union_right.trans Finset.subset_union_right)]
  exact Finset.sum_le_sum (fun i _ ↦ h i)

theorem dist_add : dist (f + h) (g + h) = dist f g := by
  rw [dist_eq_mass_sub_add, dist_eq_mass_sub_add, add_tsub_add_eq_tsub_right, add_tsub_add_eq_tsub_right]

theorem dist_sup_le : dist (f ⊔ h) (g ⊔ h) ≤ dist f g :=
  dist_mono fun _ ↦ Profile.dist_sup_le _ _ _

theorem dist_inf_le : dist (f ⊓ h) (g ⊓ h) ≤ dist f g :=
  dist_mono fun _ ↦ Profile.dist_inf_le _ _ _

theorem dist_sub_right_le : dist (f - h) (g - h) ≤ dist f g := by
  rw [dist_eq_mass_sub_add, dist_eq_mass_sub_add]
  apply add_le_add <;> apply mass_le_mass
  all_goals rw [tsub_le_iff_right]; exact tsub_le_tsub_add_tsub ..

theorem dist_sub_left_le : dist (h - f) (h - g) ≤ dist f g := by
  rw [dist_comm f, dist_eq_mass_sub_add, dist_eq_mass_sub_add]
  apply add_le_add <;> apply mass_le_mass <;> exact tsub_tsub_tsub_le_tsub ..

private theorem continuous_binop (F : MP G ι → MP G ι → MP G ι)
    (hf : ∀ f g h, dist (F f h) (F g h) ≤ dist f g)
    (hg : ∀ f g h, dist (F h f) (F h g) ≤ dist f g) : Continuous (Function.uncurry F) :=
  (LipschitzWith.uncurry (Kα := 1) (Kβ := 1)
    (fun h ↦ lipschitzWith_iff_dist_le_mul.mpr (fun f g ↦ by simpa using hf f g h))
    (fun h ↦ lipschitzWith_iff_dist_le_mul.mpr (fun f g ↦ by simpa using hg f g h))).continuous

instance : ContinuousAdd (MP G ι) where
  continuous_add :=
    continuous_binop (· + ·) (fun _ _ _ ↦ (dist_add ..).le) (fun f g h ↦ by
      rw [add_comm h, add_comm h]
      exact (dist_add ..).le)

instance : ContinuousSup (MP G ι) where
  continuous_sup :=
    continuous_binop (· ⊔ ·) dist_sup_le (fun f g h ↦ by
      rw [sup_comm h, sup_comm h]
      exact dist_sup_le ..)

instance : ContinuousInf (MP G ι) where
  continuous_inf :=
    continuous_binop (· ⊓ ·) dist_inf_le (fun f g h ↦ by
      rw [inf_comm h, inf_comm h]
      exact dist_inf_le ..)

instance : ContinuousSub (MP G ι) where
  continuous_sub := continuous_binop (· - ·) dist_sub_right_le dist_sub_left_le

theorem dist_smul (c : ℝ≥0) : dist (c • f) (c • g) = c * dist f g := by
  classical
  let s := f.support ∪ g.support
  have hf : f.support ⊆ s := Finset.subset_union_left
  have hg : g.support ⊆ s := Finset.subset_union_right
  rw [dist_eq_sum hf hg,
    dist_eq_sum (Finsupp.support_smul.trans hf) (Finsupp.support_smul.trans hg), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Profile.dist_smul ..

theorem dist_pair_smul (c d : ℝ≥0) : dist (c • f) (d • f) = dist c d * f.mass := by
  wlog h : c ≤ d generalizing c d
  · rw [dist_comm, dist_comm c]; exact this _ _ (le_of_not_ge h)
  have hfg : c • f ≤ d • f := fun _ x ↦
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) (Profile.nonneg_apply _ x)
  rw [dist_of_le hfg, mass_smul, mass_smul, ← sub_mul, dist_comm c, NNReal.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]

instance : IsBoundedSMul ℝ≥0 (MP G ι) where
  dist_smul_pair' := by intros; simp [dist_smul, NNReal.dist_eq]
  dist_pair_smul' := by intros; simp [dist_pair_smul]


variable {κ : Type*}

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

theorem mapDomain_sup {j : ι → κ} (hj : Function.Injective j) :
    (f ⊔ g).mapDomain j = f.mapDomain j ⊔ g.mapDomain j := by
  ext1 k
  by_cases h : k ∈ range j
  · obtain ⟨i, rfl⟩ := h
    simp [Finsupp.mapDomain_apply_of_injective hj]
  · simp [Finsupp.mapDomain_of_notMem_range _ _ h]

theorem mapDomain_inf {j : ι → κ} (hj : Function.Injective j) :
    (f ⊓ g).mapDomain j = f.mapDomain j ⊓ g.mapDomain j := by
  ext1 k
  by_cases h : k ∈ range j
  · obtain ⟨i, rfl⟩ := h
    simp [Finsupp.mapDomain_apply_of_injective hj]
  · simp [Finsupp.mapDomain_of_notMem_range _ _ h]

theorem mapDomain_sub {j : ι → κ} (hj : Function.Injective j) :
    (f - g).mapDomain j = f.mapDomain j - g.mapDomain j := by
  ext1 k
  by_cases h : k ∈ range j
  · obtain ⟨i, rfl⟩ := h
    simp [Finsupp.mapDomain_apply_of_injective hj]
  · simp [Finsupp.mapDomain_of_notMem_range _ _ h]

end

theorem dist_mapDomain {j : ι → κ} (hj : Function.Injective j) :
    dist (f.mapDomain j) (g.mapDomain j) = dist f g := by
  rw [dist_eq_mass_sub_add, dist_eq_mass_sub_add, ← mapDomain_sub _ _ hj, ← mapDomain_sub _ _ hj,
    mass_mapDomain, mass_mapDomain]

theorem dist_mapDomain_le (j : ι → κ) :
    dist (f.mapDomain j) (g.mapDomain j) ≤ dist f g := by
  rw [dist_eq_mass_sup_sub_inf, dist_eq_mass_sup_sub_inf,
    ← mass_mapDomain (f ⊔ g) j, ← mass_mapDomain (f ⊓ g) j]
  exact sub_le_sub
    (mass_le_mass (sup_le (Finsupp.mapDomain_mono le_sup_left)
      (Finsupp.mapDomain_mono le_sup_right)))
    (mass_le_mass (le_inf (Finsupp.mapDomain_mono inf_le_left)
      (Finsupp.mapDomain_mono inf_le_right)))

theorem dist_apply_le (i : ι) : dist (f i) (g i) ≤ dist f g := by
  classical
  let s := insert i (f.support ∪ g.support)
  rw [dist_eq_sum (s := s)
    (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))]
  exact Finset.single_le_sum (f := fun j ↦ dist (f j) (g j))
    (fun _ _ ↦ dist_nonneg) (Finset.mem_insert_self _ _)

theorem dist_single (i : ι) (f g : Profile G) :
    dist (Finsupp.single i f) (Finsupp.single i g) = dist f g := by
  classical
  rw [dist_eq_sum (s := {i}) Finsupp.support_single_subset Finsupp.support_single_subset]
  simp

end MP

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
