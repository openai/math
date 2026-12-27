module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set

namespace BSD.P2

variable {ι : Type*}

private structure UpperFace (K F : Set (ι → ℝ)) : Prop where
  sub : F ⊆ K
  compact : IsCompact F
  ne : F.Nonempty
  absorb {x y z} {a b : ℝ} : x ∈ F → y ∈ K → z ∈ K → 0 < a → 0 < b → a + b = 1 →
    (∀ i, x i ≤ a * y i + b * z i) → y ∈ F ∧ z ∈ F

private theorem face_min {K : Set (ι → ℝ)} (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ F ⊆ K, Minimal (UpperFace K) F := by
  apply zorn_superset_nonempty {F | UpperFace K F} _ K
    ⟨Subset.rfl, hc, hne, fun _ hy hz _ _ _ _ => ⟨hy, hz⟩⟩
  intro c h hch hne
  change ∀ ⦃F⦄, F ∈ c → UpperFace K F at h
  have := hne.coe_sort
  have hsub : ⋂₀ c ⊆ K := by
    obtain ⟨F, hF⟩ := hne
    exact (sInter_subset_of_mem hF).trans (h hF).sub
  refine ⟨⋂₀ c, ⟨hsub, ?_, ?_, ?_⟩, fun _ hF => sInter_subset_of_mem hF⟩
  · exact hc.of_isClosed_subset (isClosed_sInter fun _ hF => (h hF).compact.isClosed) hsub
  · have : Std.Refl (flip (fun x y : Set (ι → ℝ) => x ⊆ y)) := ⟨fun _ => Subset.rfl⟩
    exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      hch.symm.directedOn (fun _ hF => (h hF).ne) (fun _ hF => (h hF).compact)
      (fun _ hF => (h hF).compact.isClosed)
  · intro x y z a b hx hy hz ha hb hab hle
    have H F (hF : F ∈ c) := (h hF).absorb (mem_sInter.mp hx F hF) hy hz ha hb hab hle
    exact ⟨mem_sInter.mpr fun F hF => (H F hF).1, mem_sInter.mpr fun F hF => (H F hF).2⟩

private theorem face_unique {K F : Set (ι → ℝ)} (hf : Minimal (UpperFace K) F)
    {x x'} (hx : x ∈ F) (hx' : x' ∈ F) : x = x' := by
  funext i
  obtain ⟨p, hp, hpmax⟩ := hf.1.compact.exists_isMaxOn hf.1.ne (continuous_apply i).continuousOn
  let G := F ∩ {q | p i ≤ q i}
  have hg : UpperFace K G := by
    refine ⟨inter_subset_left.trans hf.1.sub, hf.1.compact.inter_right
      (isClosed_le continuous_const (continuous_apply i)), ⟨p, hp, le_refl (p i)⟩, ?_⟩
    intro x y z a b hx hy hz ha hb hab hle
    obtain ⟨hy, hz⟩ := hf.1.absorb hx.1 hy hz ha hb hab hle
    have h : a * p i + b * p i ≤ a * y i + b * z i := by
      rw [← add_mul, hab, one_mul]
      exact le_trans hx.2 (hle i)
    refine ⟨⟨hy, ?_⟩, hz, ?_⟩
    · exact le_of_not_gt fun h' => h.not_gt (add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left h' ha)
        (mul_le_mul_of_nonneg_left (hpmax hz) hb.le))
    · exact le_of_not_gt fun h' => h.not_gt (add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hpmax hy) ha.le)
        (mul_lt_mul_of_pos_left h' hb))
  have h : F ⊆ G := hf.2 hg inter_subset_left
  exact le_antisymm ((hpmax hx).trans (h hx').2) ((hpmax hx').trans (h hx).2)

theorem exists_pareto_extreme {K : Set (ι → ℝ)} (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ x ∈ K, ∀ ⦃y z⦄ ⦃a b : ℝ⦄, y ∈ K → z ∈ K → 0 < a → 0 < b → a + b = 1 →
      (∀ i, x i ≤ a * y i + b * z i) → y = x ∧ z = x := by
  obtain ⟨F, hsub, hf⟩ := face_min hc hne
  obtain ⟨x, hx⟩ := hf.1.ne
  refine ⟨x, hsub hx, fun _ _ _ _ hy hz ha hb hab hle => ?_⟩
  obtain ⟨hy, hz⟩ := hf.1.absorb hx hy hz ha hb hab hle
  exact ⟨face_unique hf hy hx, face_unique hf hz hx⟩

theorem exists_pareto_min {K : Set (ι → ℝ)} (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, y ≤ x → y = x := by
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ :=
    exists_pareto_extreme (hc.image continuous_neg) (hne.image _)
  refine ⟨x, hx, fun y hy hyx => neg_injective ?_⟩
  exact (h ⟨_, hy, rfl⟩ ⟨_, hy, rfl⟩ (half_pos one_pos) (half_pos one_pos) (add_halves _)
    (fun i => by rw [← add_mul, add_halves, one_mul]; exact neg_le_neg (hyx i))).1

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
