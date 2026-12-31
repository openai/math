module

public import OAI.LinearAlgebra.Langlands.Vector
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.LinearAlgebra.Langlands.MaxBasis

/-!
# Putting a subspace into coordinates isometrically

In finite-dimensional nonarchimedean sup norm, any subspace admits a set of pivot coordinates:
restriction to these coordinates is an isometric isomorphism. Use this to build a triangular
shear taking the subspace to a coordinate subspace.
-/

open Module Submodule Set

noncomputable section

namespace OAI.LinearAlgebra.Langlands

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [Fintype ι]

public theorem exists_isometric_pivots (W : Submodule K (ι → K)) :
    ∃ (p : Fin (finrank K W) ↪ ι) (e : W ≃ₗ[K] (Fin (finrank K W) → K)),
      (∀ x : W, ∀ j, e x j = x.val (p j)) ∧ ∀ x, ‖e x‖ = ‖x.val‖ := by
  let v (i : ι) : Dual K W := (LinearMap.proj i).comp W.subtype
  have hv : span K (range v) = ⊤ := by
    refine span_eq_top_of_ne_zero fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun h ↦ hx (Subtype.ext h))
    exact ⟨v i, mem_range_self _, hi⟩
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨b, p, hp, hb⟩ := exists_basis_coord_norm_le_one (finBasis K W).dualBasis v hv
    (fun _ ↦ continuous_of_discreteTopology)
  have inj : Function.Injective p := fun _ _ h ↦ b.injective (by rw [← hp, h, hp])
  let e := (evalEquiv K W).trans b.dualBasis.equivFun
  have e' (x : W) (j) : e x j = b j x := b.dualBasis_equivFun _ j
  have ep (x : W) (j) : e x j = x.val (p j) := by rw [e', ← hp]; rfl
  refine ⟨⟨p, inj⟩, e, ep, fun x ↦ le_antisymm ?_ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
    rw [ep]
    exact norm_le_pi_norm ..
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    change ‖v i x‖ ≤ _
    rw [← b.sum_repr (v i), LinearMap.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul, ← e', norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb i j)).trans (norm_le_pi_norm ..)

/-- Put a subspace into coordinates isometrically. The last property permits iteration down
a chain of subspaces: the shear does not affect coordinates outside the support of `W`. -/
public theorem exists_isometric_coordinates (W : Submodule K (ι → K)) :
    ∃ (s : Set ι) (e : (ι → K) ≃ₗ[K] (ι → K)), Nat.card s = finrank K W ∧
      (∀ x, ‖e x‖ = ‖x‖) ∧ (∀ x, x ∈ W ↔ ∀ i ∉ s, e x i = 0) ∧
      (∀ i, (∀ x ∈ W, x i = 0) → ∀ y, e y i = y i) := by
  classical
  obtain ⟨p, c, hc, hn⟩ := exists_isometric_pivots W
  let P : (ι → K) →ₗ[K] W :=
    c.symm.toLinearMap.comp (LinearMap.pi (fun j ↦ LinearMap.proj (p j)))
  have hP x j : c (P x) j = x (p j) := congrFun (c.apply_symm_apply _) j
  let L : (ι → K) →ₗ[K] (ι → K) := LinearMap.pi fun i ↦
    if i ∈ range p then LinearMap.proj i else
      LinearMap.proj i - (LinearMap.proj i).comp (W.subtype.comp P)
  have hin x {i} (hi : i ∈ range p) : L x i = x i := by
    simp [L, hi, -mem_range]
  have hout x {i} (hi : i ∉ range p) : L x i = x i - (P x).val i := by
    simp [L, hi, -mem_range]
  have iso x : ‖L x‖ = ‖x‖ := by
    have bound (y : ι → K) (hy : ∀ j, y (p j) = x (p j)) (i) : ‖(P x).val i‖ ≤ ‖y‖ := by
      apply (norm_le_pi_norm ..).trans
      rw [← hn]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
      rw [hP, ← hy]
      exact norm_le_pi_norm ..
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      by_cases hi : i ∈ range p
      · rw [hin _ hi]
        exact norm_le_pi_norm ..
      · rw [hout _ hi, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (norm_le_pi_norm ..) ?_)
        rw [norm_neg]
        exact bound x (fun _ ↦ rfl) i
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      by_cases hi : i ∈ range p
      · rw [← hin x hi]
        exact norm_le_pi_norm ..
      · rw [← sub_add_cancel (x i) ((P x).val i), ← hout _ hi]
        exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (norm_le_pi_norm ..)
          (bound (L x) (fun j ↦ hin x (mem_range_self _)) i))
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun x hx ↦
    norm_eq_zero.mp (by rw [← iso, hx, norm_zero])
  refine ⟨range p, L.linearEquivOfInjective inj rfl, ?_, iso, ?_, ?_⟩
  · rw [Nat.card_range_of_injective p.injective, Nat.card_fin]
  · change ∀ x, x ∈ W ↔ ∀ i ∉ range p, L x i = 0
    intro x
    constructor
    · intro hx i hi
      have h : P x = ⟨x, hx⟩ := c.injective <| funext fun j ↦ by rw [hP, hc]
      rw [hout x hi, h]
      exact sub_self _
    · intro hx
      have h : x = (P x).val := by
        funext i
        by_cases hi : i ∈ range p
        · obtain ⟨j, rfl⟩ := hi
          rw [← hc, hP]
        · exact sub_eq_zero.mp ((hout x hi).symm.trans (hx i hi))
      rw [h]
      exact (P x).property
  · intro i hi y
    change L y i = _
    by_cases h : i ∈ range p
    · exact hin y h
    · rw [hout y h, hi _ (P y).property, sub_zero]

end OAI.LinearAlgebra.Langlands
