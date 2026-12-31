module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Fill
public import OAI.LieTheory.Langlands.Bump
public import OAI.LieTheory.Langlands.Conv
public import OAI.NumberTheory.Langlands.LieInstance

/-!
# Smooth interpolation

Corollaries using the smooth Lie foundation. `IsMatrixLie G` holds in particular
for compact Lie groups with a faithful unitary representation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open LieTheory.Langlands
open Set Filter Function TimeGroup
open scoped Topology NNReal ENNReal

theorem bound_of_sublinear
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] (p : V → ℝ)
    (h0 : p 0 = 0) (ha : ∀ v w, p (v + w) ≤ p v + p w)
    (hs : ∀ (c : ℝ) v, p (c • v) = ‖c‖ * p v)
    {S : Set V} (hS : IsCompact S) :
    ∃ C, ∀ v ∈ S, p v ≤ C := by
  let b := Module.finBasis ℝ V
  have hc : Continuous (fun v ↦ ∑ i, ‖b.coord i v‖ * p (b i)) :=
    continuous_finsetSum _ fun i _ ↦
      ((b.coord i).continuous_of_finiteDimensional.norm).mul continuous_const
  obtain ⟨C, hC⟩ := hS.bddAbove_image hc.continuousOn
  refine ⟨C, fun v hv ↦ ?_⟩
  apply le_trans _ (hC (mem_image_of_mem _ hv))
  conv_lhs => rw [← b.sum_repr v]
  suffices ∀ s : Finset _, p (∑ i ∈ s, b.coord i v • b i) ≤ ∑ i ∈ s, ‖b.coord i v‖ * p (b i)
    from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (ha ..).trans (add_le_add (hs ..).le ih)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {E : (TimeGroup G → ℝ) → ℝ≥0∞}

theorem smooth_regularity : Regularity (G := G) Smooth where
  bump _ hU := by
    obtain ⟨f, hf, hc, hs, h0, h1⟩ := exists_smooth_nonneg_integral_one (kappa G) hU
    exact ⟨⟨f, .of_continuous (IsC.continuous hf) hc, h0⟩,
      (subset_tsupport f).trans hs, h1, hf⟩
  left hf hg hs := hs.mulConv_left hf.hasCompactSupport hg.integrable.locallyIntegrable
  right hf hg hs := hs.mulConv_right hg.hasCompactSupport hf.integrable.locallyIntegrable

theorem IsEnergy.smooth_cutoff (he : IsEnergy E) : HasCutoffs E Smooth :=
  he.hasCutoffs he.hasTinyBumps smooth_regularity

theorem IsEnergy.smooth_interp (he : IsEnergy E) : Interpolates E Smooth :=
  he.interpolates he.hasTinyBumps smooth_regularity

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
/-- Automatic uniform bounds in smooth seminorms for the above interpolation. -/
theorem interp_bdd (V : Submodule ℝ C(TimeGroup G, ℝ)) [FiniteDimensional ℝ V]
    {S : Set V} (hS : IsCompact S)
    (T : V →ₗ[ℝ] C(TimeGroup G, ℝ)) {L : Set (TimeGroup G)} (hL : IsCompact L)
    (h : ∀ p, support (T p) ⊆ L ∧ Smooth (T p)) (n : ℕ) :
    ∃ C, ∀ p ∈ S, smoothNorm n (T p) ≤ C := by
  have hc (p) : HasCompactSupport (T p) := HasCompactSupport.of_support_subset_isCompact hL (h p).1
  refine bound_of_sublinear (fun p ↦ smoothNorm n (T p)) ?_ ?_ ?_ hS
  · rw [map_zero]; exact smoothNorm_zero n
  · intro p q
    rw [map_add]
    exact smoothNorm_add_le ((h p).2.isC n) ((h q).2.isC n) (hc p) (hc q)
  · intro c p
    rw [map_smul]
    exact smoothNorm_const_smul ((h p).2.isC n) c

end OAI.NumberTheory.Langlands.ArithmeticIntersections
