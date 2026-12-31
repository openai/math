module

public import OAI.AlgebraicGeometry.Langlands.Stability.Steps
public import OAI.AlgebraicGeometry.Langlands.Stability.Spectral

/-! Induction principles for chart stability. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

abbrev ChartProp (K : Type) [NormedField K] :=
  ∀ (F : Type) [NormedField F] [NormedAlgebra K F], Prop

variable {K : Type} [NormedField K] (p : ℕ)

structure Stable (P : ChartProp K) : Prop where
  upgrade (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L]
    [IsScalarTower K F L] [FiniteDimensional F L] :
    P F → Cartesian F L → P L
  wild (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L]
    [IsScalarTower K F L] [FiniteDimensional F L] :
    P F → Wild p F L → Cartesian F L

structure ImmediateStable (P : ChartProp K) : Prop where
  immediate (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L]
    [IsScalarTower K F L] [FiniteDimensional F L] :
    P F → Immediate K L
  upgrade (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L]
    [IsScalarTower K F L] [FiniteDimensional F L] :
    P F → (finrank F L = 1 ∨ Wild p F L) → P L

private lemma smaller {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (E : IntermediateField F L) (h : finrank F E ≠ 1) : finrank E L < finrank F L := by
  have h' : 1 < finrank F E := lt_of_le_of_ne finrank_pos (Ne.symm h)
  simpa [finrank_mul_finrank] using
    Nat.mul_lt_mul_of_pos_right h' (finrank_pos (R := E) (M := L))

variable {p} [Fact p.Prime] [CharP K p] {P : ChartProp K}

private lemma Stable.galois (h : Stable p P)
    (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
      [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
      [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L]
      [IsScalarTower K F L] [FiniteDimensional F L]
    [IsGalois F L] (hf : P F) : Cartesian F L := by
  have := charP_of_injective_algebraMap (algebraMap K F).injective p
  by_cases h1 : finrank F L = 1
  · exact coprime_cartesian F L p (by rw [h1]; exact (Fact.out : p.Prime).not_dvd_one)
  obtain ⟨E, he, hs⟩ := galoisStep p L h1
  let := nalgBot K E
  let := nalgTop E
  have := complete_fin F E
  have := IsScalarTower.to₁₃₄ K F E L
  have := IsGalois.tower_top_of_isGalois F E L
  have hc : Cartesian F E :=
    hs.elim (coprime_cartesian F E p) (h.wild F E hf)
  exact hc.trans (Stable.galois h E L (h.upgrade _ _ hf hc))
termination_by finrank F L
decreasing_by exact smaller E he

private lemma Stable.sep (h : Stable p P)
    (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedField L] [NormedAlgebra K F] [NormedAlgebra F L] [FiniteDimensional F L]
    (hs : Algebra.IsSeparable F L) (hf : P F) : Cartesian F L := by
  apply withGalois F L
  intro M _ _ _ _ _ _ _ _
  let := NormedAlgebra.restrictScalars K F M
  have : IsScalarTower K F M := .of_algebraMap_eq' rfl
  exact (h.galois F M hf).down L

lemma Stable.cartesian (h : Stable p P)
    (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
      [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
      [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L]
      [IsScalarTower K F L] [FiniteDimensional F L]
    (hf : P F) : Cartesian F L := by
  have := charP_of_injective_algebraMap (algebraMap K F).injective p
  by_cases h1 : finrank F L = 1
  · exact coprime_cartesian F L p (by rw [h1]; exact (Fact.out : p.Prime).not_dvd_one)
  obtain ⟨E, he, hs⟩ := sep_or_wild p h1
  let := nalgBot K E
  let := nalgTop E
  have := complete_fin F E
  have := IsScalarTower.to₁₃₄ K F E L
  have hc : Cartesian F E := by
    rcases hs with hs|hs
    · exact h.sep F E hs hf
    · exact h.wild F E hf hs
  exact hc.trans (Stable.cartesian h E L (h.upgrade _ _ hf hc))
termination_by finrank F L
decreasing_by exact smaller E he

lemma Stable.extend (h : Stable p P)
    (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
      [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
      [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L]
      [IsScalarTower K F L] [FiniteDimensional F L]
    (hf : P F) : P L :=
  h.upgrade _ _ hf (h.cartesian F L hf)

private lemma ImmediateStable.sep (h : ImmediateStable p P)
    (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedField L] [NormedAlgebra K F] [NormedAlgebra F L] [FiniteDimensional F L]
    (hs : Algebra.IsSeparable F L) (hf : P F) (h1 : finrank F L ≠ 1) :
    ∃ x : L, WildRoot p F x := by
  have := charP_of_injective_algebraMap (algebraMap K F).injective p
  apply withGalois F L
  intro M _ _ _ _ _ _ _ _
  let := NormedAlgebra.restrictScalars K F M
  have : IsScalarTower K F M := .of_algebraMap_eq' rfl
  apply (coprime_or_wild p M h1).resolve_left
  rintro ⟨E, he, hc⟩
  let := nalgBot K E
  have := complete_fin F E
  exact he ((h.immediate F E hf).up.eq_one (coprime_cartesian F E p hc))

lemma ImmediateStable.extend (h : ImmediateStable p P)
    (F L : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
      [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
      [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L]
      [IsScalarTower K F L] [FiniteDimensional F L]
    (hf : P F) : P L := by
  by_cases h1 : finrank F L = 1
  · exact h.upgrade F L hf (.inl h1)
  have := charP_of_injective_algebraMap (algebraMap K F).injective p
  have step : ∃ E : IntermediateField F L, finrank F E ≠ 1 ∧ Wild p F E := by
    obtain ⟨E, he, hs|hs⟩ := sep_or_wild p h1
    · obtain ⟨x, hx⟩ := h.sep F E hs hf he
      exact ((wildRoot_map E.val x).mpr hx).step
    · exact ⟨E, he, hs⟩
  obtain ⟨E, he, hw⟩ := step
  let := nalgBot K E
  let := nalgTop E
  have := complete_fin F E
  have := IsScalarTower.to₁₃₄ K F E L
  exact ImmediateStable.extend h E L (h.upgrade _ _ hf (.inr hw))
termination_by finrank F L
decreasing_by exact smaller E he

end OAI.AlgebraicGeometry.Langlands.Stability
