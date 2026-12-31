module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
public import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Restrict interpolated signals using a finite-energy cap
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate
open scoped NNReal ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {E : (TimeGroup G → ℝ) → ℝ≥0∞}

/-- A uniform bound for energy after taking inf with a fixed profile. -/
lemma IsEnergy.exists_bound_inf (hE : IsEnergy E) (D b : Profile G)
    (hb : E b < ∞) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ f : Profile G, f ≤ D → E f ≤ M → E (f ⊓ b : Profile G) ≤ C := by
  let d := D.profile
  let y := b.profile
  let w := (d ⊔ y).mass + 1
  have hw : 0 ≤ w := add_nonneg (Profile.mass_nonneg _) zero_le_one
  let C := ENNReal.ofReal (w * d.moment) + M + energyHeight E w y
  have hC : C ≠ ∞ := by
    simp [C, energyHeight, y, hb.ne]
  refine ⟨C.toNNReal, fun f hf hfE => ?_⟩
  let x := f.profile
  have hx : x ≤ d := (Profile.profile_le_iff ..).mpr hf
  have hxy : (x ⊔ y).mass < w :=
    lt_of_le_of_lt (Profile.mass_le_mass (sup_le_sup hx le_rfl)) (lt_add_one _)
  rw [ENNReal.coe_toNNReal hC]
  calc E (f ⊓ b : Profile G)
    _ = E (x ⊓ y).signal := by simp [x, y]
    _ ≤ energyHeight E w (x ⊓ y) := le_add_self
    _ ≤ energyHeight E w x + energyHeight E w y :=
      le_trans le_add_self (hE.submodular x y w hxy)
    _ ≤ C := by
      refine add_le_add (add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_) le_rfl
      · exact mul_le_mul (sub_le_self _ x.mass_nonneg)
          (Profile.moment_le_moment hx) x.moment_nonneg hw
      · simpa [x]

variable [T2Space G]

lemma IsEnergy.exists_bound_indicator (hE : IsEnergy E)
    (V : Submodule ℝ C(TimeGroup G, ℝ)) (hd : FiniteDimensional ℝ V)
    (hv : ∀ (p : V) (z : TimeGroup G), ∃ q : V, ∀ x, q.val x = p.val (x * z))
    (S : Set V) (hS : IsCompact S) (K : Set (TimeGroup G)) (hK : IsCompact K) (hne : K.Nonempty)
    (hp : ∀ p ∈ S, ∀ x ∈ K, 0 < p.val x)
    (b : Profile G) (hb : E b < ∞) (hb' : ∀ x ∈ K, 1 ≤ b x) (hbK : support b ⊆ K) :
    ∃ C : ℝ≥0, ∀ p ∈ S, E (K.indicator p.val) ≤ C := by
  obtain ⟨T, L, M, hL, _, hT, he, hM⟩ :=
    hE.interp V hd hv S hS K Set.univ hK hne isOpen_univ (Set.subset_univ _) hp
  have hc : Continuous (fun x : V × TimeGroup G => T x.1 x.2) :=
    (T.continuous_of_finiteDimensional.comp continuous_fst).eval continuous_snd
  obtain ⟨B, hB⟩ := ((hS.prod hL).image hc).bddAbove
  let c := B.toNNReal
  let D := Profile.strip hL.measurableSet (by rwa [hL.isClosed.closure_eq]) c
  have hcE : E (c • b : Profile G) < ∞ := by
    rw [Profile.coe_smul, hE.smul b.isSignal b.nonneg]
    exact ENNReal.mul_lt_top (by simp) hb
  obtain ⟨C, hC⟩ := hE.exists_bound_inf D _ hcE M
  refine ⟨C, fun p hpS => ?_⟩
  let f : Profile G := ⟨T p, .of_continuous (T p).continuous
    (.of_support_subset_isCompact hL (hT p).1), (hM p hpS).1⟩
  have hf : f ≤ D := by
    intro x
    by_cases hz : f x = 0
    · rw [hz]; exact D.nonneg x
    have hx := (hT p).1 hz
    rw [show D x = c by simp [D, hx]]
    exact (hB ⟨(p, x), ⟨hpS, hx⟩, rfl⟩).trans (Real.le_coe_toNNReal _)
  have eq : (f ⊓ c • b : Profile G).toFun = K.indicator p.val := by
    ext x
    rw [Profile.inf_apply, Profile.smul_apply]
    by_cases hx : x ∈ K
    · have hdc : D x ≤ c := by by_cases h : x ∈ L <;> simp [D, h]
      rw [inf_eq_left.mpr (((hf x).trans hdc).trans
        (le_mul_of_one_le_right c.coe_nonneg (hb' x hx))), Set.indicator_of_mem hx]
      exact (he.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds p
    · have hz : b x = 0 := by_contra fun hn => hx (hbK hn)
      simp [hz, hx]
  rw [← eq]
  exact hC f hf (hM p hpS).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections
