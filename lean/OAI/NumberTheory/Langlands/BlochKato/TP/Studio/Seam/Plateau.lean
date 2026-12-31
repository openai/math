module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.Solid
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Window

/-!
# Single-color plateaux
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open _root_.MeasureTheory Multiplicative

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace Seam

open MeasureTheory.Langlands

theorem index_mul_mass (K : OpenNormalSubgroup G) (g : G) (p : Seam G)
    (hp : ∀ z, p z ≠ 0 → g⁻¹ * z.2 ∈ K)
    {f : ℝ → ℝ} (he : ∀ z, g⁻¹ * z.2 ∈ K → p z = f z.1.toAdd) :
    K.toSubgroup.index * p.mass = ∫ x, f x := by
  let U := (fun h => g⁻¹ * h) ⁻¹' (K.toSubgroup : Set G)
  have hK := K.toOpenSubgroup.isOpen.measurableSet
  have hU : MeasurableSet U := hK.preimage (continuous_const.mul continuous_id).measurable
  have hp' (z : TimeGroup G) :
      p z = f z.1.toAdd * U.indicator (fun _ => 1) z.2 := by
    by_cases h : z.2 ∈ U
    · rw [Set.indicator_of_mem h, mul_one]
      exact he z h
    · rw [Set.indicator_of_notMem h, mul_zero]
      exact not_ne_iff.mp (mt (hp z) h)
  simp_rw [mass_def, hp', TimeGroup.kappa]
  rw [integral_prod_mul (fun t => f (toAdd t)), integral_indicator_const _ hU,
    smul_eq_mul, mul_one, Measure.real, measure_preimage_mul,
    mul_left_comm, TimeGroup.preserving_toAdd.integral_comp]
  · have : K.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hh := congrArg ENNReal.toReal (MeasureTheory.Subgroup.index_mul_measure
      K.toSubgroup hK (haarProb G))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, measure_univ, ENNReal.toReal_one] at hh
    rw [hh, mul_one]
  · exact MeasurableEmbedding.id

open Filter
open scoped Topology

private theorem pane {a b r : ℝ} (hr : 0 ≤ r) (he : r < b - a) :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧ (∀ x, f x ≠ 0 → x ∈ Set.Ioo a b) ∧ r < ∫ x, f x := by
  let c := (b-a-r)/4
  have hc : 0 < c := by dsimp [c]; linarith
  have he' : r < b - c - (a + c) := by dsimp [c]; linarith
  have h : a ≤ b - c := by linarith
  let f := Window.shade c⁻¹ a (b - c)
  have hn : ∀ x, 0 ≤ f x := Window.shade_nonneg (by positivity) h
  have hs := (Window.shade_rapid c⁻¹ a (b-c)).smooth
  have hu (x) (hx : f x ≠ 0) : x ∈ Set.Ioo a b := by
    simpa using Window.shade_support (by positivity) h hx
  have hf : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => Set.Ioo_subset_Icc_self (hu x hx)) isClosed_Icc)
  refine ⟨f, hn, Window.shade_le_one _ _ _, hs, hf, hu, he'.trans_le ?_⟩
  let I := Set.Icc (a+c) (b-c)
  calc
    _ = ∫ _x in I, (1:ℝ) := by
      simp [I, Real.volume_real_Icc, show a+c ≤ b-c by linarith]
    _ = ∫ x in I, f x := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact (Window.shade_one (by positivity) (by simpa)).symm
    _ ≤ ∫ x, f x := setIntegral_le_integral (hs.continuous.integrable_of_hasCompactSupport hf)
      (Eventually.of_forall hn)

theorem plateau (K : OpenNormalSubgroup G) (g : G) {a b m H : ℝ}
    (hH : 0 ≤ H) (hm : 0 ≤ m) (he : m * K.toSubgroup.index < (b-a)*H) :
    ∃ p : Seam G, p.Solid K g ∧ p.mass = m ∧
      (∀ z, p z ≠ 0 → z.1.toAdd ∈ Set.Ioo a b) ∧ (∀ z, p z ≤ H) := by
  let N : ℝ := K.toSubgroup.index
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hH' : 0 < H := hH.lt_of_ne (by
    rintro rfl; rw [mul_zero] at he; exact (mul_nonneg hm hN).not_gt he)
  obtain ⟨f, fn, fb, fs, fc, fu, fr⟩ := pane (by positivity) ((div_lt_iff₀ hH').mpr he)
  obtain ⟨p, hp, pf⟩ := place K g fn fs fc
  rw [← index_mul_mass K g p hp.mono pf, div_lt_iff₀ hH', mul_assoc, mul_comm _ H,
    mul_comm m] at fr
  have hr : m < H * p.mass := lt_of_mul_lt_mul_left fr hN
  have ph : 0 < p.mass := pos_of_mul_pos_right (hm.trans_lt hr) hH
  have hn := div_nonneg hm ph.le
  refine ⟨_ • p, hp.smul hn, ?_, fun z hz => ?_, fun z => ?_⟩
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ph.ne']
  · have hz' : p z ≠ 0 := right_ne_zero_of_mul hz
    rw [pf z (hp.mono z hz')] at hz'
    exact fu _ hz'
  · have hb : p z ≤ 1 := by
      by_cases hz : p z = 0
      · simp [hz]
      · rw [pf z (hp.mono z hz)]
        apply fb
    exact (mul_le_of_le_one_right hn hb).trans ((div_le_iff₀ ph).mpr hr.le)

theorem plateau_coarse (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {a b m H : ℝ}
    (hH : 0 ≤ H) (hm : 0 ≤ m) (he : m < (b-a)*H) :
    ∃ p : Seam G, p.Solid (coarse G) 1 ∧ p.mass = m ∧
      (∀ z, p z ≠ 0 → z.1.toAdd ∈ Set.Ioo a b) ∧ (∀ z, p z ≤ H) := by
  apply plateau _ _ hH hm
  change m * (⊤ : Subgroup G).index < _
  simpa

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
