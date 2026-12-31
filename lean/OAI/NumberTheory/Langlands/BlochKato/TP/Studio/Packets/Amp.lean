module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTrim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Screen
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding

/-!
# Short-cost profiles for amplification

Scalar profiles of mass one and bounded weights, compactly supported up to time
`T+1`, admitting allowances `O(exp(-15T/4))` in both orientations simultaneously.
Compare Synthetic II, amplification; here we directly use truncation of the null
envelope.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Filter

namespace Packets

theorem amp (P : Packets G) :
    ∃ (C : ℝ) (B : ℕ → ℝ), 0 ≤ C ∧ ∀ᶠ T in atTop,
      ∃ p : Seam G, p.Level (coarse G) ∧ 0 ≤ p ∧ p.mass = 1 ∧ p.InBox (T+1) ∧
        (∀ j, p.weight j ≤ B j) ∧
        P.Allows p (C * exp (-15/4*T)) (C * exp (-15/4*T)) := by
  obtain ⟨k, C, hC, H⟩ := P.quantitative (coarse G)
  let f := P.veil
  have hf : 0 < f.mass := by
    refine Seam.mass_pos (lt_of_le_of_ne P.veil_nonneg ?_)
    intro e
    have h := P.veil_bal 1
    change 0 = P.veil at e
    rw [← e, map_zero, Pi.zero_apply] at h
    exact (Real.exp_pos _).not_ge h
  let r := 2 / f.mass
  have hr : 0 ≤ r := by unfold r; positivity
  let D := (Seam.tariff k + 1) * f.weight k
  have hD : 0 ≤ D := mul_nonneg (add_nonneg (Seam.tariff_nonneg _) zero_le_one)
    (f.weight_nonneg k)
  refine ⟨C * r * D, fun j => r * (Seam.tariff j * f.weight j),
    mul_nonneg (mul_nonneg hC hr) hD, ?_⟩
  filter_upwards [f.mass_trim_tendsto.eventually (lt_mem_nhds (half_lt_self hf)),
    eventually_ge_atTop (0 : ℝ)] with T hm hT
  change f.mass / 2 < (f.trim T).mass at hm
  have hm' := lt_trans (half_pos hf) hm
  let a := (f.trim T).mass⁻¹
  have ha := (inv_pos.mpr hm').le
  have har : |a| ≤ r := by
    simpa [abs_of_nonneg ha, r, a] using one_div_le_one_div_of_le (half_pos hf) hm.le
  have hfK : f.Level (coarse G) := P.veil_level
  refine ⟨a • f.trim T, (hfK.trim T).smul a,
    smul_nonneg ha (Seam.trim_nonneg P.veil_nonneg hT), ?_, ?_, fun j => ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hm'.ne']
  · intro z hz
    rw [Seam.smul_apply, mul_ne_zero_iff] at hz
    exact f.trim_box hT z hz.2
  · exact ((f.trim T).weight_smul_le a j).trans
      (mul_le_mul har (f.weight_trim T j) ((f.trim T).weight_nonneg j) hr)
  · let p := f.trim T - f
    have hb := H 1 le_rfl (a • p) (((hfK.trim T).sub hfK).smul a)
    rw [div_one, one_pow, one_mul] at hb
    have hn : a • f.trim T - a • p ∈ P.null := by
      rw [← smul_sub, show f.trim T - p = f by unfold p; abel]
      exact P.null.smul_mem _ P.veil_mem
    have hs : C * (a • p).size (1/4) k ≤ C * r * D * exp (-15/4*T) := by
      have h4 : (1:ℝ)/4 ≤ 4 := by norm_num
      apply le_trans (mul_le_mul_of_nonneg_left ((p.size_smul_le h4 a k).trans
        (mul_le_mul har (f.size_trim_sub T h4 k) (p.size_nonneg h4 k) hr)) hC)
      rw [show (1:ℝ)/4-4 = -15/4 by norm_num]
      exact le_of_eq (by unfold D; ring)
    exact (hb.change hn).mono hs hs

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
