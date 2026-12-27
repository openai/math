module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Phase
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Phase equidistribution, by Stone–Weierstrass
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

private def dev (a L : ℝ) : C(Ω,ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∫ y in a..a+L, f (phase y)) - L * (∫ w, f w ∂μ)
  map_add' f g := by
    simp only [ContinuousMap.add_apply]
    rw [intervalIntegral.integral_add, integral_add]
    · ring
    · exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (f.continuous.comp continuous_phase).intervalIntegrable _ _
    · exact (g.continuous.comp continuous_phase).intervalIntegrable _ _
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, integral_const_mul]
    ring

private def charMap (t : ℝ) : C(Ω,ℂ) := ⟨coord t, continuous_coord t⟩

private lemma dev_char (t : ℝ) : ∃ C, ∀ a L, ‖dev a L (charMap t)‖ ≤ C := by
  use 2 / ‖(t:ℂ) * Complex.I‖
  intro a L
  change ‖(∫ y in a..a+L, coord t (phase y)) - L * (∫ w, coord t w ∂μ)‖ ≤ _
  by_cases ht : t = 0
  · subst t; simp
  rw [integral_coord, _root_.ite_eq_right ht, mul_zero, sub_zero]
  simp_rw [coord_phase]
  rw [integral_exp_mul_complex (by simp [ht]), norm_div, ← coord_phase, ← coord_phase]
  gcongr
  exact (norm_sub_le ..).trans (by simp; norm_num)

private lemma dev_poly {f : C(Ω,ℂ)} (hf : f ∈ StarAlgebra.adjoin ℂ (Set.range charMap)) :
    ∃ C, ∀ a L, ‖dev a L f‖ ≤ C := by
  change f ∈ (StarAlgebra.adjoin ℂ (Set.range charMap)).toSubalgebra.toSubmodule at hf
  rw [StarAlgebra.adjoin_eq_span] at hf
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨C,h⟩ := ih
    obtain ⟨D,k⟩ := jh
    exact ⟨C+D, fun a L => by rw [map_add]; exact (norm_add_le ..).trans (add_le_add (h ..) (k ..))⟩
  | smul c _ _ ih =>
    obtain ⟨C,h⟩ := ih
    exact ⟨‖c‖ * C, fun a L => by rw [map_smul, norm_smul]; gcongr; apply h⟩
  | mem g hg =>
    suffices ∃ t, charMap t = g by
      obtain ⟨t,rfl⟩ := this
      exact dev_char t
    induction hg using Submonoid.closure_induction with
    | one => exact ⟨0, ContinuousMap.ext coord_zero⟩
    | mul _ _ _ _ ih jh =>
      obtain ⟨s,rfl⟩ := ih
      obtain ⟨t,rfl⟩ := jh
      exact ⟨s+t, ContinuousMap.ext (coord_add s t)⟩
    | mem w h =>
      rcases h with h|h
      · exact h
      · obtain ⟨t,eq⟩ := h
        rw [← star_star w, ← eq]
        exact ⟨-t, ContinuousMap.ext (coord_neg t)⟩

private lemma dev_le (f : C(Ω,ℂ)) (a : ℝ) {L : ℝ} (hL : 0 < L) : ‖dev a L f‖ ≤ 2*‖f‖*L := by
  refine (norm_sub_le ..).trans ?_
  rw [two_mul, add_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  apply add_le_add
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y _ => f.norm_coe_le_norm (phase y))).trans ?_
    simp [abs_of_pos hL]
  · rw [mul_comm]
    gcongr
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall f.norm_coe_le_norm)

/-- Phase equidistribution, uniformly over translates. -/
lemma phase_law {f : Ω → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ a : ℝ,
      |(∫ y in a..a+L, f (phase y)) - L * ∫ w, f w ∂μ| < ε * L := by
  let g : C(Ω,ℂ) := ⟨fun w => f w, by fun_prop⟩
  let A := StarAlgebra.adjoin ℂ (Set.range charMap)
  have hg : g ∈ closure (A : Set C(Ω,ℂ)) := by
    have sep : A.SeparatesPoints := by
      intro x y h
      obtain ⟨t,ht⟩ : ∃ t, coord t x ≠ coord t y := by
        by_contra! r
        exact h (phase_ext r)
      exact ⟨coord t, ⟨charMap t, StarAlgebra.subset_adjoin ℂ _ ⟨t,rfl⟩, rfl⟩, ht⟩
    change g ∈ A.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
    trivial
  obtain ⟨p,hp,hgp⟩ := Metric.mem_closure_iff.mp hg (ε/4) (by positivity)
  obtain ⟨C,hC⟩ := dev_poly hp
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (2*C / ε)] with L hL h a
  suffices ‖dev a L g‖ < ε * L by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
        ← intervalIntegral.integral_ofReal, ← integral_complex_ofReal]
    exact this
  rw [← sub_add_cancel g p, map_add]
  refine (norm_add_le ..).trans_lt ((add_le_add (dev_le _ a hL) (hC a L)).trans_lt ?_)
  rw [dist_eq_norm] at hgp
  nlinarith [(div_lt_iff₀ hε).mp h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
