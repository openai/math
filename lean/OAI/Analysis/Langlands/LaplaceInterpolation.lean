module

public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.Analysis.Langlands.LaplaceDecay
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Interpolation at finite sets by Laplace transforms
-/

public section

open Complex MeasureTheory Set
open scoped Topology ContDiff

namespace OAI.Analysis.Langlands

lemma exists_laplace_eq {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty) (z c : ℂ) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧ laplace f z = c := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let φ : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let g : ℝ → ℂ := ofReal ∘ (φ.normed volume)
  have hd : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have hg : ContDiff ℝ ∞ g := ofRealCLM.contDiff.comp hd
  have hc : HasCompactSupport g :=
    φ.hasCompactSupport_normed.comp_left ofReal_zero
  have hgs : tsupport g ⊆ U := by
    refine (tsupport_comp_subset ofReal_zero (φ.normed volume)).trans ?_
    rw [φ.tsupport_normed_eq]
    exact hs
  refine ⟨fun t ↦ exp (-(z*t)) * (c * g t), ?_, ?_, ?_, ?_⟩
  · have hd₁ : ContDiff ℝ ∞ (fun t : ℝ ↦ z * t) :=
      contDiff_const.mul ofRealCLM.contDiff
    exact hd₁.neg.cexp.mul (contDiff_const.mul hg)
  · exact hc.mul_left.mul_left
  · exact tsupport_mul_subset_right.trans (tsupport_mul_subset_right.trans hgs)
  simp [laplace, exp_neg, g, integral_const_mul, integral_complex_ofReal, φ.integral_normed]

lemma exists_laplace_interpolate {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty)
    (s : Finset ℂ) (w : ℂ → ℂ) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ z ∈ s, laplace f z = w z := by
  induction s using Finset.induction_on generalizing w with
  | empty => exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨f,hf,hfc,hfs,he⟩ := exists_laplace_eq ho hne a (w a)
    obtain ⟨g,hg,hgc,hgs,hi⟩ := ih (fun z ↦ (w z - laplace f z) / (a-z))
    obtain ⟨hd,hd'⟩ := contDiff_infty_iff_deriv.mp hg
    have h₁ := (contDiff_const (c := a)).mul hg
    have h₂ : HasCompactSupport (fun t ↦ a * g t) := hgc.mul_left
    refine ⟨fun t ↦ f t + (a * g t + deriv g t), hf.add (h₁.add hd'),
      hfc.add (h₂.add hgc.deriv), ?_, fun z hz ↦ ?_⟩
    · exact (tsupport_add ..).trans <| union_subset hfs ((tsupport_add ..).trans
        (union_subset (tsupport_mul_subset_right.trans hgs) (tsupport_deriv_subset.trans hgs)))
    · have fi := laplaceIntegrable_of_compact hf.continuous hfc z
      have gi := laplaceIntegrable_of_compact hg.continuous hgc z
      have ai := laplaceIntegrable_of_compact h₁.continuous h₂ z
      have di := laplaceIntegrable_of_compact hd'.continuous hgc.deriv z
      rw [laplace_add fi (ai.add di), laplace_add ai di, laplace_deriv hd gi di,
        smul_eq_mul, laplace_const_mul, ← add_mul, ← sub_eq_add_neg]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp [he]
      · rw [hi z hz, mul_div_cancel₀ _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz ha).symm)]
        ring

end OAI.Analysis.Langlands
