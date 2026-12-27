module

public import Mathlib
public import OAI.AlgebraicGeometry.AbelianVariety.TateDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Strong

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.AbelianVariety

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

variable {K : Type} [Field K] [NumberField K]

/-- The Euler product converges to L on the half-plane of absolute convergence,
and L is analytic on the open half-plane Re s > 1 and at s = 1. -/
def IsHasseWeilLFunction (A : Points K) (L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L {s | 1 < s.re ∨ s = 1} ∧
    ∃ D, IsEulerProduct A D ∧ ∀ s : ℂ, 3/2 < s.re →
      HasProd (fun v => D.factor v s) (L s)

open Filter Topology

variable {A : Points K} {L F : ℂ → ℂ}

private theorem eq_on_halfPlane (hA : A.IsAV) (hL : IsHasseWeilLFunction A L)
    (hF : IsHasseWeilLFunction A F) :
    Set.EqOn L F {s | 1 < s.re} := by
  obtain ⟨hl, D, hD, h⟩ := hL
  obtain ⟨hf, D', hD', h'⟩ := hF
  obtain rfl := (strong K A hA).euler.euler.unique
    (isEulerProduct_iff.mp hD) (isEulerProduct_iff.mp hD')
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => hl z (.inl hz)) (fun z hz => hf z (.inl hz))
    (convex_halfSpace_gt Complex.reCLM.isLinear 1).isPreconnected
    (z₀ := 2) (by norm_num) ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : 3/2 < (2:ℂ).re))] with z hz
  exact (h z hz).unique (h' z hz)

theorem eq_near_one (hA : A.IsAV) (hL : IsHasseWeilLFunction A L)
    (hF : IsHasseWeilLFunction A F) : L =ᶠ[𝓝 1] F := by
  apply ((hL.1 1 (.inr rfl)).frequently_eq_iff_eventually_eq (hF.1 1 (.inr rfl))).mp
  intro h
  obtain ⟨ε, hε, hh⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  have hx : 1 < (1 + (ε / 2 : ℝ) : ℂ).re := by simp; linarith
  have hy : (1 + (ε / 2 : ℝ) : ℂ) ∈ Metric.ball 1 ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  exact hh hy (by intro e; rw [e] at hx; simp at hx) (eq_on_halfPlane hA hL hF hx)

theorem exists_with_leading (hA : A.IsAV) (X : Arithmetic A) :
    ∃ L, IsHasseWeilLFunction A L ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
      analyticOrderAt L 1 = A.rank ∧ iteratedDeriv A.rank L 1 / A.rank.factorial = (X.B : ℂ) := by
  have h := strong K A hA
  obtain ⟨D, hD, _⟩ := h.euler.euler
  obtain ⟨L, ha, he, hn, hr, hc⟩ := h.formula X D hD
  exact ⟨L, ⟨ha, D, isEulerProduct_iff.mpr hD, fun s hs => by rw [he s hs]; exact
    (h.euler.converges D hD s hs).2.2⟩, hn, hr, hc⟩

/-- The Hasse–Weil L-function exists and has no zero in Re s > 1. -/
theorem exists_hasseWeilLFunction_and_nonvanishing (A : Points K) (hA : A.IsAV) :
    (∃ L, IsHasseWeilLFunction A L) ∧
      ∀ L, IsHasseWeilLFunction A L → ∀ s : ℂ, 1 < s.re → L s ≠ 0 := by
  obtain ⟨X⟩ := (strong K A hA).data
  obtain ⟨F, hF, hn, _⟩ := exists_with_leading hA X
  refine ⟨⟨F, hF⟩, ?_⟩
  intro L hL s hs
  rw [eq_on_halfPlane hA hL hF hs]
  exact hn s hs

end OAI.AlgebraicGeometry.AbelianVariety

end
