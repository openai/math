module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GapAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Witness
import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.Pool
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Gap law
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators


open Entangle Score
open scoped Matrix.Norms.Elementwise

private theorem gapLaw {K ν η t δ : ℝ} (hK : 1 ≤ K) (hv : 0 < ν)
    (hsml : Small K ν) (ht : 0 < t)
    (hd : (3+t⁻¹)*δ = t) (he : 3*t ≤ η) (htv : 3*t ≤ ν^2) :
    GapLaw K (ν ^ 2 / 3) η δ := by
  intro S _ C _ _ _ X ι _ c κ e slope hc hb hs hx I _ _ M n F hm T hT hi hw d J s ha hf hj hr
  change (J.point s).toScore = F at hf
  subst F
  let R := len C (bipro X)
  let r (x : Test ι) := price c J s t x + t*R
  let u (ω : Sample I n) : tests ι := ⟨T ω,hT ω⟩
  have nr : 0 < R := hx
  choose k G b hg wit bd gw using fun (x : tests ι) =>
    exists_witness hs hx hc hb J ha hj hm.pos ht x.property (r:=r x)
      (lt_add_of_pos_right _ (by positivity))
  have mean : (𝔼 ω, r (T ω)) ≤ 3*t*R := by
    have ld := hm.nd_le hx
    rw [nd2,Sb.rk_top,div_le_one (by positivity)] at ld
    change dist (J.point s) 0 ≤ √R at ld
    have df := (Real.le_sqrt dist_nonneg nr.le).mp ld

    simp only [r,price,readout_eq_payMap,Finset.expect_add_distrib,Finset.expect_sub_distrib,
      Fintype.expect_const, ← Finset.mul_expect]
    have e : payMap c J s (𝔼 ω, T ω) = 𝔼 ω, payMap c J s (T ω) :=
      map_expect ((payMap c J s).restrictScalars NNRat) _ _
    rw [readout_eq_payMap,e] at hr
    have h1 := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+t⁻¹ by positivity)
    have h2 := mul_le_mul_of_nonneg_left df ht.le
    have h3 := congrArg (· * R) hd
    unfold R at *
    linarith only [hr,h1,h2,h3]
  refine ⟨fun ω => k (u ω), fun ω => G (u ω), fun ω => hg (u ω), ?_,
    anomaly hs hx hm hK hv hsml (fun ω => b (u ω))
      (fun σ ω => congrArg b (Subtype.ext (hi σ ω))) ?_ (fun ω => wit (u ω))⟩
  · exact (Finset.expect_le_expect (fun ω _ => gw (u ω))).trans
      (mean.trans (mul_le_mul_of_nonneg_right he nr.le))
  · simp only [nd2, Sb.rk_top, div_pow, Real.sq_sqrt hx.le, ← Finset.expect_div]
    rw [div_le_iff₀ hx]
    exact (Finset.expect_le_expect (fun ω _ => bd (u ω))).trans
      (mean.trans (mul_le_mul_of_nonneg_right htv nr.le))

theorem gap (K : ℝ) (hK : 1 ≤ K) :
    ∃ α > 0, ∀ η > 0, ∃ δ > 0, GapLaw K α η δ := by
  obtain ⟨ν,hv,h⟩ := exists_small hK
  refine ⟨ν^2/3,by positivity,fun η he => ?_⟩
  let t := min η (ν^2) / 3
  have ht : 0 < t := by unfold t; positivity
  have htv : 3*t ≤ min η (ν^2) := by unfold t; linarith
  exact ⟨t / (3+t⁻¹), by positivity, gapLaw hK hv h ht (mul_div_cancel₀ _ (by positivity))
    (le_min_iff.mp htv).1 (le_min_iff.mp htv).2⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
