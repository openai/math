module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.ImposedMotion
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Curl
public import OAI.Analysis.Fourier.RealSobolev.CoefficientIsometry
public import OAI.Analysis.Fourier.WeightedSobolev.Product
public import OAI.Analysis.Fourier.WeightedSobolev.LerayProjection

/-!
# The strong vorticity equation in real Fourier coordinates

We prove equivalence for the whole strong solution class, including
the reverse implication needed for uniqueness. At this regularity the
cross product on the right also lies in H².
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public noncomputable section

open Set _root_.MeasureTheory
open Analysis.VectorCalculus Analysis.Fourier.WeightedSobolev Analysis.Fourier.RealSobolev
open scoped Real

theorem vorticity_rhs (B vort : Sobolev 2 R3) (ν : ℝ) :
    let v := Weight.polynomial 0
    (HartleySpace.curl v B + ν • HartleySpace.coordLaplacian v vort).coeff =ᵐ[volume]
      fun ξ => (-(2 * π)) • cross ξ (B.hartleyTransform (-ξ)) -
        (ν * (2 * π * ‖ξ‖) ^ 2) • vort.hartleyTransform ξ := by
  have h₁ : (Weight.polynomial 0).up 1 ≤ .polynomial 2 :=
    Weight.polynomial_mono (show 1 ≤ 2 by decide)
  have h₂ := (vort.hasHart.coordLaplacian (v := .polynomial 0) le_rfl).smul ν
  dsimp only
  rw [coeff_zero_eq]
  filter_upwards [((B.hasHart.curl h₁).add h₂).ae] with ξ h
  rw [h]
  change (-(2 * π)) • cross ξ _ + ν • ((-(2 * π * ‖ξ‖) ^ 2) • _) = _
  simp only [smul_smul, smul_neg, neg_smul, sub_eq_add_neg]

theorem curl_representative (v : Sobolev 3 R3) :
    (HartleySpace.curl (.polynomial 2) v : R3 → R3) = curl v :=
  funext (HartleySpace.curl_apply le_rfl (HartleySpace.contDiff_of_le (k := 1) le_rfl v))

theorem cross_mem_H2 (v : Sobolev 3 R3) (h : Sobolev 2 R3) :
    ∃ B : Sobolev 2 R3, ∀ x, B x = cross (v x + h x) (curl v x) := by
  have hi : 2 ≤ (Weight.polynomial 2).order := le_rfl
  refine ⟨HartleySpace.bilinear (crossCLM ℝ) (HartleySpace.toWeight (.polynomial 2) v + h)
    (HartleySpace.curl (.polynomial 2) v), fun x => ?_⟩
  rw [HartleySpace.bilinear_apply hi, HartleySpace.add_apply hi,
    HartleySpace.coe_toWeight (Weight.polynomial_mono (show 2 ≤ 3 by decide)), curl_representative]
  rfl

theorem strongVorticitySolution_iff {ν T : ℝ} (hT : 0 ≤ T)
    {h u : ℝ → R3 → R3} {v : ℝ → Sobolev 3 R3} {f : Sobolev 3 R3}
    (rep : ∀ t ∈ Icc 0 T, u t = v t)
    (motion : ∀ t ∈ Icc 0 T, ∃ z : Sobolev 2 R3, h t = z) :
    IsStrongVorticitySolution ν T h f u ↔ SobolevSolution.CurlSolves ν 1 h f T v := by
  have trace (t) (ht : t ∈ Icc 0 T) (x) : coordDivergence (v t) x =
      LinearMap.trace ℝ R3 (fderiv ℝ (u t) x).toLinearMap := by
    rw [rep t ht, coordDivergence_eq_trace]
  have e₀ := rep 0 ⟨le_rfl, hT⟩
  have e₃ := continuousOn_coefficients_iff v (f := u) (I := Icc 0 T)
    (fun t ht => rep t ht ▸ hasWeightedCoefficients _)
  have e₁ := contDiffOn_coefficients_iff (fun t => HartleySpace.toWeight (.polynomial 1) (v t))
    (f := u) (I := Icc 0 T) (n := 1) (fun t ht => rep t ht ▸
      hasWeightedCoefficients_of_le (v t) (Weight.polynomial_mono (show 1 ≤ 3 by decide)))
  let vort := fun t => HartleySpace.curl (.polynomial 2) (v t)
  let w := fun t => HartleySpace.toWeight (.polynomial 0) (vort t)
  have curl_at (t) (ht : t ∈ Icc 0 T) : (vort t : R3 → R3) = curl (u t) := by
    rw [rep t ht]
    exact curl_representative _
  have zeroth t : (w t).coeff = (vort t).hartleyTransform := coeff_toWeight_zero _
  have ev (t) (ht : t ∈ Icc 0 T) : HasWeightedCoefficients 0 0 1 (curl (u t)) (w t).coeff := by
    rw [← curl_at t ht, zeroth]
    exact hasUnweightedCoefficients _
  constructor
  · intro sol
    refine ⟨HartleySpace.ext (congrFun (e₀.symm.trans sol.init)), e₃.mp sol.continuous,
      e₁.mp sol.c1, fun t ht x => (trace t ht x).trans (sol.divergence t ht x), ?_⟩
    dsimp only
    intro t ht
    obtain ⟨z, he⟩ := motion t ht
    obtain ⟨B, hb⟩ := cross_mem_H2 (v t) z
    have eB : (fun x => cross (u t x + h t x) (curl (u t) x)) = B := by
      rw [rep t ht, he]
      exact (funext hb).symm
    refine ⟨congrFun (curl_representative (v t)), B, ?_, ?_⟩
    · simpa only [one_smul, curl_representative, he] using hb
    obtain ⟨q, hq, eq⟩ := sol.equation
    have ew := fun s hs => (hq s hs).unique (ev s hs)
    obtain ⟨r, y, rq, deriv, rhs⟩ := eq t ht
    rw [eB] at rq
    rw [rq.unique (hasUnweightedCoefficients _), ew t ht, zeroth] at rhs
    have ey := Lp.ext (Filter.EventuallyEq.trans rhs (vorticity_rhs B (vort t) ν).symm)
    rw [ey] at deriv
    exact (hasDerivWithinAt_coeff_iff w).mp
      (deriv.congr_of_mem (fun s hs => (ew s hs).symm) ht)
  · intro sol
    refine ⟨?_, ?_, e₃.mpr sol.continuous, e₁.mpr sol.c1,
      fun t ht x => (trace t ht x).symm.trans (sol.div t ht x),
      fun t => (w t).coeff, ev, ?_⟩
    · rw [e₀, sol.init]
    · exact fun t ht => rep t ht ▸ HartleySpace.continuous (show 2 ≤ 3 by decide) _
    intro t ht
    obtain ⟨_, B, eB, d⟩ := sol.equation t ht
    refine ⟨B.hartleyTransform, _, ?_, (hasDerivWithinAt_coeff_iff w).mpr d, ?_⟩
    · rw [show (fun x => cross (u t x + h t x) (curl (u t) x)) = B by
        rw [rep t ht, ← curl_representative (v t)]
        exact funext fun x => by rw [eB x, one_smul]]
      exact hasUnweightedCoefficients _
    · simp only [zeroth]
      exact vorticity_rhs B _ _

theorem IsStrongVorticitySolution.exists_curlSolves {ν T : ℝ} {h u : ℝ → R3 → R3}
    {f : Sobolev 3 R3} (sol : IsStrongVorticitySolution ν T h f u) (hT : 0 ≤ T)
    (motion : ∀ t ∈ Icc 0 T, ∃ z : Sobolev 2 R3, h t = z) :
    ∃ v, (∀ t ∈ Icc 0 T, u t = (v t : Sobolev 3 R3)) ∧
      SobolevSolution.CurlSolves ν 1 h f T v := by
  obtain ⟨q, _, hq⟩ := sol.continuous
  let v := fun t => (⟨q t⟩ : Sobolev 3 R3)
  have rep : ∀ t ∈ Icc 0 T, u t = v t := fun t ht =>
    HasWeightedCoefficients.eq_physical (v := v t) (hq t ht) (sol.representative t ht)
      (show 2 ≤ 3 by decide)
  exact ⟨v, rep, (strongVorticitySolution_iff hT rep motion).mp sol⟩

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
