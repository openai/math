module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.SobolevSingularity
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.BesovLorentz
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.PrescribedSingularities
import OAI.Analysis.Fourier.RealSobolev.UniformDistance

/-!
# Joint control of first singularities

The stable singularity hypothesis of Paper V is discharged by Paper IV.
The Hölder exponents reflect the parabolic scaling, with half the time
exponent for the site. The smallness estimate is on the entire ball.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open Set _root_.MeasureTheory
open Analysis.Fourier Analysis.Fourier.RealSobolev Analysis.Fourier.WeightedSobolev
open scoped ContDiff ENNReal

/-- Pass from the parabolic estimate with L∞ data to two Hölder
estimates for the joint dependence on the H³ datum and viscosity. -/
theorem holder_of_event_estimate {K : Set ℝ} {M γ : ℝ} (hm : 0 < M) (hg : 0 < γ) :
    ∃ L > 0, ∀ (x y : H3 × K) (e e' : Event),
      ViscosityControl.EventEstimate M γ x.2 ((physicalIsometry 3 3).symm x.1) e
        y.2 ((physicalIsometry 3 3).symm y.1) e' →
        dist e.1 e'.1 ≤ L * dist x y ^ γ ∧
        dist e.2 e'.2 ≤ L * dist x y ^ (γ / 2) := by
  let A := HartleySpace.toBoundedContinuous (w := .polynomial 3) (E := Space)
  let C := M * (‖A‖ + 1) ^ γ
  have hc : 0 < C := by dsimp [C]; positivity
  refine ⟨max C (Real.sqrt C), hc.trans_le (le_max_left ..), fun x y e e' h => ?_⟩
  have data (a b : H3) :
      ‖A ((physicalIsometry 3 3).symm a) - A ((physicalIsometry 3 3).symm b)‖ ≤
        ‖A‖ * dist a b := by
    simpa only [← dist_eq_norm, NNReal.coe_mk, coe_nnnorm,
      (physicalIsometry 3 3).symm.dist_eq] using
      A.lipschitzWith.dist_le_mul ((physicalIsometry 3 3).symm a) ((physicalIsometry 3 3).symm b)
  have comparison : ‖A ((physicalIsometry 3 3).symm x.1) - A ((physicalIsometry 3 3).symm y.1)‖ +
      |x.2.val - y.2.val| ≤ (‖A‖ + 1) * dist x y := by
    rw [add_mul, one_mul, ← Real.dist_eq]
    exact add_le_add ((data _ _).trans <| mul_le_mul_of_nonneg_left
      (le_max_left ..) (norm_nonneg _)) (le_max_right (dist x.1 y.1) (dist x.2 y.2))
  have bound : |e.1 - e'.1| + ‖e.2 - e'.2‖ ^ 2 ≤ C * dist x y ^ γ := by
    dsimp only [C]
    rw [mul_assoc, ← Real.mul_rpow (by positivity) dist_nonneg]
    exact le_trans h (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) comparison hg.le) hm.le)
  constructor
  · rw [Real.dist_eq]
    exact ((le_add_of_nonneg_right (sq_nonneg _)).trans bound).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · have hs := Real.sqrt_le_sqrt ((le_add_of_nonneg_left (abs_nonneg _)).trans bound)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hc.le, Real.sqrt_eq_rpow
      (dist x y ^ γ), ← Real.rpow_mul dist_nonneg, ← div_eq_mul_one_div] at hs
    rw [dist_eq_norm]
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem mem_sigmaBall {a : Sobolev 3 Space} {r : ℝ} {f : H3}
    (hf : f ∈ h3Ball (physicalIsometry 3 3 a) r) :
    (physicalIsometry 3 3).symm f ∈ ViscosityControl.sigmaBall a r := by
  rw [← (physicalIsometry 3 3).apply_symm_apply f] at hf
  simpa only [ViscosityControl.sigmaBall, mem_ofPred, dist_eq_norm]
    using mem_h3Ball_iff.mp hf

/-- Prescribe the first singular time and site across K, with global evolution across G.
At the center, both the values on F and the finite list of linear observations agree
exactly with the target. The Hölder estimate uses the uniform norm on initial data. -/
theorem prescribe_first_singularities_holder
    {K : Set ℝ} [CompactSpace K] (hne : K.Nonempty) (hpos : K ⊆ Ioi 0)
    (F : Finset K) (target : C(K, Event)) (ht : ∀ ν, 0 < (target ν).1)
    {G : Set ℝ} (hG : IsClosed G) (haway : ∃ g > 0, G ⊆ Ici g) (hd : Disjoint G K)
    {ε : ℝ} (hε : 0 < ε)
    (N : ℕ) (χ : DyadicPartition 3) (h : ℝ≥0∞) (hh : 2 < h) (β : ℝ) (hβ : 0 < β)
    (m : ℕ) (L : C(K, Event) →L[ℝ] (Fin m → ℝ)) :
    ∃ (a : Space → Space) (a₃ : H3), ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      DivergenceFree a ∧ VanishingMoments N a ∧ a₃.1 =ᵐ[volume] a ∧
      ∃ r > 0, ∃ event : H3 → C(K, Event),
        (∀ f ∈ h3Ball a₃ r, χ.HasBesovLorentzBound h f.1 β) ∧
        (∃ M > (0 : ℝ), ∃ γ ∈ Ioc (0 : ℝ) 1,
          ∀ f ∈ h3Ball a₃ r, ∀ g ∈ h3Ball a₃ r, ∀ ν μ : K,
            |(event f ν).1 - (event g μ).1| + ‖(event f ν).2 - (event g μ).2‖ ^ 2 ≤
              M * ((eLpNorm (fun x => f.1 x - g.1 x) ⊤ volume).toReal +
                |ν.val - μ.val|) ^ γ) ∧
        ContinuousOn (fun x : H3 × K => event x.1 x.2) (h3Ball a₃ r ×ˢ univ) ∧
        (∃ C > 0, ∀ f ∈ h3Ball a₃ r, ∀ ν : K, StrongBreakdown ν C f (event f ν)) ∧
        (∀ f ∈ h3Ball a₃ r, ∀ ν : K,
          Real.sqrt |(event f ν).1 - (target ν).1| + ‖(event f ν).2 - (target ν).2‖ < ε) ∧
        (∀ ν ∈ F, event a₃ ν = target ν) ∧ L (event a₃) = L target ∧
        (∀ f ∈ h3Ball a₃ r, ∀ ν ∈ G, GlobalStrongSolution ν f) := by
  obtain ⟨a, ha, ma, r, hr, curve, small, he, herr, hexact, hL, hg⟩ :=
    ViscosityControl.first_singularities K hne hpos F target ht G hG haway hd ε hε
      N (.ofPartition χ) h hh β hβ m L
  let i := physicalIsometry 3 3
  obtain ⟨C, hC, hevent⟩ := he.first
  refine ⟨a, i a, ha.smooth, ha.compact, (divergenceFree_iff _).mpr ha.solenoidal,
    ma, physicalIsometry_ae _, r, hr, fun f => curve (i.symm f),
    ?_, ?_, ?_, ⟨C, hC, ?_⟩,
    fun f hf => herr _ (mem_sigmaBall hf), ?_, ?_, ?_⟩
  · intro f hf
    rw [← i.apply_symm_apply f]
    exact (ViscosityControl.besovBound_iff χ (show 2 ≤ 3 by decide) _ hh.le β).mpr
      (small _ (mem_sigmaBall hf))
  · obtain ⟨M, hm, γ, hγ, est⟩ := he.holder
    refine ⟨M, hm, γ, hγ, ?_⟩
    intro f hf g hg ν μ
    have bound := est _ (mem_sigmaBall hf) _ (mem_sigmaBall hg) ν μ
    have eq : uniformDistance 3 3 f g =
        ‖(i.symm f).toBoundedContinuous - (i.symm g).toBoundedContinuous‖ := by
      simpa only [i, (physicalIsometry 3 3).apply_symm_apply] using
        uniformDistance_isometry (k := 3) (by decide) (i.symm f) (i.symm g)
    unfold ViscosityControl.EventEstimate at bound
    rw [← eq] at bound
    exact bound
  · exact he.continuous.comp (i.symm.continuous.prodMap continuous_id).continuousOn
      (fun x hx => ⟨mem_sigmaBall hx.1, mem_univ _⟩)
  · intro f hf ν
    have h := hevent _ (mem_sigmaBall hf) ν
    have hb : StrongBreakdown ν C (i (i.symm f)) (curve (i.symm f) ν) :=
      strong_breakdown (hpos ν.2) (mem_sigmaBall hf).1 ⟨h.life, h.singular_iff, h.toEnvelope⟩
    rwa [i.apply_symm_apply] at hb
  · simpa only [i.symm_apply_apply] using hexact
  · simpa only [i.symm_apply_apply] using hL
  · intro f hf ν hν
    obtain ⟨g, hgp, hlo⟩ := haway
    rw [← i.apply_symm_apply f]
    exact global_strong_solution (hgp.trans_le (hlo hν)) (mem_sigmaBall hf).1 (hg _ (mem_sigmaBall hf) ν hν)

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
