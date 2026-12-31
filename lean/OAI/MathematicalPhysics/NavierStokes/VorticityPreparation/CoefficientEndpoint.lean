module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.Statement
public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.VorticityEquation
public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.PreparationMap

/-!
# Physical endpoint of a preparation experiment
-/

namespace OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion

public section

open WholeSpace Analysis.VectorCalculus Set _root_.MeasureTheory
open Analysis.Fourier.WeightedSobolev Analysis.Fourier.RealSobolev
open scoped Real ContDiff

theorem Reaches.coefficients {w : Weight} {ν T : ℝ} {h f} {v : HartleySpace w R3}
    (r : Reaches ν h f T v) (hT : 0 ≤ T)
    (motion : ∀ t ∈ Icc 0 T, ∃ z : Sobolev 2 R3, h t = z) :
    ∃ u, IsVorticityEndpoint ν T h f u ∧
      HasWeightedCoefficients w.order w.rho w.sigma (u T) v.coeff := by
  obtain ⟨g, rfl, u, sol, smooth, classical, hit, unique⟩ := r
  have reg (t) (ht : t ∈ Icc 0 T) : ContDiff ℝ 2 (curl (u t)) := by
    have hu : ContDiff ℝ ∞ (u t) := contDiffOn_univ.mp
      (smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨ht, mem_univ x⟩))
    exact contDiff_curl hu (by simp)
  refine ⟨fun t => u t, ⟨?_, smooth, ?_, ?_⟩, ?_⟩
  · exact (strongVorticitySolution_iff hT (fun _ _ => rfl) motion).mpr sol
  · intro t ht x
    rw [← coordLaplacian_eq_laplacian ((reg t ht).contDiffAt)]
    exact classical t ht x
  · intro z hz
    obtain ⟨v, rep, hv⟩ := hz.exists_curlSolves hT motion
    intro t ht
    rw [rep t ht, unique v hv ht]
  · change HasWeightedCoefficients w.order w.rho w.sigma (u T) v.coeff
    rw [funext hit]
    exact hasWeightedCoefficients _

theorem target_coeff (w : Weight) (p : HartleySpace (w.up 1) R3) :
    ∀ᵐ ξ ∂volume, (target w p).coeff ξ =
      (Real.sqrt (1 + (2 * π * ‖ξ‖) ^ 2))⁻¹ •
        (p.coeff ξ - (inner ℝ ξ (p.coeff ξ) / ‖ξ‖ ^ 2) • ξ) := by
  have proj (ξ z : R3) :
      leraySymbol ℝ ξ z = z - (inner ℝ ξ z / ‖ξ‖ ^ 2) • ξ := by
    simp only [leraySymbol_apply, ofRealVec_real, dot_eq_inner, div_eq_inv_mul, smul_smul]
    rfl
  have output := HartleySpace.hart_iff_coeff.mp (p.hasHart.leray.toWeight (w.le_up 1))
  filter_upwards [output, HartleySpace.hart_iff_coeff.mp p.hasHart] with ξ e ep
  refine e.trans ?_
  rw [← proj, ep, map_smul, Weight.up_apply, Weight.polynomial_apply, pow_one,
    smul_smul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

variable {w : Weight} {Z : Submodule ℝ (HartleySpace (w.up 1) R3)}
  {Z' : Submodule ℝ (Field 3 3)} {l : ℕ} {ε : ℝ} {L : Z →L[ℝ] Sobolev l R3}

theorem IsSeed.exists_localizedSeed {U : Set R3} (h : IsSeed U ε L)
    (i : Z' ≃ₗᵢ[ℝ] Z) :
    ∃ L', IsLocalizedSeed U l ε L' ∧ ∀ p, L' p = (L (i p) : R3 → R3) := by
  obtain ⟨F, fin, eq⟩ := h.finite_rank
  let L' := F.comp i.toLinearMap
  have ran : LinearMap.range L' = LinearMap.range F := by
    rw [show L' = F.comp i.toLinearMap from rfl, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr i.surjective, Submodule.map_top]
  have e (p) : L' p = (L (i p) : R3 → R3) := funext (eq (i p))
  refine ⟨L', ⟨ran.symm ▸ fin, ?_, ?_, ?_, ?_⟩, e⟩
  · intro p
    rw [e]
    exact h.smooth _
  · intro p
    rw [e]
    exact ⟨h.compact _, h.support _⟩
  · intro p x
    rw [e, ← coordDivergence_eq_trace, h.div]
    rfl
  · let j := HartleySpace.coeffLIE (𝕜 := ℝ) (w := .polynomial l) (E := R3)
    let B := j.toLinearIsometry.toContinuousLinearMap.comp
      (L.comp i.toLinearIsometry.toContinuousLinearMap)
    have small : ‖B‖ ≤ ‖L‖ := by
      apply ContinuousLinearMap.opNorm_le_bound B (norm_nonneg L)
      intro p
      change ‖j (L (i p))‖ ≤ _
      simpa only [i.norm_map, j.norm_map] using L.le_opNorm (i p)
    refine ⟨B, small.trans_lt h.small, fun p => ?_⟩
    rw [e]
    exact hasWeightedCoefficients (L (i p))

theorem Success.exists_preparationMap {J : ℕ} {a b T M : ℝ} {F} (s : Success a b T M J ε F L)
    (hT : 0 ≤ T) (motion : ∀ t ∈ Icc 0 T, ∃ z : Sobolev 2 R3, F.velocity t = z)
    (i : Z' ≃ₗᵢ[ℝ] Z) (hi : ∀ p : Z', (i p).val.coeff = p.val)
    {L' : Z' →ₗ[ℝ] (R3 → R3)} (e : ∀ p, L' p = (L (i p) : R3 → R3))
    {ν : ℝ} (hν : ν ∈ Icc a b) :
    ∃ A, IsPreparationMap w.order J w.rho w.sigma ν T M ε F.velocity L' A := by
  obtain ⟨A, endpoint, smooth, error⟩ := s ν hν
  let j := HartleySpace.coeffLIE (𝕜 := ℝ) (w := w) (E := R3)
  let P := j.toLinearIsometry.toContinuousLinearMap.comp <|
    (target w).comp (Z.subtypeL.comp i.toLinearIsometry.toContinuousLinearMap)
  have inside {p} (h : ‖p‖ ≤ M) : ‖i p‖ < M + 1 :=
    (i.norm_map _).trans_lt (h.trans_lt (lt_add_one M))
  refine ⟨j ∘ A ∘ i, ?_, ?_, P, ?_, ?_⟩
  · intro p hp
    rw [e]
    exact (endpoint _ (inside hp)).coefficients hT motion
  · exact fun p hp =>
      j.contDiff.contDiffAt.comp _ ((smooth _ (inside hp)).comp _ i.contDiff.contDiffAt)
  · intro p
    rw [← hi]
    exact target_coeff _ _
  · let err := fun p : Z => A p - target w p.val
    have change_of_coordinates : (fun q => (j ∘ A ∘ i) q - P q) = j ∘ err ∘ i := by
      exact funext fun p => (map_sub j (A (i p)) (target w (i p).val)).symm
    intro p hp k hk
    rw [change_of_coordinates, j.norm_iteratedFDeriv_comp_left, i.norm_iteratedFDeriv_comp_right]
    exact error (i p) ((i.norm_map _).trans_le hp) k hk

end

end OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion
