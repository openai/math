module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.SpatialWeight
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Charging a distant stress concentration to the kernel on the same ball

On a ball far from the observation point, the two inverse-square factors in
the spatial weight need not be comparable pointwise. Their integrals are
comparable. This lets us sum over disjoint balls using the mass of a single
kernel, with no loss for the number of copies of the concentrating flow.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery

open Set
open scoped FastVector


open _root_.MeasureTheory Metric
open scoped Function

namespace DistantBalls

theorem volume_real_ball (c : R3) {R : ℝ} (hR : 0 < R) :
    volume.real (ball c R) = R ^ 3 * (mass / 3) := by
  have dim : Module.finrank ℝ R3 = 3 :=
    (finrank_euclideanSpace (ι := Fin 3)).trans (Fintype.card_fin _)
  rw [Measure.real, Measure.addHaar_ball volume c hR.le, dim, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), mass, Measure.real]
  ring

variable {R S B : ℝ} {c : R3}

/-- A lower bound for the mass of the comparison kernel on a distant ball. -/
theorem lower (hR : 0 < R) (hS : 0 < S) (far : 2 * R ≤ ‖c‖) :
    S / (S + ‖c‖) ^ 4 / 16 * (R ^ 3 * (mass / 3)) ≤ ∫ z in ball c R, density S z := by
  rw [← volume_real_ball c hR, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const (μ := volume) measure_ball_lt_top.ne)
    (integrable_density hS).integrableOn measurableSet_ball ?_
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have le : ‖z‖ ≤ 2 * ‖c‖ := by linarith [norm_le_norm_sub_add z c]
  have pos : 0 < ‖z‖ := by
    rw [norm_sub_rev] at hz
    linarith [norm_le_norm_sub_add c z]
  unfold density
  rw [div_div]
  apply div_le_div_of_nonneg_left hS.le (by positivity)
  calc
    _ ≤ (2 * (S + ‖c‖)) ^ 2 * (2 * (S + ‖c‖)) ^ 2 := by gcongr <;> linarith
    _ = _ := by ring

private theorem charge {z : R3} {a d : ℝ} (hR : 0 < R) (hS : 0 < S) (hB : 0 ≤ B)
    (ha : a ∈ Ioc 0 R) (far : 2 * R ≤ ‖c‖) (hz : ‖c - z‖ < R)
    (pos : 0 < ‖c - z‖) (hd : ‖c - z‖ ≤ d) :
    B * (S / (S + ‖z‖) ^ 4) * (1 + (a / d) ^ 2) ≤
      (256 * B * (S / (S + ‖c‖) ^ 4) * R ^ 3) * density R (c - z) := by
  have le : ‖c‖ ≤ 2 * ‖z‖ := by linarith [norm_le_norm_sub_add c z]
  have flat : S / (S + ‖z‖) ^ 4 ≤ 16 * (S / (S + ‖c‖) ^ 4) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ S * (2 * (S + ‖z‖)) ^ 4 := by gcongr; linarith
      _ = _ := by ring
  have spike : 1 + (a / d) ^ 2 ≤ 16 * R ^ 3 * density R (c - z) := by
    unfold density
    pay [hR, pos, hd, ha.1, ha.2, hz]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left flat hB) spike
    (by positivity) (by positivity)).trans_eq (by ring)

/-- Transfer the integral on one ball to the comparison kernel. -/
theorem compare {a : ℝ} {f d : R3 → ℝ} (hR : 0 < R) (hS : 0 < S) (hB : 0 ≤ B)
    (ha : a ∈ Ioc 0 R) (far : 2 * R ≤ ‖c‖) (hf : Integrable f)
    (h : ∀ z, f z ≤ B * (S / (S + ‖z‖) ^ 4) * (1 + (a / d z) ^ 2))
    (hd : ∀ z ∈ ball c R, ‖c - z‖ ≤ d z) :
    (∫ z in ball c R, f z) ≤ 16384 * B * (∫ z in ball c R, density S z) := by
  let K := 256 * B * (S / (S + ‖c‖) ^ 4) * R ^ 3
  have hK : 0 ≤ K := by unfold K; positivity
  have hi := ((integrable_density hR).comp_sub_left c).const_mul K
  calc
    _ ≤ ∫ z in ball c R, K * density R (c - z) := by
      refine setIntegral_mono_on_ae hf.integrableOn hi.integrableOn measurableSet_ball ?_
      have ne : ∀ᵐ z : R3 ∂volume, z ≠ c := by simp [ae_iff]
      filter_upwards [ne] with z hn hz
      exact (h z).trans (charge hR hS hB ha far (by rwa [mem_ball', dist_eq_norm] at hz)
        (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)) (hd z hz))
    _ ≤ ∫ z, K * density R (c - z) :=
      setIntegral_le_integral hi (.of_forall fun z => mul_nonneg hK (density_nonneg hR.le _))
    _ = K * mass := by rw [integral_const_mul, integral_sub_left_eq_self, integral_density hR]
    _ ≤ _ := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (lower hR hS far) (by positivity))
      unfold K
      pay [hB, hR, hS, mass_pos]

/-- Sum estimates on an arbitrary disjoint family of open balls. -/
theorem union_le {ι : Type*} {balls : ι → Set R3} {f g : R3 → ℝ} {K : ℝ}
    (disj : Pairwise (Disjoint on balls)) (ho : ∀ i, IsOpen (balls i))
    (hne : ∀ i, (balls i).Nonempty) (hf : Integrable f) (hg : Integrable g)
    (ng : ∀ z, 0 ≤ g z) (hK : 0 ≤ K)
    (h : ∀ i, (∫ z in balls i, f z) ≤ K * ∫ z in balls i, g z) :
    (∫ z in ⋃ i, balls i, f z) ≤ K * ∫ z, g z := by
  have := disj.countable_of_isOpen_disjoint ho hne
  have hm i := (ho i).measurableSet
  have a := hasSum_integral_iUnion hm disj hf.integrableOn
  have b := hasSum_integral_iUnion hm disj hg.integrableOn
  exact (hasSum_le h a (b.mul_left K)).trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hg (.of_forall ng)) hK)

end DistantBalls

end OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery
