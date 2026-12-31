module

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

/-!
# A finite left quantization

This is on the spacetime torus. Phase space `Stage` includes time frequencies,
unlike the beams' `Phase`. We use a total linear extension.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Semi

set_option autoImplicit false

open Torus hiding Slow

private def roof {d : ℕ} : ContDiffBump (0 : X d) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Even cutoff, 1 on the closed unit ball and 0 outside its double. -/
def dome {d : ℕ} : X d → ℝ := roof

lemma dome_one {d : ℕ} {x : X d} (h : ‖x‖ ≤ 1) : dome x = 1 :=
  roof.one_of_mem_closedBall (by simpa [roof] using h)

lemma dome_zero {d : ℕ} {x : X d} (h : 2 ≤ ‖x‖) : dome x = 0 :=
  roof.zero_of_le_dist (by simpa [roof] using h)

lemma dome_neg {d : ℕ} (x : X d) : dome (-x) = dome x := roof.neg x

lemma dome_smooth {d : ℕ} {n : ℕ∞} : ContDiff ℝ n (dome (d := d)) :=
  roof.contDiff

lemma dome_compact {d : ℕ} : HasCompactSupport (dome (d := d)) :=
  roof.hasCompactSupport

/-- Difference cutoff, for dyadic partitions. -/
@[expose] def domeRing {d : ℕ} (x : X d) : ℝ := dome x - dome ((2:ℝ) • x)

lemma domeRing_neg {d : ℕ} (x : X d) : domeRing (-x) = domeRing x := by
  simp [domeRing, dome_neg]

lemma domeRing_loc {d : ℕ} {x : X d} (h : domeRing x ≠ 0) :
    ‖x‖ ∈ Set.Icc (1/2) 2 := by
  have hx : ‖(2:ℝ) • x‖ = 2 * ‖x‖ := by norm_num [norm_smul]
  constructor
  · by_contra! ht
    apply h
    rw [domeRing, dome_one (by linarith), dome_one (by linarith), sub_self]
  · by_contra! ht
    apply h
    rw [domeRing, dome_zero ht.le, dome_zero (by linarith), sub_self]

@[expose] section

abbrev Stage := X 4 × X 4

def grid {d : ℕ} (r : ℝ) : Finset (Z d) :=
  (finite_lat r 0).toFinset

/-- Taking a Fourier coefficient (extended linearly to all functions). -/
def note (k : Z 4) : (X 4 → ℂ) →ₗ[ℝ] ℂ :=
  (Hamel.integral (μ 4)).comp (LinearMap.mulLeft ℝ (wave (-lat k)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Left quantization at wavelength `ε`, input modes restricted to `W`. -/
def op (ε : ℝ) (W : Finset (Z 4)) (a : Stage → E) :
    (X 4 → ℂ) →ₗ[ℝ] (X 4 → E) where
  toFun f x := ∑ k ∈ W, (wave (lat k) x * note k f) • a (x, ε • lat k)
  map_add' := by
    intros; funext
    simp [mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intros; funext
    simp only [RingHom.id_apply, map_smul, Pi.smul_apply, mul_smul_comm, smul_assoc,
      Finset.smul_sum]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Semi
