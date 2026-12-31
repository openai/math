module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFloquetDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.ContourAux -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spectral cut by a circle

API for `outerProj` (spectral projection) and `outerInv` (inverse there).
The power estimates are a dynamical way to describe these. `LeftGap`
extends the `CircleGap` case to allow spectrum on the bounding circle
(the projection onto the outer part includes that circle).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Filter
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {A : E →L[ℂ] E} {B : F →L[ℂ] F} {r : ℝ}

/-- Spectrum has a left gap at radius r, allowing spectrum on the circle. -/
structure LeftGap (A : E →L[ℂ] E) (r : ℝ) : Prop where
  pos : 0 < r
  gap : ∀ᶠ s in 𝓝[<] r, CircleGap A s

open Spectral -- internal

theorem CircleGap.eventually (h : CircleGap A r) : ∀ᶠ s in 𝓝 r, CircleGap A s := /-impl-/ by
  exact gap_open h

theorem CircleGap.left (h : CircleGap A r) : LeftGap A r := /-impl-/ by
  exact ⟨h.pos, h.eventually.filter_mono nhdsWithin_le_nhds⟩

theorem LeftGap.eventually_outerProj (h : LeftGap A r) :
    ∀ᶠ s in 𝓝[<] r, outerProj A s = outerProj A r := /-impl-/ by
  filter_upwards [negLim_ev h.gap] with s hs
  exact congrFun ((negLim_eq hs.1).trans hs.2.2.symm) 0

namespace CircleGap

theorem outerProj_eq (h : CircleGap A r) :
    outerProj A r =
      1 - ((2 * Real.pi * Complex.I : ℂ)⁻¹) • circleIntegral (resolvent A) 0 r := /-impl-/ by
  change negLim A r 0 = _
  rw [negLim_eq h]
  simp only [raw, ↓reduceIte, coef, Nat.cast_zero, neg_zero, zpow_zero, one_smul]

theorem norm_pow_mul_one_sub (h : CircleGap A r) {C : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖resolvent A z‖ ≤ C) (n : ℕ) :
    ‖A ^ n * (1 - outerProj A r)‖ ≤ C * r ^ (n + 1) := /-impl-/ by
  have e : outerProj A r = raw A r 0 := congrFun (negLim_eq h) 0
  rw [e]
  exact pos_bound h hb n

theorem norm_outerInv_pow (h : CircleGap A r) {C : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖resolvent A z‖ ≤ C) (n : ℕ) :
    ‖outerInv A r ^ (n + 1)‖ ≤ C * r⁻¹ ^ n := /-impl-/ by
  change ‖negLim A r 1 ^ (n + 1)‖ ≤ _
  rw [(cut h.left.gap).pow_eq, negLim_eq h]
  exact neg_bound h hb n

end CircleGap

namespace LeftGap

theorem idempotent (h : LeftGap A r) : outerProj A r * outerProj A r = outerProj A r := /-impl-/ by
  exact (cut h.gap).mul_left 0

theorem commute (h : LeftGap A r) : Commute A (outerProj A r) := /-impl-/ by
  exact (cut h.gap).comm 0

theorem mul_outerInv (h : LeftGap A r) : A * outerInv A r = outerProj A r := /-impl-/ by
  exact (cut h.gap).step 0

theorem outerInv_mul (h : LeftGap A r) : outerInv A r * A = outerProj A r := /-impl-/ by
  exact ((cut h.gap).comm 1).eq.symm.trans h.mul_outerInv

theorem outerInv_proj (h : LeftGap A r) : outerInv A r * outerProj A r = outerInv A r := /-impl-/ by
  exact (cut h.gap).mul_right 1

theorem proj_outerInv (h : LeftGap A r) : outerProj A r * outerInv A r = outerInv A r := /-impl-/ by
  exact (cut h.gap).mul_left 1

theorem pow_inner_bound (h : LeftGap A r) :
    ∃ (q C : ℝ), 0 < q ∧ q < r ∧ 0 < C ∧
      ∀ n : ℕ, ‖A ^ n * (1 - outerProj A r)‖ ≤ C * q ^ n := /-impl-/ by
  exact (cut h.gap).innerEst

theorem pow_outerInv_bound (h : LeftGap A r) {q : ℝ} (hq : r⁻¹ < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖outerInv A r ^ n‖ ≤ C * q ^ n := /-impl-/ by
  have hc := cut h.gap
  obtain ⟨C, hC, hb⟩ := hc.outerEst q hq
  refine ⟨max ‖(1 : E →L[ℂ] E)‖ C, hC.trans_le (le_max_right _ _), ?_⟩
  rintro (_ | n)
  · rw [pow_zero, pow_zero, mul_one]; exact le_max_left _ _
  · change ‖negLim A r 1 ^ (n + 1)‖ ≤ _
    rw [hc.pow_eq]
    have hq' := (inv_pos.mpr h.pos).trans hq
    exact (hb _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos hq' _).le)

theorem intertwine (h : LeftGap A r) (h' : LeftGap B r)
    (L : E →L[ℂ] F) (hL : L.comp A = B.comp L) :
    L.comp (outerProj A r) = (outerProj B r).comp L := /-impl-/ by
  exact ContinuousLinearMap.ext fun x =>
    ((cut h.gap).intertwine (cut h'.gap) L (DFunLike.congr_fun hL.symm) 0 x).symm

theorem intertwine_outerInv (h : LeftGap A r) (h' : LeftGap B r)
    (L : E →L[ℂ] F) (hL : L.comp A = B.comp L) :
    L.comp (outerInv A r) = (outerInv B r).comp L := /-impl-/ by
  exact ContinuousLinearMap.ext fun x =>
    ((cut h.gap).intertwine (cut h'.gap) L (DFunLike.congr_fun hL.symm) 1 x).symm

theorem conj (h : LeftGap A r) (R : Reality E) (hA : ∀ x, A (R.conj x) = R.conj (A x)) (x : E) :
    outerProj A r (R.conj x) = R.conj (outerProj A r x) := /-impl-/ by
  exact (cut h.gap).intertwine (cut h.gap) R.conj hA 0 x

theorem conj_outerInv (h : LeftGap A r) (R : Reality E) (hA : ∀ x, A (R.conj x) = R.conj (A x))
    (x : E) : outerInv A r (R.conj x) = R.conj (outerInv A r x) := /-impl-/ by
  exact (cut h.gap).intertwine (cut h.gap) R.conj hA 1 x

end LeftGap

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
