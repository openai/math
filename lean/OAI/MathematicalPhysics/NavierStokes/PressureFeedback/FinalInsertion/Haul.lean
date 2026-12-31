module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Child
import OAI.Analysis.AsymptoticField.Ratio
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Submotion prices through a stroke

Helper for RR and the K geometry. Inserting a rank-one slip costs
only the variation-of-constants **first iterate**, exactly, for the
two-point fundamental matrices in physical axes.

`Haul.Afford` prices submotions with optional path weights. Use on
each of a few regimes. Does not require the terminal aperture
or a norm bound for the individual slip primitive.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion.Haul

open Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

/-- Two-point submotion of the path of paint deformation matrices. -/
def arc (F : 𝓡 → AsymptoticMatrix3) (s t : 𝓡) : AsymptoticMatrix3 :=
  F t * (F s)⁻¹

/-- Increment of physical velocity gradient across a slip. -/
def kick (p : Stroke) (t : 𝓡) : AsymptoticMatrix3 :=
  vecMulVec (p.N t) (p.K t)

/-- A two-point estimate across J, in both time directions (thus also for
inverse transpose submotions); ratio always taken forwards.
No regularity of the weight is required. -/
def Afford (J : Set 𝓡) (W : 𝓡 → ℝ) (c : ℝ) (F : 𝓡 → AsymptoticMatrix3) : Prop :=
  ∀ s ∈ J, ∀ t ∈ J,
    ‖arc F s t‖ ≤ c * (W (max s t) / W (min s t))

variable {p : Stroke} {D : Set 𝓡} {a s t : 𝓡}

/-- Exact change of the two-point submotion; only the difference of
slips matters. Compare also with movements along small time arcs. -/
theorem child_relative (hp : p.Good D) (ha : a ∈ D) (hs : s ∈ D) (t) :
    p.child a t * (p.child a s)⁻¹ =
      p.F t * (p.F s)⁻¹ + vecMulVec (p.F t *ᵥ (p.l a t - p.l a s)) (p.K s) := by
  have factor : p.child a t =
      p.F t * (p.F s)⁻¹ * p.child a s +
        p.F t * vecMulVec (p.l a t - p.l a s) p.k := by
    rw [Stroke.child, Stroke.child, ← Matrix.mul_assoc,
      Matrix.mul_assoc (p.F t) _ (p.F s), inv_mul_of_det_one (hp.det _ hs), mul_one,
      ← Matrix.mul_add, Stroke.H, Stroke.H, sub_vecMulVec, add_assoc, add_sub_cancel]
  rw [factor, Matrix.add_mul, Matrix.mul_assoc (p.F t * (p.F s)⁻¹),
    mul_inv_of_det_one (hp.child_det ha hs), mul_one, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose, hp.child_K ha hs]

/-- Submotion upgrade along a single segment of the clock, in either
direction. This version can use the cost of the transported kick itself. -/
theorem segment (hp : p.Good D) (ha : a ∈ D) (hs : s ∈ D) (ht : t ∈ D)
    {C : ℝ} (h : ∀ r ∈ uIcc s t, ‖arc p.F r t * kick p r * arc p.F s r‖ ≤ C) :
    ‖arc (p.child a) s t - arc p.F s t‖ ≤ ‖t - s‖ * C := by
  have sub := hp.ord.uIcc_subset hs ht
  have n := hp.nreg.ni.mono sub
  let L : AsymptoticVector3 →L[𝓡] AsymptoticMatrix3 :=
    (((vecMulVecBilin 𝓡 𝓡).flip (p.K s)).comp (p.F t).mulVecLin).toContinuousLinearMap
  unfold arc
  rw [child_relative hp ha hs, add_sub_cancel_left, Stroke.l, Stroke.l,
    ← intervalIntegral_add_adjacent
      (hp.nreg.ni.mono (hp.ord.uIcc_subset ha hs)) n, add_sub_cancel_left]
  refine le_trans (congrArg norm (intervalIntegral_clm n L)).ge ?_
  refine norm_intervalIntegral_le (n.clm L) fun r hr => ?_
  specialize h r hr
  rw [kick, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose] at h
  unfold Stroke.N Stroke.K arc at h
  rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, ← Matrix.mul_assoc (p.F r)⁻¹,
    Matrix.mul_assoc (p.F t), inv_mul_of_det_one (hp.det _ (sub hr)), mul_one, one_mul] at h
  exact h

variable {J : Set 𝓡} {W : 𝓡 → ℝ} {c : ℝ}

variable {F G : 𝓡 → AsymptoticMatrix3}

lemma Afford.restrict (h : Afford J W c F) {J'} (hj : J' ⊆ J) :
    Afford J' W c F :=
  fun _ hs _ ht => h _ (hj hs) _ (hj ht)

lemma Afford.congr (h : Afford J W c F) (eq : EqOn F G J) :
    Afford J W c G := by
  intro s hs t ht
  rw [arc, ← eq hs, ← eq ht]
  exact h s hs t ht

lemma propagate {A B : AsymptoticMatrix3} (h : B.det = 1) {d : ℝ} (e : ‖A * B⁻¹‖ ≤ d) :
    ‖A‖ ≤ d * ‖B‖ := by
  rw [← nonsing_inv_mul_cancel_right B A (h.symm ▸ isUnit_one)]
  exact norm_matMul_le_of_le e le_rfl

/-- Add one stroke. Use on a single regime J inside D. Needs just gradient
increment, i.e. the physical rank-one slip fee. -/
theorem Afford.step (h : Afford J W c p.F)
    (hp : p.Good D) (ha : a ∈ D)
    (hJD : J ⊆ D) (ho : J.OrdConnected)
    (hspan : ∀ s ∈ J, ∀ t ∈ J, ‖t - s‖ ≤ 1)
    (hW : ∀ t ∈ J, 0 < W t)
    {e c' : ℝ} (hk : ∀ t ∈ J, ‖kick p t‖ ≤ e)
    (hold : c ≤ c') (hpays : c * c * e ≤ c') :
    Afford J W c' (p.child a) := by
  intro s hs t ht
  have ww : 0 ≤ W (max s t) / W (min s t) :=
    div_nonneg (hW _ (max_rec' (· ∈ J) hs ht)).le (hW _ (min_rec' (· ∈ J) hs ht)).le
  have base := (h s hs t ht).trans (mul_le_mul_of_nonneg_right hold ww)
  have nn := (norm_nonneg _).trans base
  refine um_stay base ?_
  refine (segment hp ha (hJD hs) (hJD ht) ?_).trans
    (mul_le_of_le_one_left nn (hspan s hs t ht))
  intro r hr'
  have hr := ho.uIcc_subset hs ht hr'
  refine (norm_matMul_le_of_le
    (norm_matMul_le_of_le (h r hr t ht) (hk _ hr)) (h s hs r hr)).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hpays ww))
  rw [← ratio_chain W hr' (hW _ hr).ne']
  ring

end PressureFeedback.FinalInsertion.Haul

end

end OAI.MathematicalPhysics.NavierStokes
