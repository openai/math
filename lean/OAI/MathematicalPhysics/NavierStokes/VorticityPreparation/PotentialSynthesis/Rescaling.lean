module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Pulse
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Algebra
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Score
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.VectorCalculus.DifferentialOperators

/-!
# Rescaling pulse controls

A dilation preserves the class of single-instrument controls. The three constant fields
are unchanged, and the gradient of the harmonic cubic scales quadratically.
The larger class of harmonic gradient fields also allows orthogonal changes of coordinates.

`ScoreOn.zoom` applies to any two classes of instantaneous controls once the similarity
sends the first class into the second. It rescales both the support of the pulses and the
Gevrey bound on the difference between the control and the prescribed velocity.
-/

open Set Metric OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.Analysis.IncompressibleFlow.VolumePreserving
open scoped ContDiff FastVector

namespace OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis

public noncomputable section

/-- Pullback by a dilation keeps the same instrument on the preimage of the workspace. -/
theorem comp_smul_mem_BasicOn {D E : Set R3} {s : ℝ} {v : R3 → R3}
    (hv : v ∈ BasicOn E) (h : MapsTo (fun x => s • x) D E) :
    (fun x => v (s • x)) ∈ BasicOn D := by
  obtain ⟨i, c, e⟩ := hv
  cases i with
  | some i => exact ⟨some i, c, fun _ hx => e (h hx)⟩
  | none =>
    refine ⟨none, c * s ^ 2, fun x hx => ?_⟩
    dsimp only
    rw [e (h hx)]
    ext j
    simp [instrument]
    ring

/-- Transport a local harmonic gradient along a similarity, rotating its values with its axes. -/
theorem similarity_mem_HarmOn {D E : Set R3} {p : R3} {s : ℝ} {v : R3 → R3}
    (O : R3 ≃ₗᵢ[ℝ] R3) (hv : v ∈ HarmOn E)
    (h : MapsTo (fun x => p + s • O.symm x) D E) :
    (fun x => O (v (p + s • O.symm x))) ∈ HarmOn D := by
  obtain ⟨w, hw, e⟩ := hv
  exact ⟨_, hw.similarity p s O, fun _ hx => congrArg O (e (h hx))⟩

/-- Rescale single-instrument controls between concentric workspaces. -/
theorem mapsTo_BasicOn_rescale {r R s : ℝ} (hs : 0 < s) (h : s * r ≤ R) :
    MapsTo (fun v x => s⁻¹ • v (s • x)) (BasicOn (ball 0 R)) (BasicOn (ball 0 r)) := by
  intro v hv
  refine smul_mem_BasicOn _ (comp_smul_mem_BasicOn hv ?_)
  intro x hx
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
  exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hs).trans_le h

/-- Rescale and rotate harmonic controls between concentric workspaces. -/
theorem mapsTo_HarmOn_rescale {r R s : ℝ} (O : R3 ≃ₗᵢ[ℝ] R3) (hs : 0 < s) (h : s * r ≤ R) :
    MapsTo (fun v x => s⁻¹ • O (v (s • O.symm x))) (HarmOn (ball 0 R)) (HarmOn (ball 0 r)) := by
  intro v hv
  have hm : MapsTo (fun x => 0 + s • O.symm x) (ball 0 r) (ball 0 R) := by
    intro x hx
    dsimp only
    rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le, O.symm.norm_map]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hs).trans_le h
  have hw := similarity_mem_HarmOn O hv hm
  simp only [zero_add] at hw
  exact smul_mem_HarmOn s⁻¹ hw

/-- Changing spatial scale and axes for a pulse score. This
works for cost of errors as well as absolute cost (`F = G = refl`). -/
theorem ScoreOn.zoom
    {F G : Motion} {a b : ℝ} {β : ℝ → ℝ} {P Q ε δ W W' s : ℝ} {w : ℝ → R3 → R3}
    {A B : Set (R3 → R3)}
    (h : ScoreOn a b F β (closedBall 0 W) A P ε w)
    (O : R3 ≃ₗᵢ[ℝ] R3)
    (pos : 0 < s) (hp : 0 < P) (price : P ≤ Q) (rate : s * Q⁻¹ ≤ P⁻¹)
    (amp : s⁻¹ * ε ≤ δ) (move : MapsTo (fun v x => s⁻¹ • O (v (s • O.symm x))) A B)
    (aperture : W ≤ s * W')
    (vel : ∀ t x, G.velocity t x = s⁻¹ • O (F.velocity t (s • O.symm x))) :
    ScoreOn a b G β (closedBall 0 W') B Q δ
      (fun t x => s⁻¹ • O (w t (s • O.symm x))) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).prodMap
    (s • O.symm.toLinearIsometry.toContinuousLinearMap)
  have n x : ‖s • O.symm x‖ = s * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg pos.le, LinearIsometryEquiv.norm_map]
  refine ⟨?_, ?_, ?_, ?_, (O.contDiff.comp (h.smooth.comp L.contDiff)).const_smul s⁻¹, ?_⟩
  · apply (h.pulsed.mono hp price).map (fun v x => s⁻¹ • O (v (s • O.symm x)))
    intro c v; funext x; simp [smul_comm c s⁻¹]
  · intro t x hx
    rw [h.support, map_zero, smul_zero]
    rw [mem_closedBall_zero_iff, n]
    exact not_le.mpr (aperture.trans_lt (mul_lt_mul_of_pos_left
      (not_le.mp (mem_closedBall_zero_iff.not.mp hx)) pos))
  · intro t; funext x
    have hd : Differentiable ℝ (w t) :=
      (h.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
    have d := divg_similarity hd (h.solenoidal t) 0 s O
    simp only [zero_add] at d
    rw [coordDivergence_op.const_smul, d, Pi.zero_apply, smul_zero]
  · exact fun t => move (h.allowed t)
  · intro k z
    have hi := (inv_pos.mpr (hp.trans_le price)).le
    have hl : ‖L‖ ≤ max 1 s := by
      refine L.opNorm_le_bound (by positivity) fun x => ?_
      change max ‖x.1‖ ‖s • O.symm x.2‖ ≤ _
      rw [n]
      exact max_le ((norm_fst_le _).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)))
        (mul_le_mul (le_max_right ..) (norm_snd_le _) (norm_nonneg _) (by positivity))
    have hj : ‖L‖ * Q⁻¹ ≤ P⁻¹ := by
      apply (mul_le_mul_of_nonneg_right hl hi).trans
      rcases max_choice 1 s with ht | ht
      · rw [ht, one_mul]; exact inv_anti₀ hp price
      · rw [ht]; exact rate
    have jet := (((h.error k _).precomp L (z := z) hj).map
      O.toLinearIsometry.toContinuousLinearMap).const_smul s⁻¹
    rw [LinearIsometry.norm_toContinuousLinearMap, one_mul, Real.norm_of_nonneg
      (inv_nonneg.mpr pos.le)] at jet
    refine (jet.weaken amp).congr (Filter.Eventually.of_forall fun _ => ?_)
    simp only [Function.uncurry, Pi.sub_apply, vel, ← smul_sub, ← map_sub]; rfl

end

end OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis
