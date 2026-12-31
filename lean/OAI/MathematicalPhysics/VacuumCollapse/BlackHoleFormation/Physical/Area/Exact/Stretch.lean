module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact.Secant
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Local linear stretch estimates
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter MeasureTheory
open scoped Topology ENNReal _root_.Matrix

variable {M : Mfd 4}

variable {G : Mat 2 2}

lemma density_lim (G : Mat 2 2) : Tendsto (fun H : Mat 2 2 => Real.sqrt H.det)
    (𝓝 G) (𝓝 (Real.sqrt G.det)) :=
  continuous_id.matrix_det.sqrt.continuousAt

/-- Above a positive semidefinite form G, find a nearby strict upper bound A, paying
at most arbitrarily little extra density; works also in a neighborhood of G. -/
lemma above (hG : Matrix.PosSemidef G) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Mat 2 2, Matrix.PosDef A ∧
      ∀ᶠ H in 𝓝 G, Below H A ∧ Real.sqrt A.det < Real.sqrt H.det + ε := by
  let a (t : ℝ) := G + t • (1 : Mat 2 2)
  have lim : Tendsto a (𝓝 0) (𝓝 G) := by
    simpa using (tendsto_const_nhds (x := G)).add
      ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul (tendsto_const_nhds (x := (1 : Mat 2 2))))
  have h := ((density_lim G).comp lim).eventually (gt_mem_nhds (lt_add_of_pos_right _ he))
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, h⟩ := (ev.and (h.filter_mono nhdsWithin_le_nhds)).exists
  have ht' : Matrix.PosDef (t • (1 : Mat 2 2)) := Matrix.PosDef.one.smul ht
  have hb : Below G (a t) := by
    intro v hv
    rw [show a t = _ from rfl, add_bil]
    exact lt_add_of_pos_right _ (ht'.bil_pos (norm_ne_zero_iff.mp (hv ▸ one_ne_zero)))
  refine ⟨a t, Matrix.PosDef.posSemidef_add hG ht',
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hb.eventually).and ?_⟩
  exact ((density_lim G).add tendsto_const_nhds).eventually (lt_mem_nhds h)

/-- A strict lower bound unless we are allowed just to pay ε. -/
lemma alternative (hG : Matrix.PosSemidef G) {ε : ℝ} (he : 0 < ε) :
    (∀ᶠ H in 𝓝 G, Real.sqrt H.det < ε) ∨
    ∃ A : Mat 2 2, Matrix.PosDef A ∧
      ∀ᶠ H in 𝓝 G, Below A H ∧ Real.sqrt H.det < Real.sqrt A.det + ε := by
  by_cases hz : G.det = 0
  · exact .inl ((density_lim G).eventually (gt_mem_nhds (by rwa [hz, Real.sqrt_zero])))
  right
  have hp := hG.posDef_iff_det_ne_zero.mpr hz
  have lim : Tendsto (fun t : ℝ => t • G) (𝓝 1) (𝓝 G) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 1)).smul (tendsto_const_nhds (x := G))
  have h := (((density_lim G).comp lim).add (tendsto_const_nhds (x := ε))).eventually
    (lt_mem_nhds (lt_add_of_pos_right _ he))
  have ev : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht, h0, h⟩ :=
    (ev.and (((lt_mem_nhds zero_lt_one).and h).filter_mono nhdsWithin_le_nhds)).exists
  have hb : Below (t • G) G := by
    intro v hv
    rw [smul_bil]
    exact mul_lt_of_lt_one_left (hp.bil_pos (norm_ne_zero_iff.mp (hv ▸ one_ne_zero))) ht
  exact ⟨t • G, hp.smul h0,
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hb.eventually).and
      ((density_lim G).eventually (gt_mem_nhds h))⟩

open scoped MatrixOrder in
private lemma factor {A : Mat 2 2} (hA : Matrix.PosDef A) :
    ∃ B : Mat 2 2, A = pull 1 B := by
  obtain ⟨B, h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  exact ⟨B, h.trans (by rw [pull, Matrix.mul_one]; rfl)⟩

private lemma cost_linear (B : Mat 2 2) (D : Set (V 2)) :
    euclidean 2 ((fun v => B *ᵥ v) '' D) =
      ENNReal.ofReal (Real.sqrt (pull 1 B).det) * volume D := by
  rw [euclidean_two, det_pull, Matrix.det_one, mul_one, Real.sqrt_sq_eq_abs]
  exact (volume.addHaar_image_linearMap (Matrix.toLin' B) D).trans
    (by rw [LinearMap.det_toLin'])

variable {g : Lor M} {f : V 2 → M} {D : Set (V 2)} {A : Mat 2 2}

lemma stretch_upper (hf : ∀ x ∈ D, CdAt (flat 2) M 1 f x)
    (ha : Matrix.PosDef A) (h : ∀ x ∈ D, Below (gram g f x) A) :
    area g (f '' D) ≤ ENNReal.ofReal (Real.sqrt A.det) * volume D := by
  obtain ⟨B, rfl⟩ := factor ha
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (pull_det_ne_iff.mp ha.det_ne).2
  rw [← cost_linear]
  refine image_le (r := fun w => B⁻¹ *ᵥ w)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_
    (continuous_const.matrix_mulVec continuous_id).continuousOn (fun x hx => ?_)
  · intro v hv
    change B⁻¹ *ᵥ (B *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · filter_upwards [chord_upper (hf x hx) (h x hx)] with q h _ _
    rwa [bil_pull, bil_one, Matrix.mulVec_sub] at h

lemma stretch_lower (hf : ∀ x ∈ D, CdAt (flat 2) M 1 f x)
    {r : M → V 2} (hr : LeftInvOn r f D) (hc : ContinuousOn r (f '' D))
    (ha : Matrix.PosDef A) (h : ∀ x ∈ D, Below A (gram g f x)) :
    ENNReal.ofReal (Real.sqrt A.det) * volume D ≤ area g (f '' D) := by
  obtain ⟨B, rfl⟩ := factor ha
  rw [← cost_linear]
  refine le_image hr hc fun x hx => ?_
  filter_upwards [chord_lower (hf x hx) (h x hx)] with q h
  rwa [bil_pull, bil_one, Matrix.mulVec_sub] at h

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact
