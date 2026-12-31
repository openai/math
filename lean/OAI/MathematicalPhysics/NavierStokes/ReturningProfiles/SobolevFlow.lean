module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.DensityTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Smoothing
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
import OAI.Analysis.Analytic.BanachSpace.Holo.Analytic


open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Fourier.WeightedSobolev
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates


public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open SobolevSolution Set Filter Topology

variable {ν s t : ℝ} {f : H}

private theorem hw : 2 ≤ (Weight.polynomial 3).order := by decide

theorem lifeH_pos (hν : 0 < ν) (f : H) : 0 < lifeH ν f :=
  (lwp ℝ hw hν 1).lifespan_pos f.val

theorem coe_SH (hν : 0 < ν) (ht : 0 ≤ t) (hl : (t : EReal) < lifeH ν f) :
    (SH ν t f).val = SobolevSolution.solution ν 1 f.val t := by
  have hf := (HartleySpace.solenoidal_iff f.val).mpr f.property
  have hg : SobolevSolution.solution ν 1 f.val t ∈ Hsub :=
    (HartleySpace.solenoidal_iff _).mp ((lwp ℝ hw hν 1).solenoidal hf ht hl)
  rw [SH, max_eq_left ht]
  exact Submodule.starProjection_eq_self_iff.mpr hg

theorem SH_zero (hν : 0 < ν) (f : H) : SH ν 0 f = f :=
  Subtype.ext ((coe_SH hν le_rfl (lifeH_pos hν f)).trans ((lwp ℝ hw hν 1).solution_zero f.val))

theorem lifeH_restart (hν : 0 < ν) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hl : (s : EReal) < lifeH ν f) :
    ((s + t : ℝ) : EReal) < lifeH ν f ↔ (t : EReal) < lifeH ν (SH ν s f) := by
  unfold lifeH
  rw [coe_SH hν hs hl]
  exact restart_lifespan hw hν hs hl ht

theorem SH_restart (hν : 0 < ν) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hl : ((s + t : ℝ) : EReal) < lifeH ν f) :
    SH ν (s + t) f = SH ν t (SH ν s f) := by
  have hs' : (s : EReal) < lifeH ν f :=
    (EReal.coe_le_coe (le_add_of_nonneg_right ht)).trans_lt hl
  apply Subtype.ext
  rw [coe_SH hν (add_nonneg hs ht) hl, coe_SH hν ht ((lifeH_restart hν hs ht hs').mp hl),
    coe_SH hν hs hs']
  exact restart hw hν hs ht hl

/-- Joint continuity and persistence of regularity (the lifespan test). -/
theorem continuousAt_SH {X : Type*} [TopologicalSpace X] {ν t : X → ℝ} {g : X → H} {x : X}
    (hν : ContinuousAt ν x) (ht : ContinuousAt t x) (hg : ContinuousAt g x)
    (hp : 0 < ν x) (hl : (t x : EReal) < lifeH (ν x) (g x)) :
    (∀ᶠ y in 𝓝 x, (t y : EReal) < lifeH (ν y) (g y)) ∧
      ContinuousAt (fun y => SH (ν y) (t y) (g y)) x := by
  have hl' : ((max (t x) 0 : ℝ) : EReal) < lifeH (ν x) (g x) := by
    rcases le_total 0 (t x) with h | h
    · rwa [max_eq_left h]
    · rw [max_eq_right h]; exact lifeH_pos hp (g x)
  have hg' : ContinuousAt (fun y => (g y).val) x :=
    continuous_subtype_val.continuousAt.comp hg
  obtain ⟨persist, cont⟩ := (lwp ℝ hw hp 1).jointly hν continuousAt_const hg'
    (ht.max continuousAt_const) (fun _ => le_max_right ..) hl'
  exact ⟨persist.mono fun _ h => (EReal.coe_le_coe (le_max_left ..)).trans_lt h,
    Hsub.orthogonalProjectionOnto.continuous.continuousAt.comp cont⟩

theorem eventually_lifeH (hν : 0 < ν) (hl : (t : EReal) < lifeH ν f) :
    ∀ᶠ g in 𝓝 f, (t : EReal) < lifeH ν g :=
  (continuousAt_SH continuousAt_const continuousAt_const continuousAt_id hν hl).1

/-! ## Smoothing -/

/-- Lemma 7.1. Positive-time evaluation into any Sobolev order:
the `G` here represents that evaluation (on the open set of strong data
whose lifetime is greater than t). -/
theorem analytic_smoothing (hν : 0 < ν) (ht : 0 < t) (j : ℕ) :
    ∃ G : H → Sobolev j R3, ∀ f, (t : EReal) < lifeH ν f →
      AnalyticAt ℝ G f ∧ ∀ x, G f x = (SH ν t f).val x := by
  let w := Weight.polynomial (max j 2)
  have hw := good_polynomial (le_max_right j 2)
  have h3 := good_polynomial (show 2 ≤ 3 by decide)
  let emb : H →L[ℝ] Sobolev 3 C3 := (HartleySpace.map (ofRealVec ℂ)).comp Hsub.subtypeL
  let smooth (z : Sobolev 3 C3) := solLift w ν 1 z t
  let proj : HartleySpace w C3 →L[ℝ] Sobolev j R3 :=
    (HartleySpace.toWeight (.polynomial j)).comp (HartleySpace.map (reVec ℂ))
  refine ⟨proj ∘ smooth ∘ emb, fun f hf => ?_⟩
  have res : lifeH ν f = SobolevSolution.lifespan ν 1 (emb f) ∧
      ∀ t : ℝ, 0 ≤ t → ↑t < lifeH ν f →
        (HartleySpace.map (ofRealVec ℂ)) (SobolevSolution.solution ν 1 f.val t) = SobolevSolution.solution ν 1 (emb f) t :=
    (real_ext (𝕜 := ℂ)).unforced h3.1 hν 1 f.val
  have hl : (t : EReal) < SobolevSolution.lifespan ν 1 (emb f) := hf.trans_eq res.1
  constructor
  · have hc : AnalyticAt ℂ smooth (emb f) := by
      have l := lwp ℂ h3.1 hν 1
      have hcont : Continuous (fun z : Sobolev 3 C3 => (ν, (1 : ℝ), z)) := by fun_prop
      apply Holo.analyticAt
      filter_upwards [(hcont.tendsto (emb f)).eventually (l.eventually_lifespan hl)] with z hz
      exact l.holo_solLiftD h3 hw hz le_rfl ht (zero_add t) (fun _ _ => rfl)
    exact (proj.analyticAt _).comp (hc.restrictScalars.comp (emb.analyticAt _))
  · intro x
    dsimp [proj, smooth]
    rw [HartleySpace.coe_toWeight (Weight.polynomial_mono (le_max_left ..)), HartleySpace.map_apply hw.1,
      solLift_apply h3 hw hν ht hl, ← res.2 t ht.le hf,
      HartleySpace.map_apply h3.1, coe_SH hν ht.le hf]
    simp

/-- Analyticity of the fixed-time map on H. -/
theorem analyticAt_SH (hν : 0 < ν) (ht : 0 ≤ t) (hl : (t : EReal) < lifeH ν f) :
    AnalyticAt ℝ (SH ν t) f := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    rw [show SH ν 0 = id from funext (SH_zero hν)]
    exact analyticAt_id
  obtain ⟨G, hG⟩ := analytic_smoothing hν ht 3
  refine ((Hsub.orthogonalProjectionOnto.analyticAt _).comp (hG _ hl).1).congr ?_
  filter_upwards [eventually_lifeH hν hl] with g hg
  rw [Function.comp_apply, HartleySpace.ext (hG _ hg).2]
  simp

/-- Agreement with the unit-viscosity flow on E. -/
theorem incl_SH [FlowTheory] {f : H} {t : ℝ} (ht : 0 ≤ t) (hl : (t : EReal) < lifeH 1 f) :
    incl (SH 1 t f) = S t (incl f) := by
  obtain ⟨g, hg, he⟩ := FlowTheory.S_incl ht hl
  rw [he, show SH 1 t f = g from Subtype.ext ((coe_SH one_pos ht hl).trans hg.symm)]

/-! ## Change of units -/

private theorem resize (hν : 0 < ν) : Resize ν 1 1 1 ν⁻¹ ν⁻¹ 1 :=
  ⟨hν, (inv_pos.mpr hν).ne', inv_pos.mpr hν, zero_lt_one, by simp [hν.ne'], by simp⟩

theorem lt_lifeH_iff_unit (hν : 0 < ν) :
    t < lifeH ν f ↔ ((ν * t : ℝ) : EReal) < lifeH 1 (ν⁻¹ • f) := by
  have h := (resize hν).lifespan_iff hw 0 f.val (ν * t)
  erw [rescale_one hw, inv_mul_cancel_left₀ hν.ne'] at h
  exact h.symm

theorem SH_unit (hν : 0 < ν) (ht : 0 ≤ t) (hl : t < lifeH ν f) :
    SH 1 (ν * t) (ν⁻¹ • f) = ν⁻¹ • SH ν t f := by
  apply Subtype.ext
  rw [coe_SH zero_lt_one (mul_nonneg hν.le ht) ((lt_lifeH_iff_unit hν).mp hl)]
  change SobolevSolution.solution 1 1 (ν⁻¹ • f.val) _ = ν⁻¹ • (SH ν t f).val
  rw [coe_SH hν ht hl]
  have h := (resize hν).solution_eq hw 0 (f := f.val) (mul_nonneg hν.le ht)
    (by rw [inv_mul_cancel_left₀ hν.ne']; exact hl)
  erw [rescale_one hw, rescale_one hw, inv_mul_cancel_left₀ hν.ne'] at h
  exact h

variable [FlowTheory]

theorem lt_lifeH_iff (hν : 0 < ν) :
    t < lifeH ν f ↔ ((ν * t : ℝ) : EReal) < life (ν⁻¹ • incl f) := by
  rw [← map_smul, FlowTheory.life_incl]
  exact lt_lifeH_iff_unit hν

theorem S_incl_unit (hν : 0 < ν) (ht : 0 ≤ t) (hl : t < lifeH ν f) :
    S (ν * t) (ν⁻¹ • incl f) = ν⁻¹ • incl (SH ν t f) := by
  have h := (lt_lifeH_iff_unit hν).mp hl
  rw [← map_smul, ← incl_SH (mul_nonneg hν.le ht) h, SH_unit hν ht hl, map_smul]

theorem speed_unit (hν : 0 < ν) (ht : 0 ≤ t) (hl : t < lifeH ν f) (x : R3) :
    (S (ν * t) (ν⁻¹ • incl f)).bcf x = ν⁻¹ • SobolevSolution.solution ν 1 f.val t x := by
  have h := (lt_lifeH_iff_unit hν).mp hl
  rw [← map_smul, FlowTheory.bcf_incl (mul_nonneg hν.le ht) h,
    ← coe_SH zero_lt_one (mul_nonneg hν.le ht) h, SH_unit hν ht hl]
  exact (HartleySpace.smul_apply hw _ _ _).trans (by rw [coe_SH hν ht hl])

theorem lifeH_eq_physical {T : ℝ} (hν : 0 < ν)
    (h : life (ν⁻¹ • incl f) = ((ν * T : ℝ) : EReal)) :
    lifeH ν f = T := by
  have iff (t : ℝ) : t < lifeH ν f ↔ t < (T : EReal) := by
    rw [lt_lifeH_iff hν, h, EReal.coe_lt_coe_iff, mul_lt_mul_iff_right₀ hν,
      EReal.coe_lt_coe_iff]
  refine le_antisymm (le_of_not_gt ((iff T).not.mpr (lt_irrefl _))) ?_
  by_contra! hlt
  obtain ⟨t, h₁, h₂⟩ := EReal.exists_between_coe_real hlt
  exact h₁.asymm ((iff t).mpr h₂)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
