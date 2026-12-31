module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JBound.JBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Kretschmann under pointwise conformal jet bounds

On the coordinate scale of Ω at a point, the physical metric has uniformly
bounded unweighted two-jet, nondegenerate uniformly. Then bound K by continuity
on jet space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Topology Kerr SmoothBranching.Coord
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

private lemma K_pull [CurvatureAPI] {g : V 4 → Mat 4 4} {f : V 4 → V 4} {z : V 4}
    (hg : Coord.IsMetricAt 2 g (f z)) (hf : ContDiffAt ℝ 3 f z) (hr : (jacmat f z).det ≠ 0) :
    Coord.K (Coord.pullback f g) z = Coord.K g (f z) := by
  unfold K
  rw [hg.riemann_pullback hf hr]
  exact Curvature.k_pull _ _ hr _

private abbrev Mat4 := Mat 4 4

private lemma compactMat (M : ℝ) :
    ∃ S : Set Mat4, IsCompact S ∧ (∀ g ∈ S, g.det ≠ 0) ∧
      ∀ g : Mat4, g.det ≠ 0 → ‖g‖ ≤ M → ‖g⁻¹‖ ≤ M → g ∈ S := by
  let B := Metric.closedBall (0 : Mat4) M
  let S := B ×ˢ B ∩ {p | p.1 * p.2 = 1}
  have hc : IsCompact B := isCompact_closedBall _ _
  have hc' : IsCompact S := (hc.prod hc).inter_right
    (isClosed_eq (continuous_fst.matrix_mul continuous_snd) continuous_const)
  refine ⟨_, hc'.image continuous_fst, ?_, fun g hd hg hi =>
    ⟨(g, g⁻¹), ⟨⟨?_, ?_⟩, g.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd)⟩, rfl⟩⟩
  · rintro _ ⟨p, hp, rfl⟩ h
    have e := congrArg Matrix.det hp.2
    rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at e
    exact zero_ne_one e
  · exact mem_closedBall_zero_iff.mpr hg
  · exact mem_closedBall_zero_iff.mpr hi

private abbrev Der (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := V 4 →L[ℝ] E

private lemma christ_bound {S : Set Mat4} (hs : IsCompact S) (hd : ∀ g ∈ S, g.det ≠ 0)
    (M : ℝ) :
    ∃ C : ℝ, ∀ {g : V 4 → Mat4} {z}, g z ∈ S → JBound 2 g z M →
      JBound 1 (christ g) z C := by
  let pds (p : Mat4 × Der Mat4) (i : Fin 4) := p.2 (Pi.single i 1)
  let F p := christAlg (p.1, pds p)
  obtain ⟨C, -, hC⟩ := JBound.exists_bound (k := 1) (f := F)
    (hs.prod (isCompact_closedBall 0 M)) (fun p hp => by
      have hpds : ContDiffAt ℝ 1 pds p := contDiffAt_pi.mpr fun i =>
        contDiffAt_id.snd.clm_apply contDiffAt_const
      exact (contDiffAt_christAlg (p := (p.1, pds p)) (hd _ hp.1)).comp p
        (contDiffAt_id.fst.prodMk hpds))
  refine ⟨jetFactor 1 M * C, fun {g z} h hg => ?_⟩
  change JBound 1 (fun y => F (g y, fderiv ℝ g y)) z _
  exact JBound.comp (f := fun y => (g y, fderiv ℝ g y))
    (hC _ ⟨h, mem_closedBall_zero_iff.mpr hg.der.val⟩)
    ((hg.of_le (by decide)).prodMk hg.der)

private abbrev ConnData := Mat4 × T3 4 × Der (T3 4)

private def riem (p : ConnData) : T4 4 :=
  let Γ := p.2.1
  let d (i : Fin 4) := p.2.2 (Pi.single i 1)
  let R (i j k l : Fin 4) := d k i l j - d l i k j +
    ∑ a, (Γ i k a * Γ a l j - Γ i l a * Γ a k j)
  fun i j k l => ∑ a, p.1 i a * R a j k l

private lemma continuous_riem : Continuous riem := by
  have c : Continuous (fun p : ConnData => p.2.1) := continuous_snd.fst
  have d (i : Fin 4) : Continuous (fun p : ConnData => p.2.2 (Pi.single i 1)) :=
    continuous_snd.snd.clm_apply continuous_const
  simp only [riem, continuous_pi_iff] at c d ⊢
  exact fun i j k l => continuous_finsetSum _ fun a _ =>
    (continuous_fst.matrix_elem i a).mul (((d ..).sub (d ..)).add
      (continuous_finsetSum _ fun b _ => ((c ..).mul (c ..)).sub ((c ..).mul (c ..))))

private lemma K_unweighted {S : Set Mat4} (hs : IsCompact S) (hd : ∀ g ∈ S, g.det ≠ 0)
    (M : ℝ) :
    ∃ C : ℝ, ∀ {g : V 4 → Mat4} {z}, g z ∈ S → JBound 2 g z M → |K g z| ≤ C := by
  obtain ⟨A, hA⟩ := christ_bound hs hd M
  let F (p : ConnData) := Curvature.k p.1 (riem p)
  have hc : ContinuousOn F (S ×ˢ Metric.closedBall 0 A) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    exact Curvature.tends_k (hd _ hp.1) (continuous_fst.tendsto p) (continuous_riem.tendsto p)
  obtain ⟨C, hC⟩ := (hs.prod (isCompact_closedBall 0 A)).exists_bound_of_continuousOn hc
  refine ⟨C, fun {g z} hz hg => ?_⟩
  have h := hA hz hg
  exact hC (g z, christ g z, fderiv ℝ (christ g) z)
    ⟨hz, mem_closedBall_zero_iff.mpr (max_le h.val h.der.val)⟩

section Zoom

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {z y : E} {f : E → F} {β : ℝ}

private def zoom (z : E) (β : ℝ) (y : E) := z + β • y

private lemma zoom_zero : zoom z β 0 = z := by rw [zoom, smul_zero, add_zero]

private lemma cd_zoom {k} : ContDiffAt ℝ k (zoom z β) y :=
  contDiffAt_const.add (contDiffAt_id.const_smul β)

private lemma deriv_zoom : HasFDerivAt (zoom z β) (β • ContinuousLinearMap.id ℝ E) y :=
  ((hasFDerivAt_id ..).const_smul β).const_add z

private lemma deriv_zoom_comp (hf : DifferentiableAt ℝ f (zoom z β y)) :
    fderiv ℝ (f ∘ zoom z β) y = β • fderiv ℝ f (zoom z β y) := by
  rw [(hf.hasFDerivAt.comp y deriv_zoom).fderiv]
  exact ContinuousLinearMap.ext fun v => map_smul (fderiv ℝ f (zoom z β y)) β v

private lemma jnorm_one (hβ : 0 < β) (hf : DifferentiableAt ℝ f z) :
    jnorm 1 (f ∘ zoom z β) 0 = max ‖f z‖ (β * ‖fderiv ℝ f z‖) := by
  rw [jnorm_succ', jnorm_zero, deriv_zoom_comp (by rwa [zoom_zero]), Function.comp_apply,
    zoom_zero, norm_smul, Real.norm_of_nonneg hβ.le]

private lemma zoom_bound {A : ℝ} (hβ : 0 < β) (hf : ContDiffAt ℝ 2 f z)
    (h0 : ‖f z‖ ≤ A) (h1 : β * ‖fderiv ℝ f z‖ ≤ A)
    (h2 : β^2 * ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ A) : JBound 2 (f ∘ zoom z β) 0 A := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right le_rfl
  have hz : Tendsto (zoom z β) (𝓝 0) (𝓝 z) := by
    simpa only [zoom_zero] using (deriv_zoom (z := z) (β := β) (y := 0)).continuousAt.tendsto
  have e : fderiv ℝ (f ∘ zoom z β) =ᶠ[𝓝 0] β • ((fderiv ℝ f) ∘ zoom z β) :=
    (hz.eventually (hf.eventually (by decide))).mono
      fun _ hv => deriv_zoom_comp (hv.differentiableAt (by decide))
  refine ⟨ContDiffAt.comp _ (by rw [zoom_zero]; exact hf) cd_zoom, ?_⟩
  rw [jnorm_succ', Function.comp_apply, zoom_zero, jnorm_congr e, jnorm_const_smul _
      (ContDiffAt.comp _ (by rw [zoom_zero]; exact hd) cd_zoom), Real.norm_of_nonneg hβ.le,
    jnorm_one hβ (hd.differentiableAt (by decide)), mul_max_of_nonneg _ _ hβ.le, ← mul_assoc, ← sq]
  exact max_le h0 (max_le h1 h2)

end Zoom

private lemma jac_zoom (z : V 4) (β : ℝ) (y : V 4) :
    jacmat (zoom z β) y = β • (1 : Mat4) := by
  ext i j
  simp only [jacmat, Matrix.of_apply, pd, deriv_zoom.fderiv, smul_apply,
    ContinuousLinearMap.id_apply, Pi.smul_apply, Pi.single_apply, Matrix.smul_apply,
    Matrix.one_apply]

private def conf (p : ℝ × Mat4) := ((p.1)^2)⁻¹ • p.2

private lemma zoom_K [CurvatureAPI] {z : V 4} {β : ℝ} {Ω : V 4 → ℝ} {g : V 4 → Mat4}
    (hβ : 0 < β) (hg : IsMetricAt 2 g z) (hΩ : ContDiffAt ℝ 2 Ω z) (hz : 0 < Ω z) :
    K (fun y => ((Ω y)^2)⁻¹ • g y) z =
      K (fun y => conf (β⁻¹ * Ω (zoom z β y), g (zoom z β y))) 0 := by
  let G y := ((Ω y)^2)⁻¹ • g y
  have hG : IsMetricAt 2 G z := by
    refine ⟨((hΩ.pow 2).inv (pow_ne_zero _ hz.ne')).smul hg.contDiffAt,
      hg.eventually_isSymm.mono (fun _ hy => hy.smul _), ?_⟩
    unfold G
    rw [Matrix.det_smul]
    exact mul_ne_zero (by positivity) hg.det_ne
  have h := K_pull (g := G) (f := zoom z β) (z := 0) (by rwa [zoom_zero]) cd_zoom (by
    rw [jac_zoom, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hβ.ne')

  have e : pullback (zoom z β) G = fun y => conf (β⁻¹ * Ω (zoom z β y), g (zoom z β y)) := by
    funext y
    simp only [pullback, pull, jac_zoom, conf, mul_pow, inv_pow, mul_inv, inv_inv]
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul]
    unfold G
    rw [smul_smul, smul_smul, sq β]
  rw [e, zoom_zero] at h
  exact h.symm

private lemma Ωzoom {Ω : V 4 → ℝ} {z : V 4} {M : ℝ}
    (hΩ : ContDiffAt ℝ 2 Ω z) (hz : 0 < Ω z)
    (h1 : ‖fderiv ℝ Ω z‖ ≤ M) (h2 : Ω z * ‖fderiv ℝ (fderiv ℝ Ω) z‖ ≤ M) :
    JBound 2 (fun y => (Ω z)⁻¹ * Ω (zoom z (Ω z) y)) 0 (max 1 M) := by
  have h : JBound 2 (Ω ∘ zoom z (Ω z)) 0 (Ω z * max 1 M) := by
    refine zoom_bound hz hΩ ?_
      (mul_le_mul_of_nonneg_left (h1.trans (le_max_right ..)) hz.le) ?_
    · rw [Real.norm_of_nonneg hz.le]
      exact le_mul_of_one_le_right hz.le (le_max_left ..)
    · rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h2.trans (le_max_right ..)) hz.le
  exact (h.scale (inv_nonneg.mpr hz.le)).mono (inv_mul_cancel_left₀ hz.ne' _).le

public theorem makeKBoundAPI [CurvatureAPI] : KBoundAPI where
  K_smul g z _ hc := by
    unfold K
    rw [riemann_smul hc]
    exact Curvature.k_smul _ _ hc
  K_pullback := K_pull
  K_bound M := by
    obtain ⟨S, hs, hd, hm⟩ := compactMat M
    obtain ⟨A, -, hA⟩ := JBound.exists_bound (k := 2) (f := conf)
      ((isCompact_singleton (x := 1)).prod hs) (fun p hp => by
        have hp1 : p.1^2 ≠ 0 := pow_ne_zero _ ((show p.1 = 1 from hp.1) ▸ one_ne_zero)
        exact ((contDiffAt_id.fst.pow 2).inv hp1).smul contDiffAt_id.snd)
    obtain ⟨C, hC⟩ := K_unweighted hs hd (jetFactor 2 (max 1 M) * A)
    refine ⟨C, ?_⟩
    intro g Ω z hg hΩ hz hg0 hgi hg1 hg2 h1 h2
    have hS := hm _ hg.det_ne hg0 hgi
    let f y := ((Ω z)⁻¹ * Ω (zoom z (Ω z) y), g (zoom z (Ω z) y))
    have hf : JBound 2 f 0 (max 1 M) :=
      (Ωzoom hΩ hz h1 h2).prodMk
        ((zoom_bound hz hg.contDiffAt hg0 hg1 hg2).mono (le_max_right ..))
    have e : f 0 = (1, g z) := by unfold f; rw [zoom_zero, inv_mul_cancel₀ hz.ne']
    rw [zoom_K hz hg hΩ hz]
    change |K (conf ∘ f) 0| ≤ _
    refine hC ?_ ((hA (f 0) (by rw [e]; exact ⟨rfl, hS⟩)).comp hf)

    simpa only [Function.comp_apply, e, conf, one_pow, inv_one, one_smul] using hS

end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.makeKBoundAPI
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
