module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tangential second derivatives

A first-power-jet regular metric has uniformly bounded second derivatives
near the face, provided at least one differentiation is tangential. Moreover,
arbitrary second derivatives are little-o of inverse depth.

This applies also in a chart flattening the face.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open _root_.Filter
open scoped _root_.ContDiff Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Ambient C¹, and on the positive side the derivative factors C¹ through
an auxiliary variable given by a positive power of the depth. -/
structure Mild (p : ℝ) (d : E → ℝ) (f : E → F) (z : E) : Prop where
  pos : 0 < p
  zero : d z = 0
  cd : ContDiffAt ℝ 1 d z
  base : ContDiffAt ℝ 1 f z
  factor : ∃ H : E × ℝ → E →L[ℝ] F, ContDiffAt ℝ 1 H (z, 0) ∧
    ∀ᶠ w in 𝓝 z, 0 < d w → fderiv ℝ f w = H (w, d w ^ p)

namespace Mild

variable {p : ℝ} {d : E → ℝ} {f : E → F} {z : E}

lemma pre {φ : G → E} {a : G} (h : Mild p d f (φ a)) (hφ : ContDiffAt ℝ 2 φ a) :
    Mild p (d ∘ φ) (f ∘ φ) a := by
  have h₁ := hφ.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  obtain ⟨H, hH, he⟩ := h.factor
  refine ⟨h.pos, h.zero, h.cd.comp a h₁, h.base.comp a h₁,
    fun q => (H (φ q.1, q.2)).comp (fderiv ℝ φ q.1), ?_, ?_⟩
  · exact (hH.comp (f := fun q => (φ q.1, q.2)) (a, 0)
      ((h₁.comp (a, (0 : ℝ)) contDiffAt_fst).prodMk contDiffAt_snd)).clm_comp
      ((hφ.fderiv_right (m := 1) le_rfl).comp (a, (0 : ℝ)) contDiffAt_fst)
  · filter_upwards [h₁.eventually (by simp), hφ.continuousAt.eventually
      (he.and (h.base.eventually (by simp)))] with w hw hw' hw''
    rw [fderiv_comp _ (hw'.2.differentiableAt one_ne_zero) (hw.differentiableAt one_ne_zero),
      hw'.1 hw'']
    rfl

lemma post (h : Mild p d f z) {φ : E × F → G} (hφ : ContDiffAt ℝ 2 φ (z, f z)) :
    Mild p d (fun w => φ (w, f w)) z := by
  have h₁ := hφ.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hi := contDiffAt_id.prodMk h.base
  obtain ⟨H, hH, he⟩ := h.factor
  let P : ((E →L[ℝ] E) × (E →L[ℝ] F)) ≃L[ℝ] (E →L[ℝ] E × F) :=
    ContinuousLinearMap.prodL ℝ
  refine ⟨h.pos, h.zero, h.cd, h₁.comp z hi,
    fun q => (fderiv ℝ φ (q.1, f q.1)).comp
      (P (.id ℝ _, H q)), ?_, ?_⟩
  · exact ((hφ.fderiv_right (m := 1) le_rfl).comp (f := fun q => (q.1, f q.1)) (z, 0)
      (hi.comp (z, (0 : ℝ)) contDiffAt_fst)).clm_comp
      (P.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk hH))
  · filter_upwards [h.base.eventually (by simp), he,
      hi.continuousAt.eventually (h₁.eventually (by simp))] with w hw hew hgw hw'
    rw [← hew hw']
    exact ((hgw.differentiableAt one_ne_zero).hasFDerivAt.comp w
      ((hasFDerivAt_id w).prodMk (hw.differentiableAt one_ne_zero).hasFDerivAt)).fderiv

lemma tendsto (h : Mild p d f z) : Tendsto (fun w => (w, d w ^ p)) (𝓝 z) (𝓝 (z, 0)) :=
  tendsto_id.prodMk_nhds (by
    have H := (h.cd.continuousAt.rpow_const (.inr h.pos.le)).tendsto
    simpa only [h.zero, Real.zero_rpow h.pos.ne'] using H)

/-- Chain rule near the face. -/
lemma chain (h : Mild p d f z) :
    ∃ L : E → E × ℝ →L[ℝ] (E →L[ℝ] F), ContinuousAt L z ∧
    ∀ᶠ w in 𝓝 z, 0 < d w →
      ContDiffAt ℝ 2 f w ∧
      ∀ v, fderiv ℝ (fderiv ℝ f) w v =
        L w (v, (p * d w ^ (p - 1)) * fderiv ℝ d w v) := by
  obtain ⟨H, hH, he⟩ := h.factor
  let φ := fun w => (w, d w ^ p)
  refine ⟨fun w => fderiv ℝ H (φ w), ?_, ?_⟩
  · have hz : φ z = (z, 0) := Prod.ext rfl (by
      change d z ^ p = 0
      rw [h.zero, Real.zero_rpow h.pos.ne'])
    change Tendsto _ _ (𝓝 (fderiv ℝ H (φ z)))
    rw [hz]
    exact (hH.continuousAt_fderiv one_ne_zero).tendsto.comp h.tendsto
  · filter_upwards [he.eventually_nhds, h.cd.eventually (by simp), h.base.eventually (by simp),
      h.tendsto.eventually (hH.eventually (by simp))] with w hew hd hf hHw hw
    have eq : fderiv ℝ f =ᶠ[𝓝 w] H ∘ φ :=
      (hew.and (hd.continuousAt.eventually (lt_mem_nhds hw))).mono fun _ hx => hx.1 hx.2
    constructor
    · apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      exact ⟨fderiv ℝ f, ⟨_, hf.eventually (by simp), fun _ hx =>
          ((show ContDiffAt ℝ 1 f _ from hx).differentiableAt one_ne_zero).hasFDerivAt⟩,
        (hHw.comp (f := φ) w
          (contDiffAt_id.prodMk (hd.rpow contDiffAt_const hw.ne'))).congr_of_eventuallyEq eq⟩
    · intro v
      have dφ := (hasFDerivAt_id w).prodMk
        ((hd.differentiableAt one_ne_zero).hasFDerivAt.rpow_const (p := p) (.inl hw.ne'))
      exact DFunLike.congr_fun
        (((hHw.differentiableAt one_ne_zero).hasFDerivAt.comp w dφ).congr_of_eventuallyEq eq).fderiv v

lemma cross (h : Mild p d f z) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, 0 < d w → ContDiffAt ℝ 2 f w ∧
      ∀ v, fderiv ℝ d w v = 0 → ‖fderiv ℝ (fderiv ℝ f) w v‖ ≤ C * ‖v‖ := by
  obtain ⟨L, hc, he⟩ := h.chain
  obtain ⟨C, hC⟩ := exists_gt ‖L z‖
  refine ⟨C, ?_⟩
  filter_upwards [he, hc.norm.eventually (gt_mem_nhds hC)] with w hew hL hw
  refine ⟨(hew hw).1, fun v hv => ?_⟩
  rw [(hew hw).2, hv, mul_zero]
  exact ((L w).le_opNorm _).trans (by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hL.le (norm_nonneg _))

lemma subcritical (h : Mild p d f z) (v : E) :
    Tendsto (fun w => d w • fderiv ℝ (fderiv ℝ f) w v)
      (𝓝[{w | 0 < d w}] z) (𝓝 0) := by
  obtain ⟨L, hc, he⟩ := h.chain
  let j := fun w => (d w • v, (p * d w ^ p) * fderiv ℝ d w v)
  have hj : ContinuousAt j z :=
    (h.cd.continuousAt.smul continuousAt_const).prodMk
      ((continuousAt_const.mul (h.cd.continuousAt.rpow_const (.inr h.pos.le))).mul
        ((h.cd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const))
  have hjz : j z = 0 := by
    simp only [j, h.zero, Real.zero_rpow h.pos.ne', zero_smul, mul_zero, zero_mul,
      Prod.mk_zero_zero]
  have hl : Tendsto (fun w => L w (j w)) (𝓝 z) (𝓝 0) := by
    have hl := (hc.clm_apply hj).tendsto
    rwa [hjz, map_zero] at hl
  refine (hl.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [he] with w hew hw
  change 0 < d w at hw
  rw [(hew hw).2, ← map_smul]
  refine congrArg (L w) (Prod.ext rfl ?_)
  change (p * d w ^ p) * _ = d w * ((p * d w ^ (p - 1)) * _)
  have e := Real.rpow_add hw (p - 1) 1
  rw [sub_add_cancel, Real.rpow_one, mul_comm _ (d w)] at e
  rw [← mul_assoc, mul_left_comm (d w) p, ← e]

end Mild

variable {k M : ℕ} {g : V 4 → Mat 4 4} {z : V 4}

lemma Co.mild (h : Co k M g z) (hk : 1 ≤ k) (hM : 0 < M) (hz : x z = 0) :
    Mild (M : ℝ)⁻¹ x g z := by
  have hp : 0 < (M : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hM)
  have hl := hz.trans_lt zero_lt_two
  let Q (p : V 4 × ℝ) := (p.1 0, ang p.1, p.2)
  refine ⟨hp, hz, contDiffAt_x hl, h.base,
    fun p => fderiv ℝ g (projects M (Q p)), ?_, ?_⟩
  · have hQ : ContDiffAt ℝ 1 Q (z, 0) :=
      ((contDiffAt_apply ..).comp (z, (0 : ℝ)) contDiffAt_fst).prodMk
        (((contDiffAt_ang hl).comp (z, (0 : ℝ)) contDiffAt_fst).prodMk contDiffAt_snd)
    have hd := h.power _ (ok_raises hM hz.ge hl) (projects_raises hM hz.ge hl)
    rw [show raises M z = Q (z, 0) by rw [raises, hz, Real.zero_rpow hp.ne']] at hd
    exact ((hd.of_le (show (1 : ℕ∞ω) ≤ k by exact_mod_cast hk)).comp _ hQ).snd
  · filter_upwards [continuous_x.continuousAt.eventually (gt_mem_nhds hl)] with w hw hw'
    exact congrArg (fderiv ℝ g) (projects_raises hM hw'.le hw).symm

lemma Co.cross_cart (h : Co k M g z) (hk : 1 ≤ k) (hM : 0 < M) (hz : x z = 0) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, 0 < x w → ContDiffAt ℝ 2 g w ∧
      ∀ v, fderiv ℝ x w v = 0 → ‖fderiv ℝ (fderiv ℝ g) w v‖ ≤ C * ‖v‖ :=
  (h.mild hk hM hz).cross

lemma Co.cross_flat {φ : V 4 → V 4} {a : ℝ} {b : V 4}
    (h : Co k M g (φ b)) (hk : 1 ≤ k) (hM : 0 < M) (hz : x (φ b) = 0)
    (hφ : ContDiffAt ℝ 3 φ b) (ha : 0 < a)
    (he : x ∘ φ =ᶠ[𝓝 b] fun w => a * w 0) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 b, 0 < w 0 →
      ContDiffAt ℝ 2 (Coord.pullback φ g) w ∧
      ∀ v u : V 4, v 0 = 0 →
        ‖fderiv ℝ (fderiv ℝ (Coord.pullback φ g)) w v u‖ ≤ C * ‖v‖ * ‖u‖ := by
  let G (q : V 4 × Mat 4 4) := pull q.2 (jacmat φ q.1)
  have hG : ContDiffAt ℝ 2 G (b, g (φ b)) := by
    have hj : ContDiffAt ℝ 2 (fun q : V 4 × Mat 4 4 => jacmat φ q.1) (b, g (φ b)) :=
      (hφ.jacmat (r := 2) le_rfl).comp (g := jacmat φ) (f := Prod.fst)
        (b, g (φ b)) contDiffAt_fst
    exact (hj.matrix_transpose.matrix_mul contDiffAt_snd).matrix_mul hj
  have hm : Mild (M : ℝ)⁻¹ (x ∘ φ) (Coord.pullback φ g) b :=
    ((h.mild hk hM hz).pre (hφ.of_le (by decide))).post hG
  obtain ⟨C, hC⟩ := hm.cross
  refine ⟨C, ?_⟩
  filter_upwards [hC, he.eventuallyEq_nhds] with w hCw hew hw
  let L : V 4 →L[ℝ] ℝ := a • ContinuousLinearMap.proj 0
  have hd : fderiv ℝ (x ∘ φ) w = L :=
    (L.hasFDerivAt.congr_of_eventuallyEq hew).fderiv
  have H := hCw (hew.eq_of_nhds.trans_gt (mul_pos ha hw))
  refine ⟨H.1, fun v u hv => ((fderiv ℝ (fderiv ℝ (Coord.pullback φ g)) w v).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (H.2 v ?_) (norm_nonneg _))⟩
  rw [hd]
  change a * v 0 = 0
  rw [hv, mul_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
