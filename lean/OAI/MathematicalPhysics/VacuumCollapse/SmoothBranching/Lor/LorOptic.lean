module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic

/-!
# Optical functions on a manifold

Intrinsic formulation of the pointwise oriented eikonal equation.
Here `u` increases to the future. We write `optRay` for the corresponding
null vector (minus gradient). We include some basic calculus for
transport between patches, changes of scale, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt

variable {M N : Mfd 4}

def optRay (g : Lor M) (u : M → ℝ) (x : M) : V 4 :=
  -((g.mat x)⁻¹ *ᵥ (jac M line u x 0))

structure OpticAt (g : Lor M) (u : M → ℝ) (x : M) : Prop where
  good : (g.cone x).Good
  cd : CdAt M line 2 u x
  causal : g.causal x (g.optRay u x)
  ne : g.optRay u x ≠ 0
  null : bil (g.mat x) (g.optRay u x) (g.optRay u x) = 0

variable {g g' : Lor M} {u u' : M → ℝ} {x : M} {v : V 4} {r : ℝ}

theorem optRay_congr (hg : g.cone x = g'.cone x) (hu : u =ᶠ[𝓝 x] u') :
    g.optRay u x = g'.optRay u' x := by
  rw [optRay, optRay, jac_congr hu]
  simp only [mat, hg]

theorem OpticAt.congr (h : g.OpticAt u x) (hg : g'.cone x = g.cone x)
    (hu : u' =ᶠ[𝓝 x] u) : g'.OpticAt u' x where
  good := hg.symm ▸ h.good
  cd := h.cd.congr_of_eventuallyEq hu
  causal := by rw [optRay_congr hg hu, Lor.causal, hg]; exact h.causal
  ne := by rw [optRay_congr hg hu]; exact h.ne
  null := by rw [optRay_congr hg hu, mat, hg]; exact h.null

theorem optRay_eq (hg : (g.cone x).Good) (u : M → ℝ) (v : V 4) :
    (jac M line u x *ᵥ v) 0 = -bil (g.mat x) (g.optRay u x) v := by
  rw [optRay, bil_neg_left, hg.bil_raise_left, neg_neg]
  rfl

theorem OpticAt.wTimeAt (h : g.OpticAt u x) : g.WTimeAt u x :=
  ⟨h.cd.of_le (by decide), h.good.mono_iff.mpr h.causal⟩

theorem OpticAt.vel (h : g.OpticAt u x) :
    (jac M line u x *ᵥ g.optRay u x) 0 = 0 := by
  rw [optRay_eq h.good, h.null, neg_zero]

theorem OpticAt.eq_smul (h : g.OpticAt u x) (hv : g.causal x v)
    (he : (jac M line u x *ᵥ v) 0 = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ v = c • g.optRay u x :=
  h.good.eq_smul h.causal h.ne hv (by rwa [optRay_eq h.good, neg_eq_zero] at he)

theorem optRay_scale (h : (g.cone x).Good) (hr : 0 < r)
    (he : g'.cone x = (g.cone x).scale r) (u : M → ℝ) :
    g'.optRay u x = r⁻¹ • g.optRay u x := by
  let := invertibleOfNonzero hr.ne'
  unfold optRay mat
  rw [he, Cone.scale_g, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr h.det_ne),
    invOf_eq_inv, Matrix.smul_mulVec, smul_neg]

theorem OpticAt.scale (h : g.OpticAt u x) (hr : 0 < r)
    (he : g'.cone x = (g.cone x).scale r) :
    g'.OpticAt u x where
  good := he.symm ▸ h.good.scale hr
  cd := h.cd
  causal := by
    rw [optRay_scale h.good hr he, Lor.causal, he, Cone.scale_causal _ hr]
    exact Cone.causal.smul h.causal (inv_nonneg.mpr hr.le)
  ne := by
    rw [optRay_scale h.good hr he]
    exact smul_ne_zero (inv_ne_zero hr.ne') h.ne
  null := by
    have he' : g'.mat x = r • g.mat x := by rw [mat, he]; rfl
    rw [optRay_scale h.good hr he, he', smul_bil, bil_smul_left, bil_smul_right, h.null]
    simp

theorem optRay_reparam (g : Lor M) (hu : CdAt M line 1 u x)
    {φ : ℝ → ℝ} (hc : ContDiffAt ℝ 1 φ (u x)) :
    g.optRay (φ ∘ u) x = deriv φ (u x) • g.optRay u x := by
  have e : jac line line φ (u x) 0 0 = deriv φ (u x) := by
    have e' : (jac line line φ (u x) *ᵥ (fun _ => 1)) 0 = deriv φ (u x) := by
      rw [jac_mulVec]; rfl
    simpa [Matrix.mulVec, dotProduct] using e'
  have d : jac M line (φ ∘ u) x 0 = deriv φ (u x) • jac M line u x 0 := by
    rw [jac_comp x ((cdAt_iff_contDiffAt line line).mpr hc) hu]
    funext i
    simp [Matrix.mul_apply, e]
  rw [optRay, d, Matrix.mulVec_smul, optRay, smul_neg]

theorem OpticAt.reparam (h : g.OpticAt u x) {φ : ℝ → ℝ}
    (hc : ContDiffAt ℝ 2 φ (u x)) (hd : 0 < deriv φ (u x)) :
    g.OpticAt (φ ∘ u) x := by
  refine ⟨h.good, ((cdAt_iff_contDiffAt line line).mpr hc).comp x h.cd, ?_, ?_, ?_⟩ <;>
    rw [g.optRay_reparam (h.cd.of_le (by decide)) (hc.of_le (by decide))]
  · exact Cone.causal.smul h.causal hd.le
  · exact smul_ne_zero hd.ne' h.ne
  · rw [bil_smul_left, bil_smul_right, h.null]
    simp

variable {h : Lor N} {f : M → N} {b : N → ℝ}

theorem optRay_pull (hb : CdAt N line 1 b (f x)) (hf : CdAt M N 1 f x)
    (hd : (jac M N f x).det ≠ 0)
    (he : (h.cone (f x)).pull (jac M N f x) = g.cone x) :
    jac M N f x *ᵥ g.optRay (b ∘ f) x = h.optRay b (f x) := by
  have d : jac M line (b ∘ f) x 0 = (jac M N f x)ᵀ *ᵥ jac N line b (f x) 0 := by
    rw [jac_comp x hb hf, Matrix.mulVec_transpose]
    rfl
  unfold optRay mat
  rw [d, Matrix.mulVec_neg, ← he, Cone.pull_g, raise_pull _ hd]

theorem OpticAt.pull (hb : h.OpticAt b (f x)) (hf : CdAt M N 2 f x)
    (hd : (jac M N f x).det ≠ 0)
    (he : (h.cone (f x)).pull (jac M N f x) = g.cone x) :
    g.OpticAt (b ∘ f) x := by
  have heq := optRay_pull (hb.cd.of_le (by decide)) (hf.of_le (by decide)) hd he
  refine ⟨he ▸ hb.good.pull hd, hb.cd.comp x hf, ?_, ?_, ?_⟩
  · rw [Lor.causal, ← he, Cone.pull_causal _ hd, heq]
    exact hb.causal
  · intro hz
    exact hb.ne (by rw [← heq, hz, Matrix.mulVec_zero])
  · rw [mat, ← he, Cone.pull_g, bil_pull, heq]
    exact hb.null

section Flat
open SmoothBranching.Extensions
variable {H : Lor (flat 4)} {F : V 4 → ℝ} {p : V 4}

theorem optRay_flat (H : Lor (flat 4)) (F : V 4 → ℝ) (p : V 4) :
    H.optRay F p = -((H.mat p)⁻¹ *ᵥ grad F p) := by
  have he : jac (flat 4) line F p 0 = grad F p := by
    funext i
    have h : (jac (flat 4) line F p *ᵥ Pi.single i 1) 0 = grad F p i := by
      rw [jac_mulVec]; rfl
    simpa only [Matrix.mulVec, dotProduct_single_one] using h
  rw [optRay, he]

theorem opticAt_iff_optical {a : V 4 → Mat 4 4} (ha : Sliced (a p)) :
    (ofSlice a).OpticAt F p ↔ ContDiffAt ℝ 2 F p ∧ Bichar.Optical a F p := by
  let w := (ofSlice a).optRay F p
  have ew : w = -((a p)⁻¹ *ᵥ grad F p) := optRay_flat ..
  have e₀ : bil (a p)⁻¹ (grad F p) (grad F p) = bil (a p) w w := by
    rw [ew, bil_neg_neg, ha.bil_raise]
  have ep : ((a p)⁻¹ *ᵥ grad F p) 0 < 0 ↔ 0 < w 0 := by
    rw [ew, Pi.neg_apply, neg_pos]
  rw [Bichar.Optical, e₀, ep, ← cdAt_iff_contDiffAt (flat 4) line]
  constructor
  · exact fun h => ⟨h.cd, h.null, ha.causal_pos h.causal h.ne⟩
  · rintro ⟨hc, h0, hp⟩
    exact ⟨ha.good, hc, ha.causal_iff.mpr ⟨h0.le, hp.le⟩,
      fun hz => hp.ne' (congrFun hz 0), h0⟩

theorem optRay_contDiffAt {k : ℕ∞ω}
    (hH : ContDiffAt ℝ k H.mat p) (hd : (H.mat p).det ≠ 0)
    (hF : ContDiffAt ℝ (k + 1) F p) :
    ContDiffAt ℝ k (H.optRay F) p := by
  have h : ContDiffAt ℝ k (grad F) p :=
    contDiffAt_pi.mpr fun _ =>
      (hF.fderiv_right le_rfl).clm_apply contDiffAt_const
  rw [show H.optRay F = _ from funext (optRay_flat H F)]
  exact ((hH.matrix_inv hd).matrix_mulVec h).neg

end Flat

theorem Regular.optRay_cd {k : ℕ∞ω} {U : Set M}
    (hg : g.Regular k U) (hx : x ∈ U) (hu : CdAt M line (k + 1) u x) :
    CdAt M (M.TM hg.reg₂) k (fun y => ⟨y, g.optRay u y⟩) x := by
  have hr : CdAt M M (k + 1) id x := hg.reg.cdAt (hg.isOpen.mem_nhds hx)
  refine (cdAt_tangent_iff_of_reg hr (M.mem x)).mpr ⟨hr.of_le le_self_add, ?_⟩
  let e := M.chart x
  have he : x ∈ e.source := M.mem x
  have hc := cdAt_chart hr he
  have hb : CdAt (flat 4) line (k + 1) (u ∘ e.symm) (e x) :=
    CdAt.comp _ (by rwa [e.left_inv he]) (cdAt_chart_symm hr he)
  have hi := g.isoEmb_chart_symm₁ (M.isChart x)
  have hd : ((g.inChart e).cone (e x)).Good :=
    hi.good (e.map_source he) (by rw [e.left_inv he]; exact hg.good _ hx)
  have ho : ContDiffAt ℝ k ((g.inChart e).optRay (u ∘ e.symm)) (e x) :=
    optRay_contDiffAt (hg.smooth x hx x he) hd.det_ne
      ((cdAt_iff_contDiffAt (flat 4) line).mp hb)
  refine (((cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr ho).comp x
    (hc.of_le le_self_add)).congr_of_eventuallyEq ?_
  have hb1 : ContDiffAt ℝ 1 (u ∘ e.symm) (e x) :=
    (cdAt_iff_contDiffAt (flat 4) line).mp (hb.of_le le_add_self)
  filter_upwards [e.open_source.eventually_mem he,
    hc.continuousAt.eventually (hb1.eventually (by decide))] with y hy hb'
  change jac M (flat 4) e y *ᵥ g.optRay u y = (g.inChart e).optRay (u ∘ e.symm) (e y)
  have heq : u =ᶠ[𝓝 y] (u ∘ e.symm) ∘ e :=
    (e.open_source.eventually_mem hy).mono fun z hz => congrArg u (e.left_inv hz).symm
  have i := g.isoEmb_chart₁ (M.isChart x)
  rw [optRay_congr rfl heq]
  exact optRay_pull ((cdAt_iff_contDiffAt (flat 4) line).mpr hb') (i.cdAt_one hy)
    (i.det _ hy) (i.cone _ hy)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
