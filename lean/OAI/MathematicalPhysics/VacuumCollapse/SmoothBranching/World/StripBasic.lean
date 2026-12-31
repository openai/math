module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Strip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus

/-!
# More on the outgoing strip

Coordinate derivatives along rulings of the optical strip.
Change of labels at the final face: the label map (from face labels to
fold labels) **and its inverse** are C¹ jointly in optical label and
angle, by the immersion condition at the face.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology
open scoped Matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

namespace Workspace.IsStrip

variable {w : Workspace} {G : RadGraph} {sky : Sky w.N} {s : Strip w.N}
variable (h : w.IsStrip G sky s)
include h
variable {p : ℝ × ℝ × sph 2}

lemma cd_u (hp : p ∈ s.dom) : CdAt w.N line 1 s.u (s.F p) :=
  (h.cd_coord _ hp).fst

lemma cd_T (hp : p ∈ s.dom) : CdAt w.N line 1 s.T (s.F p) :=
  (h.cd_coord _ hp).snd.fst

lemma cd_L (hp : p ∈ s.dom) : CdAt w.N (sph 2) 1 s.L (s.F p) :=
  (h.cd_coord _ hp).snd.snd

lemma cd_ruling (hp : p ∈ s.dom) :
    CdAt line w.N 1 (fun t => s.F (p.1, t, p.2.2)) p.2.1 := by
  have hc : CdAt line Strip.model 1 (fun t => (p.1, t, p.2.2)) p.2.1 :=
    cdAt_const.prodMk ((line.reg_one _).prodMk cdAt_const)
  exact (h.cd _ hp).comp _ hc

lemma ruling (hp : p ∈ s.dom) :
    HasVelAt w.N (fun t => s.F (p.1, t, p.2.2)) (s.vel p) p.2.1 :=
  (h.cd_ruling hp).hasVelAt le_rfl

private lemma left_ruling (hp : p ∈ s.dom) :
    ∀ᶠ t in 𝓝 p.2.1, s.coord (s.F (p.1, t, p.2.2)) = (p.1, t, p.2.2) := by
  have ht : Tendsto (fun t => (p.1, t, p.2.2)) (𝓝 p.2.1) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  exact ht.eventually (h.left _ hp)

lemma u_vel (hp : p ∈ s.dom) : jac w.N line s.u (s.F p) *ᵥ s.vel p = 0 := by
  have hv := ((h.cd_u hp).hasJacAt le_rfl).comp_hasVelAt _ (h.ruling hp)
  apply hv.unique
  apply HasVelAt.congr_of_eventuallyEq (hasVelAt_const (y := p.1))
  exact (h.left_ruling hp).mono fun _ he => congrArg Prod.fst he

lemma T_vel (hp : p ∈ s.dom) : jac w.N line s.T (s.F p) *ᵥ s.vel p = 1 := by
  have hv := ((h.cd_T hp).hasJacAt le_rfl).comp_hasVelAt _ (h.ruling hp)
  apply hv.unique
  apply HasVelAt.congr_of_eventuallyEq (hasVelAt_line_iff.mpr (hasDerivAt_id _))
  exact (h.left_ruling hp).mono fun _ he => congrArg (·.2.1) he

lemma L_vel (hp : p ∈ s.dom) : jac w.N (sph 2) s.L (s.F p) *ᵥ s.vel p = 0 := by
  have hv := ((h.cd_L hp).hasJacAt le_rfl).comp_hasVelAt _ (h.ruling hp)
  apply hv.unique
  apply HasVelAt.congr_of_eventuallyEq (hasVelAt_const (y := p.2.2))
  exact (h.left_ruling hp).mono fun _ he => congrArg (·.2.2) he

lemma vel_ne (hp : p ∈ s.dom) : s.vel p ≠ 0 := by
  intro he
  have hv := h.T_vel hp
  rw [he, Matrix.mulVec_zero] at hv
  exact zero_ne_one hv

lemma null (hp : p ∈ s.dom) : bil (w.h.mat (s.F p)) (s.vel p) (s.vel p) = 0 := by
  obtain ⟨c, hc, hopt⟩ := h.optical _ hp
  have hv := hopt (s.vel p)
  rw [h.u_vel hp] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_left (neg_ne_zero.mpr hc.ne')

lemma causalOn [Lor.PathTheory] {u : ℝ} (hu : |u| < s.ε) (θ : sph 2) :
    w.h.CausalOn (fun t => s.F (u, t, θ)) (Icc 0 1) :=
  Lor.CausalOn.of_vel
    (fun t ht => h.cd_ruling (p := (u, t, θ)) ⟨hu, ht⟩)
    (fun t ht => h.causal (u, t, θ) ⟨hu, ht⟩)

lemma scri_causal [Lor.PathTheory] (fr : sky.Frame w.g w.h w.P w.D)
    (up : w.D \ w.P ⊆ w.Upper) {q : ℝ × sph 2} (hu : |q.1| < s.ε) :
    w.h.Causal w.Upper (s.F (q.1, 0, s.L (sky.e q))) (sky.e q) :=
  ⟨_, h.causalOn hu (s.L (sky.e q)), fun _ ht => h.F_mem ⟨hu, ht⟩, rfl,
    h.F_scri fr up hu⟩

end Workspace.IsStrip

namespace Strip

variable {N : Mfd 4} (s : Strip N) (sky : Sky N)

/-- Re-label an endpoint from face labels to fold labels. Optical label
is preserved. -/
@[expose] def toFold (q : ℝ × sph 2) := (q.1, s.L (sky.e q))

/-- Re-label an endpoint from fold labels to face labels. -/
@[expose] def toSky (q : ℝ × sph 2) :=
  (q.1, Function.invFun (fun θ => s.L (sky.e (q.1, θ))) q.2)

end Strip

namespace Workspace.IsStrip

variable {w : Workspace} {G : RadGraph} {sky : Sky w.N} {s : Strip w.N}
variable (h : w.IsStrip G sky s) (fr : sky.Frame w.g w.h w.P w.D)
  (up : w.D \ w.P ⊆ w.Upper)
variable {q : ℝ × sph 2}
include h fr up

lemma toFold_toSky (hq : |q.1| < s.ε) : s.toFold sky (s.toSky sky q) = q :=
  Prod.ext rfl (Function.rightInverse_invFun (h.bijective fr up hq).surjective q.2)

lemma toSky_toFold (hq : |q.1| < s.ε) : s.toSky sky (s.toFold sky q) = q :=
  Prod.ext rfl (Function.leftInverse_invFun (h.bijective fr up hq).injective q.2)

lemma e_toSky (hq : |q.1| < s.ε) : sky.e (s.toSky sky q) = s.F (q.1, 1, q.2) := by
  have he := h.F_scri fr up (q := s.toSky sky q) hq
  change s.F ((s.toFold sky (s.toSky sky q)).1, 1, (s.toFold sky (s.toSky sky q)).2) = _ at he
  rw [h.toFold_toSky fr up hq] at he
  exact he.symm

lemma cd_toFold (hq : |q.1| < s.ε) :
    CdAt (line ×ᵐ sph 2) (line ×ᵐ sph 2) 1 (s.toFold sky) q := by
  have hc : CdAt w.N (sph 2) 1 s.L (sky.e q) := by
    rw [← h.F_scri fr up hq]
    exact h.cd_L ⟨hq, zero_le_one, le_rfl⟩
  exact (cdAt_fst (line.reg_one _)).prodMk (hc.comp _ (fr.cd_e _ (h.sky_dom hq)))

omit h fr up in
private lemma near (hq : |q.1| < s.ε) : ∀ᶠ q' in 𝓝 q, |q'.1| < s.ε :=
  continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hq)

lemma det_toFold (hq : |q.1| < s.ε) :
    (jac (line ×ᵐ sph 2) (line ×ᵐ sph 2) (s.toFold sky) q).det ≠ 0 := by
  let endMap (p : ℝ × sph 2) := s.F (p.1, 1, p.2)
  have he : endMap ∘ s.toFold sky =ᶠ[𝓝 q] sky.e :=
    (near hq).mono fun _ => h.F_scri fr up
  have hc : CdAt (line ×ᵐ sph 2) w.N 1 endMap (s.toFold sky q) := by
    have ha : CdAt (line ×ᵐ sph 2) Strip.model 1 (fun p => (p.1, 1, p.2)) (s.toFold sky q) :=
      (cdAt_fst (line.reg_one _)).prodMk (cdAt_const.prodMk (cdAt_snd ((sph 2).reg_one _)))
    exact CdAt.comp _ (h.cd _ ⟨hq, zero_le_one, le_rfl⟩) ha
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v v' hv
  apply fr.inj_jac_e q (h.sky_dom hq)
  have hz := jac_comp (M := line ×ᵐ sph 2) (N := line ×ᵐ sph 2) (f := s.toFold sky)
    q hc (h.cd_toFold fr up hq)
  rw [← jac_congr he, hz, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]

lemma cd_toSky (hq : |q.1| < s.ε) :
    CdAt (line ×ᵐ sph 2) (line ×ᵐ sph 2) 1 (s.toSky sky) q := by
  rw [← h.toFold_toSky fr up hq]
  have hp : |(s.toSky sky q).1| < s.ε := hq
  exact (h.cd_toFold fr up hp).cdAt_left_inverse le_rfl (h.det_toFold fr up hp)
    ((near hp).mono fun _ => h.toSky_toFold fr up)

omit fr up in
private lemma lip_on {f : ℝ × sph 2 → ℝ × sph 2}
    (hf : ∀ ⦃p⦄, |p.1| < s.ε → CdAt (line ×ᵐ sph 2) (line ×ᵐ sph 2) 1 f p) :
    ∃ K, LipschitzOnWith K f {p | |p.1| ≤ s.ε / 2} := by
  have hc : IsCompact {p : ℝ × sph 2 | |p.1| ≤ s.ε / 2} := by
    have he : {p : ℝ × sph 2 | |p.1| ≤ s.ε / 2} = Icc (-(s.ε / 2)) (s.ε / 2) ×ˢ univ := by
      ext p
      simp only [mem_ofPred_eq, abs_le, mem_prod, mem_Icc, mem_univ, and_true]
    rw [he]
    exact isCompact_Icc.prod isCompact_univ
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  intro p hp
  have hp' : |p.1| < s.ε := lt_of_le_of_lt hp (half_lt_self h.pos)
  obtain ⟨U, hU, K, hK⟩ := sph.exists_lipschitzOnWith (hf hp')
  exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩

/-- Both label changes are Lipschitz on a half-width strip at the face. -/
lemma bilip :
    ∃ K, LipschitzOnWith K (s.toFold sky) {q | |q.1| ≤ s.ε / 2} ∧
      LipschitzOnWith K (s.toSky sky) {q | |q.1| ≤ s.ε / 2} := by
  obtain ⟨K, hK⟩ := h.lip_on (fun _ hp => h.cd_toFold fr up hp)
  obtain ⟨K', hK'⟩ := h.lip_on (fun _ hp => h.cd_toSky fr up hp)
  exact ⟨max K K', hK.weaken (le_max_left ..), hK'.weaken (le_max_right ..)⟩

/-- Bi-Lipschitz change of angles on the end cut of the cylinder. -/
lemma bilip_zero :
    ∃ K : ℝ, 0 < K ∧ ∀ θ η,
      dist (s.L (sky.e (0, θ))) (s.L (sky.e (0, η))) ≤ K * dist θ η ∧
      dist θ η ≤ K * dist (s.L (sky.e (0, θ))) (s.L (sky.e (0, η))) := by
  obtain ⟨K, hK, hK'⟩ := h.bilip fr up
  refine ⟨(max K 1 : NNReal), ?_, fun θ η => ?_⟩
  · exact NNReal.coe_pos.mpr (zero_lt_one.trans_le (le_max_right ..))
  have hz : |(0 : ℝ)| ≤ s.ε / 2 := by rw [abs_zero]; exact (half_pos h.pos).le
  have ds (θ η : sph 2) : dist ((0 : ℝ), θ) (0, η) = dist θ η := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  have inv (θ) := h.toSky_toFold fr up (q := (0, θ)) (hz.trans_lt (half_lt_self h.pos))
  rw [← ds θ η, ← ds (s.L _) (s.L _)]
  constructor
  · exact (hK.weaken (le_max_left ..)).dist_le_mul (0, θ) hz (0, η) hz
  · have hh := (hK'.weaken (le_max_left K 1)).dist_le_mul
      (s.toFold sky (0, θ)) hz (s.toFold sky (0, η)) hz
    rw [inv, inv] at hh
    exact hh

end Workspace.IsStrip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
