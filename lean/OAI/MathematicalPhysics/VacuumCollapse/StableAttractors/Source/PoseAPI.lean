module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Extension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Run -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Moving charts and the frame tangent isomorphism

[V] F1.

Properties of the spatial chart of a valid pose, infinitesimal
precomposition, action isomorphism, and induced spacetime chart.

The core of the isomorphism proof is `ker` (injectivity). Suppose
`z.action w` is the data of a dilator (zero for `ker`, general
for `pin_neutral`). `field_here` relates precomposition to the
variation coordinates (`w`). Hence the angular polynomial of `w`
is determined through degree N (`neutral_ang`); the graph polynomial
vanishes through degree N+1 (`neutral_graph`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Extensions
open scoped Est

open Cyl _root_.Filter Topology

variable {c : Config}

-- begin internal

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F → F} {p : E} {x : F}

private theorem reg_inv {g : E → F → F} {y : F}
    (h : ∀ᶠ q in 𝓝 p, Function.LeftInverse (g q) (f q)) (hy : f p x = y)
    (hf : CAt ⊤ (Function.uncurry f) (p, x))
    (hi : Function.Injective (fderiv ℝ (f p) x)) :
    CAt ⊤ (Function.uncurry g) (p, y) := by
  subst y
  have r := CAt.inverse_facts (k := ⊤) (contDiffAt_fst.prodMk hf) le_top
    (triangular_injective (hf.diff le_top) hi)
  exact (r.2.1 (fun q => (q.1, g q.1 q.2))
    ((continuous_fst.continuousAt.eventually h).mono fun _ hp => Prod.ext rfl (hp _))).snd
end

private theorem vertical {F : X 3 → X 3} {v : ℝ} {θ : X 2}
    (h : CAt 1 F (here v θ)) :
    HasDerivAt (fun t => F (here t θ) 0) (pd 0 F (here v θ) 0) v :=
  hasDerivAt_pi.mp (h.diff1.along_path ((X.hasDerivAt_time v θ).const_add focus) rfl) 0

-- end internal

namespace Pose

theorem isOpen_valid : IsOpen {z : Pose c | z.Valid} := /-impl-/
  isOpen_valid_aux

theorem extension : Extension (fwd (c := c)) := /-impl-/
  extension_aux

namespace Valid
variable {z : Pose c} (hz : z.Valid)
include hz

theorem eventually : ∀ᶠ w in 𝓝 z, w.Valid := /-impl-/
  hz.eventually_aux

theorem axes_pos (i : Fin 2) : 0 < z.axes i i := /-impl-/
  hz.axes_pos_aux i

theorem axes_det : 0 < z.axes.det := /-impl-/
  hz.axes_det_aux

theorem smooth_fwd (x : X 3) :
    CAt ⊤ (Function.uncurry Pose.fwd) (z, x) := /-impl-/
  extension.smooth z hz x

theorem fwd_reg (x : X 3) : CAt ⊤ z.fwd x := /-impl-/
  (hz.smooth_fwd x).right

theorem back_fwd (x : X 3) : z.back (z.fwd x) = x := /-impl-/
  Function.leftInverse_invFun (extension.bijective z hz).1 x

theorem fwd_back (x : X 3) : z.fwd (z.back x) = x := /-impl-/
  Function.rightInverse_invFun (extension.bijective z hz).2 x

theorem fwd_det (x : X 3) : 0 < (jac z.fwd x).det := /-impl-/ by
  let y := focus + (1 : X 3)
  have hy : 0.04 < dist y focus := by rw [dist_eq_norm]; simp [y]; norm_num
  have e : z.fwd =ᶠ[𝓝 y] id := by
    have hd : Continuous (fun x => dist x focus) := continuous_id.dist continuous_const
    filter_upwards [(hd.continuousAt (x := y)).eventually (lt_mem_nhds hy)] with a ha
    exact extension.support z hz a (by rw [← dist_eq_norm]; exact ha.le)
  have hc : Continuous (fun x => (jac z.fwd x).det) :=
    continuous_iff_continuousAt.mpr fun x =>
      (jac_reg ((hz.fwd_reg x).lower (l := 0 + 1) le_top)).det.continuousAt
  by_contra! hx
  obtain ⟨a, -, ha⟩ := isPreconnected_univ.intermediate_value
    (Set.mem_univ x) (Set.mem_univ y) hc.continuousOn (Set.mem_Icc.mpr
      ⟨hx, by rw [jac_congr e, jac_id, Mat.det_one]; exact zero_le_one⟩)
  exact extension.nonsingular z hz a ha

theorem smooth_back (x : X 3) :
    CAt ⊤ (Function.uncurry Pose.back) (z, x) := /-impl-/ by
  exact reg_inv (hz.eventually.mono fun _ h => h.back_fwd) (hz.fwd_back x)
    (hz.smooth_fwd _) (jac_det_ne_iff.mp (hz.fwd_det _).ne')

theorem back_reg (x : X 3) : CAt ⊤ z.back x := /-impl-/
  (hz.smooth_back x).right

theorem back_jac (x : X 3) : jac z.back x = (jac z.fwd (z.back x)).inv := /-impl-/ by
  symm
  apply Mat.inv_eq_right_inv
  rw [← jac_comp ((hz.fwd_reg _).diff le_top) ((hz.back_reg x).diff le_top),
      show z.fwd ∘ z.back = id from funext hz.fwd_back, jac_id]

theorem back_det (x : X 3) : 0 < (jac z.back x).det := /-impl-/ by
  rw [hz.back_jac, Mat.det_inv]
  exact inv_pos.mpr (hz.fwd_det _)

theorem fwd_germ : z.fwd =ᶠ[𝓝 focus] z.model := /-impl-/ by
  have ht : Tendsto (fun y => (z, y)) (𝓝 focus) (𝓝 (z, focus)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ht.eventually (extension.model z hz)

theorem center_near : ‖z.center - focus‖ < 0.011 := /-impl-/ by
  rw [center, hz.fwd_germ.eq_of_nhds]
  exact hz.near

theorem fwd_support (x : X 3) (hx : 0.04 ≤ ‖x - focus‖) : z.fwd x = x := /-impl-/
  extension.support z hz x hx

theorem back_support (x : X 3) (hx : 0.04 ≤ ‖x - focus‖) : z.back x = x := /-impl-/ by
  have h := hz.back_fwd x
  rwa [hz.fwd_support x hx] at h

theorem fwd_strip (x : X 3) :
    |(z.fwd x - focus) 0| < 0.03 ↔ |(x - focus) 0| < 0.03 := /-impl-/ by
  constructor
  · contrapose!
    intro hx
    simpa only [Pi.sub_apply, extension.outside z hz x hx] using hx
  · intro hx
    obtain ⟨v, θ, rfl⟩ : ∃ v θ, x = here v θ :=
      ⟨(x-focus) 0, X.tail (x-focus), by rw [here, X.cons_tail]; simp⟩
    have hx' : |v| < 0.03 := by simpa [here] using hx
    let f := fun t => (z.fwd (here t θ) - focus) 0
    have der (t : ℝ) : HasDerivAt f (pd 0 z.fwd (here t θ) 0) t :=
      (vertical ((hz.fwd_reg _).lower le_top)).sub_const _
    have mono : StrictMonoOn f (Set.Icc (-0.03) 0.03) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..)
        (fun t _ => (der t).continuousAt.continuousWithinAt)
      intro t ht
      rw [interior_Icc] at ht
      rw [(der t).deriv]
      exact (extension.vertical z hz _ (by simpa [here] using abs_lt.mpr ht)).1
    have e (t : ℝ) (ht : 0.03 ≤ |t|) : f t = t := by
      unfold f
      rw [Pi.sub_apply, extension.outside z hz _ (by simpa [here] using ht)]
      simp [here]
    change |f v| < _
    obtain ⟨hl, hu⟩ := abs_lt.mp hx'
    have hv : v ∈ Set.Icc (-0.03) 0.03 := ⟨hl.le, hu.le⟩
    apply abs_lt.mpr
    exact ⟨(e _ (by norm_num)).symm.trans_lt (mono (Set.left_mem_Icc.mpr (by norm_num)) hv hl),
      (mono hv (Set.right_mem_Icc.mpr (by norm_num)) hu).trans_eq (e _ (by norm_num))⟩

theorem back_strip (x : X 3) :
    |(z.back x - focus) 0| < 0.03 ↔ |(x - focus) 0| < 0.03 := /-impl-/ by
  rw [← hz.fwd_strip, hz.fwd_back]

theorem fwd_vertical (x : X 3) (hx : |(x - focus) 0| < 0.03) :
    0 < pd 0 z.fwd x 0 ∧ X.tail (pd 0 z.fwd x) = 0 := /-impl-/
  extension.vertical z hz x hx

-- begin internal

private theorem vertical_inv (x : X 3) (hx : |(x - focus) 0| < 0.03) :
    (jac z.fwd x).inv.mv (axis (X 3) 0) = (pd 0 z.fwd x 0)⁻¹ • axis (X 3) 0 := by
  apply Mat.det_ne_iff.mp (hz.fwd_det x).ne'
  rw [Mat.mv_inv_mv (hz.fwd_det x).ne', Mat.mv_smul, jac_mv]
  obtain ⟨hp, he⟩ := hz.fwd_vertical x hx
  change _ = _ • pd 0 z.fwd x
  apply X.ext_tail
  · simp [hp.ne']
  · rw [X.tail_smul, he, smul_zero]
    funext i; simp [X.tail_apply]

private theorem cot_vert (a : Ray.Phase 3) (hx : |(a.1 - focus) 0| < 0.03) :
    (z.cot a).2 0 = (pd 0 z.fwd a.1 0)⁻¹ * a.2 0 := by
  have e := (jac z.fwd a.1).inv.dot_tp_mv a.2 (axis (X 3) 0)
  rw [hz.vertical_inv _ hx] at e
  rw [dotProduct_smul] at e
  simpa [dotProduct, Fin.sum_univ_succ, cot] using e

-- end internal

theorem back_vertical (x : X 3) (hx : |(x - focus) 0| < 0.03) :
    0 < pd 0 z.back x 0 ∧ X.tail (pd 0 z.back x) = 0 := /-impl-/ by
  have ha := (hz.back_strip x).mpr hx
  rw [pd, ← jac_mv, hz.back_jac, hz.vertical_inv _ ha]
  constructor
  · simpa using inv_pos.mpr (hz.fwd_vertical _ ha).1
  · rw [X.tail_smul]
    funext i; simp [X.tail_apply]

theorem smooth_jac (x : X 3) :
    CAt ⊤ (fun p => jac p.1.fwd p.2) (z, x) := /-impl-/ by
  have : CAt ⊤ (fun p => fderiv ℝ p.1.fwd p.2) (z, x) :=
    (hz.smooth_fwd x).fderiv_snd le_top
  unfold jac
  est

theorem smooth_cot (a : Ray.Phase 3) :
    CAt ⊤ (Function.uncurry Pose.cot) (z, a) := /-impl-/ by
  have q : CAt ⊤ (fun p => (p.1, p.2.1)) (z, a) := by est
  have hf := q.thenPost (hz.smooth_fwd _)
  have hj := q.thenPost (hz.smooth_jac _)
  exact hf.prodMk ((hj.matInv (hz.fwd_det _).ne').tp.mv contDiffAt_snd.snd)

theorem ray_vert : z.ray.2 0 = - z.slope⁻¹ := /-impl-/ by
  unfold ray
  rw [hz.cot_vert _ (by norm_num [lift, pole])]
  have hs : pd 0 z.fwd focus 0 = z.slope := by
    rw [pd_congr _ hz.fwd_germ, show focus = here 0 0 by simp [here]]
    have hp : CAt 1 z.model (here 0 0) := (z.smooth_model _).right.lower le_top
    rw [← (vertical hp).deriv]
    simp [Pose.model, here]
  simp [lift, pole, hs]

theorem ray_neg : z.ray.2 0 < 0 := /-impl-/ by
  rw [hz.ray_vert]
  simpa using hz.pos

theorem cot_neg (a : Ray.Phase 3) (hx : |(a.1 - focus) 0| < 0.03) :
    (z.cot a).2 0 < 0 ↔ a.2 0 < 0 := /-impl-/ by
  rw [hz.cot_vert a hx]
  simpa only [mul_zero] using
    mul_lt_mul_iff_right₀ (inv_pos.mpr (hz.fwd_vertical _ hx).1) (b := a.2 0) (c := 0)

theorem smooth_dt (w : Pose c) (x : X 3) :
    CAt ⊤ (fun p => Pose.dt p.1 p.2.1 p.2.2) (z, w, x) := /-impl-/ by
  have q : CAt ⊤ (fun p => (p.1, p.2.2)) (z, w, x) := by est
  exact (q.thenPost ((hz.smooth_fwd x).fderiv_fst le_top)).clm_apply contDiffAt_snd.fst

theorem smooth_field (w : Pose c) (x : X 3) :
    CAt ⊤ (fun p => Pose.field p.1 p.2.1 p.2.2) (z, w, x) := /-impl-/ by
  have hj := CAt.thenPost (by est : CAt ⊤ (fun p => (p.1, p.2.2)) (z, w, x)) (hz.smooth_jac _)
  exact (hj.matInv (hz.fwd_det _).ne').mv (hz.smooth_dt _ _)

theorem smooth_action (w : Pose c) :
    CAt ⊤ (Function.uncurry Pose.action) (z, w) := /-impl-/ by
  apply read_reg
  simp only [top_add]
  unfold Function.uncurry fiber
  have h := CAt.thenPost (by est : CAt ⊤ (fun p => (p.1.1, p.1.2, p.2.1)) ((z, w), pole))
    (hz.smooth_field _ _)
  est

/-- Exact triangular formula for infinitesimal precomposition. -/
theorem field_here (w : Pose c) :
    ∀ᶠ p in 𝓝 ((0, 0) : ℝ × X 2),
      let q := z.angular p.2 - z.angular 0
      let S := z.field w (here p.1 p.2)
      fderiv ℝ z.angular p.2 (X.tail S) = w.angular p.2 ∧
      z.slope * S 0 = w.slope * p.1 + w.graph q - fderiv ℝ z.graph q (w.angular 0) := /-impl-/ by
  have ht : Tendsto (fun p => (z, here p.1 p.2)) (𝓝 (0, 0)) (𝓝 (z, focus)) := by
    have : CAt 0 (fun p => (z, here p.1 p.2)) (0, 0) := by unfold here; est
    simpa [ContinuousAt, here] using this.continuousAt
  filter_upwards [ht.eventually (extension.model z hz).eventually_nhds] with p hp
  obtain ⟨v, θ⟩ := p
  dsimp only at hp ⊢
  let x := here v θ
  let S := z.field w x
  -- Perturb z by w and x by -S; image stationary to first order.
  have a := Run.line z w
  have b := Run.line x (-S)
  have ab := a.pair b
  have hf := (hz.smooth_fwd x).diff le_top
  have he := (ab.map hf).cong (ab.tend.eventually hp)
  rw [fderiv_uncurry hf, map_neg,
    show fderiv ℝ z.fwd x S = fderiv ℝ (fun p : Pose c => p.fwd x) z w from by
      rw [← jac_mv]; exact Mat.mv_inv_mv (hz.fwd_det x).ne' _, add_neg_cancel] at he
  have m := he.sub (Run.const focus)
  simp only [model, here, add_sub_cancel_left] at m
  have y := b.sub (Run.const focus)
  rw [show x - focus = X.cons v θ from by simp [x, here], sub_zero] at y
  -- Angular component: δΘ(θ) + dΘ·δθ = 0.
  have dθ := y.tail
  rw [X.tail_cons, X.tail_neg] at dθ
  have av := a.act dθ ((smooth_angular z θ).diff le_top)
    (by intro; simp [angular_add, angular_smul])
  have a0 := a.act (Run.const 0) ((smooth_angular z 0).diff le_top)
    (by intro; simp [angular_add, angular_smul])
  rw [map_zero, add_zero] at a0
  have e : w.angular θ + fderiv ℝ z.angular θ (-X.tail S) = 0 := by
    have mt := m.tail
    simp only [X.tail_cons, sub_zero, X.tail_zero] at mt
    exact av.der.unique mt.der
  constructor
  · rw [map_neg] at e
    exact (sub_eq_zero.mp e).symm
  rw [e] at av
  -- Vertical: argument of graph thus moving by -δΘ(0).
  have gr := a.act (av.sub a0) ((smooth_graph z _).diff le_top)
    (by intro; simp [graph_add, graph_smul])
  have vl := ((a.eval .vert).mul (y.eval 0)).add gr
  have mv := m.eval 0
  simp only [X.cons_zero, Pi.neg_apply, zero_sub, map_neg] at vl
  simp only [X.cons_zero, sub_zero, Pi.zero_apply] at mv
  have d := vl.der.unique mv.der
  change z.slope * S 0 = w.slope * v + _ - _
  unfold slope
  linarith only [d]

theorem field_reg (w : Pose c) (x : X 3) :
    CAt ⊤ (z.field w) x := /-impl-/
  (hz.smooth_field w x).right.right

theorem action_vert (w : Pose c) :
    z.slope * z.action w .vert = w.slope := /-impl-/ by
  let f (v : ℝ) := z.field w (here v 0) 0
  have hr : CAt 1 f 0 := by unfold f here; est [hz.field_reg w]
  have hd : HasDerivAt (fun v => z.slope * f v) w.slope 0 := by
    have h := hz.field_here w
    have h0 := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h
    let A := w.graph (z.angular 0 - z.angular 0)
    let B := fderiv ℝ z.graph (z.angular 0 - z.angular 0) (w.angular 0)
    have : HasDerivAt (fun v : ℝ => w.slope * v + A - B) w.slope 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul w.slope).add_const A).sub_const B
    exact this.congr_of_eventuallyEq (h0.mono fun _ e => e.2)
  rw [action, fiber_vert _ ((hz.field_reg _ _).lower le_top)]
  exact (hr.diff1.hasDerivAt.const_mul z.slope).unique hd

-- begin internal

omit hz in
private theorem through {n : ℕ} {f g : X 2 → ℝ} (hf : CAt n f 0) (hg : CAt n g 0)
    (h : ∀ a : AM n, pds a.list f 0 = pds a.list g 0) :
    JEq 0 n f g := by
  refine ⟨hf, hg, fun w hw => ?_⟩
  have hp := (AM.perm_counts (n := n) ⟨w, Nat.cast_le.mp hw⟩).symm
  exact (pds_perm hp (hf.lower hw)).trans ((h _).trans (pds_perm hp (hg.lower hw)).symm)

omit hz in
private theorem ang_reg (z : Pose c) (x : X 2) : CAt ⊤ z.angular x :=
  (z.smooth_angular x).right

section
open scoped PD
variable {w : Pose c} {v : Rates} (he : z.action w = (target c v).1)
include he

private theorem neutral_field :
    JEq 0 (c.N+1) (fun θ => z.field w (here 0 θ) 0) (fun _ => 0) ∧
    JEq 0 c.N (fun θ => X.tail (z.field w (here 0 θ))) (fun θ => v.b * θ) := by
  have hs := hz.field_reg w
  constructor
  · rw [← Nat.cast_add_one]
    apply through (by unfold here; est) (by est)
    intro a
    rw [← fiber_pure, pds_zero]
    exact (congrFun he _).trans (target_pure ..)
  · apply JEq.pi
    intro i
    apply through (by unfold here; est) (by est)
    intro a
    have e := congrFun he (.angular i a)
    unfold action target at e
    dsimp only at e
    rw [fiber_angular _ ((hs _).lower le_top),
      fiber_angular _ (by unfold dilator; est)] at e
    simpa [here, dilator, X.tail_apply] using e

private theorem neutral_ang :
    JEq 0 c.N w.angular (fun θ => fderiv ℝ z.angular θ (v.b * θ)) := by
  have ht := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hz.field_here w)
  have hd : CAt ⊤ (fderiv ℝ z.angular) 0 := (ang_reg z 0).fderiv_c le_top
  refine (JEq.of_eq ((ang_reg w 0).lower le_top)
    (ht.mono fun _ e => e.1.symm)).trans ?_
  have hg := (JEq.refl (by est : CAt c.N (fun θ : X 2 => θ) 0)).prodMk
    (hz.neutral_field he).2
  exact hg.post (p := fun q => fderiv ℝ z.angular q.1 q.2) (by est)

private theorem neutral_graph :
    JEq 0 (c.N+1) w.graph (fun _ => 0) := by
  -- Change of angular variables is locally invertible.
  let F (θ : X 2) := z.angular θ - z.angular 0
  have hf : CAt ⊤ F 0 := (ang_reg z 0).sub contDiffAt_const
  obtain ⟨g, hg, left, right⟩ := hf.exists_inverse le_top (by
    unfold F; rw [fderiv_sub_const]; exact jac_det_ne_iff.mp hz.axes_det.ne')
  have h0 := left.self_of_nhds
  rw [show F 0 = 0 from sub_self _] at hg h0 right
  have ha : w.angular 0 = 0 := by rw [(hz.neutral_ang he).value]; simp
  -- Evaluate along the inverse. The field's vertical component
  -- has zero jet there by neutral_field; so the graph does too.
  have eg : (fun a => z.slope * z.field w (here 0 (g a)) 0) =ᶠ[𝓝 0] w.graph := by
    have tg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt, h0] using hg.continuousAt
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tg).eventually (hz.field_here w), right] with a h e
    dsimp [F] at e
    simpa [e, ha] using h.2
  have j := (hz.neutral_field he).1.post (p := fun x => z.slope * x) (by est)
  have j' := JEq.pre (by rw [h0]; exact j) (hg.lower le_top)
  simpa [Function.comp_def] using (JEq.of_eq j'.left eg).symm.trans j'

private theorem neutral_axes (hn : 1 ≤ c.N) (i : Fin 2) :
    w.axes i i = z.axes i i * v.b i := by
  have d : pd i w.angular 0 = pd i (fun θ => fderiv ℝ z.angular θ (v.b * θ)) 0 :=
    (hz.neutral_ang he).jets [i] (by simpa)
  have h : CAt 1 (fderiv ℝ z.angular) 0 := (ang_reg z 0).fderiv_c le_top
  have m : pd i (fun θ => v.b * θ) 0 = v.b i • axis (X 2) i := by
    pdiff
    funext j
    by_cases e : j = i <;> simp [e]
  rw [pd_eval _ h.diff1 (by fun_prop), m, mul_zero, map_zero, map_smul] at d
  simp only [zero_add] at d
  change pd i w.angular 0 i = pd i z.angular 0 i * _
  rw [d, mul_comm]
  rfl

end

private theorem ker (w : Pose c) (h : z.action w = 0) : w = 0 := by
  have he : z.action w = (target c 0).1 := by rw [h, ← targetL_apply, map_zero]; rfl
  funext i
  cases i with
  | vert =>
    change w.slope = 0
    rw [← hz.action_vert, h]
    simp
  | pure a =>
    have e := (hz.neutral_graph he).jets a.list (by
      rw [a.length_list, ← Nat.cast_add_one]
      exact Nat.cast_le.mpr a.deg_le)
    rwa [pds_zero, pds_graph] at e
  | angular i a =>
    rw [← pds_angular w, (hz.neutral_ang he).jets a.list (by
      rw [a.length_list]
      exact Nat.cast_le.mpr a.deg_le)]
    rw [show Rates.b 0 = 0 from rfl]
    simp

private theorem fiber_field (w : Pose c) : CAt (c.N+1) (fiber (z.field w)) pole :=
  fiber_reg ((hz.field_reg w _).lower le_top)

private def A (h : z.Valid) : Pose c →ₗ[ℝ] Pose c where
  toFun := z.action
  map_add' w v := by
    unfold action
    rw [← read_add c (h.fiber_field _) (h.fiber_field _)]
    congr 1
    funext
    simp [fiber, field, dt, Mat.mv_add, dotProduct_add]
  map_smul' r w := by
    change _ = r • _
    unfold action
    rw [← read_smul c (h.fiber_field _)]
    congr 1
    funext
    simp [fiber, field, dt, dotProduct_smul]

-- end internal

omit hz in
def iso (_hz : z.Valid) : Pose c ≃L[ℝ] Pose c := /-impl-/
  (LinearEquiv.ofInjectiveEndo _hz.A (LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr _hz.ker))).toContinuousLinearEquiv

theorem iso_apply (w : Pose c) : hz.iso w = z.action w := /-impl-/ by rfl

theorem iso_symm_apply (w : Pose c) : hz.iso.symm w = z.unaction w := /-impl-/ by
  apply hz.iso.injective
  rw [hz.iso.apply_symm_apply, hz.iso_apply]
  have hs : Function.Surjective z.action := hz.iso.surjective
  exact (Function.rightInverse_invFun hs w).symm

theorem unaction_action (w : Pose c) : z.unaction (z.action w) = w := /-impl-/ by
  rw [← hz.iso_apply, ← hz.iso_symm_apply, hz.iso.symm_apply_apply]

theorem action_unaction (w : Pose c) : z.action (z.unaction w) = w := /-impl-/ by
  rw [← hz.iso_apply, ← hz.iso_symm_apply, hz.iso.apply_symm_apply]

theorem smooth_unaction (w : Pose c) :
    CAt ⊤ (Function.uncurry Pose.unaction) (z, w) := /-impl-/ by
  refine reg_inv (hz.eventually.mono fun _ h => h.unaction_action) (hz.action_unaction w)
    (hz.smooth_action _) ?_
  rw [← show (hz.iso : Pose c → Pose c) = z.action from funext hz.iso_apply,
    hz.iso.hasFDerivAt.fderiv]
  exact hz.iso.injective

end Valid
end Pose

namespace Frame.Valid
variable {z : Frame c} (hz : z.Valid)
include hz

-- We use "frame" to avoid dot conflicts after unfolding Frame.Valid.

theorem smooth_frameAction (w : Frame c) :
    CAt ⊤ (Function.uncurry Frame.action) (z, w) := /-impl-/ by
  have h : z.1.Valid := hz
  exact (CAt.thenPost (by est : CAt ⊤ (fun p => (p.1.1, p.2.1)) (z, w))
    (h.smooth_action _)).prodMk contDiffAt_snd.snd

theorem smooth_frameUnaction (w : Frame c) :
    CAt ⊤ (Function.uncurry Frame.unaction) (z, w) := /-impl-/ by
  have h : z.1.Valid := hz
  exact (CAt.thenPost (by est : CAt ⊤ (fun p => (p.1.1, p.2.1)) (z, w))
    (h.smooth_unaction _)).prodMk contDiffAt_snd.snd

omit hz in
def frameIso (_hz : z.Valid) : Frame c ≃L[ℝ] Frame c := /-impl-/
  (Pose.Valid.iso _hz).prodCongr (.refl ..)

theorem frameIso_apply (w : Frame c) : hz.frameIso w = z.action w := /-impl-/ by rfl

theorem frameIso_symm_apply (w : Frame c) : hz.frameIso.symm w = z.unaction w := /-impl-/ by
  exact Prod.ext (Pose.Valid.iso_symm_apply hz _) rfl

theorem frameUnaction_action (w : Frame c) : z.unaction (z.action w) = w := /-impl-/ by
  exact Prod.ext (Pose.Valid.unaction_action hz _) rfl

theorem frameAction_unaction (w : Frame c) : z.action (z.unaction w) = w := /-impl-/ by
  exact Prod.ext (Pose.Valid.action_unaction hz _) rfl

/-- Infinitesimal independent rescalings change the four pins independently. -/
theorem pin_neutral (hn : 1 ≤ c.N) (w : Rates) :
    (z.unaction (target c w)).pin =
      ![z.1.slope * w.κ, z.1.axes 0 0 * w.b 0, z.1.axes 1 1 * w.b 1, w.ω] := /-impl-/ by
  have h : z.1.Valid := hz
  have he : z.1.action (z.unaction (target c w)).1 = (target c w).1 := h.action_unaction _
  rw [pin, h.neutral_axes he hn, h.neutral_axes he hn, ← h.action_vert, he, target_vert]
  rfl

end Frame.Valid

def Frame.pinL : Frame c →L[ℝ] X 4 := /-impl-/ by
  refine LinearMap.toContinuousLinearMap {
    toFun := pin
    map_add' := ?_
    map_smul' := ?_
  }
  · intro z w
    have e (i : Fin 2) : (z.1+w.1).axes i i = z.1.axes i i + w.1.axes i i := by
      unfold Pose.axes
      rw [Pose.angular_add, jac_apply]
      exact congrFun (pd_add i ((Pose.Valid.ang_reg _ _).diff le_top)
        ((Pose.Valid.ang_reg _ _).diff le_top)) i
    simp only [pin, Prod.fst_add, e]
    funext i; fin_cases i <;> rfl
  · intro a z
    have e (i : Fin 2) : (a • z.1).axes i i = a • z.1.axes i i := by
      unfold Pose.axes
      rw [Pose.angular_smul, jac_apply]
      exact congrFun (pd_clm i (a • ContinuousLinearMap.id ℝ _)
        ((Pose.Valid.ang_reg _ _).diff le_top)) i
    simp only [pin, Prod.smul_fst, e]
    funext i; fin_cases i <;> rfl

theorem Frame.pinL_apply (z : Frame c) : Frame.pinL z = z.pin := /-impl-/ by rfl

section
variable {z : ℝ → Pose c} {x : X 4} {k : ℕ∞}

@[simp] theorem chart_time (z : ℝ → Pose c) (x : X 4) : chart z x 0 = x 0 := /-impl-/ by
  simp [chart]

@[simp] theorem unchart_time (z : ℝ → Pose c) (x : X 4) : unchart z x 0 = x 0 := /-impl-/ by
  simp [unchart]

theorem chart_reg (hz : CAt k z (x 0)) (hv : (z (x 0)).Valid) : CAt k (chart z) x := /-impl-/ by
  change CAt _ (fun y => X.cons (y 0) (Function.uncurry Pose.fwd (z (y 0), X.tail y))) _
  est [hv.smooth_fwd]

theorem unchart_reg (hz : CAt k z (x 0)) (hv : (z (x 0)).Valid) : CAt k (unchart z) x := /-impl-/ by
  change CAt _ (fun y => X.cons (y 0) (Function.uncurry Pose.back (z (y 0), X.tail y))) _
  est [hv.smooth_back]

theorem unchart_chart (hv : (z (x 0)).Valid) : unchart z (chart z x) = x := /-impl-/ by
  simp [unchart, chart, hv.back_fwd]

theorem chart_unchart (hv : (z (x 0)).Valid) : chart z (unchart z x) = x := /-impl-/ by
  simp [unchart, chart, hv.fwd_back]

theorem chart_mv (hz : CAt 1 z (x 0)) (hv : (z (x 0)).Valid) (w : X 4) :
    (jac (chart z) x).mv w = X.cons (w 0) (
      (w 0) • (z (x 0)).dt (deriv z (x 0)) (X.tail x) +
      (jac (z (x 0)).fwd (X.tail x)).mv (X.tail w)) := /-impl-/ by
  have a := Run.line x w
  have r := a.map (chart_reg hz hv).diff1
  have j := (hv.smooth_fwd (X.tail x)).diff le_top
  have b := ((((a.eval 0).map hz.diff1).pair a.tail).map j).der
  rw [fderiv_uncurry j, fderiv_eq_smul_deriv, map_smul] at b
  rw [jac_mv, jac_mv]
  exact r.der.unique ((a.eval 0).der.xcons b)

theorem chart_det_eq (hz : CAt 1 z (x 0)) (hv : (z (x 0)).Valid) :
    (jac (chart z) x).det = (jac (z (x 0)).fwd (X.tail x)).det := /-impl-/ by
  let A := (jac (chart z) x).toMatrix
  have e (j) : A 0 j = if j = 0 then 1 else 0 := by
    unfold A
    rw [Mat.toMatrix_apply, ← Mat.mv_axis_apply (jac (chart z) x), chart_mv hz hv]
    simp [eq_comm]
  have minor : A.submatrix Fin.succ Fin.succ = (jac (z (x 0)).fwd (X.tail x)).toMatrix := by
    ext i j
    rw [Matrix.submatrix_apply]
    unfold A
    rw [Mat.toMatrix_apply, ← Mat.mv_axis_apply (jac (chart z) x), chart_mv hz hv]
    have ht : X.tail (axis (X 4) j.succ) = axis (X 3) j := by funext i; simp [X.tail_apply]
    simp [ht, Mat.mv_axis_apply, Ne.symm j.succ_ne_zero]
  change A.det = _
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp [e, Mat.det, minor]
  · intro j _ hj; simp [e, hj]
  · simp

theorem chart_det (hz : CAt 1 z (x 0)) (hv : (z (x 0)).Valid) :
    0 < (jac (chart z) x).det := /-impl-/ by
  rw [chart_det_eq hz hv]
  exact hv.fwd_det _

theorem unchart_det (hz : CAt 1 z (x 0)) (hv : (z (x 0)).Valid) :
    0 < (jac (unchart z) x).det := /-impl-/ by
  have ht : (fun y => chart z (unchart z y)) =ᶠ[𝓝 x] id := by
    have : ContinuousAt (fun y => z (y 0)) x := (by est : CAt 1 _ _).continuousAt
    filter_upwards [this.eventually hv.eventually] with y hy using chart_unchart hy
  have hzt : CAt 1 z (unchart z x 0) := by simpa
  have hvt : (z (unchart z x 0)).Valid := by simpa
  have eq := jac_comp (chart_reg hzt hvt).diff1 (unchart_reg hz hv).diff1
  rw [jac_congr (show chart z ∘ _ =ᶠ[𝓝 x] id from ht), jac_id] at eq
  rw [← Mat.inv_eq_right_inv eq.symm, Mat.det_inv]
  exact inv_pos.mpr (chart_det hzt hvt)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
