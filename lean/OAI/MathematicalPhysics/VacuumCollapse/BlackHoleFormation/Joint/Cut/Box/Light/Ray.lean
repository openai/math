module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Transverse null rays

Flow for transverse rays, parametrized so that the zeroth
component of velocity is 1. The ODE on reduced phase space
(position, tangential momentum) is C¹, including at the face.
We derive the fundamental contact identity using the variational
equation; and we record C¹ dependence even for the average velocity
(through time zero).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise unitInterval
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

public lemma cd_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} {y : F}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g y) (h : f x = y) :
    ContDiffAt ℝ 1 (g ∘ f) x := by
  subst y; exact hg.comp x hf

/-! ## Calculus for the generator -/

@[expose] public section

abbrev State := V 4 × V 3

variable (B : Box)

abbrev OK (z : State) := Allowed B z.1 z.2

/-- Full momentum. -/
abbrev P (z : State) := lift B z.1 z.2

/-- Velocity for affine parameter. -/
def W (z : State) := sharp B z.1 (P B z)

/-- Factor to convert to depth parameter. -/
def k (z : State) := (W B z 0)⁻¹

def rhs (z : State) : State :=
  (k B z • W B z, k B z • sp (force B z.1 (W B z)))

variable {B} {z : State}

namespace OK

variable (a : OK B z)
include a

lemma kp : 0 < k B z := inv_pos.mpr a.positive

private lemma cd : ContDiffAt ℝ 1 (rhs B) z := by
  have w : ContDiffAt ℝ 1 (W B) z := cd_sharp contDiffAt_fst a.cd_lift a.dom
  have h : ContDiffAt ℝ 1 (k B) z := (contDiffAt_pi.mp w 0).inv a.positive.ne'
  exact (h.smul w).prodMk (h.smul (cd_force contDiffAt_fst w a.dom))

lemma depth : (rhs B z).1 0 = 1 := inv_mul_cancel₀ a.positive.ne'

lemma bil_rhs (w) :
    bil (B.g.mat z.1) (rhs B z).1 w = k B z * (P B z ⬝ᵥ w) := by
  rw [rhs, W, bil_smul_left, bil_sharp a.dom]

private lemma null : P B z ⬝ᵥ (rhs B z).1 = 0 := by
  have h : P B z ⬝ᵥ W B z = 0 := (div_eq_zero_iff.mp a.half).resolve_right two_ne_zero
  rw [rhs, dotProduct_smul, h, smul_zero]

lemma null_rhs : bil (B.g.mat z.1) (rhs B z).1 (rhs B z).1 = 0 := by
  rw [a.bil_rhs, a.null, mul_zero]

private lemma tan (d) : HasTan z d (P B) (fderiv ℝ (P B) z d) :=
  .of_diff (a.cd_lift.differentiableAt one_ne_zero)

private lemma variation (d : State) :
    fderiv ℝ (P B) z d ⬝ᵥ (rhs B z).1 =
      d.1 ⬝ᵥ (k B z • force B z.1 (W B z)) := by
  have h := tangent_H (HasTan.id z d).fst (a.tan d) a.dom
  have e := sub_eq_zero.mp (tangent_eq h (HasTan.const ..) (a.eventually.mono fun _ h => h.half))
  rw [rhs, dotProduct_smul, dotProduct_smul]
  exact congrArg (_ • ·) e

/-- Full Hamiltonian equation for momentum along rays. The
zeroth component follows from the others by transversality. -/
private lemma dp :
    fderiv ℝ (P B) z (rhs B z) = k B z • force B z.1 (W B z) := by
  let r := rhs B z
  let v := fderiv ℝ (P B) z r
  let f := k B z • force B z.1 (W B z)
  have e : sp v = sp f := tangent_eq (a.tan r).sp (HasTan.id z r).snd
    (Eventually.of_forall fun _ => lift_sp ..)
  have h : v ⬝ᵥ r.1 = f ⬝ᵥ r.1 := (a.variation r).trans (dotProduct_comm ..)
  change v = f
  rw [← tx_sp v, ← tx_sp f, e] at h ⊢
  rw [dot_tx, dot_tx, a.depth, mul_one, mul_one, add_left_inj] at h
  rw [h]

private lemma infinitesimal (d : State) :
    fderiv ℝ (P B) z (rhs B z) ⬝ᵥ d.1 +
      P B z ⬝ᵥ (fderiv ℝ (rhs B) z d).1 = 0 := by
  rw [a.dp, dotProduct_comm _ d.1, ← a.variation]
  exact tangent_eq
    ((a.tan d).dot (HasTan.of_diff (a.cd.differentiableAt one_ne_zero)).fst)
    (HasTan.const ..) (a.eventually.mono fun _ h => OK.null h)

end OK

end

/-! ## Average velocity of flows

Read off the C¹ remainder from the path integral equation. -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set (ℝ × E)} {v : ℝ × E → E}

private def avg (D : Set (ℝ × E)) (v : ℝ × E → E) (p : ℝ × E × ℝ) : E :=
  pathPrimitive (nem v (pathTrack (p,(ode D v).flowPath p))) 1

private lemma average (h : (ode D v).Good) {s t} {x} (hl : (ode D v).Lives s x t)
    (hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 v (u,(ode D v).flow s x u)) :
    ContDiffAt ℝ 1 (avg D v) (s,x,t) ∧
      (ode D v).flow s x t = x + (t - s) • avg D v (s,x,t) := by
  constructor
  · have hp := h.contDiffAt_flowPath hl le_rfl (by simp) hv
    have ht := pathTrack.contDiff.comp_contDiffAt _ (contDiffAt_id.prodMk hp)
    have hn := cd_comp ht (contDiffAt_nem (h.along_pathTrack hl hv) (by simp)) rfl
    exact (ContinuousMap.evalCLM ℝ 1).contDiff.comp_contDiffAt _
      (pathPrimitive.contDiff.comp_contDiffAt _ hn)
  · have hr := h.pathResidual_flowPath hl (fun u hu => (hv u hu).continuousAt)
    rw [pathResidual, map_smul, sub_eq_zero, sub_eq_iff_eq_add] at hr
    rw [← h.flowPath_one hl]
    exact DFunLike.congr_fun hr 1

end

/-! ## Ray flow -/

public section

variable (B : Box)

private def dom : Set (ℝ × State) := {p | OK B p.2}

private abbrev fieldR : ℝ × State → State := fun p => rhs B p.2

private abbrev rays := ode (dom B) (fieldR B)

private lemma field_cd {p} (a : p ∈ dom B) : ContDiffAt ℝ 1 (fieldR B) p :=
  cd_comp contDiffAt_snd (OK.cd a) rfl

private lemma good : (rays B).Good :=
  ode_good (isOpen_iff_mem_nhds.mpr fun _ h =>
    continuousAt_snd.eventually (Allowed.eventually h)) fun _ h =>
    .of_contDiffAt (field_cd B h)

/-- The request (depth, initial state) lies in flow domain. -/
def Run (z : ℝ × State) : Prop := (rays B).Lives 0 z.2 z.1

def advance (z : ℝ × State) := (rays B).flow 0 z.2 z.1

def rate (z : ℝ × State) := avg (dom B) (fieldR B) (0,z.2,z.1)

lemma advance_zero (x) : advance B (0,x) = x := (rays B).flow_self ..

variable {B} {z : ℝ × State}

lemma run_zero {x} (a : OK B x) : Run B (0,x) := (good B).lives_refl a

namespace Run
variable (r : Run B z)
include r

lemma along {s} (h : s ∈ uIcc 0 z.1) : Run B (s,z.2) := (good B).uIcc_life r h

lemma ok : OK B (advance B z) := (good B).finish r

private lemma cd_along : ∀ s ∈ uIcc 0 z.1,
    ContDiffAt ℝ 1 (fieldR B) (s,(rays B).flow 0 z.2 s) :=
  fun _ h => field_cd B (r.along h).ok

omit r in
private lemma permute : ContDiffAt ℝ 1 (fun p => ((0:ℝ),p.2,p.1)) z :=
  contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst)

lemma eventually : ∀ᶠ z' in 𝓝 z, Run B z' :=
  permute.continuousAt ((good B).isOpen_flowSet.mem_nhds r)

lemma cd : ContDiffAt ℝ 1 (advance B) z :=
  cd_comp permute ((good B).contDiffAt_flowMap r le_rfl (by simp) r.cd_along) rfl

lemma cd_rate : ContDiffAt ℝ 1 (rate B) z :=
  cd_comp permute (average (good B) r r.cd_along).1 rfl

lemma eq : advance B z = z.2 + z.1 • rate B z := by
  have h := (average (good B) r r.cd_along).2
  rwa [sub_zero] at h

private lemma dt :
    HasDerivAt (fun t => advance B (t,z.2)) (rhs B (advance B z)) z.1 :=
  (good B).hasDerivAt r

lemma velocity : fderiv ℝ (advance B) z (1,0) = rhs B (advance B z) :=
  ((r.cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)) rfl).unique r.dt

/-- Integrate a constant derivative over a ray. -/
private lemma integrate {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ s, Run B (s,z.2) → HasDerivAt f c s) :
    f z.1 = z.1 * c + f 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => c) (fun s hs => hf s (r.along hs)) intervalIntegrable_const
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact sub_eq_iff_eq_add.mp h.symm

lemma depth : (advance B z).1 0 = z.1 + z.2.1 0 := by
  have h (s) (rs : Run B (s,z.2)) : HasDerivAt (fun t => (advance B (t,z.2)).1 0) 1 s := by
    rw [← rs.ok.depth]
    exact hasDerivAt_pi.mp rs.dt.fst 0
  simpa only [mul_one, advance_zero] using r.integrate h

private lemma invariant_deriv (d : State) :
    HasDerivAt (fun t => P B (advance B (t,z.2)) ⬝ᵥ ((rays B).stateDeriv 0 z.2 t d).1)
      0 z.1 := by
  have hp := (r.ok.tan d).diff.hasFDerivAt.comp_hasDerivAt_of_eq z.1 r.dt rfl
  have hd := (good B).hasDerivAt_stateDeriv_apply r r.cd_along d
  conv => arg 2; rw [← r.ok.infinitesimal ((rays B).stateDeriv 0 z.2 z.1 d), add_comm]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := dotProductB)
    (fun _ => hp) (fun _ => hd.fst)

lemma contact (d : ℝ × State) :
    P B (advance B z) ⬝ᵥ (fderiv ℝ (advance B) z d).1 = P B z.2 ⬝ᵥ d.2.1 := by
  -- Separate out time tangent.
  have decomp : d = d.1 • ((1:ℝ),(0 : State)) + (0,d.2) := by simp
  conv_lhs =>
    rw [decomp, map_add, map_smul, r.velocity, Prod.fst_add, Prod.smul_fst,
      dotProduct_add, dotProduct_smul, r.ok.null, smul_zero, zero_add]
  have e : (rays B).stateDeriv 0 z.2 z.1 d.2 = fderiv ℝ (advance B) z (0,d.2) :=
    DFunLike.congr_fun (fderiv_slice2 (r.cd.differentiableAt one_ne_zero)) d.2
  have h := r.integrate
    (f := fun t => P B (advance B (t,z.2)) ⬝ᵥ ((rays B).stateDeriv 0 z.2 t d.2).1)
    (c := 0) (fun _ rs => rs.invariant_deriv d.2)
  rw [e, mul_zero, zero_add, advance_zero, Evolution.stateDeriv_self] at h
  exact h

end Run

lemma rate_zero {x} (a : OK B x) : rate B (0,x) = rhs B x := by
  have r := run_zero a
  have i := HasTan.id ((0:ℝ),x) (1,0)
  have h := tangent_eq (HasTan.of_diff (r.cd.differentiableAt one_ne_zero))
    (i.snd.add (i.fst.smul (HasTan.of_diff (r.cd_rate.differentiableAt one_ne_zero))))
    (r.eventually.mono fun _ r => r.eq)
  rw [r.velocity, advance_zero, one_smul, zero_smul, add_zero, zero_add] at h
  exact h.symm

/-! ## Reparametrizing rays -/

private lemma punctured {y : ℝ → ℝ} (hy : ContinuousOn y I) (hi : InjOn y I)
    {t : ℝ} (ht : t ∈ I) :
    𝓝[y '' I \ {y t}] (y t) ≤ map y (𝓝[I \ {t}] t) := by
  intro s hs
  obtain ⟨u,o,tu,hu⟩ := mem_nhdsWithin.mp (mem_map.mp hs)
  have c := ((show IsCompact I from isCompact_Icc).diff o).image_of_continuousOn
    (hy.mono sdiff_subset)
  refine mem_nhdsWithin.mpr ⟨_,c.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨a,⟨ha,au⟩,e⟩
    exact au ((hi ha ht e).symm ▸ tu)
  · rintro _ ⟨h,⟨a,ha,rfl⟩,ne⟩
    exact hu ⟨Classical.byContradiction fun n => h ⟨a,⟨ha,n⟩,rfl⟩,ha,fun e => ne (congrArg y e)⟩

lemma track {y d : ℝ → ℝ} {x : ℝ → State}
    (hy : ∀ t ∈ I, HasDerivWithinAt y (d t) I t)
    (hn : ∀ t ∈ I, d t < 0) (e : y 1 = 0)
    (hx : ∀ t ∈ I, OK B (x t))
    (hd : ∀ t ∈ I, HasDerivWithinAt x (d t • rhs B (x t)) I t)
    {t : ℝ} (ht : t ∈ I) :
    Run B (y t,x 1) ∧ advance B (y t,x 1) = x t := by
  have c : ContinuousOn y I := fun t ht => (hy t ht).continuousWithinAt
  have hi : InjOn y I := (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ..) c
    (fun t ht => (hy t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))).injOn
  let γ := x ∘ Function.invFunOn y I
  have eq {s} (hs : s ∈ I) : γ (y s) = x s := congrArg x (hi.leftInvOn_invFunOn hs)
  have sol : (rays B).Sol γ (y '' I) := by
    rintro _ ⟨s,hs,rfl⟩
    rw [eq hs]
    refine ⟨hx s hs, hasDerivWithinAt_iff_tendsto_slope.mpr (Tendsto.mono_left ?_
      (punctured c hi hs))⟩
    have ne := (hn s hs).ne
    have h := ((hasDerivWithinAt_iff_tendsto_slope.mp (hy s hs)).inv₀ ne).smul
      (hasDerivWithinAt_iff_tendsto_slope.mp (hd s hs))
    rw [inv_smul_smul₀ ne] at h
    refine tendsto_map'_iff.mpr (h.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [Function.comp_apply, slope_def_field, slope_def_module, slope_def_module, eq ha.1,
      eq hs, smul_smul, div_eq_inv_mul, mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr ha.2), mul_one]
  have p := isPreconnected_Icc.image y c
  rw [← eq unitInterval.one_mem, e, ← eq ht]
  have h0 : 0 ∈ y '' I := ⟨1,unitInterval.one_mem,e⟩
  have h1 := mem_image_of_mem y ht
  exact ⟨(good B).lives_of_sol p sol h0 h1, (good B).eq_of_sol p sol h0 h1⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light
