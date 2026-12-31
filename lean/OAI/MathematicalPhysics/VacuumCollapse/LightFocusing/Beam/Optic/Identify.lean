module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.StudyView
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Identification by position variation

Identify the short-step means of the corrected tidal coefficient
as background curvature. Choose a longer scale r (still power-small)
on which the frame path error is negligible even compared to r⁴,
and the mean remains stable. Launch a fan of nearby directions, both
actual and background. Test the difference of their cubic Jacobi
expansions by integrating in angle to obtain endpoint positions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section
section
open SmoothBranching
open scoped SmoothBranching.Ultra.Grow

open Set Filter SmoothBranching.Ultra SmoothBranching.Stat
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

/-!
## Position readout

The displacement Jacobi matrix measures the change of position
under a null rotation of the launch. Proof by linearizing the
slice-time ODE and taking the screen quotient.
-/

section Position

open SmoothBranching.Coord
variable {a : G} {s : Set ℝ}

namespace Variation

open SmoothBranching.Coord renaming christApply → Γ

/-! ### Differentiating connection coefficients -/

def dΓ (a : G) (p x u v : X) : X :=
  fun i => ∑ j, ∑ k, fderiv ℝ (christ a) p x i j k * u j * v k

section
open SmoothBranching.Extensions
variable {p x u v : X}

lemma dΓ_linear1 : IsLinearMap ℝ fun x => dΓ a p x u v := by
  have h : IsLinearMap ℝ (fderiv ℝ (christ a) p) := (fderiv ℝ (christ a) p).isLinear
  exact .pi fun i => .sum fun j => .sum fun k => (((h.eval i).eval j).eval k).mul_const.mul_const

lemma dΓ_linear2 : IsLinearMap ℝ fun u => dΓ a p x u v :=
  .pi fun _ => .sum fun _ => .sum fun _ => .mul_const (.const_mul .proj)

lemma dΓ_linear3 : IsLinearMap ℝ fun v => dΓ a p x u v :=
  .pi fun _ => .sum fun _ => .sum fun _ => .const_mul .proj

lemma dg_single (i j k l) :
    dΓ a p (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) i = pd j (christ a) p i k l := by
  simp [dΓ, Pi.single_apply, mul_ite, pd]

lemma left_single (i j) : Γ a p (Pi.single j 1) v i = ∑ k, christ a p i j k * v k := by
  simp [christApply, Pi.single_apply, mul_ite, ite_mul]

lemma lin_sub {f g : X → X} (h : IsLinearMap ℝ f) (k : IsLinearMap ℝ g) :
    IsLinearMap ℝ (fun x => f x - g x) :=
  (h.mk' _ - k.mk' _).isLinear

lemma curvature (a : G) (p v x y : X) :
    riemannOp a p v x y = dΓ a p x y v - dΓ a p y x v +
      (Γ a p x (Γ a p y v) - Γ a p y (Γ a p x v)) := by
  revert v
  refine riemannOp_linear1.ext_single
    (.add (lin_sub dΓ_linear3 dΓ_linear3)
      (lin_sub (christApply_linear2.comp christApply_linear2)
        (christApply_linear2.comp christApply_linear2))) fun j => ?_
  revert x
  refine riemannOp_linear2.ext_single
    (.add (lin_sub dΓ_linear1 dΓ_linear2)
      (lin_sub christApply_linear1 (christApply_linear2.comp christApply_linear1))) fun k => ?_
  revert y
  refine riemannOp_linear3.ext_single
    (.add (lin_sub dΓ_linear2 dΓ_linear1)
      (lin_sub (christApply_linear2.comp christApply_linear1) christApply_linear1)) fun l => ?_
  funext i
  rw [riemannOp_single, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, dg_single, dg_single,
    left_single, left_single]
  simp only [christApply_single, riemannUp, Finset.sum_sub_distrib]

end

lemma proj_deriv {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ι → E} {v t} (h : HasDerivWithinAt f v s t) (i) :
    HasDerivWithinAt (fun t => f t i) (v i) s t := hasDerivWithinAt_pi.mp h i

lemma connection {p u v : ℝ → X} {x u' v' : X} {t}
    (hp : HasDerivWithinAt p x s t) (hu : HasDerivWithinAt u u' s t)
    (hv : HasDerivWithinAt v v' s t) (ha : IsMetricAt ∞ a (p t)) :
    HasDerivWithinAt (fun t => Γ a (p t) (u t) (v t))
      (dΓ a (p t) x (u t) (v t) + Γ a (p t) u' (v t) + Γ a (p t) (u t) v') s t := by
  have c : ContDiffAt ℝ 1 (christ a) (p t) := ha.christ_contDiffAt (by decide)
  have d := (c.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t hp
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  simp only [Pi.add_apply, dΓ, christApply, ← Finset.sum_add_distrib]
  refine HasDerivWithinAt.fun_sum fun j _ => .fun_sum fun k _ => ?_
  rw [← add_mul]
  exact ((proj_deriv (proj_deriv (proj_deriv d i) j) k).mul (proj_deriv hu j)).mul
    (proj_deriv hv k)

/-! ### Linearizing the field -/

def TZ : State →L[ℝ] X :=
  (column 0).comp (ContinuousLinearMap.snd ..)

lemma tangent_deriv {z : ℝ → State} {w v} (h : HasDerivAt z v w) :
    HasDerivAt (fun w => tangent (z w)) (tangent v) w :=
  TZ.hasFDerivAt.comp_hasDerivAt _ h

lemma fst_deriv {z : ℝ → State} {w v} (h : HasDerivAt z v w) :
    HasDerivAt (fun w => (z w).1) v.1 w :=
  (ContinuousLinearMap.fst ℝ X (Mat 4 4)).hasFDerivAt.comp_hasDerivAt _ h

def dl (z v : State) : ℝ :=
  fderiv ℝ (fun z : State => lapse z.2) z v

/-- Linearized position, time and (affine) tangent rates. -/
structure Relations (a : G) (z v r : State) : Prop where
  pos : r.1 = lapse z.2 • tangent v + dl z v • tangent z
  time : r.1 0 = 0
  vel : tangent r = -(dΓ a z.1 v.1 (speed z) (tangent z) +
    Γ a z.1 r.1 (tangent z) + Γ a z.1 (speed z) (tangent v))

lemma relations_curve {z : ℝ → State} {w v r}
    (ha : IsMetricAt ∞ a (z w).1) (hn : (z w).2 0 0 ≠ 0)
    (h : HasDerivAt z v w) (k : HasDerivAt (field a ∘ z) r w) :
    Relations a (z w) v r := by
  have g := tangent_deriv h
  have vel : HasDerivAt (fun w => speed (z w)) r.1 w := fst_deriv k
  constructor
  · have lp := ((lap_cd hn).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt w h
    exact vel.unique (lp.smul g)
  · have n : ∀ᶠ w' in 𝓝 w, tangent (z w') 0 ≠ 0 :=
      (hasDerivAt_pi.mp g 0).continuousAt.eventually_ne hn
    exact (hasDerivAt_pi.mp vel 0).unique ((hasDerivAt_const _ (1:ℝ)).congr_of_eventuallyEq
      (n.mono fun _ hw => inv_mul_cancel₀ hw))
  · have d := (connection (s := univ) (fst_deriv h).hasDerivWithinAt vel.hasDerivWithinAt
      g.hasDerivWithinAt ha).hasDerivAt univ_mem
    exact (tangent_deriv k).unique (d.neg.congr_of_eventuallyEq
      (Eventually.of_forall fun w => field_frame a (z w) 0))

lemma relations {z : State} (ha : IsMetricAt ∞ a z.1) (hn : z.2 0 0 ≠ 0) (v : State) :
    Relations a z v (fderiv ℝ (field a) z v) := by
  let y (w : ℝ) := z + w • v
  have hz : y 0 = z := by simp only [y, zero_smul, add_zero]
  have d : HasDerivAt y v 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const v).congr_deriv (one_smul ..)).const_add z
  rw [← hz] at ha hn ⊢
  exact relations_curve ha hn d (((field_cd ha hn).differentiableAt (by decide)).hasFDerivAt
    |>.comp_hasDerivAt _ d)

/-- Vertical variation, i.e. covariant variation of the affine tangent. -/
def vert (a : G) (z v : State) : X :=
  tangent v + Γ a z.1 v.1 (tangent z)

lemma Relations.pos_cov [CurvatureAPI] {z v r} (h : Relations a z v r)
    (ha : IsMetricAt 1 a z.1) :
    r.1 = lapse z.2 • vert a z v + dl z v • tangent z - Γ a z.1 (speed z) v.1 := by
  rw [h.pos, vert, smul_add, speed, christApply_smul_left, ha.christApply_symm v.1,
    add_right_comm _ (_ • Γ _ _ _ _), add_sub_cancel_right]

lemma Relations.vel_cov {z v r} (h : Relations a z v r) :
    tangent r + (dΓ a z.1 (speed z) v.1 (tangent z) +
      Γ a z.1 r.1 (tangent z) + Γ a z.1 v.1 (-Γ a z.1 (speed z) (tangent z))) =
    lapse z.2 • (-(riemannOp a z.1 (tangent z) v.1 (tangent z))) -
      Γ a z.1 (speed z) (vert a z v) := by
  rw [h.vel, christApply_neg_right, vert, christApply_add_right,
    smul_neg, ← riemannOp_linear3.map_smul]
  rw [show lapse z.2 • tangent z = speed z from rfl, curvature]
  abel

/-- Variational Jacobi system with parametrization variation `m`. -/
structure JacobiField (a : G) (s : Set ℝ) (z : ℝ → State)
    (J W : ℝ → X) (m : ℝ → ℝ) : Prop where
  pos : CovRate a s z J (fun t => lapse (z t).2 • W t + m t • tangent (z t))
  vel : CovRate a s z W (fun t => lapse (z t).2 •
    (-riemannOp a (z t).1 (tangent (z t)) (J t) (tangent (z t))))
  time : Rate s (fun t => J t 0) (fun _ => 0)

section

variable [CurvatureAPI]

/-- A solution of the linearized ODE yields a Jacobi field. -/
lemma variational {z v : ℝ → State} (hz : Flight a s z)
    (h : Rate s v (fun t => fderiv ℝ (field a) (z t) (v t))) :
    JacobiField a s z (fun t => (v t).1) (fun t => vert a (z t) (v t))
      (fun t => dl (z t) (v t)) := by
  have r t ht := relations (hz.metric t ht) (hz.ne t ht) (v t)
  refine ⟨h.fst.eq (fun t ht => (r t ht).pos_cov (hz.g₁ t ht)), ?_,
    (h.fst.apply 0).eq fun t ht => (r t ht).time⟩
  intro t ht
  have dg := connection (hz.vel t ht) (h.fst t ht) (hz.frame 0 t ht) (hz.metric t ht)
  exact ((h.snd.col 0 t ht).add dg).congr_deriv (r t ht).vel_cov

/-! ### Screen quotient -/

def scr (a : G) (z : State) (v : X) (j : Fin 2) := bil (a z.1) (axis z.2 j) v

omit [CurvatureAPI] in
lemma scr_eq {z} (h : Valid a z) (v : X) : scr a z v = proj z.2 *ᵥ v :=
  funext fun _ => (IsFrame.project h v _).symm

variable {b : Arc} {J W : ℝ → X} {m : ℝ → ℝ}
variable (hf : JacobiField a s b.z J W m) (hb : Coasts a s b)
include hf hb

lemma screen_ode (hJ : ∀ t ∈ s, bil (a (b.z t).1) (tangent (b.z t)) (J t) = 0) :
    Oscillates s b.lap (tidal a ∘ b.z)
      (fun t => scr a (b.z t) (J t)) (fun t => scr a (b.z t) (W t)) where
  dx := Rate.pi fun j => (hb.flight.pair hf.pos (idx j)).eq fun t ht => by
    change bil _ (axis _ j) _ = _
    rw [bil_add_right, bil_smul_right, bil_smul_right, tangent,
      IsFrame.axis_null (hb.valid t ht), mul_zero, add_zero]
    rfl
  dp := Rate.pi fun j => (hb.flight.pair hf.vel (idx j)).eq fun t ht => by
    change bil _ (axis _ j) _ = _
    rw [bil_smul_right, bil_neg_right, bil_riemannOp,
      tidal_apply (hb.flight.g₂ t ht) (hb.valid t ht) (hJ t ht), scr_eq (hb.valid t ht)]
    rfl

lemma recover {s₀ t i} (hs : IsPreconnected s) (h₀ : s₀ ∈ s) (ht : t ∈ s)
    (hv : Vertex b s₀) (z₀ : J s₀ = 0) (w₀ : W s₀ = axis (b.z s₀).2 i) :
    J t = rep (b.z t).2 *ᵥ (b.D t).col i := by
  have rw₀ : Rate s (fun t => bil (a (b.z t).1) (tangent (b.z t)) (W t)) (fun _ => 0) :=
    (hb.flight.pair hf.vel 0).eq fun t h => by
      change bil _ (tangent _) _ = _
      rw [bil_smul_right, bil_neg_right, bil_riemannOp, skip_left (hb.flight.g₂ t h),
        neg_zero, mul_zero]
  have cs : Convex ℝ s := hs.convex
  have fv := hb.valid _ h₀
  have hW t (h : t ∈ s) : bil (a (b.z t).1) (tangent (b.z t)) (W t) = 0 := by
    rw [rw₀.stationary cs h₀ h, w₀, tangent, IsFrame.null_axis fv]
  have rj : Rate s (fun t => bil (a (b.z t).1) (tangent (b.z t)) (J t)) (fun _ => 0) :=
    (hb.flight.pair hf.pos 0).eq fun t h => by
      change bil _ (tangent _) _ = _
      rw [bil_add_right, bil_smul_right, bil_smul_right, hW t h, tangent,
        IsFrame.null (hb.valid t h), mul_zero, mul_zero, add_zero]
  have hJ t (h : t ∈ s) : bil (a (b.z t).1) (tangent (b.z t)) (J t) = 0 := by
    rw [rj.stationary cs h₀ h, z₀, bil_zero_right]
  have e₁ : scr a (b.z s₀) (J s₀) = (b.D s₀).col i := by
    rw [z₀, hv.D_zero, scr_eq fv, Matrix.mulVec_zero]; rfl
  have e₂ : scr a (b.z s₀) (W s₀) = (b.P s₀).col i := by
    funext j
    rw [w₀, hv.P_one, scr, IsFrame.axis_axis fv, Matrix.col_apply, Matrix.one_apply]
  have e := ((screen_ode hf hb hJ).unique (hb.jacobi.col i)
    hs hb.flight.lap_cont hb.flight.tide_cont h₀ e₁ e₂ ht).1
  rw [← e, scr_eq (hb.valid t ht)]
  refine IsFrame.section_eq (hb.valid t ht) (hb.flight.ne t ht) (hJ t ht) ?_
  rw [hf.time.stationary cs h₀ ht, z₀]; rfl

end

/-! ### Actual variation of the endpoint -/

/-- Variation of solutions w.r.t. a parameter. -/
lemma vary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {W : Set ℝ} {z : ℝ → ℝ → E} {w s₀ : ℝ} {p : E}
    (hs : IsPreconnected s) (h₀ : s₀ ∈ s)
    (hz : ∀ w ∈ W, Rate s (z w) (f ∘ z w))
    (hc : ∀ w ∈ W, ∀ t ∈ s, ContDiffAt ℝ 1 f (z w t))
    (hw : w ∈ W) (hp : HasDerivWithinAt (fun w => z w s₀) p W w) :
    ∃ v, Rate s v (fun t => fderiv ℝ f (z w t) (v t)) ∧ v s₀ = p ∧
      ∀ t ∈ s, HasDerivWithinAt (fun w => z w t) (v t) W w := by
  let F : ℝ × E → E := fun q => f q.2
  let o := odeC F
  have hg := odeC_good F
  have sol (w) (hw : w ∈ W) : o.Sol (z w) s :=
    fun t ht => ⟨(hc w hw t ht).comp (f := Prod.snd) (t, z w t) contDiffAt_snd, hz w hw t ht⟩
  have eq w hw t ht := hg.eq_of_sol hs (sol w hw) h₀ ht (t := t)
  have hl t (ht : t ∈ s) : o.Lives s₀ (z w s₀) t := hg.lives_of_sol hs (sol w hw) h₀ ht
  have hv t (ht : t ∈ s) : ∀ u ∈ uIcc s₀ t, ContDiffAt ℝ 1 F (u, o.flow s₀ (z w s₀) u) :=
    fun _ hu => hg.finish (hg.uIcc_life (hl t ht) hu)
  refine ⟨fun t => o.stateDeriv s₀ (z w s₀) t p, ?_, ?_, fun t ht => ?_⟩
  · intro t ht
    dsimp only
    rw [← eq w hw t ht]
    exact ((ContinuousLinearMap.apply ℝ E p).hasFDerivAt.comp_hasDerivAt t
      (Evolution.Good.hasDerivAt_stateDeriv hg (hl t ht) (hv t ht))).hasDerivWithinAt
  · dsimp only; rw [o.stateDeriv_self]; rfl
  · have d := (Evolution.Good.hasFDerivAt_states hg (hl t ht) (hv t ht)).comp_hasDerivWithinAt w hp
    exact d.congr_of_mem (fun w h => (eq w h t ht).symm) hw

lemma seed_deriv (p : X) (i w F) :
    ∃ v : State, HasDerivAt (fun r => (p, turn i r F)) v w ∧
      v.1 = 0 ∧ tangent v = axis (turn i w F) i := by
  have d : DifferentiableAt ℝ (fun r => turn i r F) w :=
    ((turn_cd i).comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt
      (by decide)
  have h := (hasDerivAt_const w p).prodMk d.hasDerivAt
  exact ⟨_, h, rfl, (tangent_deriv h).unique (turn_tangent i w F)⟩

end Variation

open Variation in
/-- Rotation variation principle. -/
lemma endpoint [CurvatureAPI] {a : G} {s W : Set ℝ} {s₀ t : ℝ} {b : ℝ → Arc} {p : X}
    {i : Fin 2} {F : Mat 4 4} :
    IsPreconnected s → s₀ ∈ s → t ∈ s →
    (∀ w ∈ W, Coasts a s (b w)) → (∀ w ∈ W, Vertex (b w) s₀) →
    (∀ w ∈ W, (b w).z s₀ = (p, turn i w F)) →
    Rate W (fun w => ((b w).z t).1)
      (fun w => rep ((b w).z t).2 *ᵥ ((b w).D t).col i) := by
  intro hs h₀ ht hb hv e w hw
  obtain ⟨q, d, z, k⟩ := seed_deriv p i w F
  obtain ⟨v, r, start, change⟩ := vary (f := field a) (z := fun w => (b w).z)
    hs h₀ (fun w hw => (hb w hw).flight.ode)
    (fun w hw t ht => ((hb w hw).flight.smooth t ht).of_le (by decide)) hw
    (d.hasDerivWithinAt.congr_of_mem e hw)
  have h₁ : (v s₀).1 = 0 := start.symm ▸ z
  have h₂ : vert a ((b w).z s₀) (v s₀) = axis ((b w).z s₀).2 i := by
    rw [vert, h₁, christApply_zero_left, add_zero, start, k, e w hw]
  have endpt := recover (variational (hb w hw).flight r) (hb w hw)
    hs h₀ ht (hv w hw) h₁ h₂
  exact ((ContinuousLinearMap.fst ℝ X (Mat 4 4)).hasFDerivAt.comp_hasDerivWithinAt w
    (change t ht)).congr_deriv endpt

end Position

/-! ## Cubic vertex expansion on identification scales -/

section Expand
open scoped SmoothBranching.Ultra.VPrice

variable {I : Leg} {r t : Hy ℝ} [Freq]

lemma Trend.perturb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p v : Hy (ℝ → E)} (h : Trend I p v)
    (small : I.len ≺ₛ 1)
    (g : ∀ t : Hy ℝ, I.Has t → ‖v t‖ ≲ₛ ‖p t‖)
    (x : E) (init : Ev (p I.a = x)) (ht : I.Has t) : ‖p t - x‖ ≺ₛ 1 := by
  obtain ⟨s, hs, m⟩ := h.cont.max
  have est (u : Hy ℝ) (hu : I.Has u) : ‖p u - x‖ ≺ₛ 1 + ‖p s‖ := by
    refine strict_of_ev (init.mono fun e => by rw [e]) (h.strict ?_ hu I.left)
    intro z hz
    have e := (m.and hz.ev).mono fun hh => hh.1 _ hh.2
    vgrow [e, g z hz, small]
  exact (est t ht).trans_bound (by vgrow! [est s hs])

variable {f l : Hy (ℝ → ℝ)}

omit [Freq] in
lemma Trend.smul_const (h : Trend I f l) (M : Hy Screen) :
    Trend I (fun t => f t • M) (fun t => l t • M) :=
  h.ev.mono fun g => g.smul_const _

omit [Freq] in
lemma Trend.pow_div (h : Trend I f l) (n : ℕ) (c : ℝ) :
    Trend I (fun t => f t ^ n / c) (fun t => (n : ℝ) * f t ^ (n-1) * l t / c) :=
  h.ev.mono fun g t ht => ((g t ht).pow n).div_const c

lemma tiny_zero {E : Type} [NormedAddCommGroup E] {x : Hy E}
    (nz : Ev (r ≠ 0)) (h : Ev (x = 0)) :
    ‖x‖ ≺ₛ r := strict_of_ev h (by vgrow [nz])

/-- Data for the cubic expansion. -/
structure Expansion (L : Lab) (I : Leg) (b : Hy Arc) (r : Hy ℝ) (M : Hy Screen) : Prop where
  cruise : Cruise L I b
  vertex : Ev (Vertex b I.a)
  len : I.len ≲ₛ r
  small : r ≺ₛ 1
  shear : Cumul I subpow (r^3) (L.S ∘ b.z)
  force : Cumul I subpow r (fun t => L.F (b.z t) - M)

namespace Expansion
variable {L : Lab} {b : Hy Arc} {M : Hy Screen} (h : Expansion L I b r M)
include h

lemma nz : Ev (r ≠ 0) := h.force.nz

lemma y_init : Ev (L.y b I.a = 1) :=
  h.vertex.mono fun v => by simp [Lab.y, v.P_one, v.D_zero]

lemma first (ht : I.Has t) : ‖b.D t‖ ≺ₛ 1 ∧ ‖L.y b t - 1‖ ≺ₛ 1 := by
  have m := h.cruise
  have g : ‖(b.D t, L.y b t) - ((0, 1) : Duo)‖ ≺ₛ 1 := by
    refine (m.dx.prod m.dy).perturb (h.len.trans_strict h.small) ?_ _ ?_ ht
    · intro u hu
      have x : ‖b.D u‖ ≲ₛ ‖(b.D u, L.y b u)‖ := by vgrow []
      have y : ‖L.y b u‖ ≲ₛ ‖(b.D u, L.y b u)‖ := by vgrow []
      vgrow [m.dx_bound hu x y, m.dy_bound hu x y]
    · exact (h.vertex.and h.y_init).mono fun he => Prod.ext he.1.D_zero he.2
  simp only [Prod.mk_sub_mk, sub_zero] at g
  constructor <;> vgrow [g]

lemma slow : Slow I subpow 1 b.D ∧ Slow I subpow 1 (L.y b) :=
  h.cruise.slow (fun _ ht => (h.first ht).1.bound)
    (fun _ ht => by vgrow! [(h.first ht).2])

lemma linear_slow : Slow I subpow r (fun t => b.affine t • (1 : Screen)) := by
  have k := h.cruise.clock.smul_const 1
  have v (u : Hy ℝ) (hu : I.Has u) :
      I.len * ‖b.lap u • (1 : Screen)‖ ≲ₛ r := by
    vgrow [h.cruise.lap_order hu, h.len]
  refine ⟨?_, _, k, v⟩
  intro t ht
  refine (Budget.Bound.norm_ev_eq ?_).trans (k.bound v ht I.left)
  exact h.vertex.mono fun g => by simp [g.affine_zero]

lemma linear (ht : I.Has t) :
    ‖b.D t - b.affine t • (1 : Screen)‖ ≺ₛ r := by
  have m := h.cruise
  have k := m.dx.sub (m.clock.smul_const 1)
  refine strict_of_ev ?_ (k.strict ?_ ht I.left)
  · exact h.vertex.mono fun g => by simp [g.D_zero, g.affine_zero]
  · intro u hu
    simp only [Lab.dx, ← smul_sub, sub_right_comm _ _ (1 : Screen)]
    mvgrow [m.lap_order hu, m.S_bound hu, (h.first hu).1, (h.first hu).2, h.len, h.nz]

lemma quadratic (ht : I.Has t) :
    ‖L.y b t - 1 + (b.affine t ^ 2 / 2) • M‖ ≺ₛ r ^ 2 := by
  have m := h.cruise
  have f := h.force.mm h.linear_slow h.nz
  simp only [← sq] at f
  have e : Cumul I subpow (r ^ 2)
      (fun t => L.F (b.z t) * (b.D t - b.affine t • (1 : Screen))) := by
    refine .of_point (m.F_over.mul (m.dx.cont.sub h.linear_slow.cont)) ?_
    intro u hu
    mvgrow [m.F_bound hu, h.linear hu, h.len]
  have s := (h.shear.weaken (show r ^ 3 ≲ₛ r ^ 2 by ugrow [h.small])).mm_one h.slow.2
  have c := (s.sub (f.add e)).mul_by m.lap_slow
  have k := (m.dy.sub_const 1).add ((m.clock.pow_div 2 2).smul_const M)
  refine c.small (p := fun t => L.y b t - 1 + (b.affine t ^ 2 / 2) • M) (k.eq ?_) ?_ ht
  · intro u _
    apply Ev.of_forall
    intro i
    rw [show ((2 : ℕ) : ℝ) * b.affine u ^ (2-1) * b.lap u / 2 = b.lap u * b.affine u by ring,
      mul_smul, Lab.dy, ← smul_add, mul_sub, sub_mul, mul_smul_comm _ M, mul_one,
      Function.comp_apply]
    congr 1
    abel
  · exact tiny_zero c.nz ((h.vertex.and h.y_init).mono fun g => by simp [g.2, g.1.affine_zero])

lemma cubic (ht : I.Has t) :
    ‖b.D t - b.affine t • (1 : Screen) + (b.affine t ^ 3 / 6) • M‖ ≺ₛ r ^ 3 := by
  have m := h.cruise
  have q : Cumul I subpow (r ^ 3)
      (fun t => L.y b t - 1 + (b.affine t ^ 2 / 2) • M) := by
    have k := (m.dy.sub_const 1).add ((m.clock.pow_div 2 2).smul_const M)
    exact .of_point k.cont fun _ hu => by ugrow [h.quadratic hu, h.len]
  have c := (q.sub (h.shear.mm_one h.slow.1)).mul_by m.lap_slow
  have k := (m.dx.sub (m.clock.smul_const 1)).add ((m.clock.pow_div 3 6).smul_const M)
  refine c.small (p := fun t =>
    b.D t - b.affine t • (1 : Screen) + (b.affine t ^ 3 / 6) • M) (k.eq ?_) ?_ ht
  · intro u _
    apply Ev.of_forall
    intro i
    rw [show ((3 : ℕ) : ℝ) * b.affine u ^ (3-1) * b.lap u / 6 =
        b.lap u * (b.affine u ^ 2 / 2) by ring]
    rw [mul_smul, Lab.dx, ← smul_sub, ← smul_add, Function.comp_apply]
    congr 1
    abel
  · exact tiny_zero c.nz (h.vertex.mono fun g => by simp [g.D_zero, g.affine_zero])

lemma clock {x : Hy State} {a : Hy G} (site : Site L.U a x)
    (close : ∀ t : Hy ℝ, I.Has t → ‖b.z t - x‖ ≺ₛ 1) :
    b.affine I.b - I.len * lapse x.2 ≺ₛ r := by
  have v (t : Hy ℝ) (ht : I.Has t) : I.len * ‖b.lap t - lapse x.2‖ ≺ₛ r := by
    have e : ‖b.lap t - lapse x.2‖ ≺ₛ 1 :=
      (subpow.of_bound ((h.cruise.site ht).lapse_diff site)).trans_strict (close t ht)
    ugrow [e, h.len, h.nz]
  have s : ‖b.affine I.b - I.len * lapse x.2‖ ≺ₛ r := by
    refine strict_of_ev ?_ ((h.cruise.clock.sub (Trend.line (lapse x.2))).strict v I.right I.left)
    exact h.vertex.mono fun hv => by simp [hv.affine_zero, Leg.len, sub_mul, ← sub_add]
  ugrow [s]

end Expansion

/-- Cubic coefficient. -/
abbrev coeff (I : Leg) [UIdx] (x : State) : ℝ := (I.len * lapse x.2)^3 / 6

variable {U : Set (V 3)} {a a' : Hy G} {x y : Hy State}

omit [Freq] in
lemma Site.rep_finite (h : Site U a x) : ‖rep x.2‖ ≲ 1 := by
  obtain ⟨_, r, n⟩ := h.shadow
  exact near_finite (n.snd.map_nhds (rep_cd r.nz).continuousAt)

omit [Freq] in
lemma Site.rep_diff (h : Site U a x) (k : Site U a' y) :
    ‖rep x.2 - rep y.2‖ ≲ ‖x - y‖ := by
  obtain ⟨_, r, n⟩ := h.shadow
  obtain ⟨_, r', n'⟩ := k.shadow
  exact (cd_gap' n.snd n'.snd (rep_cd r.nz) (rep_cd r'.nz)).trans (gap_snd x y)

lemma cubic_err {p q : Hy ℝ} (b : q ≲ₛ r) (e : p - q ≺ₛ r) :
    ‖p^3/6 - q^3/6‖ ≺ₛ r^3 := by
  have eq (u v : ℝ) : u^3/6 - v^3/6 = (u - v) * (u^2 + u*v + v^2) / 6 := by ring
  simp only [eq]
  ugrow [e, b]

abbrev Arc.endpoint (b : Arc) (t : ℝ) : Mat 4 2 := rep (b.z t).2 * b.D t

variable {L : Lab} {b c : Hy Arc} {M Q : Hy Screen}

lemma Expansion.approx (h : Expansion L I b r M) (bound : ‖M‖ ≲ₛ 1)
    (site : Site L.U a x) (close : ∀ t : Hy ℝ, I.Has t → ‖b.z t - x‖ ≺ₛ 1) :
    ‖b.endpoint I.b - b.affine I.b • rep (b.z I.b).2 +
      coeff I x • (rep x.2 * M)‖ ≺ₛ r ^ 3 := by
  have lead : I.len * lapse x.2 ≲ₛ r := by ugrow [h.len, site.lapse_order]
  let C : Hy ℝ := b.affine I.b ^ 3 / 6
  have ce : ‖C - coeff I x‖ ≺ₛ r ^ 3 := cubic_err lead (h.clock site close)
  have cb : coeff I x ≲ₛ r ^ 3 := by unfold coeff; ugrow [lead]
  let A : Hy (Mat 4 2) := rep (b.z I.b).2
  have k := h.cruise.site I.right
  have bd : ‖A‖ ≲ 1 := k.rep_finite
  have ae : ‖A - rep x.2‖ ≺ₛ 1 :=
    (subpow.of_bound (k.rep_diff site)).trans_strict (close _ I.right)
  have diff : ‖C • (A * M) - coeff I x • (rep x.2 * M)‖ ≺ₛ r ^ 3 := by
    mvgrow! [ce, cb, bd, ae, site.rep_finite, bound]
  have e : ‖b.D I.b - b.affine I.b • (1 : Screen) + C • M‖ ≺ₛ r ^ 3 :=
    h.cubic I.right
  have f : ‖A * (b.D I.b - b.affine I.b • (1 : Screen) + C • M)‖ ≺ₛ r ^ 3 := by
    mvgrow [bd, e]
  apply strict_of_ev _ (strict_sub f diff)
  apply Ev.of_forall
  intro
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    ← sub_add, add_sub_cancel_right]

lemma Expansion.compare (h : Expansion L I b r M) (k : Expansion L.bg I c r Q)
    (bm : ‖M‖ ≲ₛ 1) (bq : ‖Q‖ ≲ₛ 1) (site : Site L.U a x)
    (close : ∀ t : Hy ℝ, I.Has t → ‖b.z t - x‖ ≺ₛ 1)
    (close' : ∀ t : Hy ℝ, I.Has t → ‖c.z t - x‖ ≺ₛ 1)
    (agree : ∀ t : Hy ℝ, I.Has t → ‖b.z t - c.z t‖ ≺ₛ r ^ 4) :
    ‖b.endpoint I.b - c.endpoint I.b +
      coeff I x • (rep x.2 * (M - Q))‖ ≺ₛ r ^ 3 := by
  have clock := h.cruise.compare_clock k.cruise
    ((h.vertex.and k.vertex).mono fun g => g.1.affine_zero.trans g.2.affine_zero.symm)
    agree I.right
  have f := h.cruise.site I.right
  have g := k.cruise.site I.right
  have diff := (subpow.of_bound (f.rep_diff g)).trans_strict (agree _ I.right)
  have bd : b.affine I.b ≲ₛ 1 := by
    ugrow [h.clock site close, h.cruise.len, h.small, site.lapse_order]
  have d : ‖b.affine I.b • rep (b.z I.b).2 - c.affine I.b • rep (c.z I.b).2‖ ≺ₛ r ^ 3 := by
    mvgrow! [clock, bd, diff, f.rep_finite, g.rep_finite, h.small]
  have e := strict_sub (h.approx bm site close) (k.approx bq site close')
  apply strict_of_ev _ (e.norm_add d)
  apply Ev.of_forall
  intro
  rw [Matrix.mul_sub, smul_sub]
  abel

/-! ### Testing by angular variation -/

omit [Freq] in
lemma col_le (A : Mat 4 2) (j : Fin 2) : ‖A.col j‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i =>
    (Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i j

omit [Freq] in
lemma le_col (A : Mat 4 2) : ‖A‖ ≤ ‖A.col 0‖ + ‖A.col 1‖ := by
  apply (Matrix.norm_le_iff (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i j
  refine (norm_le_pi_norm (A.col j) i).trans ?_
  fin_cases j
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

/-- Interval for turning the launch direction. -/
abbrev sweep (r : Hy ℝ) : Leg := ⟨0,r⟩

/-- Each column of -A up to error ≺ₛ r³ has a primitive ≺ₛ r⁴ on
the angular sweep. So A itself has size ≺ₛ r³. -/
def Tested (r : Hy ℝ) (A : Hy (Mat 4 2)) : Prop :=
  ∀ j : Fin 2, ∃ (p : Hy (ℝ → X)) (v : Hy (ℝ → Mat 4 2)),
    Trend (sweep r) p (fun w => (v w).col j) ∧
    ∀ w : Hy ℝ, (sweep r).Has w → ‖p w‖ ≺ₛ r ^ 4 ∧ ‖v w + A‖ ≺ₛ r ^ 3

lemma Tested.column {A : Hy (Mat 4 2)} (h : Tested r A) (j : Fin 2) :
    ‖A.col j‖ ≺ₛ r ^ 3 := by
  obtain ⟨p, v, dv, e⟩ := h j
  have l : (sweep r).Has 0 := (sweep r).left
  have u : (sweep r).Has r := (sweep r).right
  have gap : ‖p r + r • A.col j - (p 0 + (0:ℝ) • A.col j)‖ ≺ₛ r ^ 4 := by
    refine (dv.add (Trend.line (A.col j))).strict ?_ u l
    intro w hw
    have k : Ev (‖(v w).col j + A.col j‖ ≤ ‖v w + A‖) := .of_forall (col_le (v w + A) j)
    change (r - 0) * _ ≺ₛ _
    simp only [sub_zero]
    vgrow [k, (e w hw).2]
  have err := strict_sub gap (strict_sub (e _ u).1 (e _ l).1)
  simp only [zero_smul, add_zero, sub_sub_sub_cancel_right, add_sub_cancel_left,
    norm_smul] at err
  ugrow [err]

lemma Tested.tiny {A : Hy (Mat 4 2)} (h : Tested r A) : ‖A‖ ≺ₛ r ^ 3 :=
  (Budget.Bound.norm_of_le (.of_forall (le_col A)) .rfl).trans_strict
    ((h.column 0).add (h.column 1))

lemma Tested.extract (site : Site L.U L.a x) (len : I.len ≐ₛ r)
    (h : Tested r (coeff I x • (rep x.2 * M))) : ‖M‖ ≺ₛ 1 := by
  have e := h.tiny
  simp only [norm_smul, coeff] at e
  have f : ‖rep x.2 * M‖ ≺ₛ 1 := by ugrow [e, site.lapse_order, len]
  obtain ⟨z, r, n⟩ := site.shadow
  have cd := proj_cd (IsFrame.det (L.valid_limit site r n))
  have b := near_finite (n.snd.map_nhds cd.continuousAt)
  have t : ‖proj x.2 * (rep x.2 * M)‖ ≺ₛ 1 := by mvgrow [b, f]
  apply strict_of_ev _ t
  exact site.valid.mono fun v => by
    rw [← Matrix.mul_assoc, IsFrame.left_inverse v, Matrix.one_mul]

end Expand

/-! ## Proof of `IdentifyAPI` -/

section Identify

namespace ID

variable {j : Fin 2} {x y : Hy State} {z : State} {w r t : Hy ℝ}

def angle (j : Fin 2) (w : ℝ) (x : State) : State :=
  (x.1, turn j w x.2)

lemma angle_zero (j x) : angle j 0 x = x := by simp [angle, turn_zero]

lemma angle_cd (j) : ContDiff ℝ ∞ (fun p : ℝ × State => angle j p.1 p.2) :=
  contDiff_snd.fst.prodMk ((turn_cd j).comp (contDiff_fst.prodMk contDiff_snd.snd))

lemma angle_move (j) (n : Near (𝓝 z) x) (h : w ≺ 1) :
    ‖angle j w x - x‖ ≲ w := by
  have e := cd_gap ((near_zero_iff.mpr h).prodMk n) ((Near.const 0).prodMk n)
    (angle_cd j).contDiffAt
  simp only [angle_zero, Prod.mk_sub_mk, sub_self, sub_zero] at e
  vgrow [e]

lemma angle_diff (j) (n : Near (𝓝 z) x) (m : Near (𝓝 z) y) (h : w ≺ 1) :
    ‖angle j w x - angle j w y‖ ≲ ‖x - y‖ := by
  have t := near_zero_iff.mpr h
  have e := cd_gap (t.prodMk n) (t.prodMk m) (angle_cd j).contDiffAt
  simp only [Prod.mk_sub_mk, sub_self] at e
  vgrow [e]

lemma size (hw : (sweep r).Has w) : w ≲ r := by
  have e : _ ≲ r - 0 := hw.gap (sweep r).left
  change w - 0 ≲ _ at e
  simpa using e

variable [Freq] {L : Lab} {I : Leg}

structure Shot (L : Lab) (I : Leg) (x : Hy State) (j : Fin 2) (w : Hy ℝ) (b : Hy Arc) :
    Prop where
  cruise : Cruise L I b
  vertex : Ev (Vertex b I.a)
  start : Ev (b.z I.a = angle j w x)

/-- Local rays shot from the event of x, turning in screen direction j. -/
def Fan (L : Lab) (I : Leg) (x : Hy State) (j : Fin 2) (r : Hy ℝ)
    (b : Hy (ℝ → Arc)) : Prop :=
  ∀ w : Hy ℝ, (sweep r).Has w → Shot L I x j w (b w)

def CanTest (L : Lab) : Prop :=
  ∀ (I : Leg) (x : Hy State) (j : Fin 2) (r : Hy ℝ),
    Site L.U L.a x → Ev (I.a = x.1 0) → Ev (I.b ∈ band) →
    I.len ≺ 1 → r ≺ 1 →
      ∃ b : Hy (ℝ → Arc), Fan L I x j r b

lemma Fan.rate [CurvatureAPI] {b : Hy (ℝ → Arc)} (h : Fan L I x j r b) :
    Trend (sweep r) (fun w => ((b w).z I.b).1) (fun w => ((b w).endpoint I.b).col j) := by
  have e : Ev (∀ w ∈ (sweep r).dom, Coasts L.a I.dom (b w) ∧
      Vertex (b w) I.a ∧ (b w).z I.a = angle j w x) :=
    Leg.every fun w hw =>
      let k := h w hw
      k.cruise.coasts.and (k.vertex.and k.start)
  exact e.mono fun g => endpoint isPreconnected_uIcc left_mem_uIcc right_mem_uIcc
    (fun w hw => (g w hw).1) (fun w hw => (g w hw).2.1) (fun w hw => (g w hw).2.2)

/-- Produce a local fan by restriction from global rays. Uses
qualitative state tracking. -/
lemma canTest {Y : Mfd 3} [Pack Y] [CurvatureAPI] [TrackAPI]
    (W : World Y) (i : Disk Y) : CanTest (W.lab i) := by
  intro I x j r site ea eb len small
  obtain ⟨z, rg, n⟩ := site.shadow
  have tgt := precinct_target rg.mem.2
  obtain ⟨u, su⟩ := shoots_here W.background (precinct_box rg.mem)
    ((W.lab i).valid_limit site rg n)
  have here : Ev (x.1 ∈ plank (precinct i)) := site.point.mem (W.ready i).op
  have e : Ev (∃ v : ℝ → Pencil Y, ∀ w, Shoots W.a (Optic.here i (angle j w x)) (v w)) := by
    filter_upwards [W.actual, here, site.valid] with k act m hv
    exact Classical.axiomOfChoice fun w =>
      shoots_here act (z := angle j w x) (precinct_box m) (IsFrame.turned hv j w)
  obtain ⟨v, sv⟩ := ev_exists.mp e
  refine ⟨fun w => view i (v w), fun w hw => ?_⟩
  have na : Near (𝓝 z) (angle j w x) :=
    near_sub n ((angle_move j n (by ugrow [size hw, small])).trans_strict
      (by ugrow [size hw, small]))
  have shoot : Ev (Shoots W.a (Optic.here i (angle j w x)) (v w)) :=
    sv.mono fun hv => hv _
  let R : Study W := ⟨_, u, su, _, v w, shoot, .of_here tgt na⟩
  have vis : R.Visible i (z.1 0) := by
    constructor
    · change Inside _ (u.r _)
      rw [su.here_start]
      exact here_inside tgt
    · change sp (see i (u.r _)).1 ∈ _
      rw [su.here_start, see_here tgt]
      exact rg.mem.2
  have a : When (z.1 0) I.a :=
    ⟨rg.mem.1, (site.point.time.and ea).mono fun g => g.2.symm ▸ g.1,
      (n.fst.apply 0).congr (ea.mono Eq.symm)⟩
  have exposed := vis.exposed (I := I) a (a.offset eb len)
  have eq : Ev (I.a = (angle j w x).1 0) := ea
  refine ⟨exposed.cruise, ?_, ?_⟩
  · filter_upwards [eq, shoot] with k eq h
    rw [eq]
    exact h.here_vertex
  · filter_upwards [eq, shoot, here] with k eq h m
    change see i ((v w).r _) = _
    rw [eq, h.here_start]
    exact see_here (precinct_target m.2)

variable {b c : Hy Arc}

lemma Shot.close (h : Shot L I x j w b) (n : Near (𝓝 z) x)
    (small : w ≺ₛ 1) (len : I.len ≺ₛ 1) (ht : I.Has t) :
    ‖b.z t - x‖ ≺ₛ 1 := by
  refine ((h.cruise.move ht I.left).trans_strict ?_).norm_gap_trans ?_
  · ugrow [ht.gap I.left, len]
  · apply strict_of_ev (h.start.mono fun e => congrArg (· - x) e)
    exact (subpow.of_bound (angle_move j n small.strict)).trans_strict small

lemma match_site (site : Site L.U L.a x) :
    ∃ y : Hy State, Site L.bg.U L.bg.a y ∧ Ev (x.1 = y.1) ∧ ‖x - y‖ ≺ₛ 1 := by
  obtain ⟨z, rg, n⟩ := site.shadow
  obtain ⟨g,s⟩ := L.ready.reg _ rg.mem
  have ng := n.fst.map_nhds g.contDiffAt.continuousAt
  have na := L.actual_near rg.mem n.fst site.point.time
  let F : Hy (Mat 4 4) := sliceCoframe (L.a x.1) * x.2
  have nf : Near (𝓝 (sliceCoframe (L.g z.1) * z.2)) F :=
    (na.map_nhds (s.contDiffAt_sliceCoframe (k := ∞)).continuousAt).mul n.snd
  have bd := cd_gap (na.prodMk nf) (ng.prodMk nf) (mounted_cd s)
  simp only [Prod.mk_sub_mk, sub_self] at bd
  let y : Hy State := (x.1, mounted (L.g x.1) F)
  have sl := L.metric site
  have gap : ‖x - y‖ ≺ₛ 1 := by
    have e : Ev (x - y = (0, mounted (L.a x.1) F - mounted (L.g x.1) F)) :=
      sl.mono fun h => by
        rw [show mounted (L.a x.1) F = x.2 from mounted_left h.2]
        exact Prod.ext (sub_self _) rfl
    exact strict_of_ev e (by vgrow [bd, L.ready.close site.point])
  refine ⟨y, rg.site (near_sub n gap.norm_gap_symm.strict) site.point.time ?_, .of_forall rfl, gap⟩
  filter_upwards [sl, site.valid, site.point.mem L.ready.op] with k h hv m
  exact mounted_frame (L.ready.reg _ m).2 (internal h.2 hv)

/-! ### Choose radius -/

variable {d : Hy ℝ} {p : Hy (ℝ → State)} {M Q : Hy Screen}

/-- Short-step means near x, strong enough for identification on scale r. -/
structure Means (L : Lab) (x : Hy State) (d r : Hy ℝ) (M : Hy Screen) : Prop where
  bound : ‖M‖ ≲ₛ 1
  law {p : Hy (ℝ → State)} : Step L.U L.a d p → ‖p 0 - x‖ ≺ₛ 1 →
    ‖avg (L.F ∘ p) - M‖ ≺ₛ 1 ∧
    ‖avg (L.S ∘ p)‖ ≺ₛ r ^ 4 ∧ ‖avg (L.err ∘ p)‖ ≺ₛ r ^ 4

def Burst (K : Set State) (a : G) (d : ℝ) (p : ℝ → State) : Prop :=
  Rate band p (fun t => d • field a (p t)) ∧
  ∀ t ∈ band, p t ∈ K ∧ (p t).1 0 ∈ band ∧ Valid a (p t)

/-- Simultaneous control of corrector and field error means, by
uniformization on the internal domain `Burst`. -/
lemma uniform (site : Site L.U L.a x) (hd : Short d) :
    ∃ c : Hy ℝ, c ≺ₛ 1 ∧ ∀ p : Hy (ℝ → State), Step L.U L.a d p → ‖p 0 - x‖ ≺ₛ 1 →
      ‖avg (L.S ∘ p)‖ ≲ₛ c ∧ ‖avg (L.err ∘ p)‖ ≲ₛ c := by
  obtain ⟨z, rg, n⟩ := site.shadow
  obtain ⟨K, tube, kz⟩ := rg.tube L.ready.op
  have burst (p : Hy (ℝ → State)) (g : Ev (Burst K L.a d p)) :
      Step L.U L.a d p := by
    refine ⟨hd, fun t ht => ?_, g.mono fun h => h.1⟩
    have e := (g.and ht).mono fun h => h.1.2 t h.2
    exact tube.site (e.mono And.left) (e.mono fun h => h.2.1) (e.mono fun h => h.2.2)
  have cor := L.ready.correct
  obtain ⟨c, hc, -, b⟩ := subpow.uniform_little (Burst K L.a d)
    (fun p => ‖avg (L.S ∘ p)‖ + ‖avg (L.err ∘ p)‖) (fun _ => 1) fun p hp =>
      let h := burst p hp
      ((cor.mean h).add (cor.field_mean h)).little
  refine ⟨c, hc, fun p h e => ?_⟩
  have g : Ev (Burst K L.a d p) := by
    refine h.ode.and (ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_)
    have f := h.site t ht
    have en := (h.move cor.fieldBound ht).trans_strict hd.tiny
    have nt := near_sub n (en.norm_gap_trans e).strict
    exact (nt.mem (mem_interior_iff_mem_nhds.mp kz)).and (f.point.time.and f.valid)
  have est := (b.and g).mono fun k => k.1 _ k.2
  constructor <;> vgrow [est]

structure Radius (d r : Hy ℝ) : Prop where
  short : Short d
  pos : Ev (0 < r)
  small : r ≺ₛ 1
  gap : d ≺ₛ r ^ 4

lemma radius (hd : Short d) {s t : Hy ℝ} (hs : s ≺ₛ 1) (ht : t ≺ₛ 1) :
    ∃ r : Hy ℝ, Radius d r ∧ s ≺ₛ r ^ 4 ∧ t ≺ₛ r ^ 4 := by
  refine ⟨(|d| + |s| + |t|) ^ (0.125 : ℝ), ⟨hd, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hd.nz.mono fun h => by positivity
  all_goals ugrow [hd.tiny, hd.nz, hs, ht]

lemma choose_radius (h : Step L.U L.a d p) {t : Hy ℝ} (small : t ≺ₛ 1) :
    ∃ r : Hy ℝ, Radius d r ∧ t ≺ₛ r ^ 4 ∧
      Means L (p 0) d r (avg (L.F ∘ p)) := by
  obtain ⟨c, hc, bd⟩ := uniform h.start h.short
  obtain ⟨r, hr, e, et⟩ := radius h.short hc small
  refine ⟨r, hr, et, ?_, ?_⟩
  · have cont : Ev (∀ t ∈ band, ContinuousAt L.F (p t)) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht =>
        let k := h.site t ht
        ((L.metric k).and (L.ready.correct.smooth k)).mono fun g => force_cont g.1.1 g.2.1
    apply avg.bound
    · exact (cont.and h.run.cont).mono fun g t ht =>
        (g.1 t ht).comp_continuousWithinAt (g.2 t ht)
    · exact fun t ht => L.ready.correct.force_bound (h.site t ht)
  · intro p' g e'
    obtain ⟨a, b⟩ := bd _ g e'
    exact ⟨L.ready.correct.stable g h e', a.trans_strict e, b.trans_strict e⟩

lemma bg_means (hr : Radius d r) (site : Site L.U L.a x) :
    Means L.bg x d r (L.T x) := by
  refine ⟨subpow.of_bound (site.tidal_finite L.ready.reg), ?_⟩
  intro p h e
  refine ⟨?_, tiny_zero hr.gap.nz ?_, tiny_zero hr.gap.nz ?_⟩
  · have f := h.freeze L.bg.ready.correct.fieldBound L.ready.op L.ready.reg
    apply strict_of_ev (L.bg_F.mono fun g => congrArg (fun F => avg (F ∘ p) - L.T x) g)
    exact f.norm_gap_trans ((subpow.of_bound
      (h.start.tidal_diff site L.ready.reg)).trans_strict e)
  · exact .of_forall (avg.const 0)
  · exact .of_forall (by intro; simp [Lab.err, Lab.bg, Function.comp_def, avg.const])

/-! ### Apply cubic expansion -/

lemma expand (hr : Radius d r) (len : I.len ≐ₛ r)
    (g : Means L x d r M)
    (h : Cruise L I b) (v : Ev (Vertex b I.a))
    (close : ∀ t : Hy ℝ, I.Has t → ‖b.z t - x‖ ≺ₛ 1) :
    Expansion L I b r M ∧ Cumul I subpow (r^4) (L.err ∘ b.z) := by
  have test (t : Hy ℝ) (e : Edge I t d) := g.law (h.step hr.short e)
    (by simpa using close t e.left)
  have l : I.len * r^4 ≲ₛ r^4 := by ugrow [len, hr.small]
  refine ⟨⟨h, v, len.1, hr.small, ?_, ?_⟩, ?_⟩
  · exact (Cumul.of_step hr.short hr.gap l h.S_over h.S_bound
      (fun t e => (test t e).2.1)).weaken (by ugrow [hr.small])
  · refine .of_step (M := 1) hr.short (by ugrow [hr.small, hr.gap]) (by ugrow [len])
      (h.F_over.sub (.const M)) (fun ht => (h.F_bound ht).norm_sub g.bound) ?_
    intro t e
    exact strict_of_ev (avg.sub_const (e.over h.F_over) M) (test t e).1
  · exact .of_step hr.short hr.gap l h.err_over h.err_bound (fun t e => (test t e).2.2)

lemma compare (site : Site L.U L.a x) (hr : Radius d r) (len : I.len ≐ₛ r)
    (g : Means L x d r M) (g' : Means L.bg x d r Q)
    (gap : ‖x - y‖ ≺ₛ r ^ 4) (hw : (sweep r).Has w)
    (h : Shot L I x j w b) (k : Shot L.bg I y j w c) :
    ‖(b.z I.b).1 - (c.z I.b).1‖ ≺ₛ r ^ 4 ∧
    ‖b.endpoint I.b - c.endpoint I.b + coeff I x • (rep x.2 * (M - Q))‖ ≺ₛ r ^ 3 := by
  have l := len.1.trans_strict hr.small
  have e : w ≺ₛ 1 := by ugrow [size hw, hr.small]
  have eg : ‖y - x‖ ≺ₛ 1 := by ugrow [gap.norm_gap_symm, hr.small]
  obtain ⟨z, _, n⟩ := site.shadow
  have m := near_sub n eg.strict
  have close (t : Hy ℝ) (ht : I.Has t) := h.close n e l ht
  have close' (t : Hy ℝ) (ht : I.Has t) := (k.close m e l ht).norm_gap_trans eg
  obtain ⟨ex, rem⟩ := expand hr len g h.cruise h.vertex close
  have ey := (expand hr len g' k.cruise k.vertex close').1
  have init : ‖b.z I.a - c.z I.a‖ ≺ₛ r ^ 4 :=
    strict_of_ev ((h.start.and k.start).mono fun a => congrArg₂ (· - ·) a.1 a.2)
      ((subpow.of_bound (angle_diff j n m e.strict)).trans_strict gap)
  have agree (t : Hy ℝ) (ht : I.Has t) := h.cruise.compare_state k.cruise rem init ht
  exact ⟨(subpow.of_bound (gap_fst (b.z I.b) (c.z I.b))).trans_strict (agree _ I.right),
    ex.compare ey g.bound g'.bound site close close' agree⟩

lemma identified [CurvatureAPI] (test : CanTest L) (bg : CanTest L.bg) : L.Identified := by
  intro d p step
  have site := step.start
  obtain ⟨y, sy, same, e⟩ := match_site site
  obtain ⟨r, hr, gap, g⟩ := choose_radius step e
  obtain ⟨_, a⟩ := When.exists_of site.point.time
  obtain ⟨t, wt, dist⟩ := a.advance hr.pos hr.small.strict
  let I : Leg := ⟨(p 0).1 0, t⟩
  change Ev (|I.len| = r) at dist
  have len : I.len ≐ₛ r := by ugrow [dist]
  have small := (len.1.trans_strict hr.small).strict
  refine Tested.extract site len ?_
  intro j
  obtain ⟨b, h⟩ := test I _ j r site (.of_forall rfl) wt.active small hr.small.strict
  obtain ⟨c, k⟩ := bg I y j r sy (same.mono fun e => congrFun e 0)
    wt.active small hr.small.strict
  exact ⟨_, fun w => (b w).endpoint I.b - (c w).endpoint I.b,
    h.rate.sub k.rate, fun w hw =>
      compare site hr len g (bg_means hr site) gap hw (h w hw) (k w hw)⟩

end ID

public theorem identifyAPI [CurvatureAPI] [TrackAPI] : IdentifyAPI where
  identified W i := ID.identified (ID.canTest W i) (ID.canTest W.bg i)

end Identify

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Optic.identifyAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
