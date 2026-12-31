module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Signal
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Analytic.Uniqueness
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.TailAPI
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.FastBox

noncomputable section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Variation

open Euler Filter Set
open scoped Topology ContDiff

private abbrev X := ℝ × ℝ

private theorem commute {f : X × ℝ → ℝ} {x : X} {t : ℝ} {g : X → ℝ}
    (hf : AnalyticAt ℝ f (x, t))
    (he : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => f (y, s)) (g y) t) (v : X) :
    HasDerivAt (fun s => fderiv ℝ f (x, s) (v, 0)) (fderiv ℝ g x v) t := by
  have eq : g =ᶠ[𝓝 x] fun y => fderiv ℝ f (y, t) (0, 1) := by
    filter_upwards [he, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        ((hf.contDiffAt (n := ω)).eventually (by decide))]
      with y hy h
    exact hy.unique (by cd [h])
  rw [AutoDiff.diffEq ℝ eq v]
  fd [hf]
  rw [((hf.contDiffAt (n := ω)).isSymmSndFDerivAt le_top).eq]
  cd [hf]

private theorem algebra (r a v w V b s u dv dθ dw da : ℝ) (hb : b ≠ 0)
    (de : 2 * v * dv + 2 * w * dw = (V * dθ + u * r ^ 2) / s) :
    (a * v * r / 2 * (dv - w * dθ / 2) +
      r * ((da * w ^ 2 + a * (2 * w * dw + u * r ^ 2 / s)) / 2 -
        (a * (V / s - v * w) / 2 * dθ + w * (da * w + a * dw)) / 2)) -
    (3 / 4 / s * u * b) * (a * r ^ 3 / b) = 0 := by
  vector [hb, de]

private structure Params where
  m : Wedge
  M : Wall
  e : ℝ
  u : X

namespace Params

variable (l : Params)

private def x : X := (0, l.e)

private def z (y : X) := l.m.launch l.M y.1 y.2
private def F (p : X × ℝ) := l.m.flow (l.z p.1) p.2
private def θ (p) := (l.F p).theta
private def v (p) := (l.F p).v
private def w (p) := l.m.w (l.F p)
private def a (p) := l.m.rate (l.F p)
private def R (p : X × ℝ) := l.m.R (l.z p.1) p.2
private def T (t) := l.m.T (l.z l.x) t

private def d (f : X × ℝ → ℝ) (t : ℝ) := fderiv ℝ f (l.x, t) (l.u, 0)

private def coeff := 3 / 4 / l.m.star * l.u.1 * l.m.bStar

private def var (t) :=
  l.R (l.x, t) * (l.d l.v t - l.w (l.x, t) * l.d l.θ t / 2) - l.coeff * l.T t

variable {l} (hm : l.m.Pos)
include hm

private theorem valid (y : X) : l.m.Valid (l.z y) := hm.valid_launch ..

private theorem ana_z (y) : AnalyticAt ℝ l.z y := by
  unfold z
  cd [hm.analyticAt_launch l.M y.1 y.2]

private theorem ana_F (p) : AnalyticAt ℝ l.F p := by
  unfold F
  cd [(valid hm p.1).analyticAt_flow p.2, ana_z hm p.1]

private theorem ana_R (p) : AnalyticAt ℝ l.R p := by
  unfold R
  cd [(valid hm p.1).analyticAt_R p.2, ana_z hm p.1]

private theorem ana_v (p) : AnalyticAt ℝ l.v p :=
  (l.F p).analyticAt_v.comp (ana_F hm p)

private theorem ana_θ (p) : AnalyticAt ℝ l.θ p :=
  (l.F p).analyticAt_theta.comp (ana_F hm p)

private theorem q (y : X) (t) : (l.F (y, t)).q = y.1 * l.R (y, t) ^ 2 :=
  (valid hm y).q_flow t

private theorem interior {p} (hi : l.m.Interior (l.F p)) :
    ∀ᶠ p' in 𝓝 p, l.m.Interior (l.F p') :=
  (ana_θ hm p).continuousAt.eventually (isOpen_Ioo.mem_nhds hi)

private theorem deriv {t : ℝ} (hi : l.m.Interior (l.F (l.x, t))) :
    HasDerivAt l.var 0 t := by
  let p := (l.x, t)
  have aw : AnalyticAt ℝ l.w p := by
    unfold w; cd [hm.analyticAt_w hi, ana_F hm p]
  have aa : AnalyticAt ℝ l.a p := by
    unfold a; cd [hm.analyticAt_rate (l.F p), ana_F hm p]
  have ev := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (interior hm hi)
  have zero : l.x.1 = 0 := rfl
  have de : 2 * l.v p * l.d l.v t + 2 * l.w p * l.d l.w t =
      (l.m.V' (l.θ p) * l.d l.θ t + l.u.1 * l.R p ^ 2) / l.m.star := by
    have energy : (fun y => l.v (y, t) ^ 2 + l.w (y, t) ^ 2) =ᶠ[𝓝 l.x]
        (fun y => (l.m.V (l.θ (y, t)) + y.1 * l.R (y, t) ^ 2) / l.m.star) := by
      filter_upwards [ev] with y hy
      rw [← q hm]
      exact ((valid hm y).flow t).energy hy
    have e := AutoDiff.diffEq ℝ energy l.u
    fd [ana_v hm p, aw, hm.hasDerivAt_V (θ := l.θ p) hi, ana_θ hm p, ana_R hm p] at e
    rw [zero] at e
    unfold d
    vector! [e]
  have hθ : HasDerivAt (l.d l.θ) (l.d l.a t * l.w p + l.a p * l.d l.w t) t := by
    apply (commute (g := fun y => l.a (y, t) * l.w (y, t)) (ana_θ hm p)
      (ev.mono fun y hy => (valid hm y).hasDerivAt_theta_of_interior hy) l.u).congr_deriv
    fd [aa, aw]
    rfl
  have hv : HasDerivAt (l.d l.v)
      ((l.d l.a t * l.w p ^ 2 + l.a p * (2 * l.w p * l.d l.w t + l.u.1 * l.R p ^ 2 / l.m.star)) / 2) t := by
    refine (commute (g := fun y => l.a (y, t) *
      (l.w (y, t) ^ 2 + (y.1 * l.R (y, t) ^ 2) / l.m.star) / 2) (ana_v hm p) ?_ l.u).congr_deriv ?_
    · filter_upwards [ev] with y hy
      rw [← q hm]
      exact (valid hm y).hasDerivAt_v_of_interior hy
    · fd [aa, aw, ana_R hm p]
      norm_num only [zero, zero_mul, zero_div, add_zero, pow_one]
      rfl
  have hz := valid hm l.x
  refine (((hz.hasDerivAt_R t).mul
      (hv.sub (((hz.hasDerivAt_w hi).mul hθ).div_const 2))).sub
        ((hz.hasDerivAt_T t).const_mul l.coeff)).congr_deriv ?_
  exact algebra (l.R p) (l.a p) (l.v p) (l.w p) _ _ _ _ _ _ _ (l.d l.a t) hm.bStar_pos.ne' de

private theorem value {t : ℝ} (hi : l.m.Interior (l.F (l.x, t))) :
    l.var t = l.u.2 := by
  let n s := (l.F (l.x, s)).n
  let f s := l.R (l.x, s) * l.d l.v s - l.coeff * l.T s - l.var t
  let g s := l.R (l.x, s) * l.m.u (l.F (l.x, s)) / 2
  have hz := valid hm l.x
  have an s : AnalyticAt ℝ n s :=
    (l.m.flow (l.z l.x) s).analyticAt_n.comp (hz.analyticAt_time_flow s)
  have af s : AnalyticAt ℝ f s := by
    unfold f d T
    cd [ana_R hm (l.x, s), ana_v hm (l.x, s), hz.analyticAt_time_T s]
  have ag s : AnalyticAt ℝ g s := by
    unfold g
    cd [ana_R hm (l.x, s), hm.analyticAt_u (z := l.F (l.x, s)) (hz.flow s).theta_mem,
      ana_F hm (l.x, s)]
  have ad s : AnalyticAt ℝ (l.d l.θ) s := by unfold d; cd [ana_θ hm (l.x, s)]
  -- Identity with would-be constant (definitionally fixed as the value at t),
  -- multiplied through by n to make it analytic. Continue from t; along
  -- this orbit off the walls, n * w = u.
  have idy : (fun s => n s * f s) = (fun s => g s * l.d l.θ s) := by
    refine funext fun s => (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun s _ => (an s).mul (af s)) (fun s _ => (ag s).mul (ad s)) isPreconnected_univ
      (mem_univ t) ?_) (mem_univ s)
    obtain ⟨a, b, ht, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (interior hm hi))
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have const : l.var s = l.var t :=
      (show IsOpen (Ioo a b) from isOpen_Ioo).is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun _ hs => (deriv hm (h hs)).differentiableAt.differentiableWithinAt)
        (fun _ hs => (deriv hm (h hs)).deriv) hs ht
    have e : n s * l.w (l.x, s) = l.m.u (l.F (l.x, s)) := by
      have hz' : l.m.Valid (l.F (l.x, s)) := hz.flow s
      rw [hz'.u_eq (h hs), sq, ← mul_assoc]
      rw [Euler.Wedge.Interior.reg_mul_w (z := l.F (l.x, s)) (h hs) hm]
      rfl
    change n s * f s = g s * l.d l.θ s
    unfold f g
    rw [← const, ← e]
    unfold var
    vector
  -- Compare linear terms at launch.
  have dθ : l.d l.θ 0 = 0 := by
    have h := AutoDiff.diffEq ℝ (show (fun y => l.θ (y, 0)) =ᶠ[𝓝 l.x]
      (fun _ => l.m.ang l.M 0) from .of_forall fun y => by simp [θ, F, z]) l.u
    fd [ana_θ hm (l.x, 0)] at h
    exact h
  have dv : l.d l.v 0 = l.u.2 := by
    have h := AutoDiff.diffEq ℝ (show (fun y => l.v (y, 0)) =ᶠ[𝓝 l.x]
      (fun y => y.2) from .of_forall fun y => by simp [v, F, z]) l.u
    fd [ana_v hm (l.x, 0)] at h
    exact h
  have ddθ : HasDerivAt (l.d l.θ) 0 0 := by
    refine (commute (g := fun _ => 0) (ana_θ hm (l.x, 0))
      (.of_forall fun y => ?_) l.u).congr_deriv (by fd)
    simpa only [Wedge.flow_zero, z, Wedge.n_launch, mul_zero] using!
      (valid hm y).hasDerivAt_theta 0
  have np : HasDerivAt n (l.m.field (l.z l.x)).n 0 := by
    simpa only [Wedge.flow_zero] using! hz.hasDerivAt_n 0
  have lhs := np.mul (af 0).differentiableAt.hasDerivAt
  have rhs := (ag 0).differentiableAt.hasDerivAt.mul ddθ
  have e := (idy.eventuallyEq.hasDerivAt_iff.mp lhs).unique rhs
  have nz : n 0 = 0 := by simp [n, F, z]
  rw [nz, zero_mul, add_zero, dθ, mul_zero, mul_zero, add_zero] at e
  have h := (mul_eq_zero.mp e).resolve_left (hz.field_n_ne (l.m.contact_launch ..))
  unfold f R T at h
  rw [Wedge.R_zero, one_mul, Wedge.T_zero, mul_zero, sub_zero, dv] at h
  exact (sub_eq_zero.mp h).symm

omit hm in
private theorem slice (f : X × ℝ → ℝ) {t : ℝ} (hf : AnalyticAt ℝ f (l.x, t))
    {y : ℝ} (hy : HasDerivAt (fun s => f (l.x, s)) y t)
    {τ : X → ℝ} (hτ : DifferentiableAt ℝ τ l.x) (he : τ l.x = t) :
    fderiv ℝ (fun x => f (x, τ x)) l.x l.u = l.d f t + y * fderiv ℝ τ l.x l.u := by
  subst t
  have e : y = fderiv ℝ f (l.x, τ l.x) (0, 1) := hy.unique (by cd [hf])
  fd lhs [hf, hτ]
  unfold d; vector [e]

private theorem cut {τ : X → ℝ} {t : ℝ} (hτ : DifferentiableAt ℝ τ l.x)
    (he : τ l.x = t) (hi : l.m.Interior (l.F (l.x, t)))
    (hc : (fun y => l.θ (y, τ y)) =ᶠ[𝓝 l.x] fun _ => l.θ (l.x, t)) :
    l.R (l.x, t) * fderiv ℝ (fun y => l.v (y, τ y)) l.x l.u =
      l.u.2 + slope l.m (l.T t) * l.u.1 := by
  have hz := valid hm l.x
  have e := AutoDiff.diffEq ℝ hc l.u
  fd rhs at e
  rw [slice _ (ana_θ hm _) (hz.hasDerivAt_theta_of_interior hi) hτ he] at e
  change l.d l.θ t + l.a (l.x, t) * l.w (l.x, t) * _ = 0 at e
  have c : slope l.m (l.T t) * l.u.1 = l.coeff * l.T t := by
    unfold slope coeff
    vector [hm.bStar_pos, hm.star_pos, hm.bStar_sq]
  rw [c, ← value hm hi, slice _ (ana_v hm _) (hz.hasDerivAt_v_of_interior hi) hτ he,
    hz.q_flow_zero rfl, zero_div, add_zero]
  change _ * (l.d l.v t + l.a (l.x, t) * l.w (l.x, t) ^ 2 / 2 * _) = _
  unfold var
  vector [e]

end Params

/-- The radial variation on a constant-angle cut through a zero-energy orbit. -/
theorem radial {m : Wedge} (hm : m.Pos) {M : Wall} {e t : ℝ}
    {τ : ℝ × ℝ → ℝ} (hτ : DifferentiableAt ℝ τ (0, e)) (he : τ (0, e) = t)
    (hi : m.Interior (m.flow (m.launch M 0 e) t))
    (hc : ∀ᶠ y in 𝓝 (0, e),
      (m.flow (m.launch M y.1 y.2) (τ y)).theta = (m.flow (m.launch M 0 e) t).theta)
    (u : ℝ × ℝ) :
    m.R (m.launch M 0 e) t *
        fderiv ℝ (fun y : ℝ × ℝ => (m.flow (m.launch M y.1 y.2) (τ y)).v) (0, e) u =
      u.2 + slope m (m.T (m.launch M 0 e) t) * u.1 :=
  Params.cut (l := ⟨m, M, e, u⟩) hm hτ he hi hc

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.Variation

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Euler Filter Set
open Expansion (Coord)
open scoped Topology ContDiff

private abbrev X := ℝ × ℝ

private structure Ray where
  m : Wedge
  D : Wall
  M : Wall
  e : ℝ
  d : ℝ
  pos : m.Pos
  ne : e ≠ 0
  app : m.Approach D (m.launch M 0 e) d

namespace Ray

variable (r : Ray)

def x : X := (0, r.e)
def z (y : X) := r.m.launch r.M y.1 y.2
def F (y : X) (t : ℝ) := r.m.flow (r.z y) t

def v (t) := (r.F r.x t).v
def w (t) := r.m.w (r.F r.x t)
def R (t) := r.m.R (r.z r.x) t
def T (t) := r.m.T (r.z r.x) t

theorem valid (y) : r.m.Valid (r.z y) := r.pos.valid_launch ..

theorem ana_z (y) : AnalyticAt ℝ r.z y := by
  unfold z; cd [r.pos.analyticAt_launch r.M y.1 y.2]

theorem ana (y t) : AnalyticAt ℝ (fun p : X × ℝ => r.F p.1 p.2) (y, t) := by
  unfold F
  cd [(r.valid y).analyticAt_flow t, r.ana_z y]

theorem limit : Tendsto (r.F r.x) atTop (𝓝 (r.m.euler 1)) := r.app.limit

theorem interior : ∀ᶠ t in atTop, r.m.Interior (r.F r.x t) :=
  r.limit.eventually (r.m.isOpen_interior.mem_nhds (r.pos.interior_euler 1))

theorem zero (t) : (r.F r.x t).q = 0 := (r.valid r.x).q_flow_zero rfl t

def point (τ : X → ℝ) (y) := r.F y (τ y)

structure Cut (t : ℝ) (τ : X → ℝ) : Prop where
  interior : r.m.Interior (r.F r.x t)
  time : τ r.x = t
  ana : AnalyticAt ℝ τ r.x
  angle : ∀ᶠ y in 𝓝 r.x, (r.point τ y).theta = (r.F r.x t).theta

theorem sign : ∀ᶠ t in atTop, r.e * r.D.sgn * r.w t < 0 := r.app.sign

theorem cuts : ∀ᶠ t in atTop, ∃ τ, r.Cut t τ := by
  filter_upwards [r.interior, r.sign] with t hi hs
  have a : AnalyticAt ℝ (fun p : X × ℝ => (r.F p.1 p.2).theta - (r.F r.x t).theta) (r.x, t) := by
    cd [r.ana r.x t, (r.F r.x t).analyticAt_theta]
  have d := (r.valid r.x).hasDerivAt_theta_of_interior hi
  have n : r.m.rate (r.F r.x t) * r.w t ≠ 0 :=
    mul_ne_zero (((r.valid r.x).flow t).rate_pos hi).ne' (right_ne_zero_of_mul hs.ne)
  obtain ⟨τ, e, b, g⟩ := Wedge.Auxiliary.implicit a (sub_self _) (d.sub_const _) n
  refine ⟨τ, hi, e, b, ?_⟩
  have ht : Tendsto τ (𝓝 r.x) (𝓝 t) := e ▸ b.continuousAt
  exact ((tendsto_id.prodMk_nhds ht).eventually g).mono fun y h => sub_eq_zero.mp (h.mpr rfl)

section
variable {r} {t : ℝ} {τ : X → ℝ}

theorem Cut.eq (h : r.Cut t τ) : r.point τ r.x = r.F r.x t := by rw [point, h.time]

theorem Cut.point (h : r.Cut t τ) : AnalyticAt ℝ (r.point τ) r.x := by
  unfold Ray.point
  cd [r.ana r.x (τ r.x), h.ana]

theorem Cut.limit (h : r.Cut t τ) :
    Tendsto (r.point τ) (𝓝 r.x) (𝓝 (r.F r.x t)) := by
  rw [← h.eq]; exact h.point.continuousAt

theorem Cut.segment (h : r.Cut t τ) :
    ∀ᶠ y in 𝓝 r.x, r.m.Interior (r.F y t) ∧
      ∀ s ∈ Icc t (τ y), r.m.Interior (r.F y s) := by
  obtain ⟨I, hi, e⟩ := Wedge.Auxiliary.box ((r.ana r.x t).continuousAt.eventually
    (r.m.isOpen_interior.mem_nhds h.interior))
  obtain ⟨a, b, ⟨ha, hb⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hi
  have ht : Tendsto τ (𝓝 r.x) (𝓝 t) := h.time ▸ h.ana.continuousAt
  filter_upwards [e, ht.eventually (gt_mem_nhds hb)] with y hy by'
  exact ⟨hy t (sub ⟨ha, hb⟩), fun s hs => hy s (sub ⟨ha.trans_le hs.1, hs.2.trans_lt by'⟩)⟩

end

/-! The rescaled cut variation and its limit. -/

def γ (t) := r.e * r.w t * r.R t

def rad (t) (u : X) := u.2 + slope r.m (r.T t) * u.1

def wav (t) (u : X) :=
  r.R t ^ 3 / (2 * r.m.star) * u.1 - r.v t * r.rad t u

def res (t : ℝ) (u : X) : Coord :=
  (r.γ t * (u.1 * r.R t ^ 2), 0, r.e * r.wav t u)

def V (τ y) := (r.point τ y).v
def W (τ y) := r.m.w (r.point τ y)
def ρ (τ : X → ℝ) (y) := r.m.R (r.z y) (τ y)
def rawCut (τ y) := raw r.m (r.point τ y)

theorem q (τ y) : (r.point τ y).q = y.1 * r.ρ τ y ^ 2 := (r.valid y).q_flow _

theorem cut_deriv {t τ} (h : r.Cut t τ) (u : X) :
    r.γ t • fderiv ℝ (r.rawCut τ) r.x u = r.res t u := by
  have hi : r.m.Interior (r.point τ r.x) := h.eq.symm ▸ h.interior
  have av : AnalyticAt ℝ (r.V τ) r.x := (r.point τ r.x).analyticAt_v.comp h.point
  have aw : AnalyticAt ℝ (r.W τ) r.x := by
    unfold W; cd [r.pos.analyticAt_w hi, h.point]
  have ar : AnalyticAt ℝ (r.ρ τ) r.x := by
    unfold ρ; cd [(r.valid r.x).analyticAt_R (τ r.x), r.ana_z r.x, h.ana]
  have energy : (fun y => r.V τ y ^ 2 + r.W τ y ^ 2) =ᶠ[𝓝 r.x]
      fun y => (r.m.V (r.F r.x t).theta + y.1 * r.ρ τ y ^ 2) / r.m.star := by
    filter_upwards [h.angle, h.point.continuousAt.eventually (r.m.isOpen_interior.mem_nhds hi)]
      with y e i
    rw [← e, ← r.q]
    exact ((r.valid y).flow _).energy i
  have de := AutoDiff.diffEq ℝ energy u
  fd [av, aw, ar] at de
  have iv : r.V τ r.x = r.v t := congrArg State.v h.eq
  have iw : r.W τ r.x = r.w t := congrArg r.m.w h.eq
  have ir : r.ρ τ r.x = r.R t := congrArg _ h.time
  have iz : r.x.1 = 0 := rfl
  rw [iv, iw, ir, iz, zero_mul, add_zero] at de
  have dv : r.R t * fderiv ℝ (r.V τ) r.x u = r.rad t u :=
    Variation.radial r.pos h.ana.differentiableAt h.time h.interior h.angle u
  have eq : r.rawCut τ =ᶠ[𝓝 r.x]
      fun y => (y.1 * r.ρ τ y ^ 2, (r.F r.x t).theta, r.W τ y) :=
    h.angle.mono fun y e => Prod.ext (r.q _ _) (Prod.ext e rfl)
  rw [AutoDiff.diffEq ℝ eq u]
  fd [ar, aw]
  rw [ir, iz, zero_mul, add_zero]
  unfold res wav γ
  vector [de, dv, r.pos.star_pos]

def cross (u : X) := u.2 + slope r.m r.d * u.1

theorem wav_limit (u : X) : Tendsto (fun t => r.wav t u) atTop (𝓝 (-r.cross u)) := by
  let delay (t) := r.T t - 2 / (3 * r.m.bStar) * r.R t ^ 3
  have ld : Tendsto delay atTop (𝓝 r.d) := r.app.delay
  have l : Tendsto (fun t => u.2 + slope r.m (delay t) * u.1) atTop (𝓝 (r.cross u)) :=
    tendsto_const_nhds.add (((ld.const_mul 3).div_const _).mul_const _)
  have lv : Tendsto r.v atTop (𝓝 1) :=
    State.continuous_v.continuousAt.tendsto.comp r.limit
  have er : Tendsto (fun t => r.R t ^ 3 * (r.v t - 1)) atTop (𝓝 0) := r.app.v_rate
  have h := ((lv.mul l).add (er.mul_const (u.1 / (2 * r.m.star)))).neg
  rw [one_mul, zero_mul, add_zero] at h
  refine h.congr (fun t => ?_)
  unfold wav rad slope delay
  vector [r.pos.bStar_sq, r.pos.star_pos, r.pos.bStar_pos]

theorem res_limit (u : X) : Tendsto (fun t => r.res t u) atTop
    (𝓝 (-(r.e * r.cross u) • ((0, 0, 1) : Coord))) := by
  have lw : Tendsto (fun t => r.R t ^ 3 * r.w t) atTop (𝓝 0) := r.app.w_rate
  have h := lw.const_mul (r.e * u.1)
  rw [mul_zero] at h
  rw [show -(r.e * r.cross u) • ((0, 0, 1) : Coord) = (0, 0, r.e * -r.cross u) by vector]
  refine (h.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    ((r.wav_limit u).const_mul _))).congr ?_
  intro t; unfold res γ; vector

def readout (H : Coord → ℝ) (t τ) (y) := r.γ t * H (r.rawCut τ y)
def variation (H : Coord → ℝ) (t u) :=
  fderiv ℝ H (raw r.m (r.F r.x t)) (r.res t u)

theorem calc_readout {H : Coord → ℝ} {t τ} (ha : AnalyticAt ℝ H (raw r.m (r.F r.x t)))
    (h : r.Cut t τ) : AnalyticAt ℝ (r.readout H t τ) r.x ∧
      ∀ u, fderiv ℝ (r.readout H t τ) r.x u = r.variation H t u := by
  have a : AnalyticAt ℝ (r.rawCut τ) r.x :=
    (analytic_raw r.pos h.interior).comp_of_eq h.point h.eq
  have eq : r.rawCut τ r.x = raw r.m (r.F r.x t) := congrArg _ h.eq
  rw [← eq] at ha
  unfold readout
  refine ⟨by cd [ha, a], fun u => ?_⟩
  fd [ha, a]
  rw [eq, variation, ← r.cut_deriv h]
  vector

theorem raw_limit : Tendsto (fun t => raw r.m (r.F r.x t)) atTop (𝓝 (center r.m)) :=
  (raw_tendsto r.pos).comp r.limit

private theorem apply_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} {l : Filter ι} {f : ι → E →L[ℝ] ℝ} {g : ι → E} {a b}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => f i (g i)) l (𝓝 (a b)) :=
  (continuousAt_fst.clm_apply continuousAt_snd).tendsto.comp (hf.prodMk_nhds hg)

theorem var_limit {H : Coord → ℝ} (ha : AnalyticAt ℝ H (center r.m)) (u) :
    Tendsto (fun t => r.variation H t u) atTop
      (𝓝 (-(r.e * r.cross u) * fderiv ℝ H (center r.m) (0, 0, 1))) := by
  have h := apply_limit (ha.fderiv.continuousAt.tendsto.comp r.raw_limit) (r.res_limit u)
  rw [map_smul] at h
  exact h

/-! Sign test. -/

def tran : X := (0, r.e⁻¹)
def edge : X := (1, -slope r.m r.d)
def J := jump r.m r.e r.d

theorem secant_test {ε : ℝ} (hp : 0 < ε) {F : X → ℝ}
    (ha : AnalyticAt ℝ F r.x) (hz : F r.x = 0)
    (test : |fderiv ℝ F r.x r.edge| < ε * fderiv ℝ F r.x r.tran) :
    ∀ᶠ y in 𝓝 r.x, (r.J y < -(ε * |y.1|) → F y < 0) ∧ (ε * |y.1| < r.J y → 0 < F y) := by
  have a := ha.contDiffAt (n := ω)
  have t : Tendsto (fun y => (r.x, y)) (𝓝 r.x) (𝓝 (r.x, r.x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have l : Tendsto (secantL F r.x) (𝓝 r.x) (𝓝 (fderiv ℝ F r.x)) := by
    rw [← secantL_self]
    have k := (ContDiffAt.secantL (m := 0) a le_top).continuousAt.tendsto.comp t
    dsimp only [Function.comp_def] at k
    exact k
  filter_upwards [t.eventually (ContDiffAt.eventually_secantL_apply a (by decide)),
    (apply_limit l tendsto_const_nhds).abs.eventually_lt
      ((apply_limit l tendsto_const_nhds).const_mul ε) test]
      with y eq h
  have vec : y - r.x = y.1 • r.edge + r.J y • r.tran := by
    unfold x edge J jump tran
    vector [r.ne]
  rw [vec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hz, sub_zero] at eq
  constructor <;> intro hy <;> est [hp, eq, h, hy]

def Seek (D : Wall) (ε : ℝ) (y : X) : Prop :=
  (D = r.D ∧ r.J y < -(ε * |y.1|)) ∨ (D = r.D.other ∧ ε * |y.1| < r.J y)

theorem detect (D : Wall) {ε : ℝ} (hp : 0 < ε) {H : Coord → ℝ}
    (ha : AnalyticAt ℝ H (center r.m))
    (hr : fderiv ℝ H (center r.m) (0, 0, 1) < 0)
    (hz : ∀ᶠ t in atTop, H (raw r.m (r.F r.x t)) = 0) :
    ∀ᶠ t in atTop, ∀ τ, r.Cut t τ →
      ∀ᶠ y in 𝓝 r.x, r.Seek D ε y → 0 < D.sgn * H (r.rawCut τ y) := by
  have test : ∀ᶠ t in atTop, |r.variation H t r.edge| < ε * r.variation H t r.tran := by
    refine (r.var_limit ha r.edge).abs.eventually_lt
      ((r.var_limit ha r.tran).const_mul ε) ?_
    rw [show r.cross r.edge = 0 by unfold cross edge; vector,
      show r.e * r.cross r.tran = 1 by unfold cross tran; vector [r.ne]]
    est [hr, hp]
  filter_upwards [test, r.sign, hz, r.raw_limit.eventually ha.eventually_analyticAt]
    with t test s z a τ h
  obtain ⟨ana, der⟩ := r.calc_readout a h
  have zero : r.readout H t τ r.x = 0 := by rw [readout, rawCut, h.eq, z, mul_zero]
  filter_upwards [r.secant_test hp ana zero (by rw [der, der]; exact test)] with y test seek
  have n : r.D.sgn * r.γ t < 0 := by
    unfold γ
    have b : 0 < r.R t := r.m.R_pos ..
    est [s, b]
  unfold readout at test
  rcases seek with ⟨rfl, neg⟩ | ⟨rfl, pos⟩
  · est [test.1 neg, n]
  · rw [Wall.sgn_other]
    est [test.2 pos, n]

theorem equilibrium (tail : TailSpec) {A} (s : Signal r.m A) :
    ∀ᶠ t in atTop, A (raw r.m (r.F r.x t)) = 0 := by
  have test (D : Wall) : ∀ᶠ t in atTop, D.sgn * A (raw r.m (r.F r.x t)) ≤ 0 := by
    obtain ⟨k, kp, h⟩ := s.exit D 0
    filter_upwards [r.limit.eventually h] with t h
    by_contra! pos
    have v := r.valid r.x
    have e := h (v.flow t) pos (by rw [r.zero, abs_zero]; exact (mul_pos kp pos).le)
    have b := (tail.hyper_flow v D t).mp e.fast.hyper
    obtain ⟨u, c, i⟩ := ((tail.binary v b.escape b.sq one_pos).contacts.and_eventually r.interior).exists
    exact i.not_contact D c
  filter_upwards [test .A, test .B] with t a b
  rw [Wall.sgn_A] at a
  rw [Wall.sgn_B] at b
  est [a, b]

theorem release (tail : TailSpec) {A} (s : Signal r.m A) {ε : ℝ} (hp : 0 < ε) (K : ℝ)
    (D : Wall) : ∀ᶠ t in atTop,
      ∀ᶠ y in 𝓝 r.x, r.Seek D ε y → Release r.m D K (r.z y) t := by
  obtain ⟨k, kp, h⟩ := s.exit D K
  have test (c : ℝ) : ∀ᶠ t in atTop, ∀ τ, r.Cut t τ →
      ∀ᶠ y in 𝓝 r.x, r.Seek D ε y →
        0 < D.sgn * (k * A (r.rawCut τ y) + c * (r.point τ y).q) := by
    apply r.detect (H := fun p => k * A p + c * p.1) D hp
    · cd [s.analytic]
    · fd [s.analytic]
      est [kp, s.response]
    · filter_upwards [r.equilibrium tail s] with t z
      change _ + c * (r.F r.x t).q = _
      rw [z, r.zero, mul_zero, mul_zero, add_zero]
  filter_upwards [test 1, test (-1), r.limit.eventually (eventually_eventually_nhds.mpr h), r.cuts]
    with t p n e ht
  obtain ⟨τ, cut⟩ := ht
  filter_upwards [p τ cut, n τ cut, cut.limit.eventually e, cut.segment]
    with y plus minus exit seg seek
  specialize plus seek
  specialize minus seek
  unfold rawCut at plus minus
  have cone : |(r.point τ y).q| < k * (D.sgn * A (raw r.m (r.point τ y))) := by
    have sign : D.sgn = 1 ∨ D.sgn = -1 := by cases D; exact .inl rfl; exact .inr rfl
    rcases sign with s | s <;> rw [s] at plus minus ⊢ <;> est [plus, minus]
  have rel := exit ((r.valid y).flow _) (by est [kp, cone]) cone.le
  exact Release.back tail (r.valid y) rel seg.2

theorem split (ej : EjectionSpec) (tail : TailSpec) {ε : ℝ} (hp : 0 < ε) (K : ℝ) :
    ∀ᶠ t in atTop, ∀ᶠ y in 𝓝 r.x, SplitAt r.m r.D r.M r.e r.d ε K t y := by
  obtain ⟨A, s⟩ := exists_signal ej tail r.pos
  filter_upwards [r.release tail s hp K r.D, r.release tail s hp K r.D.other, r.cuts]
    with t p n cut
  obtain ⟨_, c⟩ := cut
  filter_upwards [p, n, c.segment] with y lhs rhs seg
  refine ⟨seg.1.not_contact _, fun neg => ?_, fun pos clear => ?_⟩
  · have h := lhs (.inl ⟨rfl, neg⟩)
    exact ⟨h.direct, h.fast⟩
  · have h := (rhs (.inr ⟨rfl, pos⟩)).fast.hyper
    obtain ⟨u, c, l⟩ := ((tail.binary (r.valid y) h.escape h.sq one_pos).contacts.and_eventually
      (eventually_gt_atTop t)).exists
    exact clear u l c

end Ray

public theorem cone_law (ej : EjectionSpec) (tail : TailSpec) {m : Wedge} (hm : m.Pos) (D M : Wall) :
    ConeLaw m D M := by
  intro e d ne app ε hp K t₀
  exact ((eventually_gt_atTop t₀).and (Ray.split ⟨m, D, M, e, d, hm, ne, app⟩ ej tail hp K)).exists

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate
