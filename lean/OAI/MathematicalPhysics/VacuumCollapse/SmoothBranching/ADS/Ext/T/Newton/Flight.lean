module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorTNewtonRank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Test
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# From half-circle solution to oscillator model

At any of the good solutions of the Newton equations:

* Extend by symmetry (or equivalently flow the ODE). See `Request.X`,
  the state for real angles, below.
* Use the state variables to recover the model coefficients. In particular,
  recover the widths solving the forced oscillator equations.
* When equipped with a potential, this also gives the orbit for `Test` with
  its pivot properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton

set_option autoImplicit false

@[expose] public section

noncomputable section

open Newton.Extensions
open scoped RealArith

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open Complex (I)
open scoped Real

open Function
open Glide

/-! ## Angle symmetry -/

/-- A check on the half-circle extends by reflection symmetry. -/
lemma unfold_half {P : ℝ → Prop}
    (h : ∀ s : Arc, P s)
    (h0 : ∀ s, P s → P (-s))
    (hπ : ∀ s, P s → P (2*π-s))
    (s : ℝ) : P s := by
  have hp : Periodic P (2*π) := fun t => propext ⟨
    fun ht => by simpa using h0 _ (hπ _ ht),
    fun ht => by simpa [add_comm] using hπ _ (h0 _ ht)⟩
  obtain ⟨m,hm⟩ := (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s (-π)).exists
  rw [← hp.zsmul m]
  let t := s + m • (2*π)
  change P t
  rcases le_total 0 t with ht|ht
  · exact h ⟨t, ht, hm.2.le.trans (by rarith)⟩
  · rw [← neg_neg t]
    exact h0 _ (h ⟨_, neg_nonneg.mpr ht, neg_le.mpr hm.1⟩)

/-! ## Extending the solution -/

namespace Circuit

abbrev Packet := Param × Phase

def D : Set (ℝ × Packet) := {x | x.2.1.OK x.2.2}

def V (x : ℝ × Packet) : Packet := (0, x.2.1.flow x.2.2)

def eqn := ode D V

def rev (x : Packet) : Packet := (x.1,x.2.rev)

def revL : Packet →L[ℝ] Packet :=
  (ContinuousLinearMap.fst ..).prod (Phase.revL.comp (ContinuousLinearMap.snd ..))

lemma firstTrace (x : ℝ × Packet) :
    Traces ω (fun y : ℝ × Packet => fun _ => y.2.1) x :=
  Traces.base contDiffAt_snd.fst

lemma secondTrace (x : ℝ × Packet) :
    Traces ω (fun y : ℝ × Packet => fun _ => y.2.2) x :=
  Traces.base contDiffAt_snd.snd

lemma reg (x : ℝ × Packet) (h : x ∈ D) : ContDiffAt ℝ ω V x :=
  contDiffAt_const.prodMk (((firstTrace x).flow (secondTrace x) (fun _ => h)).at_time start)

lemma good : eqn.Good :=
  ode_good_of_contDiffOn
    (isOpen_iff_mem_nhds.mpr fun x hx =>
      ((firstTrace x).ok (secondTrace x) (fun _ => hx)).mono fun _ h => h start)
    (fun x hx => ((reg x hx).of_le le_top).contDiffWithinAt)

-- Reflect the life and flow about a symmetry point.

lemma mirror {x : Packet} {c s : ℝ} (hc : eqn.Lives 0 x c)
    (he : rev (eqn.flow 0 x c) = eqn.flow 0 x c)
    (hs : eqn.Lives 0 x s) :
    eqn.Lives 0 x (2*c-s) ∧ eqn.flow 0 x (2*c-s) = rev (eqn.flow 0 x s) := by
  let life := eqn.life 0 x
  let f := eqn.flow 0 x
  let r t := 2*c-t
  have rc : r c = c := by unfold r; rarith
  have rr (t : ℝ) : r (r t) = t := sub_sub_cancel ..
  let g t := rev (f (r t))
  have hi : IsPreconnected (r '' life) :=
    (good.isPreconnected_life 0 x).image r (continuous_const.sub continuous_id).continuousOn
  have hg : eqn.Sol g (r '' life) := by
    intro t ht
    have ht' : eqn.Lives 0 x (r t) := by
      obtain ⟨u,hu,rfl⟩ := ht
      rwa [rr]
    refine ⟨Param.OK.rev (good.finish ht'), HasDerivAt.hasDerivWithinAt ?_⟩
    have hr : HasDerivAt r (-1) t := (hasDerivAt_id t).const_sub _
    have hd := ((good.hasDerivAt ht').ntan.map revL).deriv.scomp t hr
    refine hd.congr_deriv ?_
    rw [neg_one_smul]
    exact Prod.ext (neg_zero) (Param.flow_rev ..).symm
  have gc : g c = eqn.flow 0 x c := by unfold g; rw [rc]; exact he
  have hc' : c ∈ r '' life := ⟨_,hc,rc⟩
  have hs' : r s ∈ r '' life := ⟨_,hs,rfl⟩
  have hl := good.lives_of_sol hi hg hc' hs'
  have hk := good.eq_of_sol hi hg hc' hs'
  rw [gc] at hl hk
  have ht := (good.lives_flow hc).mp hl
  rw [good.flow_flow hc ht] at hk
  exact ⟨ht, hk.trans (congrArg (fun t => rev (f t)) (rr s))⟩

end Circuit

namespace Request

open Circuit

def par (o : Request) := o.1
def trace (o : Request) := o.2
def world (o : Request) := o.par.world
def ell (o : Request) := o.par.ell
def initial (o : Request) := (o.par, o.trace start)
def X (o : Request) (s : ℝ) : Phase := (eqn.flow 0 o.initial s).2

structure Active (o : Request) : Prop where
  solution : Good o.par o.trace

namespace Active

variable {o : Request} (h : Active o)
include h

lemma half_data (s : Arc) :
    eqn.Lives 0 o.initial s ∧ eqn.flow 0 o.initial s = (o.par, o.trace s) := by
  obtain ⟨f,hf⟩ := h.solution.motion
  let g (t : ℝ) := (o.par, f t)
  have eg (s : Arc) : g s = (o.par, o.trace s) :=
    Prod.ext rfl (hf s).value
  have hg : eqn.Sol g half := by
    intro t ht
    let u : Arc := ⟨t,ht⟩
    rw [show g t = _ from eg u]
    exact ⟨h.solution.ok u,
      ((Tan.const o.par).pair (hf u)).deriv.hasDerivWithinAt⟩
  rw [← show g 0 = o.initial from eg start, ← eg s]
  exact ⟨good.lives_of_sol isPreconnected_Icc hg start.2 s.2,
    good.eq_of_sol isPreconnected_Icc hg start.2 s.2⟩

lemma half_eq (s : Arc) : o.X s = o.trace s := congrArg Prod.snd (h.half_data s).2

lemma right {s : ℝ} (hs : eqn.Lives 0 o.initial s) :
    eqn.Lives 0 o.initial (-s) ∧ eqn.flow 0 o.initial (-s) = rev (eqn.flow 0 o.initial s) := by
  rw [show -s = 2*start.val-s by simp [start]]
  refine mirror (h.half_data start).1 ?_ hs
  rw [(h.half_data start).2]
  exact Prod.ext rfl h.solution.start_axis.rev_eq

lemma left {s : ℝ} (hs : eqn.Lives 0 o.initial s) :
    eqn.Lives 0 o.initial (2*π-s) ∧
    eqn.flow 0 o.initial (2*π-s) = rev (eqn.flow 0 o.initial s) := by
  refine mirror (c := finish) (h.half_data finish).1 ?_ hs
  rw [(h.half_data finish).2]
  exact Prod.ext rfl h.solution.finish_axis.rev_eq

lemma lives (s : ℝ) : eqn.Lives 0 o.initial s :=
  unfold_half (P := eqn.Lives 0 o.initial) (fun s => (h.half_data s).1)
    (fun _ hs => (h.right hs).1) (fun _ hs => (h.left hs).1) s

lemma data (s : ℝ) : eqn.flow 0 o.initial s = (o.par, o.X s) := by
  refine Prod.ext ?_ rfl
  change (eqn.flow 0 o.initial s).1 = o.par
  revert s
  apply unfold_half
  · intro u; rw [(h.half_data u).2]
  · intro u hu; rw [(h.right (h.lives u)).2]; exact hu
  · intro u hu; rw [(h.left (h.lives u)).2]; exact hu

lemma reflected (s : ℝ) : o.X (-s) = (o.X s).rev :=
  congrArg Prod.snd (h.right (h.lives s)).2

lemma flipped (s : ℝ) : o.X (2*π-s) = (o.X s).rev :=
  congrArg Prod.snd (h.left (h.lives s)).2

lemma per : Periodic o.X (2*π) := by
  intro s
  rw [show s+2*π = 2*π-(-s) by rarith, h.flipped, h.reflected, Phase.rev_rev]

lemma ok (s : ℝ) : o.par.OK (o.X s) := by
  have e := good.finish (h.lives s)
  rw [h.data] at e
  exact e

lemma motion (s : ℝ) : Tan s o.X (o.X s) (o.par.flow (o.X s)) := by
  have dh := good.hasDerivAt (h.lives s)
  rw [← eqn, h.data] at dh
  exact dh.ntan.map (ContinuousLinearMap.snd ..)

lemma trajectory_cd (s : ℝ) :
    ContDiffAt ℝ ∞ (fun x : Request × ℝ => x.1.X x.2) (o,s) := by
  have h₁ : ContDiffAt ℝ ∞ eqn.flowMap (0,o.initial,s) :=
    good.contDiffAt_flowMap (h.lives s) (by simp) (by simp) fun u _ =>
      (reg _ (good.finish (h.lives u))).of_le le_top
  have hi : ContDiffAt ℝ ∞ (fun x : Request × ℝ => x.1.initial) (o,s) :=
    contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.nmap (evAt start))
  exact (h₁.ncomp (f := fun x : Request × ℝ => (0,x.1.initial,x.2))
    (contDiffAt_const.prodMk (hi.prodMk contDiffAt_snd)) rfl).snd

lemma smooth : ContDiff ℝ ∞ o.X :=
  contDiff_iff_contDiffAt.mpr fun s => (h.trajectory_cd s).ncomp
    (f := fun t => (o,t)) (contDiffAt_const.prodMk contDiffAt_id) rfl

end Active
end Request

/-! ## The model -/

lemma smooth_deriv {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    (h.contDiffAt.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := 1))

lemma tan_smooth {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (s : ℝ) :
    Tan s f (f s) (deriv f s) :=
  (h.contDiffAt.differentiableAt (by simp)).hasDerivAt.ntan

lemma D2.smooth {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (s : ℝ) :
    D2 s f (f s) (deriv f s) (deriv (deriv f) s) :=
  ⟨rfl, .mk h.contDiffAt (by simp), tan_smooth (smooth_deriv h) s⟩

lemma even_deriv {f : ℝ → ℝ} (h : Function.Even f) : Function.Odd (deriv f) := by
  intro s
  have he : (fun s => f (-s)) = f := funext h
  have hd := deriv_comp_neg f s
  rw [he] at hd
  rw [hd, neg_neg]

lemma odd_deriv {f : ℝ → ℝ} (h : Function.Odd f) : Function.Even (deriv f) := by
  intro s
  have he : (fun s => f (-s)) = fun s => -f s := funext h
  have hd := deriv_comp_neg f s
  rw [he, deriv.fun_neg] at hd
  exact neg_inj.mp hd.symm

lemma periodic_deriv {f : ℝ → ℝ} {p : ℝ} (h : Periodic f p) : Periodic (deriv f) p := by
  intro s
  have he : (fun s => f (s+p)) = f := funext h
  rw [← deriv_comp_add_const, he]

structure Regular (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  even : Function.Even f
  per : Periodic f (2*π)

lemma Regular.model {f : ℝ → ℝ} (hf : Regular f) : J.Model.Reg f :=
  ⟨hf.smooth.of_le (by decide), hf.even, hf.per⟩

def r₀ : ℝ := (√(√2))⁻¹

lemma r₀_pos : 0 < r₀ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))

lemma r₀_sq : r₀^2 = (√2)⁻¹ := by
  rw [r₀, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]

lemma r₀_four : r₀^4 = (2:ℝ)⁻¹ := by
  rw [show 4 = 2*2 from rfl, pow_mul, r₀_sq, inv_pow, Real.sq_sqrt zero_lt_two.le]

namespace Request

def g (o : Request) (s : ℝ) := o.par.g (o.X s)
def r (o : Request) (s : ℝ) := o.par.r (o.X s)
def b (o : Request) (s : ℝ) := o.par.b (o.X s)
def q (o : Request) (s : ℝ) := o.par.q (o.X s)

def M (o : Request) (s : ℝ) := √(o.X s).m
def A (o : Request) (s : ℝ) := o.M s / o.ell
def B (o : Request) (s : ℝ) := o.A s * o.b s
def ρ (o : Request) (s : ℝ) := r₀ * (o.X s).u / o.M s
def ξ (o : Request) (s : ℝ) := (o.X s).v / o.M s

def C (o : Request) (s : ℝ) :=
  -deriv (deriv o.A) s / o.A s + o.B s ^ 2 / (2 * o.A s ^ 2)

def model (o : Request) : J.Model :=
  ⟨o.A,o.B,o.C,o.ρ,o.ξ⟩

namespace Active

variable {o : Request} (h : Active o)
include h

lemma ell : 0 < o.ell := (h.ok 0).ell

lemma M_pos (s : ℝ) : 0 < o.M s := Real.sqrt_pos.mpr (h.ok s).m

lemma M_sq (s : ℝ) : o.M s ^ 2 = (o.X s).m :=
  Real.sq_sqrt (h.ok s).m.le

lemma A_pos (s : ℝ) : 0 < o.A s :=
  div_pos (h.M_pos s) h.ell

lemma ρ_pos (s : ℝ) : 0 < o.ρ s :=
  div_pos (mul_pos r₀_pos (h.ok s).u) (h.M_pos s)

lemma M_cd (s : ℝ) :
    ContDiffAt ℝ ∞ (fun x : Request × ℝ => x.1.M x.2) (o,s) :=
  (((Traces.base (h.trajectory_cd s)).m).at_time start).sqrt (h.ok s).m.ne'

lemma ρ_cd (s : ℝ) :
    ContDiffAt ℝ ∞ (fun x : Request × ℝ => x.1.ρ x.2) (o,s) :=
  (contDiffAt_const.mul ((h.trajectory_cd s).nmap Phase.uL)).div (h.M_cd s) (h.M_pos s).ne'

lemma M_reg : Regular o.M :=
  ⟨contDiff_iff_contDiffAt.mpr fun s => (h.M_cd s).ncomp
    (f := fun t => (o,t)) (contDiffAt_const.prodMk contDiffAt_id) rfl,
    fun s => by rw [M, h.reflected, Phase.m_rev]; rfl,
    fun s => by rw [M, h.per]; rfl⟩

lemma ρ_reg : Regular o.ρ :=
  ⟨contDiff_iff_contDiffAt.mpr fun s => (h.ρ_cd s).ncomp
    (f := fun t => (o,t)) (contDiffAt_const.prodMk contDiffAt_id) rfl,
    fun s => by rw [ρ, h.reflected, h.M_reg.even]; rfl,
    fun s => by rw [ρ, h.per, h.M_reg.per]; rfl⟩

lemma ξ_reg : Regular o.ξ :=
  ⟨(Phase.vL.contDiff.comp h.smooth).div h.M_reg.smooth (fun s => (h.M_pos s).ne'),
    fun s => by rw [ξ, h.reflected, h.M_reg.even]; rfl,
    fun s => by rw [ξ, h.per, h.M_reg.per]; rfl⟩

lemma A_reg : Regular o.A :=
  ⟨h.M_reg.smooth.div_const _,
    fun s => by rw [A, h.M_reg.even]; rfl,
    fun s => by rw [A, h.M_reg.per]; rfl⟩

lemma g_smooth : ContDiff ℝ ∞ o.g :=
  contDiff_iff_contDiffAt.mpr fun s =>
    ((Traces.const _).field (Traces.base h.smooth.contDiffAt).z
      (fun _ => (h.ok s).clear)).at_time start

lemma b_reg : Regular o.b :=
  ⟨contDiff_iff_contDiffAt.mpr fun s =>
    ((Traces.const _).bend (Traces.base h.smooth.contDiffAt)
      (Traces.base h.g_smooth.contDiffAt) (fun _ => (h.ok s).m.ne')).at_time start,
    fun s => by rw [b, h.reflected, Param.b_rev]; rfl,
    fun s => by rw [b, h.per]; rfl⟩

lemma B_reg : Regular o.B :=
  ⟨h.A_reg.smooth.mul h.b_reg.smooth,
    fun s => by rw [B, h.A_reg.even, h.b_reg.even]; rfl,
    fun s => by rw [B, h.A_reg.per, h.b_reg.per]; rfl⟩

lemma C_reg : Regular o.C := by
  have a := h.A_reg
  have b' := h.B_reg
  have d := smooth_deriv (smooth_deriv a.smooth)
  exact ⟨(d.neg.div a.smooth (fun s => (h.A_pos s).ne')).add
    ((b'.smooth.pow 2).div (contDiff_const.mul (a.smooth.pow 2)) (fun s =>
      mul_ne_zero two_ne_zero (pow_ne_zero _ (h.A_pos s).ne'))),
    fun s => by rw [C, a.even, b'.even, odd_deriv (even_deriv a.even)]; rfl,
    fun s => by rw [C, a.per, b'.per, periodic_deriv (periodic_deriv a.per)]; rfl⟩

lemma tan_M (s : ℝ) : Tan s o.M (o.M s) (o.r s * o.M s) := by
  have hm := (h.ok s).m.ne'
  refine ⟨rfl, (((h.motion s).motion_m hm).deriv.sqrt hm).congr_deriv ?_⟩
  apply (div_eq_iff (mul_ne_zero two_ne_zero (h.M_pos s).ne')).mpr
  change 2*o.r s*_ = _
  rw [← h.M_sq s]
  rarith

lemma tan_A (s : ℝ) : Tan s o.A (o.A s) (o.r s * o.A s) :=
  ⟨rfl, ((h.tan_M s).deriv.div_const _).congr_deriv (mul_div_assoc ..)⟩

lemma q_eq (s : ℝ) : o.q s = 2*(o.r s)^2 + (o.b s)^2/2 := by
  have hm := (h.ok s).m.ne'
  unfold q r b Param.q Param.r Param.b stiffness logRate bend
  field_simp
  simp only [Phase.m, dot, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rarith

lemma k_eq (s : ℝ) :
    o.model.k s = deriv (deriv o.A) s / o.A s + (o.b s)^2/2 := by
  change o.B s ^ 2 / o.A s ^ 2 - o.C s = _
  unfold C B
  have ha := (h.A_pos s).ne'
  field_simp
  rarith

lemma f_M (s : ℝ) : o.M s * o.model.f s = o.ell * o.b s := by
  change _ * (o.B s / o.A s ^ 2) = _
  have hl := h.ell.ne'
  have hm := (h.M_pos s).ne'
  unfold B A
  field_simp

lemma jet_M (s : ℝ) :
    D2 s o.M (o.M s) (o.r s * o.M s)
      ((o.model.k s - o.q s + 2*(o.r s)^2) * o.M s) := by
  have e (t : ℝ) : o.ell * o.A t = o.M t :=
    mul_div_cancel₀ _ h.ell.ne'
  refine (((D2.const o.ell).mul (D2.smooth h.A_reg.smooth s)).as_eq
    (e s) ?_ ?_).congr (Eventually.of_forall e)
  · rw [(h.tan_A s).deriv.deriv, ← e]
    rarith
  · rw [h.k_eq, h.q_eq, ← e]
    rarith [(div_mul_cancel₀ (deriv (deriv o.A) s) (h.A_pos s).ne') * o.ell]

/-- The second order operator under the substitution by M. -/
lemma transform {s : ℝ} {f : ℝ → ℝ} {x y z : ℝ} (hf : D2 s f x y z)
    {a c : ℝ} (ha : o.M s * x = a) (hc : o.r s * o.M s * x + o.M s * y = c) :
    D2 s (fun t => o.M t * f t) a c
      (2 * o.r s * c - o.q s * a + o.M s * (z + o.model.k s * x)) := by
  subst a c
  exact ((h.jet_M s).mul hf).as_eq rfl rfl (by rarith)

lemma Mρ (s : ℝ) : o.M s * o.ρ s = r₀ * (o.X s).u :=
  mul_div_cancel₀ _ (h.M_pos s).ne'

lemma Mξ (s : ℝ) : o.M s * o.ξ s = (o.X s).v :=
  mul_div_cancel₀ _ (h.M_pos s).ne'

lemma dρ (s : ℝ) : o.r s * o.M s * o.ρ s + o.M s * deriv o.ρ s = r₀ * (o.X s).pu :=
  (((h.tan_M s).mul (tan_smooth h.ρ_reg.smooth s)).eq h.Mρ).unique
    ((h.motion s).motion_u.lmul _)

lemma dξ (s : ℝ) : o.r s * o.M s * o.ξ s + o.M s * deriv o.ξ s = (o.X s).pv :=
  (((h.tan_M s).mul (tan_smooth h.ξ_reg.smooth s)).eq h.Mξ).unique
    (h.motion s).motion_v

lemma ρ_four (s : ℝ) : (o.ρ s ^ 4)⁻¹ = 2 * (o.X s).m^2 / (o.X s).u^4 := by
  rw [ρ, div_pow, mul_pow, r₀_four, inv_div, ← h.M_sq]
  rw [div_mul_eq_div_div, div_inv_eq_mul]
  rarith

lemma pin_eq (s : ℝ) :
    r₀ * pin (o.X s) = o.M s * (1 / o.ρ s ^ 3) := by
  calc
    _ = (r₀ * (o.X s).u) * (o.ρ s ^ 4)⁻¹ := by
      rw [h.ρ_four, pin]
      field_simp [(h.ok s).u.ne']
    _ = _ := by
      rw [← h.Mρ]
      field_simp [(h.ρ_pos s).ne']

lemma width (s : ℝ) :
    deriv (deriv o.ρ) s + o.model.k s * o.ρ s = 1 / o.ρ s ^ 3 := by
  have d := (h.transform (D2.smooth h.ρ_reg.smooth s) (h.Mρ s) (h.dρ s)).congr
    (Eventually.of_forall h.Mρ)
  have e : D2 s (fun t => r₀ * (o.X t).u) (r₀ * (o.X s).u) (r₀ * (o.X s).pu)
      (r₀ * (2 * o.r s * (o.X s).pu - o.q s * (o.X s).u + pin (o.X s))) :=
    D2.intro rfl ((h.motion s).motion_pu.lmul _)
      (Eventually.of_forall fun t => ((h.motion t).motion_u.lmul _).deriv)
  apply mul_left_cancel₀ (h.M_pos s).ne'
  rw [← h.pin_eq]
  rarith [d.next.unique e.next]

lemma center (s : ℝ) :
    deriv (deriv o.ξ) s + o.model.k s * o.ξ s = o.model.f s := by
  have d := (h.transform (D2.smooth h.ξ_reg.smooth s) (h.Mξ s) (h.dξ s)).congr
    (Eventually.of_forall h.Mξ)
  have e : D2 s (fun t => (o.X t).v) (o.X s).v (o.X s).pv
      (2 * o.r s * (o.X s).pv - o.q s * (o.X s).v + o.ell * o.b s) :=
    D2.intro rfl (h.motion s).motion_pv
      (Eventually.of_forall fun t => (h.motion t).motion_v.deriv)
  apply mul_left_cancel₀ (h.M_pos s).ne'
  rw [h.f_M]
  exact add_left_cancel (d.next.unique e.next)

lemma valid (hv : ∀ s, 0 < (o.X s).v) : o.model.Valid :=
  ⟨h.A_reg.model, h.B_reg.model, h.C_reg.model, h.ρ_reg.model, h.ξ_reg.model,
    h.A_pos, h.ρ_pos, fun s => div_pos (hv s) (h.M_pos s),
    fun _ => rfl, h.width, h.center⟩

lemma start_axis : (o.X 0).Axis := by
  change (o.X start).Axis
  rw [h.half_eq]
  exact h.solution.start_axis

lemma finish_axis : (o.X π).Axis := by
  change (o.X finish).Axis
  rw [h.half_eq]
  exact h.solution.finish_axis

omit h in
lemma r_axis {s : ℝ} (hs : (o.X s).Axis) : o.r s = 0 := by
  have he := o.par.r_rev (o.X s)
  rw [hs.rev_eq] at he
  unfold r
  rarith [he]

lemma pin_pivot {u p : ℝ → ℝ}
    (hp : ∀ᶠ s in 𝓝ˢ half, HasDerivAt u (p s) s ∧
      HasDerivAt p (-(o.model.k s + 3 / o.ρ s ^ 4) * u s) s)
    (h0 : p 0 = 0) (hπ : p π = 0) : u 0 = 0 := by
  let x (s : ℝ) := o.M s * u s
  let y (s : ℝ) := o.r s * o.M s * u s + o.M s * p s
  have hd (s : Arc) : D2 s.val x (x s) (y s)
      (2*o.par.r (o.trace s)*y s - o.par.q (o.trace s)*x s -
        (6*(o.trace s).m^2 / (o.trace s).u^4) * x s) := by
    have hu := hp.filter_mono (nhds_le_nhdsSet s.2)
    refine (h.transform
      (D2.intro rfl hu.self_of_nhds.2.ntan (hu.mono fun _ e => e.1)) rfl rfl).as_eq
      rfl rfl ?_
    rw [← h.half_eq, div_eq_mul_inv, h.ρ_four]
    dsimp only [r, q, x, y]
    rarith
  have hz (s : ℝ) (hs : (o.X s).Axis) (e : p s = 0) : y s = 0 := by
    unfold y
    rw [r_axis hs, e]
    rarith
  have hx := h.solution.neumann_two (X := fun s => x s) (P := fun s => y s)
    ⟨_, fun s => (hd s).tan⟩ ⟨_, fun s => (hd s).next⟩
    (hz _ h.start_axis h0) (hz _ h.finish_axis hπ) start
  exact (mul_eq_zero.mp hx.1).resolve_left (h.M_pos 0).ne'

end Active
end Request

/-! ## Integrals -/

lemma mean_double {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ s, f (2*π-s) = f s) :
    (∫ s in (0:ℝ)..2*π, f s) / (2*π) = (∫ s in (0:ℝ)..π, f s) / π := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f (2*π)
  rw [funext he, sub_zero, show 2*π-π=π by rarith] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 π)
    (hf.intervalIntegrable π (2*π)), ← h, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

lemma anti_match (d : Trail ℝ) (f : ℝ → ℝ) (h : ∀ s : Arc, f s = d s) (s : Arc) :
    (∫ t in (0:ℝ)..s, f t) = anti d s := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le s.2.1]
  intro t ht
  let u : Arc := ⟨t, ht.1, ht.2.trans s.2.2⟩
  exact (h u).trans (congrArg d (clip_at u).symm)

namespace Request.Active

variable {o : Request} (h : Active o)
include h

lemma psi_integrand (s : ℝ) : 1 / o.ρ s ^ 2 = (o.X s).freq := by
  rw [ρ, div_pow, mul_pow, r₀_sq, h.M_sq, one_div, inv_div, Phase.freq]
  rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ (√2)]

lemma psi_half (s : Arc) : o.model.ψ s = angle o.trace s := by
  change (∫ t in (0:ℝ)..s, 1 / o.ρ t ^ 2) = _
  apply anti_match
  intro t
  rw [pack_eq h.solution.ok.trFreq.cont.self_of_nhds, h.psi_integrand, h.half_eq]

lemma phi : o.model.Φ = pitch o.trace := by
  have hρ (s : ℝ) : o.ρ (2*π-s) = o.ρ s := by
    rw [sub_eq_add_neg, add_comm, h.ρ_reg.per, h.ρ_reg.even]
  refine (mean_double (f := fun s => 1 / o.ρ s ^ 2)
    (continuous_const.div (h.ρ_reg.smooth.continuous.pow 2)
      (fun s => pow_ne_zero _ (h.ρ_pos s).ne'))
    (fun s => by rw [hρ])).trans ?_
  exact congrArg (· / π) (h.psi_half finish)

lemma W_integrand (s : ℝ) :
    1 / o.A s ^ 2 - o.model.f s * o.ξ s = -o.ell * o.par.slip (o.X s) := by
  change 1 / (o.M s / o.ell)^2 - _ * ((o.X s).v / o.M s)
    = -o.ell * ((o.b s * (o.X s).v - o.ell) / (o.X s).m)
  rw [← h.M_sq]
  have hm := (h.M_pos s).ne'
  field_simp
  rarith [(h.f_M s) * (o.X s).v]

lemma W_half (s : Arc) : o.model.W s = -o.ell * lag o.par o.trace s := by
  change (∫ t in (0:ℝ)..s, 1 / o.A t ^ 2 - o.model.f t * o.ξ t) = _
  rw [funext h.W_integrand, intervalIntegral.integral_const_mul]
  apply congrArg
  apply anti_match
  intro t
  rw [pack_eq h.solution.ok.trSlip.cont.self_of_nhds, h.half_eq]

lemma vavg :
    (∫ s in (0:ℝ)..2*π, (o.X s).v) / (2*π) = vavgL o.trace := by
  rw [mean_double (f := fun s => (o.X s).v) (Phase.vL.continuous.comp h.smooth.continuous)
    (fun s => by rw [h.flipped]; rfl), vavgL_eq]
  exact congrArg (· / π) (anti_match _ (fun s => (o.X s).v)
    (fun s => congrArg Phase.v (h.half_eq s)) finish)

end Request.Active

/-! ## Dictionary to the Newton tests -/

open Glide.Test (XY)

def pair : ℂ →L[ℝ] XY :=
  (ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]).copy
    (fun z => ![z.re,z.im]) (by funext z i; fin_cases i <;> rfl)

def unpair : XY →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))

lemma pair_unpair (x : XY) : pair (unpair x) = x := by
  funext i; fin_cases i <;> rfl

lemma unpair_pair (z : ℂ) : unpair (pair z) = z := rfl

lemma unpair_inj : Injective unpair := LeftInverse.injective pair_unpair

lemma pair_mul (a : ℝ) (z : ℂ) : pair (a*z) = a • pair z := map_smul pair a z

lemma dot_pair (z w : ℂ) : dotProduct (pair z) (pair w) = dot z w := by
  rw [dotProduct, Fin.sum_univ_two]
  rfl

lemma pair_reflect (z : ℂ) : pair (conj z) = Test.reflect (pair z) := rfl

structure Faithful (w : World) (v : XY → ℝ) : Prop where
  diff {z : ℂ} : w.Clear z → DifferentiableAt ℝ v (pair z)
  eval {z : ℂ} : w.Clear z → ∀ u, fderiv ℝ v (pair z) u = dot (w.field z) (unpair u)

lemma World.clear_near {w : World} {z : ℂ} (h : w.Clear z) :
    ∀ᶠ u in 𝓝 z, w.Clear u :=
  ((Traces.const w).clear (Traces.base (k := ω) contDiffAt_id) (fun _ => h)).mono
    fun _ he => he start

lemma World.field_cd {w : World} {z : ℂ} (h : w.Clear z) :
    ContDiffAt ℝ ω w.field z :=
  ((Traces.const w).field (Traces.base contDiffAt_id) (fun _ => h)).at_time start

lemma Faithful.grad {w : World} {v : XY → ℝ} {z : ℂ} (h : Faithful w v) (hc : w.Clear z) :
    Test.grad v (pair z) = pair (w.field z) := by
  funext j
  rw [Test.grad, h.eval hc]
  fin_cases j
  · change (w.field z).re * 1 + (w.field z).im * 0 = (w.field z).re
    rarith
  · change (w.field z).re * 0 + (w.field z).im * 1 = (w.field z).im
    rarith

lemma Faithful.hessian {w : World} {v : XY → ℝ} {z : ℂ} (h : Faithful w v)
    (hc : w.Clear z) (u : XY) :
    fderiv ℝ (Test.grad v) (pair z) u = pair (w.slope z * conj (unpair u)) := by
  have he : (fun x => pair (w.field (unpair x))) =ᶠ[𝓝 (pair z)] Test.grad v :=
    (unpair.continuous.continuousAt.eventually (World.clear_near hc)).mono
      fun x hx => (h.grad hx).symm.trans (congrArg _ (pair_unpair x))
  have hd : DifferentiableAt ℝ (Test.grad v) (pair z) :=
    (((World.field_cd hc).ncomp unpair.contDiff.contDiffAt rfl).nmap pair).differentiableAt
      (by simp) |>.congr_of_eventuallyEq he.symm
  have hl := Tan.line (pair z) u
  have ht : Tendsto (fun t : ℝ => pair z + t • u) (𝓝 0) (𝓝 (pair z)) :=
    hl.deriv.continuousAt.tendsto.mono_right (le_of_eq (congrArg nhds hl.value))
  exact (hl.bind hd.hasFDerivAt).unique
    ((((hl.map unpair).field w hc).map pair).congr (ht.eventually he))

lemma dot_I_I (z w : ℂ) : dot (I*z) (I*w) = dot z w := by
  simp [dot, add_comm]

namespace Request

def loop (o : Request) : Test.Orbit :=
  ⟨o.ell, fun s => pair (o.X s).z, fun s => pair (I * (o.X s).n), o.ρ⟩

def energy (o : Request) (v : XY → ℝ) :=
  let x := o.trace start
  x.m / 2 + v (pair x.z)

lemma loop_dot (o : Request) (s : ℝ) :
    dotProduct (o.loop.w s) (o.loop.w s) = (o.X s).m :=
  (dot_pair ..).trans (dot_I_I ..)

lemma loop_mag (o : Request) (s : ℝ) : Test.mag (o.loop.w s) = o.M s :=
  congrArg Real.sqrt (o.loop_dot s)

lemma loop_A (o : Request) : o.loop.A = o.A :=
  funext fun s => congrArg (· / o.ell) (o.loop_mag s)

lemma loop_normal (o : Request) (s : ℝ) :
    o.loop.normal s = (o.M s)⁻¹ • pair (o.X s).n := by
  rw [Test.Orbit.normal, loop_mag]
  funext i
  fin_cases i
  · change (I * (o.X s).n).im / o.M s = (o.M s)⁻¹ * (o.X s).n.re
    simp [div_eq_inv_mul]
  · change -(I * (o.X s).n).re / o.M s = (o.M s)⁻¹ * (o.X s).n.im
    simp [div_eq_inv_mul]

lemma normal_dot (o : Request) (z : ℂ) (s : ℝ) :
    dotProduct (pair z) (o.loop.normal s) = dot (o.X s).n z / o.M s := by
  rw [loop_normal, dotProduct_smul, dot_pair, dot_comm, div_eq_inv_mul, smul_eq_mul]

namespace Active

variable {o : Request} (h : Active o)
include h

lemma z_deriv (s : ℝ) : HasDerivAt o.loop.z (o.ell • o.loop.w s) s :=
  (((h.motion s).motion_z.map pair).change (pair_mul ..)).deriv

variable {v : XY → ℝ} (hv : Faithful o.world v)
include hv

lemma loop_grad (s : ℝ) : Test.grad v (o.loop.z s) = pair (o.g s) :=
  hv.grad (h.ok s).clear

lemma loop_B : o.loop.B v = o.B := by
  funext s
  rw [Test.Orbit.B, h.loop_grad hv, normal_dot]
  change _ = (o.M s / o.ell) * (2 * o.ell * dot (o.X s).n (o.g s) / (o.X s).m)
  rw [← h.M_sq]
  field_simp [h.ell.ne', (h.M_pos s).ne']

lemma loop_C : o.loop.C v = o.C := by
  funext s
  rw [Test.Orbit.C, loop_A, h.loop_B hv]; rfl

lemma loop_k : o.loop.k v = o.model.k := by
  funext s
  rw [Test.Orbit.k, loop_A, h.loop_B hv, h.loop_C hv]; rfl

lemma w_deriv (s : ℝ) :
    HasDerivAt o.loop.w (-o.ell • Test.grad v (o.loop.z s)) s := by
  rw [h.loop_grad hv, ← pair_mul]
  refine (((h.motion s).motion_n.lmul I).map pair).deriv.congr_deriv (congrArg pair ?_)
  rw [mul_left_comm I, ← mul_assoc I, Complex.I_mul_I, Complex.ofReal_neg]
  change o.ell * (-1 * o.g s) = _
  ring

lemma solves : o.loop.Solves v (o.energy v) := by
  refine ⟨h.ell, ?_, h.ρ_pos,
    h.per.comp (fun x => pair x.z), h.per.comp (fun x => pair (I*x.n)),
    h.ρ_reg.per, ?_, ?_, h.ρ_reg.even, h.z_deriv, h.w_deriv hv, ?_, ?_⟩
  · intro s e
    have he := o.loop_dot s
    rw [e, dotProduct_zero] at he
    exact (h.ok s).m.ne he
  · intro s
    change pair (o.X (-s)).z = _
    rw [h.reflected]
    rfl
  · intro s
    change pair (I * (o.X (-s)).n) = -pair (conj (I * (o.X s).n))
    rw [h.reflected, map_mul (starRingEnd ℂ), Complex.conj_I, neg_mul, map_neg, neg_neg]
    rfl
  · change dotProduct _ _ / 2 + v (pair (o.X start).z) = _
    rw [loop_dot]
    change (o.X start).m / 2 + _ = _
    rw [h.half_eq]
    rfl
  · intro s
    rw [h.loop_k hv]
    exact h.width s

lemma pivot : o.loop.Pivot v := by
  constructor
  · intro d u w he hvary h0 hw hπ hwπ
    let z s := unpair (u s)
    let n s := -I * unpair (w s)
    have wn (s) : w s = pair (I * n s) := by
      unfold n
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, pair_unpair]
    have ni (s) (hs : w s 0 = 0) : (n s).im = 0 := by
      have hz : (unpair (w s)).re = 0 := hs
      simp [n,hz]
    have j : Jacobi o.par o.trace d (fun s => z s) (fun s => n s) := by
      refine ⟨⟨z, fun s => ?_⟩, ⟨n, fun s => ?_⟩, h0, ni _ hw, hπ, ni _ hwπ⟩
      · refine ((subset_of_mem_nhdsSet he s.2).1.ntan.map unpair).change ?_
        change unpair (d • pair (I * (o.X s).n) + _ • w s) = _
        rw [wn, ← pair_mul, ← pair_mul, ← map_add, unpair_pair, h.half_eq]
        rfl
      · refine (((subset_of_mem_nhdsSet he s.2).2.ntan.map unpair).lmul (-I)).change ?_
        rw [h.loop_grad hv]
        change _ * unpair (_ - _ • fderiv ℝ (Test.grad v) (pair (o.X s).z) _) = _
        dsimp only
        rw [hv.hessian (h.ok s).clear, ← pair_mul, ← pair_mul, ← map_sub, unpair_pair,
          ← h.half_eq, varN, Complex.ofReal_neg]
        change -I * (-↑d * o.g s - o.ell * (o.world.slope (o.X s).z * conj (z s))) = _
        unfold g Request.ell world
        ring
    have hn : dEnergy o.par (o.trace start) (z 0) (n 0) = 0 := by
      change dotProduct (pair (I * (o.X 0).n)) _ +
        fderiv ℝ v (pair (o.X 0).z) _ = 0 at hvary
      rw [wn, dot_pair, dot_I_I, hv.eval (h.ok 0).clear] at hvary
      rw [← h.half_eq]
      exact hvary
    obtain ⟨hd, hz⟩ := j.zero_of_energy h.solution hn
    have hw0 : n 0 = 0 := (hz start).2
    exact ⟨hd, unpair_inj ((hz start).1.trans (map_zero unpair).symm),
      by rw [wn, hw0, mul_zero, map_zero]⟩
  · intro u p he
    rw [h.loop_k hv] at he
    exact h.pin_pivot he

end Active
end Request

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton
