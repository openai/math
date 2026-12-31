module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton.Paths
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Tactic.FieldSimp

/-!
# Jacobi analysis of the Newton half-circle problem

Fixed sources (not estimates uniform in distances to the orbit).

For a Jacobi variation we have conserved variation of energy. The transverse
position variation `n · Z` solves a second-order equation thanks to
anti-holomorphicity. Its normalization by the energy variation is exactly
the v-variable: this follows by ruling out homogeneous Neumann solutions,
ultimately a sine nonvanishing by hypothesis on the pitch.
The longitudinal component then recovers variation of period.

This also proves the linearized pivot needed to continue the boundary value
problem. In Banach space it's enough to show the kernel is trivial: our
residual in the space of continuous functions uses only a compact operator
(the primitive, and finite rank feedback). See `residual_zero`, `Good.pivot`,
`Good.continuation`. For tracking the pitch-area test, see `test` and
`Good.test_eq` at the end.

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

variable {p : Param} {x : Track}

/-! ## Motion identities -/

lemma Param.r_m (p : Param) (x : Phase) (hm : x.m ≠ 0) :
    p.r x * x.m = -(p.ell * dot (I*x.n) (p.g x)) :=
  div_mul_cancel₀ _ hm

lemma Param.b_m (p : Param) (x : Phase) (hm : x.m ≠ 0) :
    p.b x * x.m = 2*p.ell * dot x.n (p.g x) :=
  div_mul_cancel₀ _ hm

lemma Param.q_m (p : Param) (x : Phase) (hm : x.m ≠ 0) :
    p.q x * x.m = 2*p.ell^2 * dot (p.g x) (p.g x) :=
  div_mul_cancel₀ _ hm

namespace Tan

variable {f : ℝ → Phase} {s : ℝ} {a : Phase}
  (h : Tan s f a (p.flow a))
include h

lemma motion_z :
    Tan s (fun t => (f t).z) a.z (p.ell * (I*a.n)) := h.z

lemma motion_n :
    Tan s (fun t => (f t).n) a.n (p.ell * (I*p.g a)) := h.n

lemma motion_u : Tan s (fun t => (f t).u) a.u a.pu := h.u

lemma motion_v : Tan s (fun t => (f t).v) a.v a.pv := h.v

lemma motion_pu :
    Tan s (fun t => (f t).pu) a.pu
      (2*p.r a*a.pu - p.q a*a.u + pin a) := h.pu

lemma motion_pv :
    Tan s (fun t => (f t).pv) a.pv
      (2*p.r a*a.pv - p.q a*a.v + p.ell*p.b a) := h.pv

lemma motion_m (hm : a.m ≠ 0) :
    Tan s (fun t => (f t).m) a.m (2*p.r a*a.m) := by
  refine (h.motion_n.dot h.motion_n).change ?_
  rw [mul_assoc 2, p.r_m a hm]
  simp only [Newton.dot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rarith

end Tan

/-! ## Scalar oscillator -/

private lemma harmonic_zero {a b θ t : Arc → ℝ}
    (ha : Along a (fun s => t s * b s))
    (hb : Along b (fun s => -(t s * a s)))
    (ht : Along θ t)
    (hz : θ start = 0)
    (hs : Real.sin (θ finish) ≠ 0)
    (h0 : b start = 0)
    (hπ : b finish = 0) (s : Arc) :
    a s = 0 ∧ b s = 0 := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  obtain ⟨_, ht⟩ := ht
  have h₁ : Along (fun s => Real.sin (θ s) * a s + Real.cos (θ s) * b s)
      (fun _ => 0) :=
    ⟨_, fun s => (((ht s).sin.mul (ha s)).add ((ht s).cos.mul (hb s))).change (by rarith)⟩
  have hf : a finish = 0 := by
    have h := h₁.unchanged finish
    rw [hz, h0, Real.sin_zero, hπ, mul_zero, zero_mul, mul_zero, add_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hs
  have h₂ : Along (fun s => (a s)^2 + (b s)^2) (fun _ => 0) :=
    ⟨_, fun s => ((ha s).sq.add (hb s).sq).change (by rarith)⟩
  have h := (h₂.unchanged s).trans (h₂.unchanged finish).symm
  rw [hf, hπ, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  constructor <;> apply sq_eq_zero_iff.mp
  · rarith [h, sq_nonneg (a s), sq_nonneg (b s)]
  · rarith [h, sq_nonneg (a s), sq_nonneg (b s)]

namespace Good

private lemma scalar_zero (h : Good p x) {ν : ℝ} (hn : ν ≠ 0)
    (hsin : Real.sin (ν * angle x finish) ≠ 0)
    {X P : Arc → ℝ} (hX : Along X P)
    (hP : Along P (fun s => 2*p.r (x s)*P s - p.q (x s)*X s -
      (ν^2-1) * (2*(x s).m^2 / (x s).u^4) * X s))
    (h0 : P start = 0) (hπ : P finish = 0) (s : Arc) :
    X s = 0 ∧ P s = 0 := by
  let t (s : Arc) := ν * (x s).freq
  let a (s : Arc) := ν * √2 * (X s / (x s).u)
  let b (s : Arc) := ((x s).u * P s - (x s).pu * X s) / (x s).m
  obtain ⟨_, hm⟩ := h.motion
  obtain ⟨_, hx⟩ := hX
  obtain ⟨_, hp⟩ := hP
  have ha : Along a (fun s => t s * b s) := by
    refine ⟨_, fun s => (((hx s).div (hm s).motion_u (h.ok s).u.ne').lmul _).change ?_⟩
    unfold t b Phase.freq
    field_simp [(h.ok s).m.ne', (h.ok s).u.ne']
  have hb : Along b (fun s => -(t s * a s)) := by
    refine ⟨_, fun s =>
      ((((hm s).motion_u.mul (hp s)).sub ((hm s).motion_pu.mul (hx s))).div
        ((hm s).motion_m (h.ok s).m.ne') (h.ok s).m.ne').change ?_⟩
    unfold t a Phase.freq pin
    field_simp [(h.ok s).m.ne', (h.ok s).u.ne']
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rarith
  have ht : Along (fun s => ν * angle x s) t := by
    obtain ⟨_, hd⟩ := h.ok.angle_motion
    exact ⟨_, fun s => (hd s).lmul ν⟩
  have hbdy (s : Arc) (he : (x s).Axis) (hz : P s = 0) : b s = 0 := by
    have hp : (x s).pu = 0 := he 2
    simp [b, hp, hz]
  obtain ⟨xa, xb⟩ := harmonic_zero ha hb ht (by rw [angle_start, mul_zero]) hsin
    (hbdy _ h.start_axis h0) (hbdy _ h.finish_axis hπ) s
  have hz : X s = 0 := by
    have : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by rarith)
    simpa [a, hn, this, (h.ok s).u.ne'] using xa
  refine ⟨hz, ?_⟩
  simpa [b, hz, (h.ok s).u.ne', (h.ok s).m.ne'] using xb

/-- Nonresonance for the unshifted oscillator. -/
lemma neumann (h : Good p x)
    {X P : Arc → ℝ} (hX : Along X P)
    (hP : Along P (fun s => 2*p.r (x s)*P s - p.q (x s)*X s))
    (h0 : P start = 0) (hπ : P finish = 0) (s : Arc) :
    X s = 0 ∧ P s = 0 :=
  h.scalar_zero one_ne_zero (by rw [one_mul]; exact h.sin1)
    hX (hP.change fun _ => by rarith) h0 hπ s

/-- Nonresonance for linearizing in the width. -/
lemma neumann_two (h : Good p x)
    {X P : Arc → ℝ} (hX : Along X P)
    (hP : Along P (fun s => 2*p.r (x s)*P s - p.q (x s)*X s -
      (6*(x s).m^2 / (x s).u^4) * X s))
    (h0 : P start = 0) (hπ : P finish = 0) (s : Arc) :
    X s = 0 ∧ P s = 0 :=
  h.scalar_zero two_ne_zero h.sin2 hX (hP.change fun _ => by rarith) h0 hπ s

end Good

/-! ## Jacobi equation

`Z` is variation of position, `N` variation of n (so `iN` of velocity),
`d` variation of period parameter, with potential held fixed.
-/

/-- Position part of the linearized velocity field. -/
def varZ (p : Param) (x : Phase) (d : ℝ) (N : ℂ) : ℂ :=
  d * (I*x.n) + p.ell * (I*N)

/-- Momentum part of the linearized velocity field. -/
def varN (p : Param) (x : Phase) (d : ℝ) (Z : ℂ) : ℂ :=
  d * (I*p.g x) + p.ell * (I*(p.world.slope x.z * conj Z))

def dEnergy (p : Param) (x : Phase) (Z N : ℂ) : ℝ :=
  dot x.n N + dot (p.g x) Z

def dTransverse (p : Param) (x : Phase) (Z N : ℂ) : ℝ :=
  p.ell * (dot (I*p.g x) Z + dot x.n (I*N))

structure Jacobi (p : Param) (x : Track) (d : ℝ) (Z N : Arc → ℂ) : Prop where
  position : Along Z (fun s => varZ p (x s) d (N s))
  momentum : Along N (fun s => varN p (x s) d (Z s))
  start_z : (Z start).im = 0
  start_n : (N start).im = 0
  finish_z : (Z finish).im = 0
  finish_n : (N finish).im = 0

local macro "dot_ring" : tactic =>
  `(tactic|
    (simp only [Phase.m, dot, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
     rarith))

lemma Param.g_im {x : Phase} (p : Param) (h : x.Axis) :
    (p.g x).im = 0 := by
  have he := congrArg Complex.im (p.g_rev x)
  rw [h.rev_eq, Complex.conj_im] at he
  rarith [he]

namespace Jacobi

variable {d : ℝ} {Z N : Arc → ℂ}

lemma energy_const (j : Jacobi p x d Z N) (h : Good p x) (s : Arc) :
    dEnergy p (x s) (Z s) (N s) =
      dEnergy p (x start) (Z start) (N start) := by
  obtain ⟨_, hz⟩ := j.position
  obtain ⟨_, hn⟩ := j.momentum
  obtain ⟨_, hx⟩ := h.motion
  have h₀ : Along (fun s => dEnergy p (x s) (Z s) (N s)) (fun _ => 0) := by
    refine ⟨_, fun s => (((hx s).motion_n.dot (hn s)).add
      (((hx s).motion_z.field p.world (h.ok s).clear).dot (hz s))).change ?_⟩
    unfold varZ varN Param.g
    dot_ring
  exact h₀.unchanged s

private lemma transverse (j : Jacobi p x d Z N) (h : Runs p x) :
    Along (fun s => dot (x s).n (Z s)) (fun s => dTransverse p (x s) (Z s) (N s)) := by
  obtain ⟨_, hz⟩ := j.position
  obtain ⟨_, hx⟩ := h.motion
  refine ⟨_, fun s => ((hx s).motion_n.dot (hz s)).change ?_⟩
  unfold dTransverse varZ
  dot_ring

/-- In the next derivative the Hessian terms cancel (anti-holomorphic field). -/
private lemma transverse₂ (j : Jacobi p x d Z N) (h : Good p x) :
    Along (fun s => dTransverse p (x s) (Z s) (N s))
      (fun s => 2*p.ell^2 * dot (p.g (x s)) (N s)) := by
  obtain ⟨_, hz⟩ := j.position
  obtain ⟨_, hn⟩ := j.momentum
  obtain ⟨_, hx⟩ := h.motion
  refine ⟨_, fun s =>
    ((((((hx s).motion_z.field p.world (h.ok s).clear).lmul I).dot (hz s)).add
      ((hx s).motion_n.dot ((hn s).lmul I))).lmul p.ell).change ?_⟩
  unfold varZ varN Param.g
  dot_ring

private lemma split_rhs (p : Param) (x : Phase) (hm : x.m ≠ 0) (Z N : ℂ) :
    2*p.ell^2 * dot (p.g x) N =
      2*p.r x * dTransverse p x Z N - p.q x * dot x.n Z + p.ell*p.b x * dEnergy p x Z N := by
  unfold Param.r logRate Param.b bend Param.q stiffness dTransverse dEnergy
  field_simp
  dot_ring

lemma normal (j : Jacobi p x d Z N) (h : Good p x) {e : ℝ}
    (he : dEnergy p (x start) (Z start) (N start) = e) (s : Arc) :
    dot (x s).n (Z s) = (x s).v * e ∧
    dTransverse p (x s) (Z s) (N s) = (x s).pv * e := by
  obtain ⟨_, hx⟩ := h.motion
  obtain ⟨_, h₁⟩ := j.transverse h.toRuns
  obtain ⟨_, h₂⟩ := j.transverse₂ h
  let P (s : Arc) := dTransverse p (x s) (Z s) (N s) - (x s).pv * e
  have hbd (s : Arc) (ha : (x s).Axis) (hz : (Z s).im = 0) (hn : (N s).im = 0) :
      P s = 0 := by
    have hni : (x s).n.im = 0 := ha 1
    have hp : (x s).pv = 0 := ha 3
    simp [P, hp, dTransverse, dot, p.g_im ha, hz, hn, hni]
  rw [← sub_eq_zero, ← sub_eq_zero (a := dTransverse ..)]
  refine h.neumann (X := fun s => dot (x s).n (Z s) - (x s).v * e) (P := P)
    ⟨_, fun s => (h₁ s).sub ((hx s).motion_v.rmul e)⟩ ?_
    (hbd _ h.start_axis j.start_z j.start_n)
    (hbd _ h.finish_axis j.finish_z j.finish_n) s
  refine ⟨_, fun s => ((h₂ s).sub ((hx s).motion_pv.rmul e)).change ?_⟩
  dsimp only [P]
  rw [split_rhs p (x s) (h.ok s).m.ne', j.energy_const h, he]
  rarith

private lemma longitudinal_motion (j : Jacobi p x d Z N) (h : Good p x) :
    Along (fun s => dot (I*(x s).n) (Z s) / (x s).m)
      (fun s => d + (p.ell * dEnergy p (x s) (Z s) (N s) -
        p.b (x s) * dot (x s).n (Z s)) / (x s).m) := by
  obtain ⟨_, hx⟩ := h.motion
  obtain ⟨_, hz⟩ := j.position
  refine ⟨_, fun s =>
    ((((hx s).motion_n.lmul I).dot (hz s)).div
      ((hx s).motion_m (h.ok s).m.ne') (h.ok s).m.ne').change ?_⟩
  unfold varZ dEnergy Param.r logRate Param.b bend
  field_simp [(h.ok s).m.ne']
  dot_ring

private lemma y_zero (x : Phase) (Z : ℂ) (hx : x.Axis) (hz : Z.im = 0) :
    dot (I*x.n) Z / x.m = 0 := by
  have : x.n.im = 0 := hx 1
  simp [dot, hz, this]

lemma longitudinal (j : Jacobi p x d Z N) (h : Good p x) {e : ℝ}
    (he : dEnergy p (x start) (Z start) (N start) = e) (s : Arc) :
    dot (I*(x s).n) (Z s) / (x s).m = s * d - lag p x s * e := by
  obtain ⟨_, hy⟩ := j.longitudinal_motion h
  obtain ⟨_, hl⟩ := h.ok.lag_motion
  have h₀ : Along (fun s => dot (I*(x s).n) (Z s) / (x s).m - (s * d - lag p x s * e))
      (fun _ => 0) := by
    refine ⟨_, fun s => ((hy s).sub
      (((Tan.param s).rmul d).sub ((hl s).rmul e))).change ?_⟩
    dsimp only [Param.slip]
    rw [j.energy_const h, he, (j.normal h he s).1]
    rarith
  apply sub_eq_zero.mp
  rw [h₀.unchanged s, lag_start, y_zero _ _ h.start_axis j.start_z]
  simp [start]

lemma period (j : Jacobi p x d Z N) (h : Good p x) :
    d = shear p x * dEnergy p (x start) (Z start) (N start) := by
  have he := j.longitudinal h rfl finish
  rw [y_zero _ _ h.finish_axis j.finish_z] at he
  rw [shear, div_mul_eq_mul_div]
  apply (eq_div_iff Real.pi_ne_zero).mpr
  rw [mul_comm d]
  exact sub_eq_zero.mp he.symm

end Jacobi

lemma Phase.resolve (x : Phase) (hm : x.m ≠ 0) (Z : ℂ) :
    Z = ((dot x.n Z / x.m : ℝ) : ℂ) * x.n +
      ((dot (I*x.n) Z / x.m : ℝ) : ℂ) * (I*x.n) := by
  apply Complex.ext
  · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    field_simp
    dot_ring
  · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    field_simp
    dot_ring

lemma dot_zero_right (z : ℂ) : dot z 0 = 0 := by simp [dot]

lemma dot_I_left (z w : ℂ) : dot (I*z) w = -dot z (I*w) := by dot_ring

namespace Jacobi

variable {d : ℝ} {Z N : Arc → ℂ}

lemma zero_of_energy (j : Jacobi p x d Z N) (h : Good p x)
    (he : dEnergy p (x start) (Z start) (N start) = 0) :
    d = 0 ∧ ∀ s, Z s = 0 ∧ N s = 0 := by
  have hd : d = 0 := (j.period h).trans (by rw [he, mul_zero])
  refine ⟨hd, fun s => ?_⟩
  have hm := (h.ok s).m.ne'
  obtain ⟨ha, hb⟩ := j.normal h he s
  have hy := j.longitudinal h he s
  have hz : Z s = 0 := by
    rw [(x s).resolve hm (Z s), ha, hy, hd]
    simp
  refine ⟨hz, ?_⟩
  have he' := (j.energy_const h s).trans he
  rw [dEnergy, hz, dot_zero_right, add_zero] at he'
  rw [dTransverse, hz, dot_zero_right, zero_add, mul_zero] at hb
  rw [(x s).resolve hm (N s), he', dot_I_left,
    (mul_eq_zero.mp hb).resolve_left (h.ok s).ell.ne']
  simp

lemma zero_of_period (j : Jacobi p x 0 Z N) (h : Good p x) :
    ∀ s, Z s = 0 ∧ N s = 0 :=
  (j.zero_of_energy h ((mul_eq_zero.mp (j.period h).symm).resolve_left h.shear_ne)).2

end Jacobi

/-! ## Linearized vector field -/

/-- Velocity `v` for a perturbation `d` in period and `y` in the state. -/
def LinearStep (p : Param) (x : Phase) (d : ℝ) (y v : Phase) : Prop :=
  ∃ (t : ℝ) (l : ℝ → ℝ) (z : ℝ → Phase),
    Tan t l p.ell d ∧ Tan t z x y ∧
    Tan t (fun s => rhs (l s) (z s) (p.world.field (z s).z)) (p.flow x) v

lemma Tan.dot0 {t : ℝ} {f g : ℝ → ℂ} {x y : ℂ}
    (hf : Tan t f x 0) (hg : Tan t g y 0) :
    Tan t (fun s => Newton.dot (f s) (g s)) (Newton.dot x y) 0 :=
  (hf.dot hg).change (by rw [dot_zero_right, add_zero, dot_comm, dot_zero_right])

namespace LinearStep

variable {x y v : Phase} {d : ℝ}

lemma z (h : LinearStep p x d y v) : v.z = varZ p x d y.n := by
  obtain ⟨_, _, _, hl, hy, hv⟩ := h
  exact hv.z.unique (hl.ofReal.mul (hy.n.lmul I))

lemma n (h : LinearStep p x d y v) (hok : p.OK x) : v.n = varN p x d y.z := by
  obtain ⟨_, _, _, hl, hy, hv⟩ := h
  exact hv.n.unique (hl.ofReal.mul ((hy.z.field p.world hok.clear).lmul I))

lemma u (h : LinearStep p x d y v) : v.u = y.pu := by
  obtain ⟨_, _, _, _, hy, hv⟩ := h
  exact hv.u.unique hy.pu

lemma v_coord (h : LinearStep p x d y v) : v.v = y.pv := by
  obtain ⟨_, _, _, _, hy, hv⟩ := h
  exact hv.v.unique hy.pv

lemma widths (h : LinearStep p x 0 y v) (hok : p.OK x)
    (hz : y.z = 0) (hn : y.n = 0) :
    v.pu = 2*p.r x*y.pu - p.q x*y.u - (6*x.m^2 / x.u^4)*y.u ∧
    v.pv = 2*p.r x*y.pv - p.q x*y.v := by
  obtain ⟨t,l,a,hl,hy,hv⟩ := h
  have hm' := hok.m.ne'
  let g s := p.world.field (a s).z
  have hg : Tan t g (p.g x) 0 :=
    ((hy.z.change hz).field p.world hok.clear).change (by simp)
  have hn' := hy.n.change hn
  have hm : Tan t (fun s => (a s).m) x.m 0 := hn'.dot0 hn'
  have hw := (hn'.lmul I).change (mul_zero _)
  have hr : Tan t (fun s => logRate (l s) (a s) (g s)) (p.r x) 0 :=
    ((hl.mul (hw.dot0 hg)).neg.div hm hm').change (by rarith)
  have hb : Tan t (fun s => bend (l s) (a s) (g s)) (p.b x) 0 :=
    (((hl.lmul 2).mul (hn'.dot0 hg)).div hm hm').change (by rarith)
  have hq : Tan t (fun s => stiffness (l s) (a s) (g s)) (p.q x) 0 :=
    (((hl.sq.lmul 2).mul (hg.dot0 hg)).div hm hm').change (by rarith)
  have hp : Tan t (fun s => pin (a s)) (pin x) (-(6*x.m^2 / x.u^4)*y.u) := by
    refine ((hm.sq.lmul 2).div hy.u.cube (pow_ne_zero _ hok.u.ne')).change ?_
    field_simp [hok.u.ne']
    rarith
  exact ⟨
    hv.pu.unique (((((hr.lmul 2).mul hy.pu).sub (hq.mul hy.u)).add hp).change (by rarith)),
    hv.pv.unique (((((hr.lmul 2).mul hy.pv).sub (hq.mul hy.v)).add
      (hl.mul hb)).change (by rarith))
  ⟩

end LinearStep

structure Response (p : Param) (x : Track) (d : ℝ) (y : Track) : Prop where
  linear : ∃ v : Track, Along y v ∧ ∀ s, LinearStep p (x s) d (y s) (v s)
  start_axis : (y start).Axis
  finish_axis : (y finish).Axis

namespace Response

variable {d : ℝ} {y : Track}

lemma jacobi (r : Response p x d y) (h : Safe p x) :
    Jacobi p x d (fun s => (y s).z) (fun s => (y s).n) := by
  obtain ⟨_, ⟨_, hy⟩, hv⟩ := r.linear
  exact ⟨
    ⟨_, fun s => (hy s).z.change (hv s).z⟩,
    ⟨_, fun s => (hy s).n.change ((hv s).n (h s))⟩,
    r.start_axis 0, r.start_axis 1, r.finish_axis 0, r.finish_axis 1
  ⟩

lemma zero (r : Response p x 0 y) (h : Good p x) : y = 0 := by
  have hz := (r.jacobi h.ok).zero_of_period h
  obtain ⟨_, ⟨_, hy⟩, hv⟩ := r.linear
  have hw := fun s => (hv s).widths (h.ok s) (hz s).1 (hz s).2
  apply ContinuousMap.ext
  intro s
  obtain ⟨hu, hp⟩ := h.neumann_two
    (X := fun s => (y s).u) (P := fun s => (y s).pu)
    ⟨_, fun s => (hy s).u.change (hv s).u⟩
    ⟨_, fun s => (hy s).pu.change (hw s).1⟩
    (r.start_axis 2) (r.finish_axis 2) s
  obtain ⟨hv₀, hq⟩ := h.neumann
    (X := fun s => (y s).v) (P := fun s => (y s).pv)
    ⟨_, fun s => (hy s).v.change (hv s).v_coord⟩
    ⟨_, fun s => (hy s).pv.change (hw s).2⟩
    (r.start_axis 3) (r.finish_axis 3) s
  exact Phase.ext (hz s).1 (hz s).2 hu hp hv₀ hq

end Response

/-! ## Residual

Our boundary conditions are axis conditions at the two ends
of the half-circle. Encode by feedback in the initial values.
-/

def seed : Track →L[ℝ] Phase :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp
    ((Complex.reCLM.comp ((Phase.slot i).comp (evAt start))) -
      (Complex.imCLM.comp ((Phase.slot i).comp (evAt finish))))

lemma seed_slot (x : Track) (i : Fin 4) :
    seed x i = (((x start i).re - (x finish i).im : ℝ) : ℂ) :=
  rfl

lemma seed_iff (x : Track) : seed x = x start ↔
    (x start).Axis ∧ (x finish).Axis := by
  constructor
  · intro e
    have re (i : Fin 4) := congrArg Complex.re (congrFun e i)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← e]
      rfl
    · have hi := re i
      rw [seed_slot, Complex.ofReal_re] at hi
      rarith [hi]
  · rintro ⟨h₁, h₂⟩
    funext i
    rw [seed_slot, h₂ i, sub_zero]
    exact Complex.ext rfl (h₁ i).symm

def step : Track × Track →L[ℝ] Track :=
  (plain.comp (seed.comp (ContinuousLinearMap.fst ..))) +
    prim.comp (ContinuousLinearMap.snd ..)

lemma step_compact : IsCompactOperator step := by
  have h : IsCompactOperator (id : Phase → Phase) :=
    isCompactOperator_id_iff_locallyCompactSpace.mpr inferInstance
  exact ((h.comp_clm (seed.comp (ContinuousLinearMap.fst ℝ Track Track))).clm_comp
    plain).add (prim_compact.comp_clm (ContinuousLinearMap.snd ℝ Track Track))

lemma step_at (x v : Track) (s : Arc) :
    step (x,v) s = seed x + anti v s := rfl

lemma step_iff (x v : Track) :
    step (x,v) = x ↔ Along x v ∧ (x start).Axis ∧ (x finish).Axis := by
  rw [← seed_iff]
  constructor
  · intro e
    have h (s : Arc) : seed x + anti v s = x s :=
      (step_at x v s).symm.trans (congrArg (evAt s) e)
    exact ⟨⟨_, fun s => ⟨h s, (anti_deriv_at v s).const_add (seed x)⟩⟩,
      (add_zero _).symm.trans ((congrArg (seed x + ·) (anti_zero v).symm).trans (h start))⟩
  · rintro ⟨h, hs⟩
    apply ContinuousMap.ext
    intro s
    rw [step_at, hs, h.primitive s, add_sub_cancel]

def dynamics (y : Request) : Track := pack (fun s => y.1.flow (y.2 s))

def residual (y : Request) : Track := y.2 - step (y.2, dynamics y)

lemma Safe.dynamics_cd (h : Safe p x) : ContDiffAt ℝ ω dynamics (p,x) :=
  h.trFlow.packed

lemma Safe.residual_cd (h : Safe p x) : ContDiffAt ℝ ω residual (p,x) :=
  contDiffAt_snd.sub ((contDiffAt_snd.prodMk h.dynamics_cd).nmap step)

lemma Safe.dynamics_eq (h : Safe p x) :
    ⇑(dynamics (p,x)) = fun s => p.flow (x s) :=
  pack_eq h.trFlow.cont.self_of_nhds

lemma residual_zero (h : Safe p x) : residual (p,x) = 0 ↔ Runs p x := by
  rw [residual, sub_eq_zero, eq_comm, step_iff, h.dynamics_eq]
  exact ⟨fun e => ⟨e.1, e.2.1, e.2.2⟩, fun e => ⟨e.motion, e.start_axis, e.finish_axis⟩⟩

lemma Good.zero (h : Good p x) : residual (p,x) = 0 :=
  (residual_zero h.ok).mpr h.toRuns

lemma response_of_stationary {t : ℝ} {l : ℝ → ℝ} {X : ℝ → Track}
    {d : ℝ} {y : Track} (h : Safe p x)
    (hl : Tan t l p.ell d) (hx : Tan t X x y)
    (hr : HasDerivAt (fun τ => residual ((p.world, l τ), X τ)) 0 t) :
    Response p x d y := by
  let f (τ : ℝ) : Request := ((p.world, l τ), X τ)
  have hf : Tan t f (p,x) ((0,d), y) :=
    ((Tan.const p.world).pair hl).pair hx
  let v := fderiv ℝ dynamics (p,x) ((0,d), y)
  have hv : Tan t (fun τ => dynamics (f τ)) (dynamics (p,x)) v :=
    hf.bind (h.dynamics_cd.differentiableAt (by simp)).hasFDerivAt
  have he : y - step (y,v) = 0 :=
    (hx.sub ((hx.pair hv).map step)).deriv.unique hr
  obtain ⟨hm,h0,hπ⟩ := (step_iff y v).mp (sub_eq_zero.mp he).symm
  refine ⟨⟨v, hm, fun s => ⟨t, l, fun τ => X τ s, hl, hx.map (evAt s), ?_⟩⟩, h0, hπ⟩
  have ht : Tendsto f (𝓝 t) (𝓝 (p,x)) := hf.value ▸ hf.deriv.continuousAt
  refine ((hv.map (evAt s)).as_eq (congrFun h.dynamics_eq s) rfl).congr ?_
  exact (ht.eventually h.eventually).mono fun _ h' => congrFun h'.dynamics_eq s

lemma response_of_solution {t : ℝ} {l : ℝ → ℝ} {X : ℝ → Track}
    {d : ℝ} {y : Track} {w : World}
    (h : ∀ᶠ τ in 𝓝 t, Good (w, l τ) (X τ))
    (hl : HasDerivAt l d t) (hx : HasDerivAt X y t) :
    Response (w, l t) (X t) d y :=
  response_of_stationary h.self_of_nhds.ok hl.ntan hx.ntan
    ((hasDerivAt_const t (0 : Track)).congr_of_eventuallyEq (h.mono fun _ h' => h'.zero))

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Tan.line (x y : E) : Tan 0 (fun t => x + t • y) x y :=
  ⟨by rw [zero_smul, add_zero],
    (((hasDerivAt_id (0:ℝ)).smul_const y).const_add x).congr_deriv (one_smul ..)⟩

private lemma fredholm [CompleteSpace E] {L : F →L[ℝ] E} {g : E → F}
    (hc : IsCompactOperator L)
    {f : E → E} (he : f = fun x => x - L (g x)) {x : E}
    (hg : DifferentiableAt ℝ g x)
    (hz : ∀ (X : ℝ → E) (y : E), Tan 0 X x y → HasDerivAt (fun t => f (X t)) 0 0 → y = 0) :
    Function.Bijective (fderiv ℝ f x) := by
  let T := L.comp (fderiv ℝ g x)
  have hf : HasFDerivAt f (1 - T) x :=
    he.symm ▸ (hasFDerivAt_id x).sub (L.hasFDerivAt.comp x hg.hasFDerivAt)
  have hT : IsCompactOperator T := hc.comp_clm _
  rcases hT.hasEigenvalue_or_mem_resolventSet one_ne_zero with h|h
  · obtain ⟨y, hy⟩ := h.exists_hasEigenvector
    have hey : y - T y = 0 := sub_eq_zero.mpr
      (hy.apply_eq_smul.trans (one_smul ..)).symm
    have hl := Tan.line x y
    exact (hy.2 (hz _ y hl ((hl.bind hf).change hey).deriv)).elim
  · rw [spectrum.mem_resolventSet_iff, map_one, ContinuousLinearMap.isUnit_iff_bijective] at h
    rwa [hf.fderiv]

lemma Good.pivot (h : Good p x) :
    Function.Bijective (fderiv ℝ (fun z => residual (p,z)) x) := by
  refine fredholm (g := fun z => (z, dynamics (p,z))) step_compact rfl ?_ ?_
  · exact (contDiffAt_id.prodMk (h.ok.dynamics_cd.ncomp
      (contDiffAt_const.prodMk contDiffAt_id) rfl)).differentiableAt (by simp)
  · intro X y hx hr
    exact (response_of_stationary h.ok (.const p.ell) hx hr).zero h

/-! ## Canonical implicit function

We use the implicit function theorem here to continue solutions, and will
also use it for tuning the parameters later. Select the solution closest to
a reference point; locally this choice belongs to the unique branch, even
allowing the reference point to vary.
-/

structure Pivot (f : E × F → F) (a : E) (x b : F) : Prop where
  value : f (a,x) = b
  cd : ContDiffAt ℝ 1 f (a,x)
  bij : Function.Bijective (fderiv ℝ (fun z => f (a,z)) x)

def Nearest (f : E × F → F) (q : E × F) (x y : F) : Prop :=
  f (q.1,y) = q.2 ∧ ∀ z, f (q.1,z) = q.2 → dist x z ≤ dist x y → z = y

open Classical in
def solve (f : E × F → F) (q : E × F) (x : F) : F :=
  if h : ∃ y, Nearest f q x y then h.choose else x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Nearest.eq {f : E × F → F} {q : E × F} {x y : F} (h : Nearest f q x y) :
    solve f q x = y := by
  have he : ∃ y, Nearest f q x y := ⟨_, h⟩
  rw [solve, dite_eq_left he]
  rcases le_total (dist x he.choose) (dist x y) with h'|h'
  · exact h.2 _ he.choose_spec.1 h'
  · exact (he.choose_spec.2 _ h.1 h').symm

attribute [irreducible] solve

namespace Pivot

variable {f : E × F → F} {a : E} {x b : F} {k : ℕ∞ω}

lemma solve_self (h : Pivot f a x b) : solve f (a,b) x = x :=
  Nearest.eq ⟨h.value, fun _ _ hz =>
    (dist_le_zero.mp (hz.trans_eq (dist_self _))).symm⟩

private lemma tri_bij (h : Pivot f a x b) :
    Function.Bijective (fderiv ℝ (fun p => (p.1, f p)) (a,x)) := by
  let L := fderiv ℝ f (a,x)
  have hd : HasFDerivAt f L (a,x) :=
    (h.cd.differentiableAt one_ne_zero).hasFDerivAt
  have hd₂ : HasFDerivAt (fun z => f (a,z))
      (L.comp (ContinuousLinearMap.inr ℝ E F)) x :=
    hd.comp x ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hv : Function.Bijective (fun z => L (0,z)) := by
    have hb := h.bij
    rw [hd₂.fderiv] at hb
    exact hb
  have hT : HasFDerivAt (fun p => (p.1, f p)) ((ContinuousLinearMap.fst ℝ E F).prod L) (a,x) :=
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.prodMk hd
  rw [hT.fderiv]
  have split (s : E) (z : F) : L (s,z) = L (0,z) + L (s,0) := by
    rw [← map_add]
    exact congrArg _ (Prod.ext (zero_add _).symm (add_zero _).symm)
  change Function.Bijective (fun p => (p.1, L p))
  constructor
  · rintro ⟨s,y⟩ ⟨t,z⟩ he
    obtain ⟨rfl, hL⟩ := Prod.mk.inj he
    rw [split s y, split s z] at hL
    exact Prod.ext rfl (hv.1 (add_right_cancel hL))
  · rintro ⟨s,r⟩
    obtain ⟨y, hy⟩ := hv.2 (r - L (s,0))
    exact ⟨(s,y), Prod.ext rfl ((split s y).trans (eq_sub_iff_add_eq.mp hy))⟩

private lemma cle [CompleteSpace E] {g : E → E} {a : E}
    (hc : ContDiffAt ℝ 1 g a) (hb : Function.Bijective (fderiv ℝ g a)) :
    ∃ L : E ≃L[ℝ] E, HasFDerivAt g L.toContinuousLinearMap a :=
  ⟨.ofBijective _ (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2),
    (hc.differentiableAt one_ne_zero).hasFDerivAt⟩

private lemma regular [CompleteSpace E] (e : OpenPartialHomeomorph E E)
    {a : E} (ha : a ∈ e.source) (hc : ContDiffAt ℝ 1 e a)
    (hb : Function.Bijective (fderiv ℝ e a)) :
    ∀ᶠ z in 𝓝 (e a),
      ContDiffAt ℝ k e (e.symm z) → ContDiffAt ℝ k e.symm z := by
  have hu := ContinuousLinearMap.isUnit_iff_bijective.mpr hb
  have ht : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by
    have h := e.continuousAt_symm (e.map_source ha)
    simpa only [ContinuousAt, e.left_inv ha] using h
  filter_upwards [
    e.open_target.mem_nhds (e.map_source ha),
    ht.eventually (hc.eventually (by simp)),
    ht ((hc.continuousAt_fderiv one_ne_zero) (Units.isOpen.mem_nhds hu))
  ] with z hz h₁ h₂ h₃
  obtain ⟨_, hl⟩ := cle h₁ (ContinuousLinearMap.isUnit_iff_bijective.mp h₂)
  exact e.contDiffAt_symm hz hl h₃

variable [CompleteSpace E] [CompleteSpace F]

private lemma homeo (h : Pivot f a x b) :
    ∃ e : OpenPartialHomeomorph (E × F) (E × F),
      (a,x) ∈ e.source ∧ ⇑e = fun p => (p.1, f p) := by
  have hc := contDiffAt_fst.prodMk h.cd
  obtain ⟨_, hl⟩ := cle hc h.tri_bij
  exact ⟨_, hc.mem_toOpenPartialHomeomorph_source hl one_ne_zero, rfl⟩

lemma restore (h : Pivot f a x b) :
    ∀ᶠ q in 𝓝 ((a,x),x), solve f (q.1.1, f q.1) q.2 = q.1.2 := by
  obtain ⟨e, hs, he⟩ := h.homeo
  obtain ⟨U,hU,V,hV,hsub⟩ :=
    mem_nhds_prod_iff.mp (e.open_source.mem_nhds hs)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hV
  have hall : ∀ᶠ q in 𝓝 ((a,x),x), dist q.2 q.1.2 + dist q.2 x < r :=
    ((continuousAt_snd.dist (continuousAt_snd.comp continuousAt_fst)).add
      (continuousAt_snd.dist continuousAt_const)) (gt_mem_nhds (by simpa))
  filter_upwards [
    continuousAt_fst (e.open_source.mem_nhds hs),
    (continuousAt_fst.comp continuousAt_fst) hU,
    hall
  ] with q hq hq' hq''
  refine Nearest.eq ⟨rfl, fun z hz hz' => ?_⟩
  have hzV : z ∈ V := hball <| Metric.mem_ball.mpr <| calc
    dist z x ≤ dist z q.2 + dist q.2 x := dist_triangle ..
    _ < r := (add_le_add_left ((dist_comm z q.2).trans_le hz') _).trans_lt hq''
  have heq : e (q.1.1, z) = e q.1 := he.symm ▸ Prod.ext rfl hz
  exact congrArg Prod.snd (e.injOn (show (q.1.1,z) ∈ e.source from hsub ⟨hq', hzV⟩) hq heq)

lemma inverse (h : Pivot f a x b) :
    ∀ᶠ q in 𝓝 ((a,b),x),
      f (q.1.1, solve f q.1 q.2) = q.1.2 ∧
      (ContDiffAt ℝ k f (q.1.1, solve f q.1 q.2) →
        ContDiffAt ℝ k (fun z : (E × F) × F => solve f z.1 z.2) q) := by
  obtain ⟨e, hs, he⟩ := h.homeo
  have hc : ContDiffAt ℝ 1 e (a,x) := by rw [he]; exact contDiffAt_fst.prodMk h.cd
  have hb : Function.Bijective (fderiv ℝ e (a,x)) := by rw [he]; exact h.tri_bij
  rw [← show e (a,x) = (a,b) by rw [he]; exact Prod.ext rfl h.value]
  have ht : Tendsto e.symm (𝓝 (e (a,x))) (𝓝 (a,x)) := by
    simpa only [ContinuousAt, e.left_inv hs] using e.continuousAt_symm (e.map_source hs)
  have hp : Tendsto Prod.fst (𝓝 (e (a,x),x)) (𝓝 (e (a,x))) := continuousAt_fst
  have hq : Tendsto Prod.snd (𝓝 (e (a,x),x)) (𝓝 x) := continuousAt_snd
  have hu : ∀ᶠ q in 𝓝 (e (a,x), x),
      e.symm q.1 = (q.1.1, solve f q.1 q.2) := by
    filter_upwards [
      ((ht.comp hp).prodMk_nhds hq).eventually h.restore,
      continuousAt_fst (e.open_target.mem_nhds (e.map_source hs))
    ] with q hq hz
    have hl := e.right_inv hz
    rw [he] at hl
    change ((e.symm q.1).1, f (e.symm q.1)) = q.1 at hl
    dsimp only [Function.comp_apply] at hq
    rw [hl] at hq
    have hl' := congrArg Prod.fst hl
    exact Prod.ext hl' hq.symm
  filter_upwards [
    hu.eventually_nhds,
    hp (e.open_target.mem_nhds (e.map_source hs)),
    hp.eventually (regular (k := k) e hs hc hb)
  ] with q hq hz hreg
  rw [← hq.self_of_nhds]
  have hl : e (e.symm q.1) = q.1 := e.right_inv hz
  rw [he] at hl
  refine ⟨congrArg Prod.snd hl, fun hdiff => ?_⟩
  have hd := hreg (by rw [he]; exact contDiffAt_fst.prodMk hdiff)
  exact (hd.snd.ncomp contDiffAt_fst rfl).congr_of_eventuallyEq
    (hq.mono fun _ h' => congrArg Prod.snd h'.symm)

lemma right (h : Pivot f a x b) :
    ∀ᶠ q in 𝓝 ((a,b),x), f (q.1.1, solve f q.1 q.2) = q.1.2 :=
  (h.inverse (k := 1)).mono fun _ h' => h'.1

lemma solve_cd (h : Pivot f a x b) (hc : ContDiffAt ℝ k f (a,x)) :
    ContDiffAt ℝ k (fun z : (E × F) × F => solve f z.1 z.2) ((a,b),x) :=
  h.inverse.self_of_nhds.2 (by simpa only [h.solve_self] using hc)

end Pivot

/-! ## Continuation -/

/-- Seek a solution at the given parameters, near a reference state. -/
def branch (p : Param) (x : Track) := solve residual (p,0) x

namespace Good

lemma pivot_residual (h : Good p x) : Pivot residual p x 0 :=
  ⟨h.zero, h.ok.residual_cd.of_le le_top, h.pivot⟩

lemma self (h : Good p x) : branch p x = x :=
  h.pivot_residual.solve_self

lemma branch_cd (h : Good p x) :
    ContDiffAt ℝ ω (fun q : Request => branch q.1 q.2) (p,x) :=
  (h.pivot_residual.solve_cd h.ok.residual_cd).ncomp
    (f := fun q : Request => ((q.1, (0:Track)), q.2))
    ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd) rfl

lemma continuation (h : Good p x) :
    ∀ᶠ q in 𝓝 (p,x), Good q.1 (branch q.1 q.2) := by
  have hb : Tendsto (fun q : Request => (q.1, branch q.1 q.2)) (𝓝 (p,x)) (𝓝 (p,x)) :=
    continuousAt_fst.prodMk_nhds (by
      simpa only [ContinuousAt, h.self] using h.branch_cd.continuousAt)
  have ht : Tendsto (fun q : Request => ((q.1,(0:Track)),q.2)) (𝓝 (p,x)) (𝓝 ((p,0),x)) :=
    (continuousAt_fst.prodMk_nhds tendsto_const_nhds).prodMk_nhds continuousAt_snd
  filter_upwards [
    hb.eventually h.toReady.eventually,
    ht.eventually h.pivot_residual.right
  ] with q h₁ h₂
  exact ⟨h₁, (residual_zero h₁.ok).mp h₂⟩

lemma follow (h : Good p x) :
    ∀ᶠ q in 𝓝 ((p,x),x),
      Good q.1.1 q.1.2 → branch q.1.1 q.2 = q.1.2 := by
  filter_upwards [h.pivot_residual.restore] with q hq hgood
  rw [hgood.zero] at hq
  exact hq

end Good

/-! ### Pitch-area rank

For continuation in period. The two inputs are pitch and area-slope
as functions of period at fixed potential. The bracket is the
Wronskian for (pitch derivative, constant 1, area-slope).
-/

def wr (f g : ℝ → ℝ) (l : ℝ) : ℝ :=
  deriv f l *
    (deriv (deriv (deriv f)) l * deriv g l - deriv (deriv f) l * deriv (deriv g) l)

lemma wr_congr {f g f' g' : ℝ → ℝ} {l : ℝ} (hf : f =ᶠ[𝓝 l] f') (hg : g =ᶠ[𝓝 l] g') :
    wr f g l = wr f' g' l := by
  unfold wr
  rw [hf.deriv_eq, hf.deriv.deriv_eq, hf.deriv.deriv.deriv_eq, hg.deriv_eq, hg.deriv.deriv_eq]

lemma cd_partial {f : E → ℝ → F} {z : E × ℝ}
    (h : ContDiffAt ℝ ω (Function.uncurry f) z) :
    ContDiffAt ℝ ω (Function.uncurry (fun x => deriv (f x))) z := by
  have h₁ : ContDiffAt ℝ ω (Function.uncurry (fun x : E × ℝ => f x.1)) (z,z.2) :=
    h.ncomp (contDiffAt_fst.fst.prodMk contDiffAt_snd) rfl
  exact (h₁.fderiv contDiffAt_snd le_top).clm_apply (contDiffAt_const (c := 1))

lemma cd_wr {f g : E → ℝ → ℝ} {z : E × ℝ}
    (hf : ContDiffAt ℝ ω (Function.uncurry f) z)
    (hg : ContDiffAt ℝ ω (Function.uncurry g) z) :
    ContDiffAt ℝ ω (fun y : E × ℝ => wr (f y.1) (g y.1) y.2) z := by
  have f₁ := cd_partial hf
  have f₂ := cd_partial f₁
  have g₁ := cd_partial hg
  exact f₁.mul (((cd_partial f₂).mul g₁).sub (f₂.mul (cd_partial g₁)))

def periodPitch (q : Request) (l : ℝ) : ℝ :=
  pitch (branch (q.1.world,l) q.2)

def periodArea (q : Request) (l : ℝ) : ℝ :=
  areaSlope (q.1.world,l) (branch (q.1.world,l) q.2)

def test (q : Request) : ℝ :=
  wr (periodPitch q) (periodArea q) q.1.ell

namespace Good

lemma test_cd (h : Good p x) : ContDiffAt ℝ ω test (p,x) := by
  let r := ((p,x),p.ell)
  let par (z : Request × ℝ) : Param := (z.1.1.world,z.2)
  have hp : ContDiffAt ℝ ω par r := contDiffAt_fst.fst.fst.prodMk contDiffAt_snd
  have hb : ContDiffAt ℝ ω (fun z => branch (par z) z.1.2) r :=
    h.branch_cd.ncomp (f := fun z => (par z,z.1.2)) (hp.prodMk contDiffAt_fst.snd) rfl
  have hf : ContDiffAt ℝ ω (Function.uncurry periodPitch) r :=
    h.ok.pitch_cd.ncomp hb h.self
  have hg : ContDiffAt ℝ ω (Function.uncurry periodArea) r :=
    h.toReady.area_cd.ncomp (hp.prodMk hb) (Prod.ext rfl h.self)
  exact (cd_wr hf hg).ncomp (f := fun q : Request => (q,q.1.ell))
    (contDiffAt_id.prodMk contDiffAt_fst.snd) rfl

/-- Can compute with any continuing branch. -/
lemma test_eq (h : Good p x) {f g : ℝ → ℝ} {X : ℝ → Track}
    (hx : Tendsto X (𝓝 p.ell) (𝓝 x))
    (he : ∀ᶠ l in 𝓝 p.ell,
      Good (p.world,l) (X l) ∧ pitch (X l) = f l ∧ areaSlope (p.world,l) (X l) = g l) :
    test (p,x) = wr f g p.ell := by
  have ht : Tendsto (fun l => (((p.world,l),X l), x)) (𝓝 p.ell) (𝓝 ((p,x),x)) :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds hx).prodMk_nhds tendsto_const_nhds
  have hb := ht.eventually h.follow
  refine wr_congr ?_ ?_
  · filter_upwards [he, hb] with l h₁ h₂
    change pitch (branch (p.world,l) x) = _
    exact (congrArg pitch (h₂ h₁.1)).trans h₁.2.1
  · filter_upwards [he, hb] with l h₁ h₂
    change areaSlope (p.world,l) (branch (p.world,l) x) = _
    exact (congrArg (areaSlope _) (h₂ h₁.1)).trans h₁.2.2

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton
