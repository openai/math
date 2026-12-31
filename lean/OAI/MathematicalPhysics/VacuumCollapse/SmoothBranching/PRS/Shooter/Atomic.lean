module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.Finiteness.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Aim

/-!
# Atomic matching

PRS I.B.3–4. We need only the symmetric shots and transversality there.
We shoot *from* the section of equal masses towards one horizon.
This is a choice of direction; our clock runs backwards relative
to the manuscript's shooting clock.

The first part analyzes the real planar shooting system, retaining
the mass ratio coordinate as well. It includes the continuation
and Lyapunov arguments needed to reach arbitrarily high subcritical
endpoint masses, and the sign analysis behind transversality.

Then we show that the pair of phase-space endpoint maps give
coordinates (together with residual and section mark) near our
continuous arc of shots. As in I.B.4 the infinite-dimensional
block is easy after preconditioning; the crux is a finite-dimensional
transversality, here obtained from the adjoint signs. This gives
a holomorphic section through vacuum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Filter Set Topology
open scoped ContDiff FastInstances FastInstances.Normed Spec.Tempo

open scoped RealArith

/-- State on the atomic constraint. -/
abbrev Tri := ℝ × ℝ × ℝ

namespace Tri

/-- Combined mass. -/
def M (x : Tri) := x.1

def b (x : Tri) := x.2.1

/-- Signed mass ratio. -/
def r (x : Tri) := x.2.2

/-- Initial state on the section of equal masses, with `b = 0`. -/
def start (m : ℝ) : Tri := (m, 0, 0)

/-- Horizon state. -/
def tip (h : ℝ) : Tri := (h, 1, 1)

def disc (x : Tri) := x.M^2 + 3*(4 - x.b^2 - 2*x.M*x.b*x.r)

/-- The larger quadratic root gives the stretch at the center energy. -/
def d (x : Tri) := (x.M + Real.sqrt x.disc)/3

def q (x : Tri) := 3*(x.d^2 - 1)/2

def f (x : Tri) := x.r - x.d*x.b
def X (x : Tri) := x.M*x.f
def Y (x : Tri) := x.d*(1 - x.b^2)/2 - x.M*((x.d^2 + 1)/2 - x.d*x.b*x.r)

def v (x : Tri) : Tri := (x.X, x.Y, 1 - x.r^2)

def Arena (x : Tri) : Prop := 0 < x.disc ∧ 9/10 < x.d

variable {x : Tri} {m h s t : ℝ}

theorem arena_eq (hx : x.Arena) :
    x.q = (1 - x.b^2)/2 + x.M*(x.d - x.b*x.r) := by
  unfold q d
  have a := Real.sq_sqrt hx.1.le
  nth_rw 2 [disc] at a
  rarith [a]

theorem pivot_pos (hx : x.Arena) : 0 < 3*x.d - x.M := by
  unfold d
  rarith [Real.sqrt_pos.mpr hx.1]

/-! ## Smoothness -/

theorem smooth_M (x : Tri) : ContDiffAt ℝ ∞ M x := contDiffAt_fst

theorem smooth_b (x : Tri) : ContDiffAt ℝ ∞ b x := contDiffAt_snd.fst

theorem smooth_r (x : Tri) : ContDiffAt ℝ ∞ r x := contDiffAt_snd.snd

theorem smooth_disc (x : Tri) : ContDiffAt ℝ ∞ disc x :=
  ((smooth_M x).pow 2).add (contDiffAt_const.mul ((contDiffAt_const.sub
    ((smooth_b x).pow 2)).sub (((contDiffAt_const.mul (smooth_M x)).mul
      (smooth_b x)).mul (smooth_r x))))

theorem smooth_d (hx : x.Arena) : ContDiffAt ℝ ∞ d x :=
  ((smooth_M x).add ((smooth_disc x).sqrt hx.1.ne')).div_const _

theorem arena_open : IsOpen {x : Tri | x.Arena} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  exact ((smooth_disc x).continuousAt.eventually (lt_mem_nhds hx.1)).and
    ((smooth_d hx).continuousAt.eventually (lt_mem_nhds hx.2))

theorem smooth_f (hx : x.Arena) : ContDiffAt ℝ ∞ f x :=
  (smooth_r x).sub ((smooth_d hx).mul (smooth_b x))

theorem smooth_v (hx : x.Arena) : ContDiffAt ℝ ∞ v x := by
  have D := smooth_d hx
  have B := smooth_b x
  have R := smooth_r x
  have hY : ContDiffAt ℝ ∞ Y x :=
    ((D.mul (contDiffAt_const.sub (B.pow 2))).div_const _).sub
      ((smooth_M x).mul ((((D.pow 2).add contDiffAt_const).div_const _).sub ((D.mul B).mul R)))
  exact ((smooth_M x).mul (smooth_f hx)).prodMk (hY.prodMk (contDiffAt_const.sub (R.pow 2)))

def dyn : Dyn Tri where
  D := {x | x.Arena}
  v := v
  isOpen := arena_open
  smooth _ := smooth_v

theorem tangent (x u : Tri) : ∃ c : ℝ → Tri, c 0 = x ∧ HasDerivAt c u 0 := by
  refine ⟨fun t => x + t • u, by simp, ?_⟩
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x)

theorem coord_start (m : ℝ) : (start m).M = m ∧ (start m).b = 0 ∧ (start m).r = 0 :=
  ⟨rfl, rfl, rfl⟩

theorem coord_tip (h : ℝ) : (tip h).M = h ∧ (tip h).b = 1 ∧ (tip h).r = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem coord_v (x : Tri) : x.v.M = x.X ∧ x.v.b = x.Y ∧ x.v.r = 1 - x.r^2 :=
  ⟨rfl, rfl, rfl⟩

private theorem dsq {c : ℝ → ℝ} {a : ℝ} (hc : HasDerivAt c a t) :
    HasDerivAt (fun s => c s ^ 2) (2 * c t * a) t := by
  simpa using hc.fun_pow 2

/-- Jacobian. -/
def J (x u : Tri) : Tri := fderiv ℝ v x u

private theorem jac (hx : x.Arena) (u : Tri) :
    let a := fderiv ℝ d x u
    (3*x.d - x.M)*a =
      u.M*(x.d - x.b*x.r) - u.b*(x.b + x.r*x.M) - u.r*x.b*x.M ∧
    (J x u).M = u.M*(x.r - x.d*x.b) + x.M*(u.r - a*x.b - x.d*u.b) ∧
    (J x u).b =
      a*((1 - x.b^2)/2 - x.M*(x.d - x.b*x.r)) - u.M*((x.d^2 + 1)/2 - x.d*x.b*x.r)
        + u.b*x.d*(x.M*x.r - x.b) + u.r*x.d*x.b*x.M ∧
    (J x u).r = -2*x.r*u.r := by
  obtain ⟨c, rfl, hc⟩ := tangent x u
  have A : HasDerivAt (fun s => (c s).M) u.M 0 := d₁ hc
  have B : HasDerivAt (fun s => (c s).b) u.b 0 := d₁ (d₂ hc)
  have R : HasDerivAt (fun s => (c s).r) u.r 0 := d₂ (d₂ hc)
  have D : HasDerivAt (fun s => (c s).d) (fderiv ℝ d (c 0) u) 0 :=
    ((smooth_d hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hc
  have V : HasDerivAt (fun s => (c s).v) (J (c 0) u) 0 :=
    ((smooth_v hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hc
  have j := (dsq B).const_sub 1
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have lhs := ((((dsq D).sub_const 1).const_mul 3).div_const 2)
    have rhs := (j.div_const 2).add (A.mul (D.fun_sub (B.fun_mul R)))
    have e := lhs.unique (rhs.congr_of_eventuallyEq
      ((hc.continuousAt.eventually (arena_open.mem_nhds hx)).mono (fun _ => arena_eq)))
    rarith [e]
  · have W := A.mul (R.fun_sub (D.fun_mul B))
    have e : (J (c 0) u).M = _ := (d₁ V).unique W
    rarith [e]
  · have W := (((dsq D).add_const 1).div_const 2).fun_sub ((D.fun_mul B).fun_mul R)
    have e : (J (c 0) u).b = _ :=
      (d₁ (d₂ V)).unique (((D.mul j).div_const 2).sub (A.mul W))
    rarith [e]
  · have e : (J (c 0) u).r = _ := (d₂ (d₂ V)).unique ((dsq R).const_sub 1)
    rarith [e]

/-! ## Within the shooting rectangle -/

def Box (x : Tri) : Prop :=
  x.M ∈ Icc 0 1 ∧ x.b ∈ Icc (-1) 1 ∧ x.r ∈ Icc 0 1

theorem compact : IsCompact {x : Tri | x.Box} :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem box_start (hm : m ∈ Icc 0 1) : (start m).Box :=
  ⟨hm, by change (0 : ℝ) ∈ _; constructor <;> rarith, left_mem_Icc.mpr zero_le_one⟩

theorem box_tip (hh : h ∈ Icc 0 1) : (tip h).Box :=
  ⟨hh, right_mem_Icc.mpr (by rarith), right_mem_Icc.mpr zero_le_one⟩

def eM : Tri := (1, 0, 0)
def eb : Tri := (0, 1, 0)

theorem coord_eM : eM.M = 1 ∧ eM.b = 0 ∧ eM.r = 0 := ⟨rfl, rfl, rfl⟩
theorem coord_eb : eb.M = 0 ∧ eb.b = 1 ∧ eb.r = 0 := ⟨rfl, rfl, rfl⟩

namespace Box

variable (hx : x.Box)
include hx

lemma j : x.b^2 ≤ 1 := by rarith [hx.2.1.1 * hx.2.1.2]

lemma br : x.b*x.r ∈ Icc (-1) 1 := by
  constructor
  · rarith [hx.2.1.1 * hx.2.2.1, hx.2.2.2]
  · rarith [hx.2.1.2 * hx.2.2.1, hx.2.2.2]

lemma disc_lower : (3 - x.M)^2 ≤ x.disc := by
  unfold disc
  rarith [hx.j, hx.br.2 * hx.1.1]

lemma lower : 1 ≤ x.d := by
  unfold d
  rarith [Real.le_sqrt_of_sq_le hx.disc_lower]

lemma dpos : 0 < x.d := zero_lt_one.trans_le hx.lower

lemma arena : x.Arena :=
  ⟨lt_of_lt_of_le (sq_pos_of_pos (by rarith [hx.1.2])) hx.disc_lower, by rarith [hx.lower]⟩

lemma gap : 0 ≤ x.d - x.b*x.r := by rarith [hx.lower, hx.br.2]

lemma q_lower : (1 - x.b^2)/2 ≤ x.q := by
  rarith [arena_eq hx.arena, hx.1.1 * hx.gap]

lemma nonneg : 0 ≤ x.q := by rarith [hx.j, hx.q_lower]

lemma upper : x.d ≤ 2 := by
  have e := arena_eq hx.arena
  unfold q at e
  rarith [e, sq_nonneg x.b, hx.1.2 * hx.gap, hx.br.1, sq_nonneg (x.d - 2)]

lemma q_upper : x.q < 10 := by
  unfold q
  rarith [hx.upper, hx.upper * hx.dpos]

lemma coop_M (hm : x.M ∈ Ioo 0 1) : (x.J eb).M < 0 := by
  obtain ⟨D, L, _⟩ := jac hx.arena eb
  simp only [coord_eb] at D L
  have p := pivot_pos hx.arena
  have g : 0 < x.b*(fderiv ℝ d x eb) + x.d := by
    apply pos_of_mul_pos_right _ p.le
    rarith [D * x.b, hx.j, hm.1 * hx.br.2, hx.lower, hm.2, p * hx.lower]
  rarith [L, hm.1 * g]

lemma coop_b : (x.J eM).b ≤ 0 := by
  obtain ⟨D, _, L, _⟩ := jac hx.arena eM
  simp only [coord_eM] at D L
  have p := pivot_pos hx.arena
  have lo : 0 ≤ fderiv ℝ d x eM := by
    apply nonneg_of_mul_nonneg_right _ p
    rarith [D, hx.gap]
  have hi : fderiv ℝ d x eM ≤ x.d := by
    apply (mul_le_mul_iff_right₀ p).mp
    rarith [D, hx.br.1, hx.1.2, hx.lower, p * hx.lower]
  have k : (1 - x.b^2)/2 ≤ 1 - x.b*x.r := by
    rarith [sq_nonneg (x.b - x.r), hx.2.2.2 * hx.2.2.1, hx.2.2.2]
  rarith [L, hi * hx.j, k * hx.dpos, sq_nonneg (x.d - 1), lo * hx.1.1 * hx.gap]

end Box

theorem J_ratio (hx : x.Arena) (u : Tri) (hu : u.r = 0) : (x.J u).r = 0 := by
  rw [(jac hx u).2.2.2, hu, mul_zero]

theorem tip_d (hh : h ≤ 1) : (tip h).d = 1 := by
  have he : (tip h).disc = (3 - h)^2 := by simp only [disc, coord_tip]; rarith
  rw [d, he, Real.sqrt_sq (by rarith [hh]), (coord_tip h).1]
  rarith

theorem tip_v (hh : h ≤ 1) : (tip h).v = 0 := by
  apply Prod.ext _ (Prod.ext _ _)
  · change (tip h).X = 0
    simp only [X, f, coord_tip, tip_d hh]
    rarith
  · change (tip h).Y = 0
    simp only [Y, coord_tip, tip_d hh]
    rarith
  · change 1 - (1 : ℝ)^2 = 0
    rarith

theorem tip_J (hh : h ∈ Icc 0 1) : ((tip h).J eb).b = h - 1 := by
  rw [(jac (box_tip hh).arena eb).2.2.1]
  simp only [coord_eb, coord_tip, tip_d hh.2]
  rarith

/-! ## Trajectory derivatives -/

-- Notation in derivative and comparison lemmas.

abbrev path := dyn.flow

lemma arena (ht : dyn.Has x t) : (path x t).Arena := ht.finish

lemma deriv_M (ht : dyn.Has x t) : HasDerivAt (fun s => (path x s).M) (path x t).X t :=
  d₁ ht.deriv

lemma deriv_b (ht : dyn.Has x t) : HasDerivAt (fun s => (path x s).b) (path x t).Y t :=
  d₁ (d₂ ht.deriv)

lemma deriv_r (ht : dyn.Has x t) : HasDerivAt (fun s => (path x s).r) (1 - (path x t).r^2) t :=
  d₂ (d₂ ht.deriv)

def rate (x : Tri) := x.q*(x.r*x.M - x.b)/3

lemma dv (hx : x.Arena) : fderiv ℝ d x x.v = x.rate := by
  apply mul_left_cancel₀ (pivot_pos hx).ne'
  rw [(jac hx x.v).1]
  have e := arena_eq hx
  simp only [coord_v, rate, X, f, Y]
  unfold q at *
  rarith [e * (x.d*(x.M*x.r - x.b))]

lemma deriv_d (ht : dyn.Has x t) : HasDerivAt (fun s => (path x s).d) (path x t).rate t := by
  rw [← dv (arena ht)]
  exact ((smooth_d (arena ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ ht.deriv

lemma deriv_q (ht : dyn.Has x t) : HasDerivAt (fun s => (path x s).q)
    (let y := path x t; y.d*(y.r*y.M - y.b)*y.q) t := by
  convert! ((((dsq (deriv_d ht)).sub_const 1).const_mul 3).div_const 2) using 1
  dsimp only [rate]
  rarith

private def trend (x : Tri) := 1 - x.r^2 - (x.rate*x.b + x.d*x.Y)

private lemma deriv_f (ht : dyn.Has x t) :
    HasDerivAt (fun s => (path x s).f) (trend (path x t)) t :=
  (deriv_r ht).sub ((deriv_d ht).mul (deriv_b ht))

-- In the interior, any vanishing of the logarithmic mass derivative
-- is an up-crossing. This keeps the mass nondecreasing from a
-- symmetric start.

private lemma trend_pos (hx : x.Box) (hm : x.M < 1) (hb : x.b ∈ Ioo (-1) 1)
    (hf : x.f = 0) : 0 < trend x := by
  have er : x.r = x.d*x.b := sub_eq_zero.mp hf
  have e := arena_eq hx.arena
  unfold q at e
  rw [er] at e
  have id : trend x = (x.d^2 - 1)*(1 - x.d*x.M + 3*(1 - x.b^2)*x.d*x.M/2) := by
    rw [trend, rate, Y, q, er]
    rarith [e]
  rw [id]
  have j : x.b^2 < 1 := by rarith [hb.1 * hb.2]
  -- Here 3(d²−1) = (1−b²)(1+2dM).
  refine mul_pos ?_ ?_
  · rarith [e, j, j * hx.dpos * hx.1.1]
  · have step : x.d - 1 ≤ 1 - x.b^2 := by
      have md : x.d*x.M ≤ 2 := by rarith [hx.upper, hx.dpos * hm]
      rarith [e, sq_nonneg (x.d - 1), j, j * md]
    rarith [step * hx.1.1, hm, j * hx.lower * hx.1.1, j * hx.1.1]

/-- Lyapunov function for detecting an endpoint. -/
def height (x : Tri) := x.b + 2*(x.r*x.M) + x.r/2

private lemma cont_height : Continuous height :=
  (continuous_snd.fst.add
    (continuous_const.mul (continuous_snd.snd.mul continuous_fst))).add
      (continuous_snd.snd.div_const _)

private lemma deriv_height (ht : dyn.Has x t) :
    HasDerivAt (fun s => height (path x s))
      (let y := path x t; y.q*(y.d - y.M) + (1 - y.r^2)/2) t := by
  have D := ((deriv_b ht).add (((deriv_r ht).mul (deriv_M ht)).const_mul 2)).add
    ((deriv_r ht).div_const 2)
  convert! D using 1
  have e := arena_eq (arena ht)
  dsimp only [Y, X, f]
  unfold q at *
  rarith [e * (path x t).d]

/-! ## Barriers -/

private lemma rise {y : ℝ → ℝ} {a : ℝ} (dy : HasDerivAt y a t) (ha : 0 < a) :
    ∀ᶠ u in 𝓝[>] t, y t < y u := by
  filter_upwards [self_mem_nhdsWithin,
    (nhdsGT_le_nhdsNE t) (dy.tendsto_slope (lt_mem_nhds ha))] with u hu h
  change 0 < slope y t u at h
  rwa [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hu), sub_pos] at h

private lemma increase {y : ℝ → ℝ} (st : s ≤ t)
    (h : ∀ u ∈ Icc s t, ∃ a, HasDerivAt y a u ∧ 0 ≤ a) : y s ≤ y t := by
  have hd (u) (hu : u ∈ Icc s t) : DifferentiableAt ℝ y u :=
    (h u hu).choose_spec.1.differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableWithinAt) ?_
    (left_mem_Icc.mpr st) (right_mem_Icc.mpr st) st
  intro u hu
  obtain ⟨a, d, h0⟩ := h u (interior_subset hu)
  rwa [d.deriv]

/-- Sign propagation. -/
def Up (a b : ℝ) : Prop := (0 ≤ a → 0 ≤ b) ∧ (0 < a → 0 < b)

/-- Scalar comparison along the trajectory, by an integrating factor. -/
theorem compare (ht : dyn.Has x t) (hs : 0 ≤ s) (st : s ≤ t)
    (y a : Tri → ℝ) (ha : ∀ z : Tri, z.Arena → ContinuousAt a z)
    (hy : ∀ u ∈ Icc s t, dyn.Has x u →
      ∃ w, HasDerivAt (fun v => y (path x v)) w u ∧ a (path x u) * y (path x u) ≤ w) :
    Up (y (path x s)) (y (path x t)) := by
  let A := dyn.accum a x
  have h : Real.exp (-A s) * y (path x s) ≤ Real.exp (-A t) * y (path x t) := by
    apply increase (y := fun u => Real.exp (-A u) * y (path x u)) st
    intro u hu
    have lives := ht.seg (Icc_subset_uIcc ⟨hs.trans hu.1, hu.2⟩)
    have dA : HasDerivAt A (a (path x u)) u :=
      Dyn.accum_deriv (fun _ h => ha _ (arena h)) lives
    obtain ⟨w, dw, ineq⟩ := hy u hu lives
    refine ⟨_, dA.fun_neg.exp.mul dw, ?_⟩
    rarith [ineq * Real.exp_pos (-A u)]
  exact ⟨fun hy => nonneg_of_mul_nonneg_right
    ((mul_nonneg (Real.exp_pos _).le hy).trans h) (Real.exp_pos _),
    fun hy => pos_of_mul_pos_right ((mul_pos (Real.exp_pos _) hy).trans_le h) (Real.exp_pos _).le⟩

/-- Shot from the symmetric start. -/
abbrev shot (m : ℝ) := path (start m)

theorem shot_zero (m : ℝ) : shot m 0 = start m := Dyn.flow_zero ..

def Here (m t : ℝ) := 0 ≤ t ∧ dyn.Has (start m) t

namespace Here

private lemma up (ht : Here m t) (y a : Tri → ℝ)
    (ha : ∀ z : Tri, z.Arena → ContinuousAt a z)
    (hy : ∀ u, Here m u →
      ∃ w, HasDerivAt (fun v => y (shot m v)) w u ∧ a (shot m u) * y (shot m u) ≤ w) :
    Up (y (start m)) (y (shot m t)) := by
  have h := compare ht.2 le_rfl ht.1 y a ha (fun u hu g => hy u ⟨hu.1, g⟩)
  rw [show path (start m) 0 = _ from shot_zero m] at h
  exact h

lemma mass (ht : Here m t) : Up m (shot m t).M :=
  up ht M f (fun _ h => (smooth_f h).continuousAt)
    (fun u hu => ⟨_, deriv_M hu.2, (mul_comm (shot m u).f _).le⟩)

lemma ratio (ht : Here m t) : (shot m t).r ∈ Icc 0 1 := by
  constructor
  · refine (up ht r (fun x => -x.r) (fun x _ => (smooth_r x).continuousAt.neg) ?_).1 le_rfl
    exact fun _ hu => ⟨_, deriv_r hu.2, by rarith⟩
  · refine sub_nonneg.mp ((up ht (fun x => 1 - x.r) (fun x => -1 - x.r)
      (fun x _ => continuousAt_const.sub (smooth_r x).continuousAt) ?_).1
        (by change 0 ≤ 1 - (0 : ℝ); rarith))
    exact fun _ hu => ⟨_, (deriv_r hu.2).const_sub 1, by rarith⟩

lemma ceiling (ht : Here m t) (hm : 0 ≤ m) : (shot m t).b < 1 := by
  refine sub_pos.mp ((up ht (fun x => 1 - x.b)
    (fun x => x.d * (x.M*x.r - (1 + x.b)/2)) ?_ ?_).2 (by change 0 < 1 - (0 : ℝ); rarith))
  · exact fun x hx => (smooth_d hx).continuousAt.mul
      (((smooth_M x).continuousAt.mul (smooth_r x).continuousAt).sub
        ((continuousAt_const.add (smooth_b x).continuousAt).div_const _))
  intro u hu
  refine ⟨_, (deriv_b hu.2).const_sub 1, ?_⟩
  have hp : 0 < (shot m u).d := by rarith [(arena hu.2).2]
  have h : 0 ≤ ((shot m u).d^2 + 1)/2 - (shot m u).d*(shot m u).r := by
    rarith [sq_nonneg ((shot m u).d - 1), hu.ratio.2 * hp]
  unfold Y
  rarith [h * hu.mass.1 hm]

lemma vacuum (ht : Here 0 t) : (shot 0 t).M = 0 := by
  refine le_antisymm (neg_nonneg.mp ?_) (ht.mass.1 le_rfl)
  refine (up ht (fun x => -x.M) f (fun x h => (smooth_f h).continuousAt)
    (fun _ h => ⟨_, (deriv_M h.2).neg, ?_⟩)).1 (neg_nonneg.mpr le_rfl)
  unfold X
  rarith

lemma floor (ht : Here 0 t) : -1 < (shot 0 t).b := by
  refine sub_pos.mp ((up ht (fun x => x.b - -1) (fun x => x.d*(1 - x.b)/2)
    ?_ ?_).2 (by change 0 < 0 - (-1 : ℝ); rarith))
  · exact fun x hx => ((smooth_d hx).continuousAt.mul
      (continuousAt_const.sub (smooth_b x).continuousAt)).div_const _
  intro u hu
  refine ⟨_, (deriv_b hu.2).sub_const _, ?_⟩
  have e : (path (start 0) u).M = 0 := hu.vacuum
  rw [Y, e]
  rarith

end Here

/-! ## Safety up to a subcritical cap

All checks are at finite times in the open lifetime. Thus for fixed cap
safety is a closed condition. We can then deduce that the shot does run for all
positive time and goes to the horizon.
-/

structure Safe (h m : ℝ) : Prop where
  subcrit : h < 1
  initial : m ∈ Icc 0 1
  check : ∀ t, Here m t → (shot m t).M ≤ h ∧ -1 ≤ (shot m t).b

lemma safe_zero (hh : h ∈ Ico 0 1) : Safe h 0 :=
  ⟨hh.2, left_mem_Icc.mpr zero_le_one, fun _ ht => ⟨ht.vacuum.trans_le hh.1, ht.floor.le⟩⟩

lemma cont_start : Continuous start := continuous_id.prodMk continuous_const

lemma safe_closed (hh : h < 1) : IsClosed {m | Safe h m} := by
  refine isClosed_of_closure_subset fun m hm => ⟨hh, ?_, ?_⟩
  · exact closure_minimal (fun _ => Safe.initial) isClosed_Icc hm
  intro t ht
  have cl : IsClosed {y : Tri | y.M ≤ h ∧ -1 ≤ y.b} :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd.fst)
  apply cl.mem_of_frequently_of_tendsto _ (ht.2.cont.comp cont_start.continuousAt)
  have fr : ∃ᶠ z in 𝓝 m, Safe h z := mem_closure_iff_frequently.mp hm
  exact (fr.and_eventually (cont_start.continuousAt.eventually ht.2.nearby)).mono
    (fun _ hz => hz.1.check _ ⟨ht.1, hz.2⟩)

namespace Safe

variable (g : Safe h m)
include g

private lemma box_here (ht : Here m t) : (shot m t).Box :=
  ⟨⟨ht.mass.1 g.initial.1, (g.check t ht).1.trans g.subcrit.le⟩,
    ⟨(g.check t ht).2, (ht.ceiling g.initial.1).le⟩, ht.ratio⟩

lemma lives (ht : 0 ≤ t) : dyn.Has (start m) t :=
  dyn.good.subset_life_of_isCompact isPreconnected_Ici self_mem_Ici
    (box_start g.initial).arena compact (fun _ h => Box.arena h.2)
    (fun _ hs hs' => g.box_here ⟨hs, hs'⟩) ht

lemma here (ht : 0 ≤ t) : Here m t := ⟨ht, g.lives ht⟩
lemma box (ht : 0 ≤ t) : (shot m t).Box := g.box_here (g.here ht)
lemma cap (ht : 0 ≤ t) : (shot m t).M ≤ h := (g.check t (g.here ht)).1

lemma start_le : m ≤ h := by
  have z := g.cap (le_refl 0)
  rw [shot_zero] at z
  exact z

lemma inside (ht : 0 ≤ t) : (shot m t).b ∈ Ioo (-1) 1 := by
  refine ⟨?_, (g.here ht).ceiling g.initial.1⟩
  rcases g.initial.1.eq_or_lt with rfl|hm
  · exact (g.here ht).floor
  refine (g.box ht).2.1.1.lt_of_ne ?_
  intro e
  have hy : 0 < -(shot m t).Y := by
    rw [Y, ← e]
    have p := (g.here ht).mass.2 hm
    rarith [p, p * sq_nonneg (shot m t).d, p * (g.box ht).dpos * (g.box ht).2.2.1]
  -- Strictly through the floor, impossible.
  obtain ⟨u, hup, (htu : t < u)⟩ :=
    ((rise (deriv_b (g.lives ht)).fun_neg hy).and self_mem_nhdsWithin).exists
  rarith [e, hup, (g.box (ht.trans htu.le)).2.1.1]

lemma forward (ht : 0 ≤ t) : 0 ≤ (shot m t).f := by
  let F u := (shot m u).f
  have cont (u) (hu : 0 ≤ u) : ContinuousAt F u :=
    (deriv_f (g.lives hu)).continuousAt
  have cl : IsClosed (F ⁻¹' Ici 0 ∩ Icc 0 t) := by
    rw [inter_comm]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      (fun u hu => (cont u hu.1).continuousWithinAt) isClosed_Icc isClosed_Ici
  refine cl.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ (right_mem_Icc.mpr ht)
  · change 0 ≤ (shot m 0).f
    rw [shot_zero, f, (coord_start m).2.1, (coord_start m).2.2]; rarith
  intro u hu
  have h0 := hu.2.1
  change ∀ᶠ y in 𝓝[>] u, 0 ≤ F y
  rcases (show 0 ≤ F u from hu.1).eq_or_lt with he|hp
  · have d := trend_pos (g.box h0) ((g.cap h0).trans_lt g.subcrit) (g.inside h0) he.symm
    exact (rise (deriv_f (g.lives h0)) d).mono (fun _ h => he.trans_le h.le)
  · exact nhdsWithin_le_nhds ((cont u h0) (Ici_mem_nhds hp))

lemma mass_mono (hs : 0 ≤ s) (st : s ≤ t) : (shot m s).M ≤ (shot m t).M :=
  increase (y := fun u => (shot m u).M) st (fun _ hu =>
    have h0 := hs.trans hu.1
    ⟨_, deriv_M (g.lives h0), mul_nonneg (g.box h0).1.1 (g.forward h0)⟩)

end Safe

/-! ## Detection of a horizon point in the orbit closure -/

def hull (m : ℝ) := closure (shot m '' Ici 0)

private lemma Safe.stays (g : Safe h m) (hx : x ∈ hull m)
    (ht : 0 ≤ t) (l : dyn.Has x t) : path x t ∈ hull m := by
  have h := mem_closure_image l.cont hx
  refine closure_mono ?_ h
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have hp := add_nonneg (show 0 ≤ s from hs) ht
  exact ⟨_, hp, ((g.lives hs).next (g.lives hp)).2.symm⟩

private lemma horizontal (hx : x.Box) (hm : x.M < 1) (hh : 0 ≤ height x)
    (he : x.q*(x.d - x.M) + (1 - x.r^2)/2 ≤ 0) : x = tip x.M := by
  have gap : x.M < x.d := hm.trans_le hx.lower
  have r0 := hx.2.2.1
  have r1 := hx.2.2.2
  have rr : x.r = 1 := by rarith [he, hx.nonneg * gap, r1 * r0, r1]
  rw [rr] at he
  have hq : x.q ≤ 0 := by by_contra! p; rarith [he, p * gap]
  have bb : x.b = 1 := by
    by_contra ne
    have lb : x.b = -1 := by
      by_contra ne'
      rarith [hx.q_lower, hq, hx.2.1.1.lt_of_ne (Ne.symm ne') * hx.2.1.2.lt_of_ne ne]
    have e := arena_eq hx.arena
    rw [lb, rr] at e
    rw [height, lb, rr] at hh
    rarith [e, hq, hh, hx.1.1 * hx.lower]
  exact Prod.ext rfl (Prod.ext bb rr)

/-- Take a maximum of the Lyapunov function on the orbit closure.
There the derivative has to vanish, putting us exactly at a horizon. -/
theorem Safe.detect (g : Safe h m) : ∃ k ∈ Icc 0 h, tip k ∈ hull m := by
  have sub : hull m ⊆ {x | x.Box} :=
    closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact g.box ht) compact.isClosed
  have first : start m ∈ hull m := subset_closure ⟨_, self_mem_Ici, shot_zero m⟩
  obtain ⟨x, hx, max⟩ := (compact.of_isClosed_subset isClosed_closure sub).exists_isMaxOn
    ⟨_, first⟩ cont_height.continuousOn
  have b : x.Box := sub hx
  have cap : x.M ≤ h := by
    have cl : IsClosed {y : Tri | y.M ≤ h} := isClosed_le continuous_fst continuous_const
    exact closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact g.cap ht) cl hx
  have hh : 0 ≤ height x := by
    have e : height (start m) = 0 := by simp only [height, coord_start]; rarith
    exact e ▸ (show height (start m) ≤ height x from max first)
  refine ⟨x.M, ⟨b.1.1, cap⟩, (horizontal b (cap.trans_lt g.subcrit) hh ?_) ▸ hx⟩
  by_contra! up
  have l : dyn.Has x 0 := Dyn.zero b.arena
  have dh := deriv_height l
  rw [show path x 0 = x from Dyn.flow_zero ..] at dh
  have a : ∀ᶠ t in 𝓝[>] (0 : ℝ), dyn.Has x t :=
    nhdsWithin_le_nhds ((dyn.isOpen_life x).mem_nhds l)
  obtain ⟨t, high, ht, (hp : 0 < t)⟩ := ((rise dh up).and (a.and self_mem_nhdsWithin)).exists
  rw [show path x 0 = x from Dyn.flow_zero ..] at high
  exact high.not_ge (max (g.stays hx hp.le ht))

/-! ## Mapping into the full phase space -/

open Phase (dot)

theorem dot_one (h : ℝ) : (dot h) 1 = h := by
  rw [Phase.dot, smul_apply, atom_one, smul_eq_mul, mul_one]

theorem dot_real : dot = fun h : ℝ => h • atom center :=
  funext fun h => IsScalarTower.algebraMap_smul ℂ h (atom center)

theorem ddot {c : ℝ → ℝ} {a : ℝ} (hc : HasDerivAt c a t) :
    HasDerivAt (fun s => dot (c s)) (dot a) t := by
  rw [dot_real]
  exact hc.smul_const _

theorem star_dot (h : ℝ) : starMass (dot h) = dot h := by
  simp only [dot_real]
  rw [map_smul, starMass_atom center_mem, conj_center]

def plus (x : Tri) := x.M*(1 + x.r)/2
def minus (x : Tri) := x.M*(1 - x.r)/2

/-- The state as an atomic point in phase space. -/
def phase (x : Tri) : Phase := ((x.q, dot x.minus), x.b, dot x.plus)

theorem phase_q (x : Tri) : x.phase.q = x.q := rfl
theorem phase_m (x : Tri) : x.phase.m = dot x.minus := rfl
theorem phase_b (x : Tri) : x.phase.b = x.b := rfl
theorem phase_n (x : Tri) : x.phase.n = dot x.plus := rfl

theorem bar (x : Tri) : Phase.bar x.phase = x.phase :=
  Phase.ext (Complex.conj_ofReal _) (Complex.conj_ofReal _) (star_dot _) (star_dot _)

def flip (x : Tri) : Tri := (x.M, -x.b, -x.r)

theorem phase_flip (x : Tri) : x.flip.phase = x.phase.rev := by
  have hm : x.flip.M = x.M := rfl
  have hb : x.flip.b = -x.b := rfl
  have hr : x.flip.r = -x.r := rfl
  have hd : x.flip.disc = x.disc := by unfold disc; rw [hm, hb, hr]; rarith
  refine Phase.ext ?_ ?_ ?_ ?_
  · rw [Phase.q_rev, phase_q, phase_q]; simp only [q, d, hd, hm]
  · rw [Phase.b_rev, phase_b, phase_b, hb, Complex.ofReal_neg]
  · rw [Phase.n_rev, phase_n, phase_m, plus, minus, hm, hr, sub_eq_add_neg]
  · rw [Phase.m_rev, phase_m, phase_n, minus, plus, hm, hr, sub_neg_eq_add]

theorem smooth_phase (hx : x.Arena) : ContDiffAt ℝ ∞ phase x := by
  have sm : ContDiffAt ℝ ∞ minus x :=
    ((smooth_M x).mul (contDiffAt_const.sub (smooth_r x))).div_const _
  have sp : ContDiffAt ℝ ∞ plus x :=
    ((smooth_M x).mul (contDiffAt_const.add (smooth_r x))).div_const _
  have sq : ContDiffAt ℝ ∞ q x :=
    (contDiffAt_const.mul (((smooth_d hx).pow 2).sub contDiffAt_const)).div_const _
  unfold phase
  rw [dot_real]
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x sq).prodMk (sm.smul contDiffAt_const)).prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (smooth_b x)).prodMk (sp.smul contDiffAt_const))

theorem phase_N (x : Tri) : x.phase.N = ↑(x.r*x.M) := by
  rw [Phase.N, phase_n, phase_m, dot_one, dot_one, ← Complex.ofReal_sub]
  congr 1
  unfold plus minus
  rarith

theorem phase_H (x : Tri) : x.phase.H = dot x.M := by
  have e : x.plus + x.minus = x.M := by unfold plus minus; rarith
  rw [Phase.H, phase_n, phase_m]
  simp only [dot_real, ← add_smul, e]

theorem phase_D (hx : x.Arena) : x.phase.D := by
  change -(4/10) < x.q
  unfold q
  rarith [hx.2, hx.2 * hx.2]

theorem phase_δ (hx : x.Arena) : x.phase.δ = x.d := by
  rw [Phase.δ, Kernel.eval_d (phase_D hx) center_mem]
  apply (div_eq_iff (Kernel.ne center_mem)).mpr
  refine Kernel.root_eq (phase_D hx) center_mem ?_ ?_
  · rw [mul_pow, center_sq, phase_q, q]
    push_cast
    ring
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have d0 : 0 < x.d := by rarith [hx.2]
    rarith [d0 * Kernel.pos center_mem]

theorem phase_Hd (hx : x.Arena) : x.phase.Hd = ↑(x.M*x.d) := by
  rw [Phase.Hd, phase_H, Phase.dot, smul_apply, smul_eq_mul, ← Phase.δ, phase_δ hx,
    Complex.ofReal_mul]

theorem phase_E (hx : x.Arena) : x.phase.E = 0 := by
  rw [Phase.E, phase_b, phase_N, phase_Hd hx, phase_q, arena_eq hx]
  push_cast
  ring

private lemma inverse (hx : x.Arena) :
    x.phase.δ * atom center (Kernel.di x.phase.q) = 1 := by
  rw [Phase.δ, ← atom_mul, Kernel.d_mul_di (phase_D hx), atom_one]

private lemma phase_db (hx : x.Arena) : x.phase.db = x.Y := by
  have e : (x.d : ℂ) * x.phase.Hi = x.M := by
    rw [← phase_δ hx, Phase.Hi, phase_H, Phase.dot, smul_apply, smul_eq_mul,
      mul_left_comm, inverse hx, mul_one]
  rw [Phase.db, phase_δ hx, phase_b, phase_N, phase_Hd hx, Y]
  push_cast
  linear_combination -e/2

private lemma phase_σ (hx : x.Arena) : atom center x.phase.σ = ↑(1 - x.d*x.b) := by
  rw [Phase.σ, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, atom_one, mul_one,
    mul_sub, inverse hx, phase_δ hx, phase_b]
  push_cast
  rfl

private lemma phase_τ (hx : x.Arena) : atom center x.phase.τ = ↑(-1 - x.d*x.b) := by
  rw [Phase.τ, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul, atom_one, mul_one,
    neg_mul, mul_add, inverse hx, phase_δ hx, phase_b]
  push_cast
  ring

private lemma phase_v (hx : x.Arena) :
    x.phase.v =
      (((↑(x.d*(x.r*x.M - x.b)*x.q), dot (x.minus*(-1 - x.d*x.b))),
        x.Y, dot (x.plus*(1 - x.d*x.b))) : Phase) := by
  rw [Phase.v, phase_m, phase_n, phase_db hx, Phase.α, Phase.k, phase_N, phase_b,
    phase_q, phase_δ hx]
  simp only [Phase.dot, map_smul, weight_atom, phase_σ hx, phase_τ hx, smul_smul]
  push_cast
  rfl

private lemma deriv_phase (ht : dyn.Has x t) :
    HasDerivAt (fun s => (path x s).phase) (path x t).phase.v t := by
  let y := path x t
  have dp : HasDerivAt (fun s => (path x s).plus) (y.plus*(1 - y.d*y.b)) t := by
    convert! (((deriv_M ht).mul ((deriv_r ht).const_add 1)).div_const 2) using 1
    unfold plus X f
    rarith
  have dm : HasDerivAt (fun s => (path x s).minus) (y.minus*(-1 - y.d*y.b)) t := by
    convert! (((deriv_M ht).mul ((deriv_r ht).const_sub 1)).div_const 2) using 1
    unfold minus X f
    rarith
  rw [phase_v (arena ht)]
  exact ((deriv_q ht).ofReal_comp.prodMk (ddot dm)).prodMk
    ((deriv_b ht).ofReal_comp.prodMk (ddot dp))

theorem pushes (ht : dyn.Has x t) : Phase.dyn.Has x.phase t ∧
    Phase.dyn.flow x.phase t = (path x t).phase :=
  Dyn.shot (γ := fun s => (path x s).phase) (dyn.pre_life x) (Dyn.zero ht.start)
    (congrArg phase (dyn.flow_zero x))
    (fun _ hu => ⟨phase_D (arena hu), (deriv_phase hu).hasDerivWithinAt⟩) ht

theorem tip_phase (hh : h ≤ 1) : (tip h).phase = Phase.X (dot h) := by
  simp [phase, q, coord_tip, plus, minus, tip_d hh, Phase.X, dot_real]
  rw [show h*(1 + 1)/2 = h by rarith]

/-! ## Stable endpoint mass -/

/-- Endpoint mass, defined and smooth on the open basin. -/
def H (x : Tri) := (x.phase.ν 1).re

structure Basin (x : Tri) : Prop where
  arena : x.Arena
  stable : x.phase.Stable

namespace Basin

lemma near (hx : x.Basin) : ∀ᶠ y in 𝓝 x, y.Basin := by
  filter_upwards [arena_open.mem_nhds hx.arena,
    (smooth_phase hx.arena).continuousAt.eventually hx.stable.near]
    with _ ha hs using ⟨ha, hs⟩

lemma smooth (hx : x.Basin) : ContDiffAt ℝ ∞ H x := by
  have hd : DifferentiableOn ℂ (fun z : Phase => z.ν 1) {z : Phase | z.Stable} :=
    fun _ h => ((Phase.Stable.diffν h).clm_apply (differentiableAt_const _)).differentiableWithinAt
  have h := (Holo.smooth Phase.sink.isOpen hd).contDiffAt hx.stable.near
  exact Complex.reCLM.contDiff.contDiffAt.comp x
    ((h.restrict_scalars ℝ).comp x (smooth_phase hx.arena))

lemma shift (hx : x.Basin) (ht : dyn.Has x t) : (path x t).Basin := by
  refine ⟨Tri.arena ht, ?_⟩
  rw [← (pushes ht).2]
  exact hx.stable.stable (pushes ht).1

lemma first_integral (hx : x.Basin) (ht : dyn.Has x t) : (path x t).H = x.H := by
  rw [H, ← (pushes ht).2, hx.stable.ν_flow (pushes ht).1, H]

lemma endpoint (hx : x.Basin) : x.phase.ν = dot x.H := by
  have e : (x.H : ℂ) = x.phase.ν 1 := by
    have b := hx.stable.ν_bar
    rw [bar] at b
    apply Complex.conj_eq_iff_re.mp
    calc
      _ = starMass x.phase.ν 1 := by rw [starMass_apply, mirror_one]
      _ = _ := by rw [← b]
  rw [Phase.dot, e, hx.stable.ν_eq, phase_n, Phase.dot, map_smul, weight_atom, smul_smul,
    smul_apply, atom_one, smul_eq_mul, mul_one]

end Basin

lemma tip_hit (hh : h ∈ Ico 0 1) : (tip h).Basin ∧ (tip h).H = h := by
  have fair : Phase.Fair (dot h) := by
    rw [Phase.Fair, dot_one, Complex.ofReal_re]
    exact ⟨by rarith [hh.1], hh.2⟩
  have e := tip_phase hh.2.le
  refine ⟨⟨(box_tip ⟨hh.1, hh.2.le⟩).arena, ?_⟩, ?_⟩
  · rw [e]; exact Phase.stableX fair
  · rw [H, e, Phase.νX fair, dot_one, Complex.ofReal_re]

/-- Symmetric shooting function: map initial to terminal mass. -/
def launch (m : ℝ) := (start m).H

private def readM (z : Phase) := (z.H 1).re

private lemma continuous_read : Continuous readM :=
  Complex.continuous_re.comp (continuous_iff_continuousAt.mpr (fun z =>
    ((Phase.diff_H z).clm_apply (differentiableAt_const _)).continuousAt))

private lemma read_phase (x : Tri) : readM x.phase = x.M := by
  rw [readM, phase_H, dot_one, Complex.ofReal_re]

private lemma read_X (x : Tri) : readM (Phase.X x.phase.ν) = x.H := by
  rw [readM, Phase.HX, H]

lemma tube {z : Phase} (h : z.Stable) {W : Set Phase} (ho : IsOpen W)
    (hf : ∀ t, 0 ≤ t → Phase.dyn.flow z t ∈ W)
    (hl : Phase.X z.ν ∈ W) :
    ∀ᶠ y in 𝓝 z, ∀ t, 0 ≤ t → Phase.dyn.flow y t ∈ W := by
  obtain ⟨T, _, late⟩ := h.late (ho.mem_nhds (by rw [h.last_eq]; exact hl))
  have early : ∀ᶠ p in (𝓝 z) ×ˢ 𝓝ˢ (Icc 0 T), Phase.dyn.flow p.1 p.2 ∈ W := by
    refine isCompact_Icc.mem_prod_nhdsSet_of_forall fun t ht => ?_
    rw [← nhds_prod_eq]
    exact (h.1 t ht.1).cd.continuousAt (ho.mem_nhds (hf _ ht.1))
  filter_upwards [early.curry, late] with y he hl t ht
  rcases le_total t T with h'|h'
  · exact subset_of_mem_nhdsSet he ⟨ht, h'⟩
  · exact hl.2 _ h'

namespace Safe

variable (g : Safe h m)
include g

theorem basin : (start m).Basin := by
  obtain ⟨k, hk, c⟩ := g.detect
  have b := (tip_hit ⟨hk.1, hk.2.trans_lt g.subcrit⟩).1
  obtain ⟨_, ⟨t, ht, rfl⟩, bin⟩ :=
    ((mem_closure_iff_frequently.mp c).and_eventually b.near).exists
  obtain ⟨l, e⟩ := (g.lives ht).back
  rw [← e]
  exact bin.shift l

theorem terminal : launch m ∈ Icc 0 h ∧ tip (launch m) ∈ hull m := by
  obtain ⟨k, hk, c⟩ := g.detect
  obtain ⟨b, e⟩ := tip_hit ⟨hk.1, hk.2.trans_lt g.subcrit⟩
  have hit : (tip k).H ∈ ({launch m} : Set ℝ) := by
    apply isClosed_singleton.mem_of_frequently_of_tendsto _ b.smooth.continuousAt
    refine (mem_closure_iff_frequently.mp c).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact g.basin.first_integral (g.lives ht)
  rw [e, mem_singleton_iff] at hit
  exact hit ▸ And.intro hk c

theorem good : (start m).phase.Good where
  stable := g.basin.stable
  pos := by
    rw [phase_q, Complex.ofReal_re]
    have lb := (box_start g.initial).q_lower
    rw [(coord_start m).2.1] at lb
    rarith [lb]
  bound t ht := by
    rw [(pushes (g.lives ht)).2, phase_q, Complex.ofReal_re]
    exact (g.box ht).q_upper

lemma below (ht : 0 ≤ t) : (shot m t).M ≤ launch m := by
  unfold launch
  rw [← read_X]
  apply ge_of_tendsto (continuous_read.continuousAt.tendsto.comp g.basin.stable.tends)
  filter_upwards [eventually_ge_atTop t] with u hu
  rw [Function.comp_apply, (pushes (g.lives (ht.trans hu))).2, read_phase]
  exact g.mass_mono ht hu

theorem lower : m ≤ launch m := by
  have h := g.below (le_refl 0)
  rw [shot_zero] at h
  exact h

/-- If the shot doesn't saturate the cap even at the horizon,
nearby shots are safe with the same cap. -/
theorem slack (gap : launch m < h) : ∀ᶠ a in 𝓝 m, a ∈ Icc 0 1 → Safe h a := by
  let W := {z : Phase | readM z < h ∧ -1 < z.b.re}
  have test (x : Tri) : x.phase ∈ W ↔ x.M < h ∧ -1 < x.b := by
    simp only [W, mem_ofPred_eq, read_phase, phase_b, Complex.ofReal_re]
  have trail : ∀ᶠ z in 𝓝 (start m).phase, ∀ t, 0 ≤ t → Phase.dyn.flow z t ∈ W := by
    apply tube g.basin.stable
    · exact (isOpen_lt continuous_read continuous_const).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd.fst))
    · intro t ht
      rw [(pushes (g.lives ht)).2, test]
      exact ⟨(g.below ht).trans_lt gap, (g.inside ht).1⟩
    · exact ⟨(read_X _).trans_lt gap, by change -1 < (1 : ℝ); rarith⟩
  have c := (smooth_phase g.basin.arena).continuousAt.comp cont_start.continuousAt
  filter_upwards [c.eventually trail] with a ha hin
  refine ⟨g.subcrit, hin, fun t ht => ?_⟩
  have w : Phase.dyn.flow (start a).phase t ∈ W := ha t ht.1
  rw [(pushes ht.2).2, test] at w
  exact ⟨w.1.le, w.2.le⟩

end Safe

/-! ## Transversality via the adjoint equation

The manuscript emphasizes order propagation in the shooting
rectangle. Here we propagate the dual order on the sensitivities
of the endpoint mass; since we shoot in reverse we propagate it
*backwards*. Strict signs are obtained from the linearization at
the horizon.
-/

def grad (x : Tri) := fderiv ℝ H x
/-- Sensitivity to mass. -/
def A (x : Tri) := x.grad eM
/-- Sensitivity to *minus* the second coordinate. -/
def B (x : Tri) := -(x.grad eb)

lemma grad_at (x u : Tri) (hu : u.r = 0) : x.grad u = u.M*x.A - u.b*x.B := by
  have e : u = u.M • eM + u.b • eb := by
    unfold M b
    unfold r at hu
    apply Prod.ext _ (Prod.ext _ _) <;> simp [eM, eb, hu]
  nth_rw 1 [e]
  rw [map_add, map_smul, map_smul, A, B, smul_eq_mul, smul_eq_mul]
  rarith

namespace Basin

lemma dH (hx : x.Basin) : HasFDerivAt H x.grad x :=
  (hx.smooth.differentiableAt (by simp)).hasFDerivAt

lemma diff (hx : x.Basin) : DifferentiableAt ℝ grad x :=
  (hx.smooth.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)

lemma perp (hx : x.Basin) : x.grad x.v = 0 := by
  have l : dyn.Has x 0 := Dyn.zero hx.arena
  have dp : HasDerivAt (path x) x.v 0 := by
    have d := l.deriv
    rw [dyn.flow_zero] at d
    exact d
  have h : HasFDerivAt H x.grad (path x 0) := by
    rw [show path x 0 = x from Dyn.flow_zero ..]
    exact hx.dH
  refine (h.comp_hasDerivAt _ dp).unique ((hasDerivAt_const _ x.H).congr_of_eventuallyEq ?_)
  filter_upwards [(dyn.isOpen_life x).mem_nhds l] with _ ht using hx.first_integral ht

/-- Differentiate the perpendicularity identity. -/
lemma adjoint (hx : x.Basin) (u : Tri) :
    (fderiv ℝ grad x x.v) u = -x.grad (x.J u) := by
  have e : (fderiv ℝ grad x x.v) u = (fderiv ℝ grad x u) x.v :=
    (hx.smooth.isSymmSndFDerivAt (by simp)).eq _ _
  rw [e, ← add_eq_zero_iff_eq_neg]
  obtain ⟨c, rfl, hc⟩ := tangent x u
  have dv' := ((smooth_v hx.arena).differentiableAt (by simp)).hasFDerivAt
  have d := (hx.diff.hasFDerivAt.comp_hasDerivAt _ hc).clm_apply (dv'.comp_hasDerivAt _ hc)
  refine d.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_)
  exact (hc.continuousAt.eventually hx.near).mono (fun _ hy => hy.perp)

lemma adj_along (hx : x.Basin) (ht : dyn.Has x t) (u : Tri) :
    HasDerivAt (fun s => (path x s).grad u) (-(path x t).grad ((path x t).J u)) t := by
  have hy := hx.shift ht
  rw [← hy.adjoint]
  have d := (hy.diff.hasFDerivAt.comp_hasDerivAt t ht.deriv).clm_apply (hasDerivAt_const _ u)
  rw [map_zero, add_zero] at d
  exact d

lemma cont_A (hx : x.Basin) : ContinuousAt A x :=
  hx.diff.continuousAt.clm_apply continuousAt_const

lemma cont_B (hx : x.Basin) : ContinuousAt B x :=
  (hx.diff.continuousAt.clm_apply continuousAt_const).neg

end Basin

lemma tip_positive (hh : h ∈ Ioo 0 1) : 0 < (tip h).A ∧ 0 < (tip h).B := by
  have g := (tip_hit ⟨hh.1.le, hh.2⟩).1
  have a : (tip h).A = 1 := by
    have d : HasDerivAt tip eM h := (hasDerivAt_id' h).prodMk (hasDerivAt_const ..)
    refine (g.dH.comp_hasDerivAt _ d).unique ((hasDerivAt_id' _).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds hh] with k hk using (tip_hit ⟨hk.1.le, hk.2⟩).2
  refine ⟨by rw [a]; exact zero_lt_one, ?_⟩
  have e := g.adjoint eb
  have hc := Ioo_subset_Icc_self hh
  rw [tip_v hh.2.le, map_zero, zero_apply, grad_at _ _ (J_ratio g.arena eb rfl), a, tip_J hc] at e
  by_contra! b
  rarith [e, (box_tip hc).coop_M hh, hh.2 * b]

open OrderDual in
private lemma back {S : Set ℝ} (cl : IsClosed (Icc 0 t ∩ S)) (last : t ∈ S)
    (step : ∀ u ∈ Ioc 0 t, Icc u t ⊆ S → S ∈ 𝓝[<] u) :
    Icc 0 t ⊆ S := by
  -- Continuous induction towards the left.
  have c : IsClosed (ofDual ⁻¹' S ∩ Icc (toDual t) (toDual 0)) := by
    rw [Icc_toDual, inter_comm]
    exact cl
  have f := c.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset last (by
    intro u hu sub
    apply step (ofDual u) ⟨hu.2, hu.1⟩
    exact fun _ hv => sub ⟨hv.2, hv.1⟩)
  exact fun _ hv => f ⟨hv.2, hv.1⟩

private lemma Up.back {a b : ℝ} (h : Up (-a) (-b)) (hb : 0 < b) : 0 < a := by
  by_contra! ha
  exact hb.not_ge (neg_nonneg.mp (h.1 (neg_nonneg.mpr ha)))

private lemma cont_J (hx : x.Arena) (u : Tri) : ContinuousAt (fun y => J y u) x :=
  ((smooth_v hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const

namespace Safe

variable (g : Safe h m)
include g

-- Given nonnegative signs on the interval and strictly positive
-- signs at its end, get strict signs at the beginning.

private lemma strict (hm : 0 < m) (hs : 0 ≤ s) (st : s ≤ t)
    (last : 0 < (shot m t).A ∧ 0 < (shot m t).B)
    (mid : ∀ u ∈ Icc s t, 0 ≤ (shot m u).A ∧ 0 ≤ (shot m u).B) :
    0 < (shot m s).A ∧ 0 < (shot m s).B := by
  have l := g.lives (hs.trans st)
  constructor
  · refine (compare l hs st (fun y => -y.A) (fun y => -(J y eM).M)
      (fun _ hz => (cont_J hz eM).fst.neg) ?_).back last.1
    intro u hu lu
    have b := g.box (hs.trans hu.1)
    refine ⟨_, (g.basin.adj_along lu eM).neg, ?_⟩
    rw [grad_at _ _ (J_ratio (arena lu) eM rfl)]
    rarith [b.coop_b * (mid u hu).2]
  · refine (compare l hs st (fun y => -y.B) (fun y => -(J y eb).b)
      (fun _ hz => (cont_J hz eb).snd.fst.neg) ?_).back last.2
    intro u hu lu
    have h0 := hs.trans hu.1
    have Mlt : (shot m u).M ∈ Ioo 0 1 :=
      ⟨(g.here h0).mass.2 hm, (g.cap h0).trans_lt g.subcrit⟩
    refine ⟨_, (g.basin.adj_along lu eb).neg.neg, ?_⟩
    rw [grad_at _ _ (J_ratio (arena lu) eb rfl)]
    rarith [(g.box h0).coop_M Mlt * (mid u hu).1]

/-- Both sensitivities are strictly positive on a non-vacuum shot
at the symmetric start. -/
theorem positive (hm : 0 < m) : 0 < (start m).A ∧ 0 < (start m).B := by
  obtain ⟨k, c⟩ := g.terminal
  have lt := k.2.trans_lt g.subcrit
  have b := (tip_hit ⟨k.1, lt⟩).1
  have p := tip_positive ⟨hm.trans_le g.lower, lt⟩
  have n := (b.cont_A.eventually (lt_mem_nhds p.1)).and (b.cont_B.eventually (lt_mem_nhds p.2))
  obtain ⟨_, ⟨t, (ht : 0 ≤ t), rfl⟩, pt⟩ :=
    ((mem_closure_iff_frequently.mp c).and_eventually n).exists
  let F := fun u => ((shot m u).A, (shot m u).B)
  have cont (u) (hu : 0 ≤ u) : ContinuousAt F u :=
    let v := g.basin.shift (g.lives hu)
    (v.cont_A.prodMk_nhds v.cont_B).comp (g.lives hu).deriv.continuousAt
  rw [← shot_zero]
  apply g.strict hm le_rfl ht pt
  suffices Icc 0 t ⊆ F ⁻¹' (Ici 0 ×ˢ Ici 0) from fun _ hu => this hu
  refine back ?_ ⟨le_of_lt pt.1, le_of_lt pt.2⟩ ?_
  · exact ContinuousOn.preimage_isClosed_of_isClosed
      (fun _ hu => (cont _ hu.1).continuousWithinAt)
      isClosed_Icc (isClosed_Ici.prod isClosed_Ici)
  · intro u hu sub
    have j := g.strict hm hu.1.le hu.2 pt (fun _ hy => sub hy)
    exact nhdsWithin_le_nhds (cont u hu.1.le
      (prod_mem_nhds (Ici_mem_nhds j.1) (Ici_mem_nhds j.2)))

end Safe

/-! ## Continuous arc of symmetric solutions -/

lemma Safe.d_launch (g : Safe h m) : HasDerivAt launch (start m).A m :=
  g.basin.dH.comp_hasDerivAt _
    (show HasDerivAt start eM m from (hasDerivAt_id' m).prodMk (hasDerivAt_const ..))

-- Initial segment of safe masses.

private def segment : Set ℝ := {m | 0 ≤ m ∧ ∃ h, ∀ u ∈ Icc 0 m, Safe h u}

private lemma safe_of (hm : m ∈ segment) : ∃ h, Safe h m :=
  have ⟨h, g⟩ := hm.2
  ⟨h, g m (right_mem_Icc.mpr hm.1)⟩

-- If the cap were never attained by the terminal mass, safety
-- could be continued to the entire interval of possible starts.

private lemma spans (hh : h ∈ Ico 0 1) : ∃ m ∈ segment, launch m = h := by
  by_contra miss
  have g : Safe h 1 := by
    have cl := (safe_closed hh.2).inter (isClosed_Icc (a := 0) (b := 1))
    refine cl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      (safe_zero hh) ?_ (right_mem_Icc.mpr zero_le_one)
    intro m hm ok
    have g : Safe h m := ok (right_mem_Icc.mpr hm.1)
    have mem : m ∈ segment := ⟨hm.1, h, fun _ hu => ok hu⟩
    have gap := g.terminal.1.2.lt_of_ne (fun e => miss ⟨m, mem, e⟩)
    filter_upwards [nhdsWithin_le_nhds (g.slack gap), Ioc_mem_nhdsGT hm.2] with a ha i
    exact ha ⟨hm.1.trans i.1.le, i.2⟩
  exact hh.2.not_ge g.start_le

private lemma order : segment.OrdConnected := by
  refine ⟨fun a ha b hb x hx => ⟨ha.1.trans hx.1, ?_⟩⟩
  obtain ⟨h, g⟩ := hb.2
  exact ⟨h, fun u hu => g u ⟨hu.1, hu.2.trans hx.2⟩⟩

private lemma increasing : StrictMonoOn launch segment := by
  refine strictMonoOn_of_deriv_pos order.convex ?_ ?_
  · intro m hm
    obtain ⟨h, g⟩ := safe_of hm
    exact g.d_launch.continuousAt.continuousWithinAt
  intro m hm
  obtain ⟨h, g⟩ := safe_of (interior_subset hm)
  have p : m ∈ interior (Ici (0 : ℝ)) := interior_mono (fun _ hz => hz.1) hm
  rw [interior_Ici] at p
  rw [g.d_launch.deriv]
  exact (g.positive p).1

/-- Continuous arc of successful shots parameterized by horizon mass. -/
theorem arc : ∃ μ : ℝ → ℝ, ContinuousOn μ (Ico 0 1) ∧
    ∀ k ∈ Ico 0 1, (∃ h, Safe h (μ k)) ∧ launch (μ k) = k := by
  classical
  let f : segment → Ico (0 : ℝ) 1 := fun m => ⟨launch m, by
    obtain ⟨h, g⟩ := safe_of m.property
    exact ⟨g.terminal.1.1, g.terminal.1.2.trans_lt g.subcrit⟩⟩
  have onto (k) : ∃ m, f m = k := by
    obtain ⟨m, hm, e⟩ := spans k.property
    exact ⟨⟨m, hm⟩, Subtype.ext e⟩
  let e := StrictMono.orderIsoOfSurjective f (fun x y => increasing x.property y.property) onto
  let μ (k : ℝ) : ℝ := if hk : k ∈ Ico 0 1 then (e.symm ⟨k, hk⟩).val else 0
  refine ⟨μ, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · have h : (Ico 0 1).domRestrict μ = fun k => (e.symm k).val :=
      funext (fun k => dite_eq_left k.property)
    let := order
    rw [h]
    exact continuous_subtype_val.comp e.symm.continuous
  intro k hk
  dsimp only [μ]
  rw [dite_eq_left hk]
  exact ⟨safe_of (e.symm _).property, congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)⟩

end Tri

open Function

/-! ## Finite-rank criterion

Right precondition by a surjective linear map `S` so that `L ∘ S`
differs from the identity by an operator with range in a given
finite-dimensional space `V`. Then `L` is bijective if its range
contains `V`.
-/

private theorem criterion {E : Type*} [AddCommGroup E] [Module ℂ E]
    (V : Submodule ℂ E) (fin : FiniteDimensional ℂ V)
    (L S : E →ₗ[ℂ] E) (onto : Surjective S)
    (defect : ∀ u, L (S u) - u ∈ V) (hit : V ≤ LinearMap.range L) :
    Bijective L := by
  have back (x) (h : L (S x) ∈ V) : x ∈ V := by
    simpa using V.sub_mem h (defect x)
  let T : V →ₗ[ℂ] V := (L.comp S).restrict (fun x hx => by
    simpa using V.add_mem (defect x) hx)
  have inj : Injective T := by
    apply LinearMap.injective_iff_surjective.mpr
    intro y
    obtain ⟨z, e⟩ := hit y.property
    obtain ⟨x, rfl⟩ := onto z
    exact ⟨⟨x, back x (by rw [e]; exact y.property)⟩, Subtype.ext e⟩
  constructor
  · apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := onto z
    have xv := back x (by rw [hz]; exact V.zero_mem)
    have e : (⟨x, xv⟩ : V) = 0 := inj (by rw [map_zero]; exact Subtype.ext hz)
    have : x = 0 := congrArg Subtype.val e
    rw [this, map_zero]
  · intro x
    obtain ⟨z, hz⟩ := hit (defect x)
    exact ⟨S x - z, by rw [map_sub, hz, sub_sub_cancel]⟩

namespace Atomic

open Phase

variable {z : Phase} {a h : ℝ}

/-! ## The aiming map -/

def PairOK (z : Phase) := z.Good ∧ z.rev.Good

lemma good_near (hz : z.Good) : ∀ᶠ w in 𝓝 z, w.Good := by
  have c : Continuous (fun w : Phase => w.q.re) :=
    Complex.continuous_re.comp continuous_fst.fst
  have cl : IsOpen {w : Phase | w.q.re < 10} := isOpen_lt c continuous_const
  have n := Tri.tube hz.stable cl hz.bound (by change (0 : ℝ) < 10; rarith)
  filter_upwards [hz.stable.near, c.continuousAt.eventually (lt_mem_nhds hz.pos), n]
    with w hs hp hb using ⟨hs, hp, hb⟩

lemma pair_open : IsOpen {z | PairOK z} :=
  isOpen_iff_mem_nhds.mpr (fun z hz => (good_near hz.1).and
    ((diff_rev z).continuousAt.eventually (good_near hz.2)))

lemma diff (hz : PairOK z) : DifferentiableAt ℂ aim z :=
  (hz.1.stable.ok.diffE.prodMk (hz.2.stable.diffν.comp z (diff_rev z))).prodMk
    (((diff_b z).add ((differentiableAt_const _).mul (diff_N z))).prodMk hz.1.stable.diffν)

lemma aim_bar (hz : PairOK z) : (bar z).aim = bar z.aim := by
  refine Phase.ext hz.1.stable.ok.E_bar ?_ hz.1.stable.ν_bar ?_
  · change (bar z).mark = starRingEnd ℂ z.mark
    rw [mark, b_bar, N_bar, mark, map_add, map_mul, map_ofNat]
  · change (bar z).rev.ν = starMass z.rev.ν
    rw [← bar_rev, hz.2.stable.ν_bar]

def linear (z : Phase) := (fderiv ℂ aim z).toLinearMap

lemma curve {c : ℝ → Phase} {u : Phase} (hz : PairOK z)
    (hc : c 0 = z) (dc : HasDerivAt c u 0) :
    HasDerivAt (fun s => (c s).aim) (linear z u) 0 := by
  subst z
  have d := (((diff hz).hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt _ dc
  exact d

/-- Proposed seam, coming from the symmetric atomic shot. -/
def point (a : ℝ) := (Tri.start a).phase

lemma flip (a : ℝ) : (Tri.start a).flip = Tri.start a := by
  simp [Tri.flip, Tri.start, Tri.M, Tri.b, Tri.r]

lemma rev_point (a : ℝ) : (point a).rev = point a := by
  rw [point, ← Tri.phase_flip, flip]

lemma n_point (a : ℝ) : (point a).n = dot (a/2) := by
  rw [point, Tri.phase_n]
  simp only [Tri.plus, Tri.coord_start, add_zero, mul_one]

lemma pair (g : Tri.Safe h a) : PairOK (point a) :=
  ⟨g.good, by rw [rev_point]; exact g.good⟩

lemma mark_phase (x : Tri) : x.phase.mark = ↑(x.b + 10*(x.r*x.M)) := by
  rw [mark, Tri.phase_b, Tri.phase_N]
  push_cast
  rfl

lemma symmetric_aim (g : Tri.Safe h a) :
    (point a).aim = target (dot (Tri.launch a)) (dot (Tri.launch a)) := by
  have e : (point a).ν = dot (Tri.launch a) := g.basin.endpoint
  have z : (point a).E = 0 := Tri.phase_E g.basin.arena
  rw [aim, target, rev_point, e, z]
  have m0 : (point a).mark = 0 := by
    simp [point, mark_phase, Tri.coord_start]
  rw [m0]

/-! ## The preconditioner

On both measure factors, invert the endpoint weighting multiplier
frozen at the symmetric shot. This makes the infinite part of the
Jacobian the identity. Crucially, the finite-dimensional defect
space uses the span of the measure *at the seam*; through vacuum
this span simply drops out.
-/

def stretch (F : Disk) : Phase →ₗ[ℂ] Phase :=
  let j := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).prodMap (weight F).toLinearMap
  j.prodMap j

def undo (z : Phase) := stretch (-z.M).exp

lemma onto (z : Phase) : Surjective (undo z) :=
  fun x => ⟨stretch z.M.exp x, Phase.ext rfl rfl (weight_inverse ..) (weight_inverse ..)⟩

lemma redo (z : Phase) (u : Mass) : weight z.M.exp (weight (-z.M).exp u) = u := by
  simpa only [neg_neg] using weight_inverse (-z.M) u

def line (a : ℝ) := ℂ ∙ dot (a/2)

def pocket (a : ℝ) : Submodule ℂ Phase :=
  let W := (⊤ : Submodule ℂ ℂ).prod (line a)
  W.prod W

lemma in_pocket {u : Phase} (hm : u.m ∈ line a) (hn : u.n ∈ line a) : u ∈ pocket a :=
  ⟨⟨trivial, hm⟩, ⟨trivial, hn⟩⟩

lemma pocket_finite (a : ℝ) : FiniteDimensional ℂ (pocket a) := by
  have fin := (Module.Finite.fg_top (R := ℂ) (M := ℂ)).prod
    (show (line a).FG from Submodule.fg_span_singleton _)
  exact Module.Finite.of_fg (fin.prod fin)

-- The unfrozen part of the differentiated multiplier only contributes
-- into the line, because it multiplies a measure supported at the atom.

lemma defect_one (g : Tri.Safe h a) {c : ℝ → Phase} {u : Phase} {N w : Mass}
    (hc : c 0 = point a) (dc : HasDerivAt c u 0)
    (de : HasDerivAt (fun t => (c t).ν) N 0)
    (hw : u.n = weight (-(point a).M).exp w) :
    N - w ∈ line a := by
  have st : (c 0).Stable := hc.symm ▸ (pair g).1.stable
  obtain ⟨p, dp⟩ : ∃ p, HasDerivAt (fun t => (c t).M.exp) p 0 :=
    ⟨_, (((Disk.diff_exp _).comp _ st.diffM).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt _ dc⟩
  have dn : HasDerivAt (fun t => (c t).n) u.n 0 := d₂ (d₂ dc)
  have e := de.unique ((dapply (dclm weight dp) dn).congr_of_eventuallyEq
    ((dc.continuousAt.eventually st.near).mono (fun _ hz => Phase.Stable.ν_eq hz)))
  rw [hc, hw, redo, n_point] at e
  rw [e, add_sub_cancel_right, line, Submodule.mem_span_singleton]
  exact ⟨atom center p, by rw [Phase.dot, map_smul, weight_atom, smul_comm]⟩

lemma rev_deriv {c : ℝ → Phase} {u : Phase} (dc : HasDerivAt c u 0) :
    HasDerivAt (fun t => (c t).rev) u.rev 0 :=
  ((d₁ (d₁ dc)).prodMk (d₂ (d₂ dc))).prodMk
    ((d₁ (d₂ dc)).neg.prodMk (d₂ (d₁ dc)))

lemma defect (g : Tri.Safe h a) (x : Phase) :
    linear (point a) (undo (point a) x) - x ∈ pocket a := by
  let v := undo (point a) x
  let c (t : ℝ) := point a + t • v
  have hc : c 0 = point a := by simp [c]
  have dc : HasDerivAt c v 0 := by
    simpa [c] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (point a))
  have d := curve (pair g) hc dc
  have dm := d₂ (d₁ d)
  have dn := d₂ (d₂ d)
  refine in_pocket ?_ ?_
  · have hr : (c 0).rev = point a := by rw [hc, rev_point]
    have k := defect_one g (c := fun t => (c t).rev) (w := x.m) hr (rev_deriv dc)
      dm rfl
    exact k
  · have k := defect_one g (w := x.n) hc dc dn rfl
    exact k

/-! ## Columns of the finite block -/

def image (a : ℝ) := LinearMap.range (linear (point a))

-- Varying within atomic states on the constraint. Read off the
-- endpoint columns using the first integral from the plane analysis.

lemma column (g : Tri.Safe h a) (u : Tri) :
    let d := (Tri.start a).grad
    (((0, dot (d u.flip)), ↑(u.b + 10*(u.r*a)), dot (d u)) : Phase) ∈ image a := by
  obtain ⟨c, hc, dc⟩ := Tri.tangent (Tri.start a) u
  have dM : HasDerivAt (fun t => (c t).M) u.M 0 := d₁ dc
  have db : HasDerivAt (fun t => (c t).b) u.b 0 := d₁ (d₂ dc)
  have dr : HasDerivAt (fun t => (c t).r) u.r 0 := d₂ (d₂ dc)
  have df : HasDerivAt (fun t => (c t).flip) u.flip 0 := dM.prodMk (db.neg.prodMk dr.neg)
  have hf : (c 0).flip = Tri.start a := by rw [hc, flip]
  have b0 : (c 0).Basin := hc.symm ▸ g.basin
  have b1 : (c 0).flip.Basin := hf.symm ▸ g.basin
  have d := curve (pair g) (c := Tri.phase ∘ c) (congrArg Tri.phase hc)
    (((Tri.smooth_phase b0.arena).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ dc)
  have dn := Tri.ddot (b0.dH.comp_hasDerivAt _ dc)
  have dm := Tri.ddot (b1.dH.comp_hasDerivAt _ df)
  rw [hf] at dm
  rw [hc] at dn
  have dp := (db.fun_add ((dr.fun_mul dM).const_mul 10)).ofReal_comp
  simp only [hc, Tri.coord_start, zero_mul, add_zero] at dp
  have da := ((hasDerivAt_const _ (0 : ℂ)).prodMk dm).prodMk (dp.prodMk dn)
  refine ⟨_, d.unique (da.congr_of_eventuallyEq ?_)⟩
  filter_upwards [dc.continuousAt.eventually b0.near, df.continuousAt.eventually b1.near]
    with t h0 h1
  rw [Function.comp_apply, aim, mark_phase, Tri.phase_E h0.arena, ← Tri.phase_flip,
    h0.endpoint, h1.endpoint]
  rfl

lemma dot_zero : dot 0 = 0 := by simp [Phase.dot]
lemma dot_neg (x : ℝ) : dot (-x) = -dot x := by simp [Phase.dot]

lemma flip_odd (u : Tri) (hu : u.M = 0) : u.flip = -u :=
  Prod.ext (by change u.M = -u.M; rw [hu, neg_zero]) rfl

lemma mark_column (g : Tri.Safe h a) (w : ℂ) :
    (((0, 0), w, 0) : Phase) ∈ image a := by
  -- Vary along the flow. At the symmetric start the mark has
  -- strictly positive derivative Y + 10a.
  let x := Tri.start a
  let p := x.v.b + 10*(x.v.r*a)
  have hM : x.v.M = 0 := by
    change x.M * x.f = 0
    simp [Tri.f, x, Tri.coord_start]
  have pos : 0 < p := by
    dsimp only [p, x]
    simp only [Tri.coord_v, Tri.Y, Tri.coord_start]
    have hx := Tri.box_start g.initial
    have e : (Tri.start a).d ^ 2 ≤ 4 := by rarith [hx.upper, hx.dpos * hx.upper]
    rarith [hx.dpos, g.initial.1, g.initial.1 * e]
  have perp : x.grad x.v = 0 := g.basin.perp
  have k := column g x.v
  dsimp only at k
  change (((0, dot (x.grad x.v.flip)), (p : ℂ), dot (x.grad x.v)) : Phase) ∈ _ at k
  rw [flip_odd x.v hM, map_neg, perp, neg_zero, dot_zero] at k
  have ne : (p : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have s := (image a).smul_mem (w/p) k
  simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_zero, div_mul_cancel₀ _ ne] using s

lemma scale (g : Tri.Safe h a) (d : ℝ) (hd : 0 < a → d ≠ 0)
    {x : Mass} (hx : x ∈ line a) :
    ∃ r : ℂ, r • dot d = x := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rcases g.initial.1.eq_or_lt with e|p
  · refine ⟨0, ?_⟩
    rw [zero_smul, ← e, zero_div, dot_zero, smul_zero]
  · have n : (d : ℂ) ≠ 0 := by exact_mod_cast hd p
    exact ⟨(r*↑(a/2 : ℝ))/d, by
      rw [Phase.dot, Phase.dot, smul_smul, div_mul_cancel₀ _ n, smul_smul]⟩

-- Scale and combine the symmetric and antisymmetric columns using
-- the adjoint signs, then adjust the mark. Works also at vacuum
-- because then the target endpoint columns are simply zero.

lemma fill_zero (g : Tri.Safe h a) {l r : Mass} (hl : l ∈ line a) (hr : r ∈ line a) (p : ℂ) :
    (((0, l), p, r) : Phase) ∈ image a := by
  let d := (Tri.start a).grad
  obtain ⟨s, hs⟩ := scale g (d Tri.eM) (fun t => (g.positive t).1.ne') ((line a).add_mem hl hr)
  have nb (t : 0 < a) : d Tri.eb ≠ 0 :=
    (neg_pos.mp (g.positive t).2).ne
  obtain ⟨t, ht⟩ := scale g _ nb ((line a).sub_mem hr hl)
  have cM := column g Tri.eM
  have cb := column g Tri.eb
  have fm : Tri.eM.flip = Tri.eM := by
    simp [Tri.flip, Tri.eM, Tri.M, Tri.b, Tri.r]
  simp only [fm, Tri.coord_eM, zero_mul, mul_zero, add_zero, Complex.ofReal_zero] at cM
  simp only [flip_odd Tri.eb rfl, map_neg, dot_neg, Tri.coord_eb,
    zero_mul, mul_zero, add_zero, Complex.ofReal_one] at cb
  dsimp only [d] at hs ht
  have sum := (image a).add_mem ((image a).smul_mem s cM) ((image a).smul_mem t cb)
  simp only [Prod.smul_mk, smul_zero, smul_neg, hs, ht, Prod.mk_add_mk, zero_add] at sum
  rw [show l + r + -(r - l) = l + l by abel, show l + r + (r - l) = r + r by abel] at sum
  have both := (image a).add_mem sum (mark_column g (p + p - t • 1))
  simp only [Prod.mk_add_mk, add_zero, add_sub_cancel] at both
  apply ((image a).smul_mem_iff (show (2 : ℂ) ≠ 0 by norm_num)).mp
  simpa only [two_smul, Prod.mk_add_mk, add_zero] using both

def axis : Phase := ((1, 0), 0, 0)

/-- Derivative of the constraint residual in the q direction. -/
lemma transverse (hz : PairOK z) : (linear z axis).q = z.H (Kernel.cc z.q) - 1 := by
  let c (t : ℂ) : Phase := ((t, z.m), z.b, z.n)
  have dc : HasDerivAt c axis z.q :=
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const ..)).prodMk
      ((hasDerivAt_const ..).prodMk (hasDerivAt_const ..))
  have da := (diff hz).hasFDerivAt.comp_hasDerivAt (f := c) _ dc
  let qproj : Phase →L[ℂ] ℂ := (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.fst ..)
  have dE : HasDerivAt (fun t => (c t).E) (linear z axis).q z.q := by
    have d := qproj.hasFDerivAt.comp_hasDerivAt _ da
    exact d
  have d := z.H.hasFDerivAt.comp_hasDerivAt _ (Kernel.deriv_d hz.1.stable.ok)
  exact dE.unique ((d.const_add ((1 - z.b^2)/2 - z.b*z.N)).sub (hasDerivAt_id' _))

lemma axis_ne (g : Tri.Safe h a) : (linear (point a) axis).q ≠ 0 := by
  rw [transverse (pair g)]
  let x := Tri.start a
  change x.phase.H (Kernel.cc x.phase.q) - 1 ≠ 0
  have D := g.basin.arena
  have K := Tri.phase_D D
  have d := Tri.phase_δ D
  rw [δ, Kernel.eval_d K center_mem, div_eq_iff (Kernel.ne center_mem)] at d
  have e : center * Kernel.root x.phase.q center = ↑(3*x.d) := by
    change Kernel.root x.phase.q center = (x.d : ℂ)*center at d
    rw [d, mul_comm (x.d : ℂ), ← mul_assoc, ← pow_two, center_sq]
    push_cast
    rfl
  rw [Tri.phase_H, Phase.dot, smul_apply, smul_eq_mul,
    Kernel.eval_cc (Tri.phase_D (x := x) D) center_mem, e, ← div_eq_mul_inv, ← Complex.ofReal_div]
  have r : x.M / (3*x.d) ≠ 1 :=
    ((div_lt_one (by rarith [show 9/10 < x.d from D.2])).mpr
      (sub_pos.mp (Tri.pivot_pos D))).ne
  exact sub_ne_zero.mpr (by exact_mod_cast r)

lemma axis_in (g : Tri.Safe h a) : linear (point a) axis ∈ pocket a := by
  have u : undo (point a) axis = axis :=
    Phase.ext rfl rfl (map_zero (weight _)) (map_zero (weight _))
  have d := defect g axis
  rw [u] at d
  have c := (pocket a).add_mem d
    (show axis ∈ pocket a from in_pocket (line a).zero_mem (line a).zero_mem)
  rwa [sub_add_cancel] at c

lemma invert (g : Tri.Safe h a) : Bijective (fderiv ℂ aim (point a)) := by
  refine criterion (pocket a) (pocket_finite a) (linear (point a)) _ (onto _) (defect g) ?_
  intro y hy
  let d := linear (point a) axis
  let c := y.q / d.q
  let v := y - c • d
  have hv : v ∈ pocket a := (pocket a).sub_mem hy ((pocket a).smul_mem _ (axis_in g))
  have q0 : v.q = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (axis_ne g)).symm
  have fill := fill_zero g (l := v.m) (r := v.n) hv.1.2 hv.2.2 v.b
  rw [← q0] at fill
  have hd : d ∈ image a := ⟨_, rfl⟩
  have endgame : y - c • d + c • d ∈ image a :=
    (image a).add_mem fill ((image a).smul_mem _ hd)
  rw [sub_add_cancel] at endgame
  exact endgame

/-! ## A single inverse near the arc

To avoid patching open domains, define it everywhere as a
preimage nearest a suggested seam (arbitrary if this fails).
Locally along the arc it must agree with the local inverse.
-/

section

variable {W : Type*} [MetricSpace W] [Nonempty W] (F : W → W)

def Nearest (guess y u : W) := F u = y ∧
  ∀ w : W, F w = y → dist u guess ≤ dist w guess

def pick (g : W → W) (y : W) := Classical.epsilon (Nearest F (g y) y)

lemma pick_eq {g : W → W} {y u : W} (hu : F u = y)
    (h : ∀ w : W, F w = y → dist w (g y) ≤ dist u (g y) → w = u) :
    pick F g y = u := by
  have k : Nearest F (g y) y u := by
    refine ⟨hu, fun w hw => ?_⟩
    rcases le_total (dist u (g y)) (dist w (g y)) with e|e
    · exact e
    · rw [h w hw e]
  have p : Nearest F (g y) y (pick F g y) := Classical.epsilon_spec ⟨_, k⟩
  exact h _ p.1 (p.2 u hu)

lemma pick_local {x : W} {g f : W → W}
    (left : ∀ᶠ w in 𝓝 x, f (F w) = w)
    (right : ∀ᶠ y in 𝓝 (F x), F (f y) = y)
    (cf : Tendsto f (𝓝 (F x)) (𝓝 x))
    (cg : Tendsto g (𝓝 (F x)) (𝓝 x)) :
    pick F g =ᶠ[𝓝 (F x)] f := by
  obtain ⟨r, r0, uniq⟩ := Metric.mem_nhds_iff.mp left
  have third : 0 < r/3 := by rarith [r0]
  have n := Metric.ball_mem_nhds x third
  filter_upwards [right, cf n, cg n] with y hy (fy : dist (f y) x < _) (gy : dist (g y) x < _)
  refine pick_eq F hy (fun w hw d => ?_)
  have h : dist w x < r := by
    rarith [dist_triangle w (g y) x, d, dist_triangle (f y) x (g y), dist_comm x (g y), fy, gy]
  exact (show f (F w) = w from uniq h).symm.trans (congrArg f hw)

end

def Valid (s : Phase → Phase) (y : Phase) :=
  (PairOK (s y) ∧ (s y).aim = y) ∧ DifferentiableAt ℂ s y ∧
  (bar y = y → bar (s y) = s y)

lemma pick_valid {g : Phase → Phase} (hz : PairOK z) (hr : bar z = z)
    (hb : Bijective (fderiv ℂ aim z))
    (cg : Tendsto g (𝓝 z.aim) (𝓝 z)) :
    ∀ᶠ y in 𝓝 z.aim, Valid (pick aim g) y := by
  have sm := (Holo.smooth pair_open (fun _ h => (diff h).differentiableWithinAt)).contDiffAt
    (pair_open.mem_nhds hz)
  obtain ⟨f, df, left, right⟩ := inverse (sm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)) (by simp) hb
  have cf : Tendsto f (𝓝 z.aim) (𝓝 z) := by
    have c := df.continuousAt.tendsto
    rwa [left.self_of_nhds] at c
  have cb : Tendsto (fun y => bar (f y)) (𝓝 z.aim) (𝓝 z) := by
    have c := bar.continuous.continuousAt.tendsto.comp cf
    rwa [hr] at c
  have eq := pick_local aim left right cf cg
  filter_upwards [right, eq.eventually_nhds, cf (pair_open.mem_nhds hz), cb.eventually left,
    df.eventually (by decide)] with y hf he ok fixy dy
  have d := (dy.differentiableAt (by simp)).congr_of_eventuallyEq he
  rw [Valid, he.self_of_nhds]
  refine ⟨⟨ok, hf⟩, d, fun real => ?_⟩
  rw [aim_bar ok, hf, real] at fixy
  exact fixy.symm

def project (y : Phase) := max 0 (y.n 1).re

lemma project_arc (k : ℝ) (hk : k ∈ Ico 0 1) :
    Tendsto project (𝓝 (target (dot k) (dot k))) (𝓝[Ico 0 1] k) := by
  let y := target (dot k) (dot k)
  have d := ((diff_n y).clm_apply (differentiableAt_const (1 : Disk))).continuousAt
  have c : ContinuousAt project y :=
    continuousAt_const.max (Complex.continuous_re.continuousAt.comp d)
  have e : project y = k := by
    change max 0 ((dot k) 1).re = k
    rw [Tri.dot_one, Complex.ofReal_re, max_eq_right hk.1]
  have t := c.tendsto
  rw [e] at t
  refine tendsto_nhdsWithin_iff.mpr ⟨t, ?_⟩
  exact (t.eventually (gt_mem_nhds hk.2)).mono (fun w hw => ⟨le_max_left _ _, hw⟩)

lemma solved : Matching := by
  obtain ⟨μ, c, success⟩ := Tri.arc
  let g := point ∘ μ ∘ project
  let s := pick aim g
  let U := interior {y | Valid s y}
  have ok {y} (hy : y ∈ U) : Valid s y := by
    have j := interior_subset hy
    exact j
  refine ⟨U, s, isOpen_interior, ?_,
    fun _ hy => ⟨(ok hy).1.1.1, (ok hy).1.1.2, (ok hy).1.2⟩,
    fun _ hy => (ok hy).2.1, fun _ hy => (ok hy).2.2⟩
  intro k hk
  obtain ⟨⟨h, safe⟩, e⟩ := success k hk
  have hit : (point (μ k)).aim = target (dot k) (dot k) := by
    rw [symmetric_aim safe, e]
  rw [← hit]
  refine mem_interior_iff_mem_nhds.mpr (pick_valid (pair safe) (Tri.bar _) (invert safe) ?_)
  have cp : ContinuousAt point (μ k) :=
    (Tri.smooth_phase safe.basin.arena).continuousAt.comp Tri.cont_start.continuousAt
  rw [hit]
  exact cp.tendsto.comp ((c k hk).tendsto.comp (project_arc k hk))

end Atomic

/-- Inversion of the matching map near the symmetric shooting arc. -/
public theorem makeMatching : Matching := Atomic.solved

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Shooter.makeMatching

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter
