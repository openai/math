module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.Price

/-!
# Calibration

First we work pointwise on the cone. We then combine with the angular length
calibration and show rigidity at zero spin.

Complete a square to compare the cone with the radial price and angular speed.
The identity has the form

`g = -F * surplus + (S * x - a * L)^2 + a^2 * remainder`,

where `x` is angular speed deviation from the zero-spin profile. Along the
model semicircle at zero spin, `F > 0` and the remainder vanishes. This gives
both a lower bound to second order and a matching upper test (with `x` suitably
controlled to first order).

See `State.basic` (zero spin), `State.lower` and `State.upper`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split

open scoped SmoothBranching.RealArith

set_option autoImplicit false

@[expose] public noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

/-- Point, velocity and parameters. -/
structure State where
  a : ℝ
  e : E
  w : ℝ
  n : E
  dt : ℝ
  dw : ℝ
  dn : E

def Trip.state (c : Trip) (a : ℝ) (e : E) (s : ℝ) : State :=
  ⟨a, e, c.w s, c.n s, c.dt s, c.dw s, c.dn s⟩

namespace State
open scoped SmoothBranching.RealLinear

variable (s : State)

/-- Rate of retarded time. -/
def u : ℝ := s.dt + s.dw

def m : ℝ := -s.dw

structure Good : Prop where
  radial : 0 ≤ s.w
  axis : s.e ⬝ᵥ s.e = 1
  angle : s.n ⬝ᵥ s.n = 1

variable [Orbit]
open Orbit (b k)

def g : ℝ := form G (s.a • s.e) s.w s.n s.dt s.dw s.dn

def surplus (r : Circle) : ℝ :=
  s.dt - r.price s.a s.w * s.dw - r.impact s.a * mag s.dn

def x : ℝ := mag s.dn - s.m * T s.w

/-- The velocity of the reference trip, up to positive factor. -/
structure Model (r : Circle) : Prop where
  radial : 0 ≤ s.w
  out : 0 < s.m
  spin : s.a = 0
  axis : s.e = r.e
  angle : s.n = r.point s.w
  time : s.u = s.m * U s.w
  vel : s.dn = (s.m * T s.w) • r.dir s.w

lemma Model.forward {s : State} {r : Circle} (h : s.Model r) : 0 < s.dt := by
  have eq := h.time
  have pos := h.out
  unfold u m at *
  rarith [eq, pos, pos * U_pos s.w]

/-! ## Expanding the metric -/

private def A : E := s.a • s.e
private def R : E := s.e ⨯₃ s.n
private def q : ℝ := 1 + s.w^2 * (s.A ⬝ᵥ s.n)^2
private def N : E := s.dn - (G s.w * s.dw) • (s.A ⨯₃ s.n)
private def Z : ℝ := s.R ⬝ᵥ s.N

omit [Orbit] in
private lemma q_pos : 0 < s.q :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (sq_nonneg _))

omit [Orbit] in
private lemma q_eq : s.q = 1 + s.a^2 * s.w^2 * (s.e ⬝ᵥ s.n)^2 := by
  rw [q, A, smul_dot]; rarith

omit [Orbit] in
private lemma A_cross : (s.A ⨯₃ s.n) = s.a • s.R := by
  rw [A, LinearMap.map_smul]
  rfl

omit [Orbit] in
private lemma delta_sq (N r : E) (w t q : ℝ) (hq : q ≠ 0) :
    let d := N - (w^2 / q * t) • r
    q * (d ⬝ᵥ d) =
      q * (N ⬝ᵥ N) - 2*w^2*t*(r ⬝ᵥ N) + w^4/q*t^2*(r ⬝ᵥ r) := by
  dsimp only
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dot, smul_dot,
    dot_smul, dot_smul, dotProduct_comm N r]
  rarith [mul_inv_cancel₀ hq * (w^2*t*(r ⬝ᵥ N)),
    mul_inv_cancel₀ hq * (w^4/q*t^2*(r ⬝ᵥ r))]

private lemma expand₁ (h : s.Good) :
    s.g =
      -s.w^2 * (s.u^2 - (s.a*s.Z)^2) + 2*s.w^3/s.q * (s.u-s.a*s.Z)^2
      + 2*(s.u-s.a*s.Z)*s.dw + s.q * (s.N ⬝ᵥ s.N) := by
  let r := s.A ⨯₃ s.n
  let f := s.w^2 * (1 - 2*s.w + s.w^2*(s.A ⬝ᵥ s.A)) / s.q
  have hz : r ⬝ᵥ s.N = s.a*s.Z := by
    unfold r
    rw [A_cross, smul_dot]; rfl
  have coef : f - s.w^4/s.q * (r ⬝ᵥ r) = s.w^2 - 2*s.w^3/s.q := by
    unfold f r
    rw [cross_sq, h.angle]
    have hq := mul_inv_cancel₀ s.q_pos.ne'
    unfold q at hq ⊢
    rarith [hq * (s.w^2)]
  have raw : s.g =
      let t := s.u - (r ⬝ᵥ s.N)
      let d := s.N - (s.w^2/s.q*t) • r
      (-f)*t^2 + 2*t*s.dw + s.q * (d ⬝ᵥ d) := rfl
  dsimp only at raw
  rw [raw, delta_sq _ _ _ _ _ s.q_pos.ne', hz]
  rarith [coef * ((s.u-s.a*s.Z)^2)]

private lemma N_sq :
    s.N ⬝ᵥ s.N = (mag s.dn)^2 + 2*s.a*s.m*G s.w*s.Z -
      (s.a*s.m*G s.w)^2 * (s.R ⬝ᵥ s.R) := by
  rw [Z, N, A_cross, mag_sq]
  simp only [dotProduct_sub, sub_dotProduct, smul_dot, dot_smul]
  rw [dotProduct_comm s.dn s.R]
  unfold m
  rarith

private def D : ℝ :=
  (s.w^2 + 2*s.w^3)*s.Z^2 +
  s.w^2*(s.e ⬝ᵥ s.n)^2 * (s.N ⬝ᵥ s.N - 2*s.w^3/s.q * (s.u-s.a*s.Z)^2) -
  (s.m*G s.w)^2 * (s.R ⬝ᵥ s.R)

private lemma expand (h : s.Good) :
    s.g =
      -B s.w * s.u^2 - 2*s.u*s.m + (mag s.dn)^2 -
      4*s.a*s.Z*s.w^3 * (s.u - s.m*U s.w) + s.a^2*s.D := by
  rw [s.expand₁ h, show s.dw = -s.m by unfold m; rarith]
  unfold D B
  have gauge : 1 + G s.w = 2*s.w^3 * U s.w := by unfold G; rarith
  rarith [s.q_eq * (s.N ⬝ᵥ s.N - 2*s.w^3/s.q*(s.u-s.a*s.Z)^2),
    mul_inv_cancel₀ s.q_pos.ne' * (2*s.w^3*(s.u-s.a*s.Z)^2),
    s.N_sq, gauge * (s.a*s.Z*s.m)]

/-- The basic Schwarzschild calibration and equality case. -/
lemma basic (h : s.Good) (spin : s.a = 0) (fwd : 0 < s.dt)
    (causal : s.g ≤ 0) (r : Circle) :
    0 ≤ s.surplus r ∧ (s.surplus r = 0 →
      0 < s.m ∧ s.u = s.m * U s.w ∧ mag s.dn = s.m * T s.w) := by
  have f : 0 < s.u + s.m := by unfold u m; rarith [fwd]
  have g : -B s.w * s.u^2 - 2*s.u*s.m + (mag s.dn)^2 ≤ 0 := by
    rw [s.expand h, spin] at causal
    rarith [causal]
  have cost : s.surplus r = s.u - b * mag s.dn + s.m * H s.w := by
    rw [surplus, spin, Circle.impact_zero, Circle.price_zero]
    unfold u m
    rarith

  rcases lt_trichotomy s.u 0 with n | z | p
  · have w : -1/10 ≤ s.w := by rarith [h.radial]
    exfalso
    rarith [g, n * f, B_le w * sq_nonneg s.u, sq_nonneg s.u, sq_nonneg (mag s.dn)]
  · rw [z] at f g cost
    have mp : 0 < s.m := by rarith [f]
    have t : mag s.dn = 0 := sq_eq_zero_iff.mp (by rarith [g, sq_nonneg (mag s.dn)])
    rw [t] at cost
    have hp : 0 < s.surplus r := by rarith [cost, mp * H_pos s.w]
    exact ⟨hp.le, fun hh => (hp.ne' hh).elim⟩
  have Hpos := H_pos s.w
  have gap : (H s.w * mag s.dn - b*s.u)^2 ≤
      2 * H s.w * s.u * s.surplus r := by
    rw [cost]
    rarith [g * sq_nonneg (H s.w), H_one_S s.w * (s.u^2),
      BH h.radial * (H s.w * s.u^2)]
  refine ⟨?_, fun z => ?_⟩
  · exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans gap) (by positivity)

  rw [z, mul_zero] at gap
  rw [z] at cost
  have sq := sq_eq_zero_iff.mp (le_antisymm gap (sq_nonneg _))
  have eq : s.u * S s.w = s.m * H s.w := by
    apply mul_right_cancel₀ Hpos.ne'
    rarith [cost * H s.w, sq * b, H_one_S s.w * s.u]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! n
    rarith [eq, p * S_pos s.w, n * Hpos]
  · apply mul_right_cancel₀ (S_pos s.w).ne'
    rarith [eq, US s.w * s.m]
  · apply mul_right_cancel₀ Hpos.ne'
    rarith [sq, eq * T s.w, TS s.w * s.u]

/-! ## The square identity -/

private def y : ℝ := s.u - s.m * U s.w

private def F : ℝ :=
  2*s.m*(1 + B s.w * U s.w) +
  B s.w * (s.y + b*s.x) + 4*s.a*s.Z*s.w^3

private def L (r : Circle) : ℝ :=
  (s.F * r.delta + 4*s.Z*s.w^3*b) / (2 * S s.w)

private lemma L_eq (r : Circle) :
    s.L r * (2 * S s.w) = s.F * r.delta + 4*s.Z*s.w^3*b :=
  div_mul_cancel₀ _ (by rlinear [S_pos s.w])

private def remainder (r : Circle) : ℝ :=
  s.D - s.L r ^ 2 + s.F * s.m * r.second s.w

private lemma square (r : Circle) (h : s.Good) :
    s.g =
      -s.F * s.surplus r +
      (S s.w * s.x - s.a * s.L r)^2 + s.a^2 * s.remainder r := by
  have t : T s.w = b * (1 + B s.w * U s.w) := by
    apply mul_right_cancel₀ (S_pos s.w).ne'
    rarith [TS s.w, BU h.radial * b]
  have step : s.g =
      -s.F * (s.y - b*s.x) + (S s.w * s.x)^2 -
      4*s.a*s.Z*s.w^3*b*s.x + s.a^2*s.D := by
    have x : mag s.dn = s.x + s.m*T s.w := by unfold x; rarith
    have y : s.u = s.y + s.m*U s.w := by unfold y; rarith
    rw [s.expand h, x, y, F]
    rarith [t * (s.m*s.x), S_sq h.radial * (s.x^2), T_sq h.radial * (s.m^2)]
  have cost : s.surplus r =
      s.y - (b + s.a*r.delta)*s.x + s.a^2*s.m*r.second s.w := by
    unfold surplus Circle.price Circle.impact x y u m
    rarith [bT s.w * s.dw]
  rw [step, cost, remainder]
  rarith [s.L_eq r * (s.a*s.x)]

/-! ## Coefficients at model states -/

namespace Model

variable {s : State} {r : Circle}

private lemma speed (h : s.Model r) : mag s.dn = s.m * T s.w := by
  rw [h.vel]
  exact mag_of_unit (r.point_dir s.w).vv (mul_pos h.out (T_pos _)).le

private lemma F_val (h : s.Model r) : S s.w * s.F = 2*s.m := by
  rw [F, x, y, h.speed, h.time, h.spin]
  rarith [BU h.radial * s.m]

private lemma pos (h : s.Model r) : 0 < s.F := by
  by_contra! n
  rarith [h.out, h.F_val, S_pos s.w * n]

private lemma N_val (h : s.Model r) : s.N = s.dn := by
  rw [N, A_cross, h.spin, zero_smul, smul_zero, sub_zero]

private lemma Z_val (h : s.Model r) : S s.w * s.Z = s.m * r.ell := by
  rw [Z, h.N_val, R, h.vel, h.axis, h.angle, dot_smul, r.ell_here s.w]
  rarith [TS s.w * (s.m * ((r.e ⨯₃ r.point s.w) ⬝ᵥ r.dir s.w))]

private lemma L_val (h : s.Model r) :
    s.L r = S s.w * (s.m * (r.ell * W s.w)) := by
  have l := s.L_eq r
  rw [Circle.delta] at l
  apply mul_right_cancel₀ (pow_pos (S_pos s.w) 2).ne'
  rarith [l * S s.w, h.F_val * (k*r.ell), h.Z_val * (s.w^3*b),
    W_S s.w * (s.m*r.ell)]

private lemma gauge_sq {w : ℝ} (hw : 0 ≤ w) :
    S w ^ 2 * (G w ^ 2 + w^2 * (T w ^ 2 - 2*w^3 * U w ^ 2)) = 1 := by
  rw [G, T_sq hw]
  have h := congrArg (· ^ 2) (BU hw)
  unfold B at *
  rarith [h]

private lemma D_val (h : s.Model r) :
    S s.w ^ 2 * s.D =
      s.m^2 * ((s.w^2 + 2*s.w^3) * r.ell^2 +
        (r.e ⬝ᵥ r.point s.w)^2 - (S s.w * G s.w)^2) := by
  have q₀ : s.q = 1 := by rw [s.q_eq, h.spin]; rarith
  have nz : s.R ⬝ᵥ s.R = 1 - (r.e ⬝ᵥ r.point s.w)^2 := by
    rw [R, h.axis, h.angle, cross_sq, r.axis, (r.point_dir s.w).pp, one_mul]
  rw [D, h.spin, q₀, h.axis, h.angle, h.time, h.N_val, nz, ← mag_sq, h.speed]
  rarith [congrArg (· ^ 2) h.Z_val * (s.w^2 + 2*s.w^3),
    gauge_sq h.radial * (s.m^2 * (r.e ⬝ᵥ r.point s.w)^2)]

private lemma remainder_zero (h : s.Model r) : s.remainder r = 0 := by
  rw [remainder, h.L_val]
  apply mul_left_cancel₀ (pow_pos (S_pos s.w) 2).ne'
  rarith [h.D_val, h.F_val * (S s.w * s.m * r.second s.w),
    r.second_identity h.radial * (s.m^2)]

end Model

/-! ## Limits -/

structure Converges {ι : Type} (l : Filter ι) (v : ι → State) (s : State) : Prop where
  a : Conv l (fun i => (v i).a) s.a
  e : Conv l (fun i => (v i).e) s.e
  w : Conv l (fun i => (v i).w) s.w
  n : Conv l (fun i => (v i).n) s.n
  dt : Conv l (fun i => (v i).dt) s.dt
  dw : Conv l (fun i => (v i).dw) s.dw
  dn : Conv l (fun i => (v i).dn) s.dn

variable {ι : Type} {l : Filter ι} {v : ι → State} {s : State}

namespace Converges

variable (h : Converges l v s)
include h

omit [Orbit] in
private lemma lim_u : Conv l (fun i => (v i).u) s.u := h.dt.add h.dw

omit [Orbit] in
private lemma lim_m : Conv l (fun i => (v i).m) s.m := h.dw.neg

omit [Orbit] in
private lemma lim_A : Conv l (fun i => (v i).A) s.A := h.a.smul h.e

omit [Orbit] in
private lemma lim_R : Conv l (fun i => (v i).R) s.R := lim_cross h.e h.n

omit [Orbit] in
private lemma lim_q : Conv l (fun i => (v i).q) s.q :=
  ((h.w.pow 2).mul ((lim_dot h.lim_A h.n).pow 2)).const_add _

private lemma lim_N : Conv l (fun i => (v i).N) s.N :=
  h.dn.sub (((h.w.post G_cont).mul h.dw).smul (lim_cross h.lim_A h.n))

private lemma lim_Z : Conv l (fun i => (v i).Z) s.Z :=
  lim_dot h.lim_R h.lim_N

lemma lim_g : Conv l (fun i => (v i).g) s.g := by
  have R := lim_cross h.lim_A h.n
  have f :=
    ((h.w.pow 2).mul (((h.w.const_mul 2).const_sub 1).add
      ((h.w.pow 2).mul (lim_dot h.lim_A h.lim_A)))).div h.lim_q s.q_pos.ne'
  have θ := h.lim_u.sub (lim_dot R h.lim_N)
  have d := h.lim_N.sub ((((h.w.pow 2).div h.lim_q s.q_pos.ne').mul θ).smul R)
  exact ((f.neg.mul (θ.pow 2)).add ((θ.const_mul 2).mul h.dw)).add
    (h.lim_q.mul (lim_dot d d))

private lemma lim_D : Conv l (fun i => (v i).D) s.D := by
  have t := (h.w.pow 3).const_mul 2
  have a := ((h.w.pow 2).add t).mul (h.lim_Z.pow 2)
  have d := (lim_dot h.lim_N h.lim_N).sub ((t.div h.lim_q s.q_pos.ne').mul
    ((h.lim_u.sub (h.a.mul h.lim_Z)).pow 2))
  have b := ((h.w.pow 2).mul ((lim_dot h.e h.n).pow 2)).mul d
  exact (a.add b).sub (((h.lim_m.mul (h.w.post G_cont)).pow 2).mul (lim_dot h.lim_R h.lim_R))

private lemma lim_F : Conv l (fun i => (v i).F) s.F := by
  have x : Conv l (fun i => (v i).x) s.x :=
    (lim_mag h.dn).sub (h.lim_m.mul (h.w.post T_cont))
  have y : Conv l (fun i => (v i).y) s.y :=
    h.lim_u.sub (h.lim_m.mul (h.w.post U_cont))
  have p := h.w.post B_cont
  have t := (h.lim_m.const_mul 2).mul ((p.mul (h.w.post U_cont)).const_add 1)
  exact (t.add (p.mul (y.add (x.const_mul b)))).add
    (((h.a.const_mul 4).mul h.lim_Z).mul (h.w.pow 3))

private lemma lim_L (r : Circle) : Conv l (fun i => (v i).L r) (s.L r) :=
  ((h.lim_F.mul_const _).add (((h.lim_Z.const_mul _).mul (h.w.pow 3)).mul_const _)).div
    ((h.w.post S_cont).const_mul 2) (by rlinear [S_pos s.w])

private lemma lim_rem (r : Circle) :
    Conv l (fun i => (v i).remainder r) (s.remainder r) :=
  (h.lim_D.sub ((h.lim_L r).pow 2)).add
    ((h.lim_F.mul h.lim_m).mul (h.w.post r.second_cont))

end Converges

variable {r : Circle} {ε : ℝ}

/-- Lower calibration with second-order slack. -/
lemma lower (h : Converges l v s) (model : s.Model r) (he : 0 < ε) :
    ∀ᶠ i in l, (v i).Good → (v i).g ≤ 0 →
      0 ≤ (v i).surplus r + ε * (v i).a ^ 2 := by
  have p : 0 < s.remainder r + s.F * ε := by
    rw [model.remainder_zero, zero_add]
    exact mul_pos model.pos he
  filter_upwards [h.lim_F.eventually (lt_mem_nhds model.pos),
    ((h.lim_rem r).add (h.lim_F.mul_const ε)).eventually (lt_mem_nhds p)]
    with i f slack good causal
  change 0 < (v i).remainder r + (v i).F * ε at slack
  rw [(v i).square r good] at causal
  apply nonneg_of_mul_nonneg_right _ (show 0 < (v i).F from f)
  rarith [causal, slack * sq_nonneg (v i).a,
    sq_nonneg (S (v i).w * (v i).x - (v i).a * (v i).L r)]

/-- Timelike upper test. -/
lemma upper (h : Converges l v s) (model : s.Model r) (he : 0 < ε)
    {ξ : ι → ℝ} (hξ : Conv l ξ (s.m * (r.ell * W s.w))) :
    ∀ᶠ i in l, (v i).Good → (v i).a ≠ 0 →
      (v i).x = (v i).a * ξ i →
      (v i).surplus r = ε * (v i).a ^ 2 →
      0 < (v i).dt ∧ (v i).g < 0 := by
  have gap : Conv l (fun i => S (v i).w * ξ i - (v i).L r) 0 := by
    rw [show 0 = S s.w * (s.m * (r.ell * W s.w)) - s.L r by rw [model.L_val, sub_self]]
    exact ((h.w.post S_cont).mul hξ).sub (h.lim_L r)
  have p : 0^2 + s.remainder r < s.F * ε := by rarith [model.pos * he, model.remainder_zero]
  filter_upwards [h.dt.eventually (lt_mem_nhds model.forward),
    ((gap.pow 2).add (h.lim_rem r)).eventually_lt (h.lim_F.mul_const ε) p]
    with i f slack good ha hx cost
  refine ⟨f, ?_⟩
  rw [(v i).square r good, hx, cost]
  rarith [slack * sq_pos_of_ne_zero ha]

end State

end

/-!
# Calibration along trips

Combine metric and angular calibrations in an available-length account:
an upper bound on cost now bounds the available length. Rigidity for
zero spin forces the whole semicircle model.
-/

@[expose] public noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

namespace Trip

variable [Orbit]

lemma available {c : Trip} {a ε : ℝ} {e p z : E} {r : Circle}
    (g : c.Good a p z)
    (pos : 0 < r.impact a)
    (paid : ∀ s ∈ seg, 0 ≤ (c.state a e s).surplus r + ε*a^2) :
    ∃ L dL, Course c.n c.dn L dL ∧
      (∀ s, (dL s - mag (c.dn s)) * r.impact a =
        (c.state a e s).surplus r + ε*a^2) ∧
      ∀ β, c.cost + ε*a^2 = baseline a - a^2 * r.gain a β +
        r.impact a * (L 1 - (π - a^2*β)) := by
  let L (s : ℝ) :=
    (c.t s - c.t 0 + r.bank a (horizon a) - r.bank a (c.w s) + ε*a^2*s) / r.impact a
  let dL (s : ℝ) :=
    (c.dt s - r.price a (c.w s)*c.dw s + ε*a^2) / r.impact a
  have der (s : ℝ) (hs : s ∈ seg) : HasDerivWithinAt L (dL s) seg s :=
    let t := ((g.hasT s hs).sub_const (c.t 0)).add_const (r.bank a (horizon a))
    let w := (r.bank_deriv a _).comp_hasDerivWithinAt _ (g.hasW s hs)
    let u := ((hasDerivAt_id' s).const_mul (ε*a^2)).congr_deriv (mul_one _)
    ((t.fun_sub w).fun_add u.hasDerivWithinAt).div_const _
  have eq (s : ℝ) : (dL s - mag (c.dn s)) * r.impact a =
      (c.state a e s).surplus r + ε*a^2 := by
    dsimp only [dL, State.surplus, state]
    rw [sub_mul, div_mul_cancel₀ _ pos.ne']
    rarith
  have course : Course c.n c.dn L dL := by
    refine ⟨g.unit, g.hasN, der, ?_, fun s hs => ?_⟩
    · unfold L
      rw [g.sourceW]
      rarith
    · have h := paid s hs
      rw [← eq] at h
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h pos)
  refine ⟨L, dL, course, eq, fun β => ?_⟩
  unfold cost L
  rw [g.targetW, r.bank_zero, ← r.budget, mul_sub (r.impact a) (_ / _) _,
    mul_div_cancel₀ _ pos.ne']
  rarith

omit [Orbit] in
lemma Good.state_good {c : Trip} {a : ℝ} {e p z : E}
    (g : c.Good a p z) (he : e ⬝ᵥ e = 1) (s : ℝ) (hs : s ∈ seg) :
    (c.state a e s).Good :=
  ⟨(g.slab s hs).1, he, g.unit s hs⟩

lemma rigidity {c : Trip} {r : Circle}
    (g : c.Good 0 r.p (-r.p))
    (cheap : c.cost ≤ baseline 0)
    (causal : ∀ s ∈ seg, (c.state 0 r.e s).g ≤ 0) :
    ∃ q : Circle, q.e = r.e ∧ q.p = r.p ∧
      ∀ s ∈ seg, (c.state 0 r.e s).Model q := by
  have pay (s : ℝ) (hs : s ∈ seg) :=
    (c.state 0 r.e s).basic (g.state_good r.axis s hs) rfl (g.forward s hs) (causal s hs) r
  have pos : 0 < r.impact 0 := r.impact_zero.symm ▸ b_pos
  obtain ⟨L, dL, course, eq, budget⟩ := available (ε := 0) (e := r.e) g pos fun s hs =>
    add_nonneg (pay s hs).1 (by rarith)
  have short : L 1 ≤ π := by
    by_contra! h
    rarith [budget 0, cheap, pos * h]
  obtain ⟨full, v, o, geo⟩ := course.semicircle g.sourceN g.targetN short

  have sat (s : ℝ) (hs : s ∈ seg) := (pay s hs).2 (by
    have h := eq s
    rw [(geo s hs).2.2] at h
    rarith [h])
  have rate (s : ℝ) (hs : s ∈ seg) : dL s = (-c.dw s)*T (c.w s) :=
    (geo s hs).2.2.symm.trans (sat s hs).2.2
  have mono := mono_seg
    (fun s hs => (course.hasL s hs).fun_sub
      ((phase_deriv _).comp_hasDerivWithinAt _ (g.hasW s hs)))
    (fun s hs => by rarith [rate s hs])

  refine ⟨⟨r.e, r.p, v, r.axis, o⟩, rfl, rfl, fun s hs => ?_⟩
  have ang : L s = phase (c.w s) := by
    have lo : L 0 - phase (c.w 0) ≤ L s - phase (c.w s) :=
      mono seg_zero hs hs.1
    have hi : L s - phase (c.w s) ≤ L 1 - phase (c.w 1) :=
      mono hs seg_one hs.2
    rw [course.start, g.sourceW, horizon_zero, phase_half] at lo
    rw [full, g.targetW, phase_zero] at hi
    rarith [lo, hi]
  have arcEq := geo s hs
  rw [ang, rate s hs] at arcEq
  exact ⟨(g.slab s hs).1, (sat s hs).1, rfl, rfl,
    arcEq.1, (sat s hs).2.1, arcEq.2.1⟩

end Trip

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split
