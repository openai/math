module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.ChargingGeometryRay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.Analysis.AsymptoticField.Tropical.NormRules

import OAI.Analysis.AsymptoticField.NI
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging.Stave

variable {R : Type} [CommRing R]

/-! ## Equations -/

/-- An operator with the Leibniz rule. -/
structure Op (R : Type) [CommRing R] where
  run : R → R
  add (x y) : run (x + y) = run x + run y
  mul (x y) : run (x * y) = run x * y + x * run y

instance : CoeFun (Op R) (fun _ => R → R) := ⟨Op.run⟩

namespace Op

variable (D : Op R)

theorem sub (x y) : D (x - y) = D x - D y := by
  rw [eq_sub_iff_add_eq, ← add, sub_add_cancel]

theorem zero : D 0 = 0 := by simpa using D.sub 1 1

theorem neg (x) : D (-x) = -D x := by simpa [D.zero] using D.sub 0 x

theorem one : D 1 = 0 := by simpa using (D.mul 1 1).symm

theorem half {h : R} (hh : h + h = 1) : D h = 0 := by
  have e : D h + D h = 0 := by rw [← add, hh, D.one]
  rw [← one_mul (D h), ← hh, add_mul, ← mul_add, e, mul_zero]

theorem square {h : R} (hh : h + h = 1) (x) :
    D (h * x ^ 2) = x * D x := by
  rw [sq, mul, half D hh, zero_mul, zero_add, mul, mul_comm (D x) x,
    mul_add, ← add_mul, hh, one_mul]

end Op

/-- Time, longitude, transverse partials; arclength derivative; fields. -/
structure Score (R : Type) [CommRing R] where
  T : Op R
  Z : Op R
  Q : Op R
  S : Op R
  g : R
  gi : R
  m : R
  /-- Square root and reciprocal square root. -/
  k : R
  ki : R
  /-- 1/2. -/
  h : R
  /-- Momentum. -/
  u : R
  /-- Hamiltonian coefficients. -/
  B : R
  I : R
  /-- Transverse wind. -/
  w : R
  half : h + h = 1
  tz (f) : T (Z f) = Z (T f)
  tq (f) : T (Q f) = Q (T f)
  zq (f) : Z (Q f) = Q (Z f)
  sz (f) : S f = gi * Z f
  qs (f) : Q (S f) = S (Q f)
  gg : g * gi = 1
  time : T g = m * g
  qg : Q g = 0
  qm : Q m = 0
  kk : k * ki = 1
  mom : T u + m * u + S (h * (k ^ 2 * u ^ 2) + B * u + I) + w * Q u = 0

namespace Score

variable (s : Score R)

def b : R := s.ki * s.B
def phi : R := s.I - s.h * s.b ^ 2
def l : R := s.g * s.ki
def tau : R := s.ki * s.T s.k
def r : R := s.m - s.tau
def p : R := s.k * s.u + s.b
def v : R := s.gi * (s.k * s.p)
def shift : R := s.w * (s.Q s.k * s.u + s.Q s.b)
def force : R := s.r * s.b + s.T s.b - s.k * s.S s.phi + s.shift

/-- Material derivative. -/
def ride (f : R) : R := s.T f + s.v * s.Z f + s.w * s.Q f

theorem zs (f) : s.Z f = s.g * s.S f := by
  rw [s.sz, ← mul_assoc, s.gg, one_mul]

theorem kb : s.k * s.b = s.B := by rw [b, ← mul_assoc, s.kk, one_mul]

theorem speed : s.k * s.p = s.k ^ 2 * s.u + s.B := by
  rw [p, mul_add, s.kb, ← mul_assoc, sq]

theorem flux :
    s.h * (s.k ^ 2 * s.u ^ 2) + s.B * s.u + s.I = s.h * s.p ^ 2 + s.phi := by
  rw [p, phi, ← s.kb]
  linear_combination -(s.k * s.u * s.b) * s.half

theorem ki_deriv (D : Op R) :
    D s.ki = -(s.ki * (D s.k * s.ki)) := by
  have e := D.mul s.k s.ki
  rw [s.kk, D.one] at e
  linear_combination -(D s.ki) * s.kk - s.ki * e

/-- The adjusted strain. -/
theorem tl : s.T s.l = s.r * s.l := by
  rw [l, s.T.mul, s.time, s.ki_deriv, r, tau]
  ring

theorem gv : s.g * s.v = s.k * s.p := by
  rw [v, ← mul_assoc, s.gg, one_mul]

theorem lv : s.l * s.v = s.p := by
  rw [l, mul_comm s.g, mul_assoc, s.gv, ← mul_assoc, mul_comm s.ki s.k, s.kk, one_mul]

theorem rd (f) : s.ride f = s.T f + s.k * (s.p * s.S f) + s.w * s.Q f := by
  rw [ride, v, s.sz]
  ring

theorem dp (D : Op R) : D s.p = D s.k * s.u + s.k * D s.u + D s.b := by
  rw [p, D.add, D.mul]

/-- Jacobi-friendly form of the momentum equation. -/
theorem ride_p : s.ride s.p = s.force - s.r * s.p := by
  have e := s.mom
  rw [s.flux, s.S.add, s.S.square s.half] at e
  rw [s.rd, s.dp s.T, s.dp s.Q, force, shift]
  conv_rhs => rhs; rw [p]
  rw [r, tau]
  linear_combination s.k * e - (s.T s.k * s.u) * s.kk

private theorem ride_cross (D : Op R) (f)
    (t : D (s.T f) = s.T (D f)) (z : D (s.Z f) = s.Z (D f))
    (q : D (s.Q f) = s.Q (D f)) :
    D (s.ride f) = s.ride (D f) + D s.v * s.Z f + D s.w * s.Q f := by
  rw [ride, ride, D.add, D.add, D.mul, D.mul, t, z, q]
  abel

end Score

open Analysis.AsymptoticField

variable [Scale]

/-! ## Bounds on Jacobi coefficients -/

/-- Pointwise evaluation bound over a region. -/
def Small (L : Set (R →+* 𝓡)) (f : R) (A : ℝ) :=
  ∀ ⦃e⦄, e ∈ L → ‖e f‖ ≤ A

abbrev fine := scalePowerNorm (-0.84)
abbrev dust := scalePowerNorm (-70)

/-- Budget over the region. -/
structure Budget (s : Score R) (L : Set (R →+* 𝓡)) : Prop where
  g : Small L s.g (scalePowerNorm 3)
  g1 {e} : e ∈ L → 1 ≤ ‖e s.g‖
  m : Small L s.m 1
  k : Small L (s.k - 1) fine
  u : Small L s.u (scalePowerNorm 2)
  w : Small L s.w (scalePowerNorm 20)
  B : Small L s.B fine
  I : Small L s.I fine
  qk2 : Small L (s.Q (s.k ^ 2)) dust
  qB : Small L (s.Q s.B) dust
  qI : Small L (s.Q s.I) dust
  steep {e} : e ∈ L → scalePowerNorm (-10) ≤ ‖e (s.Q s.u)‖
  t {f A} : Small L f A → Small L (s.T f) A
  x {f A} : Small L f A → Small L (s.S f) A
  q {f A} : Small L f A → Small L (s.Q f) (A * scalePowerNorm 1)

namespace Budget
variable {s : Score R} {L : Set (R →+* 𝓡)} {e : R →+* 𝓡}

variable (h : Budget s L)
include h

theorem gi (m : e ∈ L) : ‖e s.gi‖ ≤ 1 := by
  have k := congrArg e s.gg
  rw [e.map_mul, e.map_one] at k
  trop [congrArg norm k, h.g1 m]

theorem diff (m : e ∈ L) : ‖e s.k - 1‖ ≤ fine := by
  simpa only [e.map_sub, e.map_one] using h.k m

theorem unit (m : e ∈ L) : ‖e s.k‖ = 1 := by
  trop [h.diff m]

theorem ki (m : e ∈ L) : ‖e s.ki‖ = 1 := by
  have k := congrArg e s.kk
  rw [e.map_mul, e.map_one] at k
  trop [congrArg norm k, h.unit m]

private theorem tk : Small L (s.T s.k) fine := by
  simpa only [s.T.sub, s.T.one, sub_zero] using h.t h.k

private theorem b : Small L s.b fine := by
  intro e m
  rw [Score.b, e.map_mul]
  trop [h.ki m, h.B m]

private theorem phi : Small L s.phi fine := by
  intro e m
  rw [Score.phi, e.map_sub, e.map_mul, e.map_pow]
  have k := congrArg e s.half
  rw [e.map_add, e.map_one, ← two_mul] at k
  trop [congrArg norm k, h.I m, h.b m]

theorem tau : Small L s.tau fine := by
  intro e m
  rw [Score.tau, e.map_mul]
  trop [h.ki m, h.tk m]

theorem r : Small L s.r 1 := by
  intro e m
  rw [Score.r, e.map_sub]
  trop [h.m m, h.tau m]

theorem p : Small L s.p (scalePowerNorm 2) := by
  intro e m
  rw [Score.p, e.map_add, e.map_mul]
  trop [h.unit m, h.u m, h.b m]

theorem v : Small L s.v (scalePowerNorm 2) := by
  intro e m
  rw [Score.v, e.map_mul, e.map_mul]
  trop [h.gi m, h.unit m, h.p m]

theorem l (m : e ∈ L) : ‖e s.l‖ = ‖e s.g‖ := by
  rw [Score.l, e.map_mul, norm_mul, h.ki m, mul_one]
/-!
### Transverse derivatives

Coefficient derivatives retain their `dust` bound after taking
time or arclength derivatives of the derivative (we are taking
estimates on the family L). This makes `r` also cheap to
differentiate in Q, without using up powers.
-/

private theorem qk : Small L (s.Q s.k) dust := by
  intro e m
  have n := h.qk2 m
  rw [sq, s.Q.mul, mul_comm (s.Q s.k), e.map_add, e.map_mul, ← two_mul] at n
  trop [n, h.unit m]

private theorem qki : Small L (s.Q s.ki) dust := by
  intro e m
  rw [s.ki_deriv, e.map_neg, e.map_mul, e.map_mul]
  trop [h.ki m, h.qk m]

theorem ql : Small L (s.Q s.l) (scalePowerNorm (-67)) := by
  intro e m
  rw [Score.l, s.Q.mul, s.qg, zero_mul, zero_add, e.map_mul]
  trop [h.qki m, h.g m]

private theorem qb : Small L (s.Q s.b) dust := by
  intro e m
  rw [Score.b, s.Q.mul, e.map_add, e.map_mul, e.map_mul]
  trop [h.qki m, h.B m, h.ki m, h.qB m]

private theorem qphi : Small L (s.Q s.phi) dust := by
  intro e m
  rw [Score.phi, s.Q.sub, s.Q.square s.half, e.map_sub, e.map_mul]
  trop [h.qI m, h.b m, h.qb m]

theorem qr : Small L (s.Q s.r) dust := by
  intro e m
  rw [Score.r, s.Q.sub, s.qm, Score.tau, s.Q.mul, ← s.tq]
  simp only [e.map_add, e.map_mul, e.map_sub, e.map_zero]
  trop [h.qki m, h.tk m, h.ki m, h.t h.qk m]

theorem slope (m : e ∈ L) : scalePowerNorm (-10) ≤ ‖e (s.Q s.p)‖ := by
  rw [s.dp, e.map_add, e.map_add, e.map_mul, e.map_mul]
  trop [h.unit m, h.steep m, h.qk m, h.u m, h.qb m]

/-!
### Force and curvature

Only the `shift` piece of the force depends on the transverse
wind or the momentum; it stays very cheap even after
a Q-derivative. The force as a whole is small; its Q-derivative
is especially small. This controls variations of the force.
-/

private theorem shift : Small L s.shift (scalePowerNorm (-48)) := by
  intro e m
  rw [Score.shift, e.map_mul, e.map_add, e.map_mul]
  trop [h.w m, h.qk m, h.u m, h.qb m]

theorem force : Small L s.force fine := by
  intro e m
  simp only [Score.force, e.map_add, e.map_mul, e.map_sub]
  trop [h.r m, h.b m, h.t h.b m, h.unit m, h.x h.phi m, h.shift m]

theorem qforce : Small L (s.Q s.force) (scalePowerNorm (-47)) := by
  intro e m
  rw [Score.force, s.Q.add, s.Q.sub, s.Q.add, s.Q.mul, s.Q.mul, ← s.tq, s.qs]
  simp only [e.map_add, e.map_mul, e.map_sub]
  trop [h.qr m, h.b m, h.r m, h.qb m, h.t h.qb m, h.qk m, h.x h.phi m,
    h.unit m, h.x h.qphi m, h.q h.shift m]

theorem curve (m : e ∈ L) :
    ‖(e (s.T s.r) + (e s.r) ^ 2) - (e (s.T s.m) + (e s.m) ^ 2)‖ ≤ fine := by
  rw [add_sub_add_comm, sq_sub_sq, ← e.map_sub, ← s.T.sub, ← e.map_sub]
  have d : s.r - s.m = -s.tau := by rw [Score.r]; abel
  rw [d, s.T.neg, e.map_neg, e.map_neg]
  trop [h.t h.tau m, h.tau m, h.r m, h.m m]

end Budget

/-!
## Variation: pointwise equations

If a longitude/label variation is `d`, set

$$ X=l\delta x,\qquad Y=rX+\delta p $$

with adjusted metric `l` and adjusted strain `r`. Derive a nearly Jacobi
evolution. The large horizontal derivatives cancel.
-/

abbrev Pairing := 𝓡 × 𝓡

namespace Score

variable (s : Score R) (e : R →+* 𝓡) (d : Pairing)

/-- Variation of `f`. -/
def jump (f : R) := d.1 * e (s.Z f) + d.2 * e (s.Q f)

def X := e s.l * d.1
def Y := e s.r * s.X e d + s.jump e d s.p

-- Proposed derivatives along a path.
def X' := e (s.ride s.l) * d.1 + e s.l * s.jump e d s.v
def Y' := e (s.ride s.r) * s.X e d + e s.r * s.X' e d + s.jump e d (s.ride s.p)

theorem jump_mul (f g) :
    s.jump e d (f * g) = s.jump e d f * e g + e f * s.jump e d g := by
  simp only [jump, s.Z.mul, s.Q.mul, e.map_add, e.map_mul]
  ring

theorem jump_sub (f g) :
    s.jump e d (f - g) = s.jump e d f - s.jump e d g := by
  simp only [jump, s.Z.sub, s.Q.sub, e.map_sub, mul_sub]
  abel

theorem ride_at (f) :
    e (s.ride f) = e (s.T f) + e s.v * e (s.Z f) + e s.w * e (s.Q f) := by
  simp only [ride, e.map_add, e.map_mul]

theorem X_error :
    s.X' e d - s.Y e d = e (s.Q s.l) * (e s.w * d.1 - e s.v * d.2) := by
  rw [X', Y, X, ← s.lv, s.jump_mul, s.ride_at, s.tl, e.map_mul]
  unfold jump
  ring

theorem Y_error :
    s.Y' e d - (e (s.T s.r) + (e s.r) ^ 2) * s.X e d =
      e (s.Q s.r) * (e s.w * s.X e d - e s.p * d.2) +
      e s.r * (s.X' e d - s.Y e d) + s.jump e d s.force := by
  rw [Y', s.ride_p, s.jump_sub, s.jump_mul, s.ride_at, Y]
  rw [jump.eq_def s e d s.r, X]
  have v := congrArg e s.lv
  rw [e.map_mul] at v
  linear_combination d.1 * e (s.Z s.r) * v

/-- Variation commutes with material derivative, along trajectories;
see `Trail.jump`. -/
theorem jump_ride (f) :
    s.jump e d (s.ride f) =
      (s.jump e d s.v * e (s.Z f) + d.1 * e (s.ride (s.Z f))) +
      (s.jump e d s.w * e (s.Q f) + d.2 * e (s.ride (s.Q f))) := by
  unfold jump
  rw [s.ride_cross _ _ (s.tz _).symm rfl (s.zq _),
    s.ride_cross _ _ (s.tq _).symm (s.zq _).symm rfl]
  simp only [e.map_add, e.map_mul]
  ring

/-- Variation in Jacobi variables. -/
abbrev amp := max ‖s.X e d‖ ‖s.Y e d‖

end Score

namespace Budget
variable {s : Score R} {L : Set (R →+* 𝓡)} {e : R →+* 𝓡}

variable (h : Budget s L) (m : e ∈ L) (d : Pairing)
include h m

private theorem longitude :
    ‖e s.g‖ * ‖d.1‖ ≤ s.amp e d := by
  rw [← h.l m, ← norm_mul]
  exact le_max_left ..

private theorem Y_shift :
    ‖s.jump e d s.p‖ ≤ s.amp e d := by
  rw [show s.jump e d s.p = s.Y e d - e s.r * s.X e d by rw [Score.Y, add_sub_cancel_left]]
  unfold Score.amp
  trop [h.r m]

/-- Control of original variation by Jacobi variation;
the transverse component comes from the momentum slope bound. -/
theorem lower : ‖d‖ ≤ scalePowerNorm 15 * s.amp e d := by
  have a := h.longitude m d
  have b := h.Y_shift m d
  rw [Score.jump, s.zs, e.map_mul] at b
  rw [Prod.norm_def]
  trop [a, b, h.g1 m, h.x h.p m, h.slope m]

theorem upper : s.amp e d ≤ scalePowerNorm 6 * ‖d‖ := by
  rw [Score.amp, Score.Y, Score.X, Score.jump, s.zs, e.map_mul, Prod.norm_def]
  trop [h.r m, h.l m, h.g m, h.x h.p m, h.q h.p m]

theorem X_rate : ‖s.X' e d - s.Y e d‖ ≤ fine * s.amp e d := by
  rw [s.X_error]
  have b := h.lower m d
  rw [Prod.norm_def] at b
  trop [b, h.ql m, h.w m, h.v m]

private theorem force_small : ‖s.jump e d s.force‖ ≤ fine * s.amp e d := by
  have b := h.lower m d
  rw [Prod.norm_def] at b
  rw [Score.jump, s.zs, e.map_mul]
  trop [h.longitude m d, b, h.x h.force m, h.qforce m]

theorem Y_rate :
    ‖s.Y' e d - (e (s.T s.m) + (e s.m) ^ 2) * s.X e d‖ ≤ fine * s.amp e d := by
  rw [← sub_add_sub_cancel _ ((e (s.T s.r) + (e s.r) ^ 2) * s.X e d),
    s.Y_error, ← sub_mul]
  have b := h.lower m d
  rw [Prod.norm_def] at b
  have x : ‖s.X e d‖ ≤ s.amp e d := le_max_left ..
  trop [x, b, h.curve m, h.X_rate m d, h.r m, h.qr m, h.w m, h.p m, h.force_small m d]

theorem v_rate : ‖e s.g * e s.v - e s.p‖ < max 1 ‖e s.p‖ := by
  rw [← e.map_mul, s.gv, e.map_mul, ← sub_one_mul]
  trop [h.diff m]

theorem p_rate : ‖e (s.ride s.p) + e s.m * e s.p‖ < max 1 ‖e s.p‖ := by
  rw [s.ride_p, e.map_sub, e.map_mul, Score.r, e.map_sub,
    sub_mul, sub_sub_eq_add_sub, sub_add_cancel]
  trop [h.force m, h.tau m]

end Budget

/-! ## Pathwise estimate -/

open Set MovingLoop ChargingGeometry

variable [MovingLoop]

/-- Along a trajectory with a variation `d`, eval `e` at time t. -/
structure Trail (s : Score R) (L : Set (R →+* 𝓡)) (e : 𝓡 → R →+* 𝓡) (I : Set 𝓡)
    (x : 𝓡 → 𝓡) (d : 𝓡 → Pairing) : Prop where
  good : Budget s L
  mem {t} : t ∈ I → e t ∈ L
  ni (f) : NearlyInternalOn (fun t => e t f) I
  rides (f) {t} : t ∈ I → HasDerivWithinAt (fun t => e t f) (e t (s.ride f)) I t
  metric {t} : t ∈ I → MovingLoop.g (t, x t) = e t s.g
  strain {t} : t ∈ I → MovingLoop.m (t, x t) = e t s.m
  jac {t} : t ∈ I → jacobi (t, x t) = e t (s.T s.m) + (e t s.m) ^ 2
  paths : NearlyInternalOn x I
  vel {t} : t ∈ I → HasDerivWithinAt x (e t s.v) I t
  smooth : NearlyInternalOn d I
  dx {t} : t ∈ I → HasDerivWithinAt (fun t => (d t).1) (s.jump (e t) (d t) s.v) I t
  dq {t} : t ∈ I → HasDerivWithinAt (fun t => (d t).2) (s.jump (e t) (d t) s.w) I t

namespace Trail

variable {s : Score R} {L : Set (R →+* 𝓡)} {e : 𝓡 → R →+* 𝓡} {I : Set 𝓡}
    {x : 𝓡 → 𝓡} {d : 𝓡 → Pairing} (h : Trail s L e I x d) {t : 𝓡}
include h

theorem path : NearPath I x (fun t => e t s.p) where
  x_ni := h.paths
  P_ni := h.ni s.p
  deriv t ht := by
    rw [h.metric ht, h.strain ht]
    exact ⟨_, _, h.vel ht, h.rides _ ht, h.good.v_rate (h.mem ht), h.good.p_rate (h.mem ht)⟩

/-- The derivative of the variation is the variation of the derivative. -/
theorem jump (f) (ht : t ∈ I) : HasDerivWithinAt (fun t => s.jump (e t) (d t) f)
    (s.jump (e t) (d t) (s.ride f)) I t := by
  rw [s.jump_ride]
  exact ((h.dx ht).mul (h.rides _ ht)).add ((h.dq ht).mul (h.rides _ ht))

theorem vx (ht : t ∈ I) : HasDerivWithinAt (fun t => s.X (e t) (d t))
    (s.X' (e t) (d t)) I t :=
  (h.rides _ ht).mul (h.dx ht)

theorem vy (ht : t ∈ I) : HasDerivWithinAt (fun t => s.Y (e t) (d t))
    (s.Y' (e t) (d t)) I t :=
  ((h.rides _ ht).mul (h.vx ht)).add (h.jump _ ht)

private theorem ni_x : NearlyInternalOn (fun t => s.X (e t) (d t)) I :=
  (h.ni _).mul h.smooth.fst

/-- Convert to a near-Jacobi variation, as required for the
passive stability theorem around near-geodesics. -/
theorem variation :
    NearVariation I x (fun t => s.X (e t) (d t)) (fun t => s.Y (e t) (d t)) where
  X_ni := h.ni_x
  Y_ni := ((h.ni _).mul h.ni_x).add ((h.smooth.fst.mul (h.ni _)).add
    (h.smooth.snd.mul (h.ni _)))
  deriv t ht := by
    rw [h.jac ht]
    refine ⟨_, _, h.vx ht, h.vy ht, ?_⟩
    by_cases a : 0 < s.amp (e t) (d t)
    · left
      rw [Prod.norm_def]
      exact (max_le (h.good.X_rate (h.mem ht) (d t))
        (h.good.Y_rate (h.mem ht) (d t))).trans_lt
        (mul_lt_of_lt_one_left a (by trop []))
    · right
      have z := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ fine by trop []) (le_of_not_gt a)
      exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp ((h.good.X_rate (h.mem ht) (d t)).trans z)),
        sub_eq_zero.mp (norm_le_zero_iff.mp ((h.good.Y_rate (h.mem ht) (d t)).trans z))⟩

variable [Stability]

omit h in
/-- Passive stability along this path. -/
theorem estimate {a b} (tr : Trail s L e (uIcc a b) x d)
    (g : ∀ p, ‖MovingLoop.g p‖ ≤ scalePowerNorm 3)
    (ha : a ∈ Icc start 1) (hb : b ∈ Icc start 1) :
    ‖d b‖ ≤ scalePowerNorm 1000 * ‖d a‖ := by
  have k : s.amp (e b) (d b) ≤ (scalePowerNorm 3) ^ 4 * s.amp (e a) (d a) :=
    jacobi_bound g ha hb tr.path tr.variation
  trop [k, tr.good.lower (tr.mem right_mem_uIcc) (d b),
    tr.good.upper (tr.mem left_mem_uIcc) (d a)]

end Trail
end HarmonicTransfer.LayerCharging.Stave

end

end OAI.MathematicalPhysics.NavierStokes
