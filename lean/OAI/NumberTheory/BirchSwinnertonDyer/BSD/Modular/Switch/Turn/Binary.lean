module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Turn.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Tactic

/-!
# The switching family via a binary-form ODE

Choose a marked point of order five and lift its Tate parameters
to a pair of binary coordinates. Evaluating the binary forms along
the line through this pair in the direction of the vector field gives
a polynomial family of short Weierstrass equations. Its two coefficients
satisfy the differential system `Flow`. By `Flow.unique` their values
at zero determine them, so every marking gives the same family.

[`Turn.switch`](Travel.lean) uses this uniqueness to descend the family
to ℚ. That file also gives references for the switching argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial

namespace BSD.Modular.Switch.Turn

variable {K : Type} [Field K]

structure Flow (A B Z H : K[X]) : Prop where
  z0 : Z.eval 0 = 1
  h0 : H.eval 0 = 0
  dz : derivative Z = 12*H
  dh : Z * derivative H = 11*H^2 + 528*A
  da : Z * derivative A = 20*H*A + 360*B
  db : Z * derivative B = 30*H*B - 80*A^2

variable {A B Z H A' B' Z' H' : K[X]}

namespace Flow

theorem map (F : Flow A B Z H) (f : K →+* K) :
    Flow (A.map f) (B.map f) (Z.map f) (H.map f) := by
  constructor
  · simpa only [Hit.apply_eval, map_zero, map_one] using congrArg f F.z0
  · simpa only [Hit.apply_eval, map_zero, map_one] using congrArg f F.h0
  · rw [derivative_map, F.dz]; simp
  · simpa [derivative_map] using congrArg (Polynomial.map f) F.dh
  · simpa [derivative_map] using congrArg (Polynomial.map f) F.da
  · simpa [derivative_map] using congrArg (Polynomial.map f) F.db

private def jet (n : ℕ) :=
  Ideal.Quotient.mk (Ideal.span {(X^n : K[X])})

private theorem jet_eq {n : ℕ} :
    jet n A = jet n A' ↔ ∀ i < n, A.coeff i = A'.coeff i := by
  simp [jet, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff, sub_eq_zero]

private theorem jet_step [CharZero K] {n : ℕ} (h : A.eval 0 = A'.eval 0)
    (e : jet n (derivative A) = jet n (derivative A')) :
    jet (n+1) A = jet (n+1) A' := by
  rw [jet_eq] at *
  rintro (_|i) hi
  · simpa only [coeff_zero_eq_eval_zero] using h
  · have := e i (by omega)
    rw [coeff_derivative, coeff_derivative] at this
    exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero i) this

private theorem jet_unit (n : ℕ) (h : Z.eval 0 = 1) : IsUnit (jet n Z) := by
  have hd : X ∣ 1-Z := by simpa [X_dvd_iff, sub_eq_zero, coeff_zero_eq_eval_zero] using h.symm
  have hn : IsNilpotent (jet n (1-Z)) :=
    ⟨n, by
      rw [← _root_.map_pow, jet, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact pow_dvd_pow_of_dvd hd _⟩
  simpa using hn.isUnit_one_sub

theorem unique [CharZero K] (F : Flow A B Z H) (G : Flow A' B' Z' H')
    (ha : A.eval 0 = A'.eval 0) (hb : B.eval 0 = B'.eval 0) : A = A' ∧ B = B' := by
  suffices ∀ n, jet n A = jet n A' ∧ jet n B = jet n B' ∧
      jet n Z = jet n Z' ∧ jet n H = jet n H' by
    constructor
    · ext i; exact jet_eq.mp (this (i+1)).1 i (by omega)
    · ext i; exact jet_eq.mp (this (i+1)).2.1 i (by omega)
  intro n
  induction n with
  | zero => simp [jet_eq]
  | succ n ih =>
    obtain ⟨a,b,z,h⟩ := ih
    have aux (p q) (e : jet n (Z*p) = jet n (Z'*q)) : jet n p = jet n q := by
      rw [_root_.map_mul, _root_.map_mul, ← z] at e
      exact (jet_unit n F.z0).mul_right_inj.mp e
    refine ⟨jet_step ha (aux _ _ ?_), jet_step hb (aux _ _ ?_),
      jet_step (F.z0.trans G.z0.symm) ?_, jet_step (F.h0.trans G.h0.symm) (aux _ _ ?_)⟩
    · rw [F.da, G.da]; simp [a,b,h]
    · rw [F.db, G.db]; simp [a,b,h]
    · rw [F.dz, G.dz]; simp [h]
    · rw [F.dh, G.dh]; simp [a,h]

end Flow

theorem Flow.sharp [CharZero K] (F : Flow A B Z H) {c : K} (hc : c ≠ 0)
    (he : delta A B = C c * Z^5) (clean : IsCoprime Z A) : Sharp A B := by
  refine ⟨Z,c,hc,he,?_,?_,clean⟩
  · by_contra! hz
    have ez : Z = 1 := by
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz), coeff_zero_eq_eval_zero, F.z0, C_1]
    have eh : H = 0 := by simpa [ez] using F.dz.symm
    have ea : A = 0 := by simpa [eh] using F.dh.symm
    have eb : B = 0 := by simpa [ea] using F.da.symm
    simpa [ea, eb, ez, delta, hc] using he.symm
  · rw [F.dz]
    obtain ⟨p,q,h⟩ := clean
    let s : K[X] := C (6336⁻¹)
    have hs : 6336*s = 1 := by
      simpa only [s, _root_.map_mul, _root_.map_one, map_ofNat] using congrArg C (mul_inv_cancel₀ (show (6336 : K) ≠ 0 by norm_num))
    refine ⟨s*(6336*p+12*q*derivative H), -11*q*H*s, ?_⟩
    linear_combination s*12*q*F.dh + s*6336*h + hs

/-- An affine line through (u₀,v₀). -/
structure Ray (K : Type) [Field K] where
  e : K
  sq : e^2 = 5
  u₀ : K
  v₀ : K
  w : K
  n : K

namespace Ray
variable (s : Ray K)

def d := s.u₀ * s.n - s.v₀ * s.w
def u := C s.u₀ + C s.w * X
def v := C s.v₀ + C s.n * X

def α := (11+5*s.e)/2
def β := (11-5*s.e)/2

def r := s.u^5 + s.v^5
def q := C s.α * s.u^5 + C s.β * s.v^5

def f := -(s.r^2) + 6*C s.e*s.r*s.q - s.q^2
def g := -(s.r^2) - 6*C s.e*s.r*s.q - s.q^2
def i := s.u * s.f
def j := s.v * s.g

def z := (s.u*s.j-s.v*s.i)*C s.d⁻¹
def h := (C s.w*s.j-C s.n*s.i)*C s.d⁻¹

def x := (s.r^2-6*s.r*s.q+s.q^2)*C (12⁻¹)
def y := -(s.r^2*s.q)*C (2⁻¹)
def a := (s.r-s.q)*s.y - 3*s.x^2
def b := s.y^2 - s.x^3 - s.a*s.x

structure Directed : Prop where
  nonzero : s.d ≠ 0
  i0 : s.i.eval 0 = s.w
  j0 : s.j.eval 0 = s.n

section
variable (t : K)

theorem x_eval : s.x.eval t = Tate.x (s.r.eval t) (s.q.eval t) := by
  simp [x, Tate.x, div_eq_mul_inv]
theorem y_eval : s.y.eval t = Tate.y (s.r.eval t) (s.q.eval t) := by
  simp [y, Tate.y, div_eq_mul_inv]
theorem a_eval : s.a.eval t = Tate.a (s.r.eval t) (s.q.eval t) := by
  simp [a, Tate.a, x_eval, y_eval]
theorem b_eval : s.b.eval t = Tate.b (s.r.eval t) (s.q.eval t) := by
  simp [b, Tate.b, a_eval, x_eval, y_eval]
end

def D (p : K[X]) := s.z * derivative p

section
variable (p q : K[X])

theorem D_add : s.D (p+q) = s.D p + s.D q := by simp [D, mul_add]
theorem D_sub : s.D (p-q) = s.D p - s.D q := by simp [D, mul_sub]
theorem D_neg : s.D (-p) = -s.D p := by simp [D]
theorem D_mul : s.D (p*q) = (s.D p)*q + p*(s.D q) := by
  unfold D; rw [derivative_mul]; ring
theorem D_pow (k : ℕ) : s.D (p^k) = (k:K[X])*p^(k-1)*s.D p := by
  unfold D; rw [derivative_pow, map_natCast]; ring
theorem D_C (a : K) : s.D (C a) = 0 := by simp [D]
theorem D_3 : s.D 3 = 0 := by simp [D]
theorem D_6 : s.D 6 = 0 := by simp [D]
end

theorem det (hs : s.Directed) :
    (s.u*C s.n-s.v*C s.w)*C s.d⁻¹ = 1 := by
  rw [show s.u*C s.n-s.v*C s.w = C s.d by simp [u,v,d]; ring,
    ← _root_.map_mul, mul_inv_cancel₀ hs.nonzero, _root_.map_one]

attribute [local simp] D_add D_sub D_neg D_mul D_pow D_C D_3 D_6

variable (hs : s.Directed)
include hs

theorem du : s.D s.u = s.h*s.u+s.i := by
  rw [D, show derivative s.u = C s.w by simp [u]]
  unfold h z
  linear_combination s.i * (s.det hs)

theorem dv : s.D s.v = s.h*s.v+s.j := by
  rw [D, show derivative s.v = C s.n by simp [v]]
  unfold h z
  linear_combination s.j * (s.det hs)

variable [CharZero K] [Infinite K]

theorem dr : s.D s.r = (5*s.h-5*s.r^2-66*s.r*s.q+7*s.q^2)*s.r := by
  rw [r, D_add, D_pow, D_pow, s.du hs, s.dv hs]
  apply Polynomial.funext
  intro t
  norm_num [i,j,f,g,r,q]
  splash [s.e,s.u.eval t,s.v.eval t,s.h.eval t] using [s.sq]

theorem dq : s.D s.q = (5*s.h+7*s.r^2+66*s.r*s.q-5*s.q^2)*s.q := by
  rw [q]
  simp only [D_add, D_mul, D_C, D_pow, s.du hs, s.dv hs]
  apply Polynomial.funext
  intro t
  norm_num [i,j,f,g,r,q]
  splash [s.e,s.u.eval t,s.v.eval t,s.h.eval t] using [s.sq]

theorem di : s.D s.i = 11*s.h*s.i-528*s.a*s.u := by
  apply Polynomial.funext
  intro t
  norm_num [i,f,a,x,y,s.du hs,s.dr hs,s.dq hs]
  splash [s.e,s.u.eval t,s.h.eval t,s.r.eval t,s.q.eval t] using [s.sq]

theorem dj : s.D s.j = 11*s.h*s.j-528*s.a*s.v := by
  apply Polynomial.funext
  intro t
  norm_num [j,g,a,x,y,s.dv hs,s.dr hs,s.dq hs]
  splash [s.e,s.v.eval t,s.h.eval t,s.r.eval t,s.q.eval t] using [s.sq]

theorem da : s.D s.a = 20*s.h*s.a+360*s.b := by
  apply Polynomial.funext
  intro t
  norm_num [b,a,x,y,s.dr hs,s.dq hs]
  splash [s.r.eval t,s.q.eval t,s.h.eval t]

theorem db : s.D s.b = 30*s.h*s.b-80*s.a^2 := by
  apply Polynomial.funext
  intro t
  norm_num [b,a,x,y,s.dr hs,s.dq hs]
  splash [s.r.eval t,s.q.eval t,s.h.eval t]

theorem dz : s.D s.z = 12*s.h*s.z := by
  rw [z]
  simp only [D_mul,D_C,D_sub,s.du hs,s.dv hs,s.di hs,s.dj hs]
  ring

theorem dh : s.D s.h = 11*s.h^2+528*s.a := by
  have e : s.h = (C s.w*s.j-C s.n*s.i)*C s.d⁻¹ := rfl
  nth_rw 1 [e]
  simp only [D_mul,D_C,D_sub,s.di hs,s.dj hs]
  linear_combination -11*s.h*e + 528*s.a*(s.det hs)

theorem flow : Flow s.a s.b s.z s.h := by
  have z0 : s.z.eval 0 = 1 := by
    simpa [z,u,v,hs.i0,hs.j0,d] using mul_inv_cancel₀ hs.nonzero
  refine ⟨z0, by simp [h,hs.i0,hs.j0, mul_comm], ?_, s.dh hs, s.da hs, s.db hs⟩
  have nz : s.z ≠ 0 := by intro e; simp [e] at z0
  apply mul_left_cancel₀ nz
  rw [← D, s.dz hs]; ring

def kappa := -125*(s.d/(-12*s.e))^5

theorem discriminant : delta s.a s.b = C s.kappa * s.z^5 := by
  apply Polynomial.funext
  intro t
  simp [delta, s.a_eval, s.b_eval]
  rw [← neg_mul, Tate.discriminant]
  have e : s.q.eval t ^ 2 - 11*s.r.eval t*s.q.eval t - s.r.eval t ^ 2 =
      -125*(s.u.eval t*s.v.eval t)^5 := by
    simp [q,r]
    splash [s.e,s.u.eval t,s.v.eval t] using [s.sq]
  rw [e]
  have ez : s.d/(-12*s.e)*s.z.eval t = s.r.eval t*s.q.eval t*(s.u.eval t*s.v.eval t) := by
    simp [z,i,j,f,g]
    splash [s.d,s.e,s.u.eval t,s.v.eval t,s.r.eval t,s.q.eval t] using [hs.nonzero,s.sq]
  rw [kappa, mul_assoc (-125), ← mul_pow, ez, mul_pow (_ * _) (_ * _)]
  ring

variable [IsAlgClosed K]

theorem sharp : Sharp s.a s.b := by
  apply (s.flow hs).sharp _ (s.discriminant hs)
  · rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
    intro t
    change s.z.eval t ≠ 0 ∨ s.a.eval t ≠ 0
    by_contra! hz
    have hb : s.b.eval t = 0 := by
      simpa [delta, hz] using congrArg (eval t) (s.discriminant hs)
    have ha := hz.2
    rw [s.a_eval] at ha
    rw [s.b_eval] at hb
    have hr : s.r.eval t = 0 := by
      splash [s.q.eval t,s.r.eval t] using [ha,hb]
    have hq : s.q.eval t = 0 := by
      splash [s.r.eval t,s.q.eval t] using [ha,hr]
    simp [q,r] at hr hq
    have hu : s.u.eval t = 0 := by
      splash [s.e,s.v.eval t,s.u.eval t] using [s.sq,hr,hq]
    have hv : s.v.eval t = 0 := by simpa [hu] using hr
    simpa [hu,hv] using congrArg (eval t) (s.det hs)
  · splash [s.d,s.e] using [hs.nonzero,s.sq]

end Ray

variable [CharZero K] [IsAlgClosed K] {E : Brief K}

theorem start {r q : K} (h : Tate.Fits E r q) :
    ∃ s : Ray K, s.Directed ∧ s.r.eval 0 = r ∧ s.q.eval 0 = q := by
  obtain ⟨e,he⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (show 0 < 2 by decide)
  let α := (11+5*e)/2
  let β := (11-5*e)/2
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((q-β*r)/(α-β)) (show 0 < 5 by decide)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((q-α*r)/(β-α)) (show 0 < 5 by decide)
  have disc : q^2-11*r*q-r^2 ≠ 0 := by
    have hn := E.Δ_ne
    rw [Brief.Δ, h.1, h.2, Tate.discriminant] at hn
    exact right_ne_zero_of_mul hn
  let w := u * (-(r^2) + 6*e*r*q-q^2)
  let n := v * (-(r^2) - 6*e*r*q-q^2)
  let s : Ray K := ⟨e,he,u,v,w,n⟩
  have hr : s.r.eval 0 = r := by
    simp [Ray.r,Ray.u,Ray.v,s,hu,hv]
    splash [e,r,q] using [he]
  have hq : s.q.eval 0 = q := by
    simp [Ray.q,Ray.u,Ray.v,s,hu,hv,Ray.α,Ray.β]
    splash [e,r,q] using [he]
  refine ⟨s, ⟨?_, ?_, ?_⟩, hr, hq⟩
  · have inu : u ≠ 0 := by splash [u,q,e,r] using [he,hu,disc]
    have inv : v ≠ 0 := by splash [v,q,e,r] using [he,hv,disc]
    change u*n-v*w ≠ 0
    splash [e,r,q,u,v] using [he,inu,inv,h.ne]
  · simp [Ray.i, Ray.u, Ray.f, hr,hq]
    rfl
  · simp [Ray.j, Ray.v, Ray.g, hr,hq]
    rfl

/-- Affine section through a marked point. -/
def Section (P : E.Pt) (A B : K[X]) : Prop :=
  ∃ x y : K[X], x.eval 0 = P.X ∧ y.eval 0 = P.Y ∧
    ∀ (t : K) (D : Brief K), A.eval t = D.a → B.eval t = D.b →
      ∃ h : D.Eqn (x.eval t) (y.eval t), (5:ℕ) • h.pt = 0

theorem marked (P : E.Pt) (hP : P ≠ 0) (h5 : (5:ℕ) • P = 0) :
    ∃ A B Z H : K[X], Flow A B Z H ∧ A.eval 0 = E.a ∧ B.eval 0 = E.b ∧
      Sharp A B ∧ Section P A B := by
  obtain ⟨r,q,h,rfl⟩ := Tate.represent hP h5
  obtain ⟨s,hs,rfl,rfl⟩ := start h
  refine ⟨_, _, _, _, s.flow hs, (s.a_eval _).trans h.1.symm, (s.b_eval _).trans h.2.symm,
    s.sharp hs, s.x, s.y, s.x_eval _, s.y_eval _, ?_⟩
  intro t D a b
  rw [s.x_eval, s.y_eval]
  have f : Tate.Fits D (s.r.eval t) (s.q.eval t) :=
    ⟨a.symm.trans (s.a_eval _), b.symm.trans (s.b_eval _)⟩
  exact ⟨f.eqn, f.five⟩

end BSD.Modular.Switch.Turn

end OAI.NumberTheory.BirchSwinnertonDyer
