module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue.Force
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Route
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Meridian weight: rate formula

Scalarization at active signs, differentiating with signs frozen.
For each chamber, isolate the dimensionless rate test. On meridians
we can use a virtual displacement staying on the angular-momentum
constraint.

Cf. ADS Proposition “Frequency weight” and Lemma “Meridian and
pair delays”.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open Filter Topology Finset
open scoped Real

/-- Local parameters for evaluating the averaged-bracket term. -/
structure Site where
  u : ℝ
  r : ℝ
  b : ℝ
  h : ℝ
  z : ℝ

namespace Site

variable (S : Site)

def B := (S.u^2 + S.r^2 + S.b)/2

def D := S.z * ((S.u^2 + S.r^2 - S.b)/2) + S.u * S.h

def A := (S.u^2 - S.r^2 - S.b)/2 + S.r^2 * S.z^2 - S.z * S.D

def c (s : ℝ) := (S.B + s*S.D)/2

def J (s : ℝ) := Real.log (S.c s)/2 - S.A/(4*S.c s)

def dB (u b : ℝ) := S.u*u + b/2

def dD (u b h z : ℝ) :=
  z*((S.u^2 + S.r^2 - S.b)/2) + S.z*(S.u*u - b/2) + u*S.h + S.u*h

def dA (u b h z : ℝ) :=
  S.u*u - b/2 + S.r^2*(2*S.z*z) - (z*S.D + S.z*S.dD u b h z)

def dc (s u b h z : ℝ) :=
  (S.dB u b + s*S.dD u b h z)/2

def L (s u b h z : ℝ) :=
  S.dc s u b h z / S.c s / 2 -
    (S.dA u b h z * (4*S.c s) - S.A * (4*S.dc s u b h z)) / (4*S.c s)^2

def tilt (s : ℝ) := S.L s 0 0 0 1

theorem hasDeriv {f : ℝ → Site} {x u b h z s : ℝ}
    (hu : HasDerivAt (fun t => (f t).u) u x)
    (hr : HasDerivAt (fun t => (f t).r) 0 x)
    (hb : HasDerivAt (fun t => (f t).b) b x)
    (hh : HasDerivAt (fun t => (f t).h) h x)
    (hz : HasDerivAt (fun t => (f t).z) z x)
    (hc : (f x).c s ≠ 0) :
    HasDerivAt (fun t => (f t).J s) ((f x).L s u b h z) x := by
  have a := (hu.pow 2).add (hr.pow 2)
  have v : HasDerivAt (fun t => (f t).B) ((f x).dB u b) x := by
    refine ((a.add hb).div_const 2).congr_deriv ?_
    simp only [dB, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rarith
  have d : HasDerivAt (fun t => (f t).D) ((f x).dD u b h z) x := by
    refine ((hz.mul ((a.sub hb).div_const 2)).add (hu.mul hh)).congr_deriv ?_
    simp only [dD, Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    rarith
  have hA : HasDerivAt (fun t => (f t).A) ((f x).dA u b h z) x := by
    refine ((((((hu.pow 2).sub (hr.pow 2)).sub hb).div_const 2).add
      ((hr.pow 2).mul (hz.pow 2))).sub (hz.mul d)).congr_deriv ?_
    simp only [dA, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rarith
  have c' : HasDerivAt (fun t => (f t).c s) ((f x).dc s u b h z) x :=
    (v.add (d.const_mul s)).div_const 2
  exact ((c'.log hc).div_const 2).sub
    (hA.div (c'.const_mul 4) (mul_ne_zero (by rarith) hc))

theorem split (s u b h z : ℝ) :
    S.L s u b h z = S.L s u b h 0 + S.tilt s * z := by
  have d : S.dD u b h z = S.dD u b h 0 + S.dD 0 0 0 1 * z := by unfold dD; rarith
  have a : S.dA u b h z = S.dA u b h 0 + S.dA 0 0 0 1 * z := by
    unfold dA; rw [d]; rarith
  have c : S.dc s u b h z = S.dc s u b h 0 + S.dc s 0 0 0 1 * z := by
    unfold dc dB; rw [d]; rarith
  unfold tilt L
  rw [a,c]
  simp only [div_eq_mul_inv]
  rarith

theorem zero (s : ℝ) : S.L s 0 0 0 0 = 0 := by
  simp [L,dc,dA,dD,dB]

theorem hom (s u b h z k : ℝ) :
    S.L s (k*u) (k*b) (k*h) (k*z) = k*S.L s u b h z := by
  have d : S.dD (k*u) (k*b) (k*h) (k*z) = k*S.dD u b h z := by unfold dD; rarith
  have a : S.dA (k*u) (k*b) (k*h) (k*z) = k*S.dA u b h z := by
    unfold dA; rw [d]; rarith
  have c : S.dc s (k*u) (k*b) (k*h) (k*z) = k*S.dc s u b h z := by
    unfold dc dB; rw [d]; rarith
  unfold L; rw [a,c]
  simp only [div_eq_mul_inv]
  rarith

def Active (s : ℝ) := Route.Sign s S.D

theorem c_ge {s : ℝ} (a : S.Active s) : S.B/2 ≤ S.c s := by
  rw [c, a.2]
  rarith [abs_nonneg S.D]

theorem c_pos {s : ℝ} (a : S.Active s) (p : 0 < S.r) (b : 0 ≤ S.b) :
    0 < S.c s := by
  refine lt_of_lt_of_le ?_ (S.c_ge a)
  rw [B]; rarith [sq_nonneg S.u,pow_pos p 2,b]

/-- Test a linear combination at an endpoint of the sign face. -/
theorem endpoint {s : ℝ} (a : S.Active s) (u b h z w : ℝ) :
    ∃ t, S.Active t ∧ |t| = 1 ∧ S.J t = S.J s ∧
      w * S.L t u b h z ≤ w * S.L s u b h z := by
  by_cases d : S.D = 0
  swap
  · have k := congrArg abs a.2
    rw [abs_mul, abs_abs] at k
    exact ⟨s,a,(mul_eq_right₀ (abs_pos.mpr d).ne').mp k,rfl,le_rfl⟩
  have flat (t) : S.c t = S.c s := by rw [c,c,d,mul_zero,mul_zero]
  have ok (t) (e : |t| = 1) : S.Active t := by
    exact ⟨e.le, by rw [d,mul_zero,abs_zero]⟩
  have same (t) : S.J t = S.J s := by rw [J,J,flat t]
  let f t := w * S.L t u b h z
  have affine : (1+s)*f 1 + (1-s)*f (-1) = 2*f s := by
    unfold f L
    rw [flat 1, flat (-1)]
    unfold dc
    simp only [div_eq_mul_inv]
    rarith
  have lo : 0 ≤ 1+s := by rarith [(abs_le.mp a.1).1]
  have hi : 0 ≤ 1-s := by rarith [(abs_le.mp a.1).2]
  rcases le_total (f 1) (f (-1)) with l|l
  · refine ⟨1,ok _ abs_one,abs_one,same _,?_⟩
    change f 1 ≤ f s
    rarith [affine,mul_le_mul_of_nonneg_left l hi]
  · have k : |(-1:ℝ)| = 1 := by simp
    refine ⟨-1,ok _ k,k,same _,?_⟩
    change f (-1) ≤ f s
    rarith [affine,mul_le_mul_of_nonneg_left l lo]

def zoom (k : ℝ) : Site := ⟨S.u*k,S.r*k,S.b*k^2,S.h*k,S.z⟩

theorem D_zoom (k : ℝ) : (S.zoom k).D = S.D * k^2 := by
  simp only [D,zoom]; rarith

theorem A_zoom (k : ℝ) : (S.zoom k).A = S.A * k^2 := by
  unfold A; rw [D_zoom]; simp only [zoom]; rarith

theorem c_zoom (s k : ℝ) : (S.zoom k).c s = S.c s * k^2 := by
  unfold c; rw [D_zoom]; simp only [B,zoom]; rarith

theorem active_zoom (k : ℝ) {s : ℝ} (a : S.Active s) : (S.zoom k).Active s :=
  ⟨a.1, by rw [D_zoom, ← mul_assoc, a.2, abs_mul, abs_of_nonneg (sq_nonneg k)]⟩

theorem J_zoom {s k : ℝ} (nz : k ≠ 0) (p : S.c s ≠ 0) :
    (S.zoom k).J s = S.J s + Real.log k := by
  unfold J
  rw [A_zoom,c_zoom, ← mul_assoc, mul_div_mul_right _ _ (pow_ne_zero 2 nz),
    Real.log_mul p (pow_ne_zero 2 nz), Real.log_pow]
  push_cast
  rarith

theorem L_zoom (s u b h z : ℝ) {k : ℝ} (nz : k ≠ 0) :
    (S.zoom k).L s (u*k) (b*k^2) (h*k) z = S.L s u b h z := by
  have d : (S.zoom k).dD (u*k) (b*k^2) (h*k) z = S.dD u b h z * k^2 := by
    simp only [dD,zoom]; rarith
  have a : (S.zoom k).dA (u*k) (b*k^2) (h*k) z = S.dA u b h z * k^2 := by
    unfold dA; rw [d,D_zoom]; simp only [zoom]; rarith
  have c : (S.zoom k).dc s (u*k) (b*k^2) (h*k) z = S.dc s u b h z * k^2 := by
    unfold dc; rw [d]; simp only [dB,zoom]; rarith
  have ne := pow_ne_zero 2 nz
  unfold L
  rw [a,c,c_zoom,A_zoom,mul_div_mul_right _ _ ne, ← mul_assoc 4, mul_pow (4*S.c s)]
  conv_rhs => rhs; rw [← mul_div_mul_right _ _ (pow_ne_zero 2 ne)]
  congr 2
  rarith

end Site

/-! ## Meridians -/

structure Ray where
  q : ℝ
  b : ℝ
  z : ℝ
  x : ℝ

/-- Parameters of the virtual displacement. -/
structure Kick where
  t : ℝ
  g : ℝ
  k : ℝ

namespace Ray

variable (r : Ray) (K : Kick)

def h := r.x + r.q*r.z
def Y := r.b + r.q^2
def w := 1 - r.z^2

structure Valid : Prop where
  b : 0 ≤ r.b
  w : 0 ≤ r.w
  x : r.x^2 ≤ r.Y
  eq : r.h^2 = r.b * r.w

def v := K.t*r.b + K.k*r.h
def du := 1 + r.v K
def db := 2*(K.g*r.h + r.q*r.v K)
def dz := K.t*r.h + K.k*r.w
def dh := K.g*r.w - r.z*r.v K + r.q*r.dz K

def site (T R : ℝ) : Site := ⟨T-r.q, R, r.b, r.h, r.z⟩
def comp (T R : ℝ) : Site := ⟨T,R,0,0,r.z⟩

def delay (T R s a : ℝ) := (r.comp T R).J a - (r.site T R).J s

def slope (T R s a : ℝ) :=
  (r.comp T R).L a 0 0 0 (r.dz K) -
  (r.site T R).L s (r.du K) (r.db K) (r.dh K) (r.dz K)

def rate (T R s a : ℝ) := R * r.slope K T R s a

structure Strong (T R s a : ℝ) : Prop where
  live : (r.site T R).Active s
  back : (r.comp T R).Active a
  ps : |s| = 1
  pa : |a| = 1

theorem endpoint {T R s a : ℝ} (hs : (r.site T R).Active s) (ha : (r.comp T R).Active a) :
    ∃ s' a', r.Strong T R s' a' ∧ r.delay T R s' a' = r.delay T R s a ∧
      r.slope K T R s' a' ≤ r.slope K T R s a := by
  obtain ⟨s',l,p,d,k⟩ := Site.endpoint _ hs (r.du K) (r.db K) (r.dh K) (r.dz K) (-1)
  obtain ⟨a',u,v,j,m⟩ := Site.endpoint _ ha 0 0 0 (r.dz K) 1
  exact ⟨s',a',⟨l,u,p,v⟩, by unfold delay; rw [d,j], by unfold slope; rarith [k,m]⟩

end Ray

def castRay (y n : V 3) : Ray :=
  ⟨y ⬝ᵥ n, y ⬝ᵥ y - (y ⬝ᵥ n)^2, n 2, -y 2⟩

theorem castY (y n : V 3) : (castRay y n).Y = y ⬝ᵥ y := sub_add_cancel ..

namespace Axis

open Route (ax)

theorem reach (y : V 3) : (y 2)^2 ≤ y ⬝ᵥ y := by
  rw [dotProduct, Fin.sum_univ_three]
  rarith [sq_nonneg (y 0), sq_nonneg (y 1)]

theorem normal (n : V 3) : ax ⬝ᵥ n = n 2 := by simp [ax]

theorem perp (y n : V 3) : cross3 y n ⬝ᵥ n = 0 := by
  simp only [dotProduct,Fin.sum_univ_three,cross3,arr3_0,arr3_1,arr3_2]
  rarith

theorem norm (y n : V 3) :
    cross3 y n ⬝ᵥ cross3 y n = (y ⬝ᵥ y)*(n ⬝ᵥ n) - (y ⬝ᵥ n)^2 := by
  simp only [dotProduct,Fin.sum_univ_three,cross3,arr3_0,arr3_1,arr3_2]
  rarith

theorem horiz (y n : V 3) :
    (cross3 y n 2)^2 = ((y ⬝ᵥ y)-(y 2)^2) * ((n ⬝ᵥ n)-(n 2)^2) -
      (y ⬝ᵥ n - y 2*n 2)^2 := by
  simp only [dotProduct,Fin.sum_univ_three,cross3,arr3_2]
  rarith

structure Mer (y n : V 3) : Prop where
  unit : n ⬝ᵥ n = 1
  horiz : cross3 y n 2 = 0

namespace Mer

variable {y n : V 3} (m : Mer y n)
include m

theorem sq : cross3 y n ⬝ᵥ cross3 y n = (castRay y n).b := by
  rw [norm,m.unit,mul_one]; rfl

theorem valid : (castRay y n).Valid := by
  constructor
  · rw [← m.sq]; exact (sq_nonneg _).trans (reach _)
  · exact sub_nonneg.mpr ((reach n).trans m.unit.le)
  · rw [castY]; change (-y 2)^2 ≤ _
    rw [neg_sq]; exact reach y
  · have e := Axis.horiz y n
    rw [m.unit,m.horiz] at e
    simp only [Ray.h,Ray.w,castRay]
    rarith [e]

theorem zero : Mer 0 n :=
  ⟨m.unit, by simp [cross3]⟩

theorem k_sq (R : ℝ) :
    Route.k R y n ⬝ᵥ Route.k R y n = R^2 + (castRay y n).b := by
  unfold Route.k
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul, m.sq, normal, m.horiz]
  rw [dotProduct_comm, normal, m.horiz]
  have : ax 2 = 1 := Pi.single_eq_same ..
  rw [this]; rarith

omit m in
theorem along (R : ℝ) : Route.k R y n ⬝ᵥ n = R*n 2 := by
  rw [Route.k, sub_dotProduct,smul_dotProduct, normal, perp,sub_zero]; rfl

theorem axial (R : ℝ) : Route.k R y n 2 = R := by
  simp [Route.k,m.horiz,ax]

theorem twist (R : ℝ) : cross3 (Route.k R y n) n 2 = -(castRay y n).h := by
  have e := m.unit
  simp [Route.k,cross3,ax,Ray.h,castRay,dotProduct,Fin.sum_univ_three] at e ⊢
  rarith [e * (y 2)]

theorem D (T R : ℝ) :
    Route.D T R y n 2 = ((castRay y n).site T R).D := by
  simp only [Route.D, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    m.k_sq, along, m.axial, m.twist, Site.D, Ray.site, Route.u]
  simp only [castRay]
  rarith

theorem A (T R : ℝ) :
    Route.D T R y n ⬝ᵥ n - Route.D T R y n 2 * n 2 = ((castRay y n).site T R).A := by
  rw [m.D]
  simp only [Route.D,sub_dotProduct,add_dotProduct,smul_dotProduct, smul_eq_mul,
    m.k_sq, along, perp, m.unit, Site.A, Ray.site, Route.u]
  simp only [castRay]
  rarith

theorem J (T R s : ℝ) :
    Route.J T R s y n = ((castRay y n).site T R).J s := by
  have b : Route.B T R y n = ((castRay y n).site T R).B := by
    simp only [Route.B, m.k_sq, Site.B, Ray.site]
    rw [← add_assoc]; rfl
  simp only [Route.J]
  rw [m.A,m.D,b]; rfl

end Mer

theorem comp (T R : ℝ) (y n : V 3) :
    (castRay 0 n).site T R = (castRay y n).comp T R := by
  simp [castRay, Ray.site, Ray.comp, Ray.h]

end Axis

/-! ## Virtual displacement

If G(y,n) is a scalar weight depending on Y, x and z, put
t = −2 ∂Y G, g = ∂z G, k = −∂x G.
The test rate is precisely the derivative of the frozen Hamiltonian
for the following variation of position and momentum.
-/

namespace Virtual

open Route (ax)

def dy (K : Kick) (n : V 3) := -n - K.g • (ax - n 2 • n)
def dp (K : Kick) (y : V 3) := K.k • ax - K.t • y

def line (x v : V 3) (t : ℝ) := x + t • v

theorem origin (x v : V 3) : line x v 0 = x := by simp [line]

theorem linear (x v : V 3) : HasDerivAt (line x v) v 0 :=
  (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul _ _)

theorem slot {f : ℝ → V 3} {d : V 3} (h : HasDerivAt f d 0) (i : Fin 3) :
    HasDerivAt (fun t => f t i) (d i) 0 :=
  (ContinuousLinearMap.proj i : V 3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h

theorem dot {f g : ℝ → V 3} {u v : V 3} (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (u ⬝ᵥ g 0 + f 0 ⬝ᵥ v) 0 := by
  unfold dotProduct
  rw [← sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (slot hf i).mul (slot hg i))

def dn (K : Kick) (y n : V 3) := dp K y - (dp K y ⬝ᵥ n) • n

structure Follows (K : Kick) (f : ℝ → Ray) : Prop where
  q : HasDerivAt (fun t => (f t).q) (-(f 0).du K) 0
  z : HasDerivAt (fun t => (f t).z) ((f 0).dz K) 0
  b : HasDerivAt (fun t => (f t).b) ((f 0).db K) 0
  h : HasDerivAt (fun t => (f t).h) ((f 0).dh K) 0

theorem axial (y : V 3) : y ⬝ᵥ ax = y 2 := by rw [dotProduct_comm, Axis.normal]

theorem follows (K : Kick) {y n : ℝ → V 3} (hy : HasDerivAt y (dy K (n 0)) 0)
    (hn : HasDerivAt n (dn K (y 0) (n 0)) 0) (u : n 0 ⬝ᵥ n 0 = 1) :
    Follows K (fun t => castRay (y t) (n t)) := by
  let r := castRay (y 0) (n 0)
  have Q : HasDerivAt (fun t => y t ⬝ᵥ n t) (-r.du K) 0 := by
    refine (dot hy hn).congr_deriv ?_
    simp only [dy,dn,dp,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      neg_dotProduct,Axis.normal,axial,u,smul_eq_mul,r,castRay,Ray.du,Ray.v,Ray.h]
    rarith
  have e : ax 2 = 1 := Pi.single_eq_same ..
  have Z : HasDerivAt (fun t => n t 2) (r.dz K) 0 := by
    refine (slot hn 2).congr_deriv ?_
    simp only [dn,dp,Pi.sub_apply,Pi.smul_apply,sub_dotProduct,smul_dotProduct,
      Axis.normal,smul_eq_mul,e,r,castRay,Ray.dz,Ray.h,Ray.w]
    rarith
  refine ⟨Q,Z,?_,?_⟩
  · refine ((dot hy hy).sub (Q.pow 2)).congr_deriv ?_
    rw [dotProduct_comm]
    simp only [dy,dotProduct_sub,dotProduct_smul,dotProduct_neg,smul_eq_mul,axial,
      Ray.du,Ray.db,r,castRay,Ray.h,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    rarith
  · refine ((slot hy 2).neg.add (Q.mul Z)).congr_deriv ?_
    simp only [dy,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,e,smul_eq_mul,r,castRay,
      Ray.du,Ray.dh,Ray.w]
    rarith

theorem Follows.delay {K : Kick} {f : ℝ → Ray} (d : Follows K f)
    {T R s a : ℝ} (p : 0 < R) (v : (f 0).Valid)
    (hs : ((f 0).site T R).Active s) (ha : ((f 0).comp T R).Active a) :
    HasDerivAt (fun t => (f t).delay T R s a) ((f 0).slope K T R s a) 0 := by
  have q : HasDerivAt (fun t => T - (f t).q) ((f 0).du K) 0 :=
    (d.q.const_sub T).congr_deriv (neg_neg _)
  have front := Site.hasDeriv (f := fun t => (f t).site T R) q
    (hasDerivAt_const _ R) d.b d.h d.z (Site.c_pos _ hs p v.b).ne'
  have back := Site.hasDeriv (f := fun t => (f t).comp T R)
    (hasDerivAt_const _ T) (hasDerivAt_const _ R) (hasDerivAt_const _ (0:ℝ))
    (hasDerivAt_const _ (0:ℝ)) d.z (Site.c_pos _ ha p le_rfl).ne'
  exact back.sub front

def dir (p : V 3) := (rad p)⁻¹ • p

theorem dir_unit {p : V 3} (nz : rad p ≠ 0) : dir p ⬝ᵥ dir p = 1 := by
  rw [dir, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← rad_sq,
    sq, inv_mul_cancel_left₀ nz, inv_mul_cancel₀ nz]

theorem meridian (K : Kick) {y n : V 3} (m : Axis.Mer y n) (t a : ℝ) :
    cross3 (line y (dy K n) t) (a • line n (dp K y) t) 2 = 0 := by
  have h := m.horiz
  simp [cross3,line,dy,dp,ax] at h ⊢
  rarith [h * (a*(1+t^2*K.t*(-1+K.g*n 2)))]

variable {l : ℕ}

theorem delay_eq (b : Pattern l) (s a : Fin l → ℝ) {y n : V 3} (m : Axis.Mer y n) :
    Route.delay b s a y n =
      ∑ i, b.m i * (castRay y n).delay (b.T i) (b.R i) (s i) (a i) := by
  refine sum_congr rfl (fun i _ => ?_)
  rw [m.zero.J, m.J, Axis.comp _ _ y]
  rfl

theorem variation (K : Kick) (b : Pattern l) (pos : ∀ i, 0 < b.R i)
    (s a : Fin l → ℝ) {y n : V 3} (m : Axis.Mer y n) (u : rad n = 1)
    (hs : ∀ i, ((castRay y n).site (b.T i) (b.R i)).Active (s i))
    (ha : ∀ i, ((castRay y n).comp (b.T i) (b.R i)).Active (a i))
    (zero : Route.delay b s a y n = 0) :
    HasDerivAt (fun t => Route.ham b s a (line y (dy K n) t, line n (dp K y) t))
      (∑ i, b.m i * (castRay y n).slope K (b.T i) (b.R i) (s i) (a i)) 0 := by
  let Y := line y (dy K n)
  let P := line n (dp K y)
  let N t := dir (P t)
  have y0 : Y 0 = y := origin ..
  have p0 : P 0 = n := origin ..
  have r0 : rad (P 0) = 1 := by rw [p0,u]
  have n0 : N 0 = n := by unfold N dir; rw [p0,u,inv_one,one_smul]
  have p : HasDerivAt P (dp K y) 0 := linear ..
  have rad' : HasDerivAt (fun t => rad (P t)) (dp K y ⬝ᵥ n) 0 := by
    have nz : P 0 ⬝ᵥ P 0 ≠ 0 := by rw [p0,m.unit]; exact one_ne_zero
    refine ((dot p p).sqrt nz).congr_deriv ?_
    rw [p0,m.unit,Real.sqrt_one,dotProduct_comm n]; rarith
  have ne : rad (P 0) ≠ 0 := by rw [r0]; exact one_ne_zero
  have nn : HasDerivAt N (dn K y n) 0 := by
    refine ((rad'.inv ne).smul p).congr_deriv ?_
    simp only [Pi.inv_apply,u,p0,inv_one,one_smul,one_pow,div_one,neg_smul,dn,
      sub_eq_add_neg]
  let f t := castRay (Y t) (N t)
  have f0 : f 0 = castRay y n := by unfold f; rw [y0,n0]
  have step : Follows K f := follows K (y := Y) (n := N)
    (by rw [n0]; exact linear ..)
    (by rw [n0,y0]; exact nn)
    (by rw [n0]; exact m.unit)
  have d : HasDerivAt (fun t => Route.delay b s a (Y t) (N t))
      (∑ i, b.m i * (castRay y n).slope K (b.T i) (b.R i) (s i) (a i)) 0 := by
    rw [← f0]
    refine (HasDerivAt.fun_sum (fun i _ =>
      (step.delay (pos i) (by rw [f0]; exact m.valid)
        (by rw [f0]; exact hs i) (by rw [f0]; exact ha i)).const_mul (b.m i))).congr_of_eventuallyEq ?_
    filter_upwards [rad'.continuousAt.eventually_ne ne] with t k
    exact delay_eq b s a (y := Y t) (n := N t) ⟨dir_unit k, meridian K m t _⟩
  refine (rad'.mul d).congr_deriv ?_
  rw [y0,n0,zero,r0,mul_zero,one_mul,zero_add]

theorem derivative {G : V 3 × V 3 → ℝ} {y n : V 3} (g : DifferentiableAt ℝ G (y,n))
    (u v : V 3) :
    HasDerivAt (fun t => G (line y u t, line n v t)) (fderiv ℝ G (y,n) (u,v)) 0 := by
  have h : HasFDerivAt G (fderiv ℝ G (y,n)) (line y u 0, line n v 0) := by
    rw [origin,origin]; exact g.hasFDerivAt
  exact h.comp_hasDerivAt _ ((linear y u).prodMk (linear n v))

end Virtual

/-! ## The reduced test -/

structure Weight where
  G : V 3 × V 3 → ℝ
  smooth : ContDiff ℝ 1 G
  bound : ∃ C, ∀ z, |G z| ≤ C
  kick : Ray → Kick
  formula (y n u v : V 3) :
    let K := kick (castRay y n)
    fderiv ℝ G (y,n) (u,v) = K.g * v 2 + K.k * u 2 - K.t * (y ⬝ᵥ u)

structure Probe (l : ℕ) extends Ray where
  s : Fin l → ℝ
  a : Fin l → ℝ

variable {l : ℕ}

namespace Probe

variable (p : Probe l) (b : Pattern l)

def tick (i : Fin l) := b.m i * p.delay (b.T i) (b.R i) (p.s i) (p.a i)
def speed (K : Kick) (i : Fin l) := p.rate K (b.T i) (b.R i) (p.s i) (p.a i)
def gain (K : Kick) (i : Fin l) := weight b i * p.speed b K i

structure Admissible : Prop where
  valid : p.Valid
  strong (i) : p.Strong (b.T i) (b.R i) (p.s i) (p.a i)
  zero : ∑ i, p.tick b i = 0

end Probe

def tol (k : ℕ) := target / (2 * (k+1))

theorem tolerance (k : ℕ) : 0 < tol k := by
  unfold tol target; positivity

open Virtual

theorem test (W : Weight) (b : Pattern l) (rp : ∀ i, 0 < b.R i) (mp : ∀ i, 0 < b.m i)
    (k : ℕ)
    (h : ∀ p : Probe l, p.Admissible b → -tol k ≤ ∑ i, p.gain b (W.kick p.toRay) i) :
    Route.Pass b k := by
  refine ⟨W.G, W.smooth, W.bound, ?_⟩
  rintro y n X P hn hc ⟨s,a,hs,ha,hz,eval⟩
  let r := castRay y n
  let K := W.kick r
  have transfer :
      -(n ⬝ᵥ X) + fderiv ℝ W.G (y,n) (P,-X + (X ⬝ᵥ n) • n) =
      fderiv ℝ (Route.ham b s a) (y,n) (dy K n, dp K y) := by
    rw [W.formula, eval]
    simp only [dy,dp,dotProduct_sub,dotProduct_smul,dotProduct_neg,
      Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,axial,
      dotProduct_comm n X,dotProduct_comm y P]
    unfold K r
    rarith
  rw [transfer, neg_div]
  change -tol k ≤ _
  by_cases diff : DifferentiableAt ℝ (Route.ham b s a) (y,n)
  swap
  · rw [fderiv_zero_of_not_differentiableAt diff, zero_apply]
    exact neg_nonpos.mpr (tolerance k).le
  have m : Axis.Mer y n := ⟨by rw [← rad_sq,hn,one_pow], hc⟩
  have zero : Route.delay b s a y n = 0 := by
    simpa only [Route.ham,hn,inv_one,one_smul,one_mul] using hz
  have live (i) : (r.site (b.T i) (b.R i)).Active (s i) := by
    have h := hs i; rw [m.D] at h; exact h
  have back (i) : (r.comp (b.T i) (b.R i)).Active (a i) := by
    have h := ha i; rw [m.zero.D, Axis.comp _ _ y] at h; exact h
  rw [(derivative diff _ _).unique (variation K b rp s a m hn live back zero)]
  choose s' a' ok tick slope using fun i => r.endpoint K (live i) (back i)
  let p : Probe l := ⟨r,s',a'⟩
  have good : p.Admissible b := by
    refine ⟨m.valid,ok,?_⟩
    rw [delay_eq b s a m] at zero
    exact (sum_congr rfl (fun i _ => congrArg (b.m i * ·) (tick i))).trans zero
  refine (h p good).trans (sum_le_sum fun i _ => ?_)
  rw [Probe.gain, Probe.speed, weight, Ray.rate, ← mul_assoc, div_mul_cancel₀ _ (rp i).ne']
  exact mul_le_mul_of_nonneg_left (slope i) (mp i).le

theorem offending (W : Weight) (b : Pattern l) (sh : b.Shape)
    (k : ℕ) (neg : ¬Route.Pass b k) :
    ∃ p : Probe l, p.Admissible b ∧ ∑ i, p.gain b (W.kick p.toRay) i < -tol k := by
  by_contra h
  exact neg (test W b sh.R_pos sh.m_pos k (fun p g =>
    le_of_not_gt fun l => h ⟨p,g,l⟩))

/-! ## Constructing the weight

τ sets the angular scale. A saturated cusp in the *tilted*
angle (`tilt`), plus a smaller cusp in height x with the opposite
sign. Smooth both through a tiny width. Use a common cutoff in
Y (squared distance).
-/

structure Dial where
  L : ℝ
  τ : ℝ
  κ : ℝ

namespace Dial

def chip (x : ℝ) := (max x 0)^2

theorem chip_d (x : ℝ) : HasDerivAt chip (2*max x 0) x := by
  have right (p : 0 ≤ x) : HasDerivWithinAt chip (2*max x 0) (Set.Ici 0) x := by
    have d := ((hasDerivAt_id' x).pow 2).congr_deriv (g' := 2*max x 0)
      (by simp [max_eq_left p])
    have e (y) (hy : 0 ≤ y) : chip y = y^2 := by rw [chip,max_eq_left hy]
    exact d.hasDerivWithinAt.congr e (e x p)
  have left (p : x ≤ 0) : HasDerivWithinAt chip (2*max x 0) (Set.Iic 0) x := by
    rw [max_eq_right p,mul_zero]
    have e (y) (hy : y ≤ 0) : chip y = 0 := by rw [chip,max_eq_right hy]; rarith
    exact (hasDerivAt_const x 0).hasDerivWithinAt.congr e (e x p)
  rcases lt_trichotomy x 0 with n|z|p
  · exact (left n.le).hasDerivAt (Iic_mem_nhds n)
  · rw [← hasDerivWithinAt_univ, ← (Set.Iic_union_Ici : Set.Iic (0:ℝ) ∪ _ = _)]
    exact (left z.le).union (right z.ge)
  · exact (right p.le).hasDerivAt (Ici_mem_nhds p)

theorem chip_smooth : ContDiff ℝ 1 chip := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (chip_d x).differentiableAt, ?_⟩
  have e : deriv chip = fun x => 2*max x 0 := funext fun x => (chip_d x).deriv
  rw [e]; exact continuous_const.mul (continuous_id.max continuous_const)

variable (d : Dial)

structure OK : Prop where
  l : 1 ≤ d.L
  t : 0 < d.τ
  k : 0 < d.κ
  small : d.κ ≤ 1

def ε := d.κ^2
def ρ (x : ℝ) := √(x^2 + d.ε^2)
def damp (x : ℝ) := d.τ / (d.τ + d.ρ x)
def sign (x : ℝ) := x / d.ρ x
def core (z x : ℝ) := 2*d.L + 2 - d.ρ x - d.damp (z-d.κ*x)

def tilt (r : Ray) := r.z - d.κ*r.x
def χ (r : Ray) := chip (d.L-r.Y)
def g (r : Ray) := d.τ * d.χ r * (d.damp (d.tilt r))^2 * d.sign (d.tilt r)

def kick (r : Ray) : Kick where
  t := d.τ^2 * (4 * max (d.L-r.Y) 0 * d.core r.z r.x)
  g := d.g r
  k := d.κ * d.g r + d.τ^2 * d.χ r * d.sign r.x

def G (v : V 3 × V 3) := d.τ^2 * chip (d.L - v.1 ⬝ᵥ v.1) * d.core (v.2 2) (-v.1 2)

namespace OK

variable {d : Dial} (ok : d.OK)
include ok

theorem ep : 0 < d.ε := pow_pos ok.k _
theorem tiny : d.ε ≤ 1 :=
  (pow_le_pow_left₀ ok.k.le ok.small 2).trans_eq (one_pow _)
theorem pos (x : ℝ) : 0 < x^2 + d.ε^2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ok.ep _)

theorem rad_pos (x : ℝ) : 0 < d.ρ x := Real.sqrt_pos_of_pos (ok.pos x)
theorem den (x : ℝ) : 0 < d.τ + d.ρ x := add_pos ok.t (ok.rad_pos x)
theorem damp_pos (x : ℝ) : 0 < d.damp x := div_pos ok.t (ok.den x)
theorem damp_le (x : ℝ) : d.damp x ≤ 1 :=
  (div_le_one (ok.den x)).mpr (le_add_of_nonneg_right (ok.rad_pos x).le)

theorem smooth : ContDiff ℝ 1 d.G := by
  have r : ContDiff ℝ 1 d.ρ :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => (ok.pos x).ne')
  have f : ContDiff ℝ 1 d.damp :=
    contDiff_const.div (contDiff_const.add r) (fun x => (ok.den x).ne')
  have y : ContDiff ℝ 1 (fun v : V 3 × V 3 => d.L - v.1 ⬝ᵥ v.1) := by
    unfold dotProduct
    fun_prop
  have x : ContDiff ℝ 1 (fun v : V 3 × V 3 => -v.1 2) := by fun_prop
  have z : ContDiff ℝ 1 (fun v : V 3 × V 3 => v.2 2 - d.κ*(-v.1 2)) := by fun_prop
  exact ((contDiff_const (c := d.τ^2)).mul (chip_smooth.comp y)).mul
    (((contDiff_const (c := 2*d.L+2)).sub (r.comp x)).sub (f.comp z))

theorem nonneg {x : ℝ} (h : x^2 ≤ d.L) (z : ℝ) : 0 ≤ d.core z x := by
  have e : d.ρ x ≤ 2*d.L+1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by rarith [ok.l], by
      rarith [ok.l,h,pow_le_pow_left₀ ok.ep.le ok.tiny 2, sq_nonneg d.L]⟩
  unfold core
  rarith [e, ok.damp_le (z-d.κ*x)]

theorem bounded : ∃ C, ∀ v, |d.G v| ≤ C := by
  have p : 0 ≤ 2*d.L+2 := by rarith [ok.l]
  refine ⟨d.τ^2 * d.L^2 * (2*d.L+2), fun v => ?_⟩
  have r := Axis.reach v.1
  unfold G chip
  rcases le_total d.L (v.1 ⬝ᵥ v.1) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), sq 0, mul_zero,mul_zero,zero_mul,abs_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) p
  rw [max_eq_left (sub_nonneg.mpr h)]
  have a := ok.nonneg (x := -v.1 2) (by rw [neg_sq]; exact r.trans h) (v.2 2)
  have b : d.core (v.2 2) (-v.1 2) ≤ 2*d.L+2 := by
    unfold core
    rarith [ok.rad_pos (-v.1 2), ok.damp_pos (v.2 2-d.κ*(-v.1 2))]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) a)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ ((sq_nonneg _).trans r)) 2)
    (sq_nonneg _)) b a (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem rad_d (x : ℝ) : HasDerivAt d.ρ (d.sign x) x := by
  refine ((((hasDerivAt_id' x).pow 2).add_const (d.ε^2)).sqrt (ok.pos x).ne').congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one,sign,ρ]
  exact mul_div_mul_left _ _ (by rarith)

def amp (d : Dial) (x : ℝ) := d.τ / (d.τ + d.ρ x)^2 * d.sign x

theorem damp_d (x : ℝ) : HasDerivAt d.damp (-amp d x) x := by
  refine ((hasDerivAt_const x d.τ).div ((ok.rad_d x).const_add d.τ)
    (ok.den x).ne').congr_deriv ?_
  rw [zero_mul,zero_sub,neg_div,amp,div_mul_eq_mul_div]

omit ok in
theorem amp_eq (r : Ray) :
    d.τ^2 * d.χ r * amp d (d.tilt r) = d.g r := by
  unfold amp g damp
  rw [div_pow]
  simp only [div_eq_mul_inv]; rarith

theorem formula (y n u v : V 3) :
    let K := d.kick (castRay y n)
    fderiv ℝ d.G (y,n) (u,v) = K.g * v 2 + K.k * u 2 - K.t * (y ⬝ᵥ u) := by
  apply (derivative ((ok.smooth.differentiable one_ne_zero) (y,n)) u v).unique
  have Y := (dot (linear y u) (linear y u)).const_sub d.L
  have x := (slot (linear y u) 2).neg
  have z := (slot (linear n v) 2).sub (x.const_mul d.κ)
  have a := ((chip_d _).comp _ Y).const_mul (d.τ^2)
  have b := (((ok.rad_d _).comp _ x).const_sub (2*d.L+2)).sub ((ok.damp_d _).comp _ z)
  refine (a.mul b).congr_deriv ?_
  simp only [Pi.sub_apply,Pi.neg_apply,Function.comp_apply,origin,
    dotProduct_comm u y,kick]
  rw [← amp_eq, χ, castY]
  simp only [tilt,castRay,core]
  rarith

def weight : Weight where
  G := d.G
  smooth := ok.smooth
  bound := ok.bounded
  kick := d.kick
  formula := ok.formula

end OK
end Dial

/-! ## Canonical model values -/

namespace Site

def ideal (z : ℝ) : Site := ⟨-1,1,0,0,z⟩
def flat (u r : ℝ) : Site := ⟨u,r,0,0,0⟩

theorem D_ideal (z : ℝ) : (ideal z).D = z := by
  simp only [D,ideal]; rarith

theorem c_ideal (z s : ℝ) : (ideal z).c s = (1+s*z)/2 := by
  rw [c,D_ideal]; simp only [B,ideal]; rarith

theorem A_ideal (z : ℝ) : (ideal z).A = 0 := by
  rw [A,D_ideal]; simp only [ideal]; rarith

theorem tilt_zero (s : ℝ) : (ideal 0).tilt s = s/2 := by
  rw [tilt,L,c_ideal,A_ideal,dA,D_ideal]
  simp only [dc,dB,dD,ideal]
  rw [mul_zero s,add_zero]
  norm_num
  rarith

theorem clean (S : Site) (s u b h z : ℝ) (a : S.A = 0) (p : S.c s ≠ 0) :
    4 * S.c s * S.L s u b h z = 2*S.dc s u b h z - S.dA u b h z := by
  rw [L,a, zero_mul, sub_zero]
  generalize S.c s = c at *
  field_simp
  rarith

theorem L_ideal {z s : ℝ} (p : (ideal z).c s ≠ 0) (pure : |s| = 1) (h : ℝ) :
    (ideal z).L s 1 0 h 0 = -(s*z+s*h)/2 := by
  apply mul_left_cancel₀ (mul_ne_zero (by rarith : (4:ℝ) ≠ 0) p)
  rw [clean _ _ _ _ _ _ (A_ideal z) p,c_ideal,dA,D_ideal]
  simp only [dc,dB,dD,ideal]
  have e : s^2 = 1 := by rw [← sq_abs,pure,one_pow]
  rarith [e * (z*(z+h))]

theorem c_flat (u r s : ℝ) : (flat u r).c s = (u^2+r^2)/4 := by
  simp only [c,B,D,flat]; rarith

theorem J_flat (u s : ℝ) {r : ℝ} (p : 0 < r) :
    (flat u r).J s = -Pair.F u r + 1/2 - Real.log 4/2 := by
  have d : u^2+r^2 ≠ 0 := by positivity
  rw [J,c_flat,Real.log_div d (by rarith),Pair.F,A]
  simp only [flat,zero_mul]
  have e : 4*((u^2+r^2)/4) = u^2+r^2 := by rarith
  rw [e]
  simp only [div_eq_mul_inv]
  rarith [mul_inv_cancel₀ d]

theorem L_flat (u s : ℝ) {r : ℝ} (p : 0 < r) :
    (flat u r).L s 1 0 0 0 = Pair.f u r := by
  have nz : (flat u r).c s ≠ 0 := by rw [c_flat]; positivity
  apply (hasDeriv (f := fun t => flat t r) (hasDerivAt_id' u) (hasDerivAt_const _ r)
    (hasDerivAt_const _ 0) (hasDerivAt_const _ 0) (hasDerivAt_const _ 0) nz).unique
  simp only [J_flat _ _ p]
  exact ((((F_deriv u p).neg).add_const _).sub_const _).congr_deriv (neg_neg _)

theorem L_step (S : Site) (s u b h : ℝ) {k : ℝ} (nz : k ≠ 0) :
    S.L s u b h 0 = k * (S.zoom k).L s u (b*k) h 0 := by
  rw [← S.L_zoom _ _ _ _ _ nz, ← Site.hom, mul_zero]
  rw [mul_comm u, mul_comm h, sq, ← mul_assoc b, mul_comm (b*k)]

theorem tilt_zoom (S : Site) (s : ℝ) {k : ℝ} (nz : k ≠ 0) :
    S.tilt s = (S.zoom k).tilt s := by
  rw [tilt, ← S.L_zoom _ _ _ _ _ nz, zero_mul,zero_mul]; rfl

end Site

def calm : Kick := ⟨0,0,0⟩

namespace Ray

variable (r : Ray) (K : Kick) (T R s a : ℝ)

def spot := (r.site T R).zoom R⁻¹
def center := (r.comp T R).zoom R⁻¹
def swing := (r.center T R).tilt a - (r.spot T R).tilt s

theorem scaled (p : R ≠ 0) :
    r.rate K T R s a =
      -(r.spot T R).L s (r.du K) (r.db K * R⁻¹) (r.dh K) 0 +
        R * (r.swing T R s a * r.dz K) := by
  have nz := inv_ne_zero p
  unfold rate slope swing center spot
  rw [(r.comp T R).split, (r.site T R).split,
    Site.zero, Site.L_step (r.site T R) _ _ _ _ nz,
    Site.tilt_zoom (r.site T R) s nz, Site.tilt_zoom (r.comp T R) a nz]
  rarith [(mul_inv_cancel₀ p) *
    (((r.site T R).zoom R⁻¹).L s (r.du K) (r.db K*R⁻¹) (r.dh K) 0)]

theorem quiet :
    r.slope calm T R s a = -(r.site T R).L s 1 0 0 0 := by
  simp [slope,du,dz,db,dh,v,calm,Site.zero]

theorem calm_zoom {k : ℝ} (nz : k ≠ 0) :
    r.rate calm T R s a = -(R*k * ((r.site T R).zoom k).L s 1 0 0 0) := by
  rw [rate,quiet,Site.L_step _ _ _ _ _ nz,zero_mul,mul_neg,mul_assoc]

theorem delay_zoom (v : r.Valid) (p : 0 < R) (u : r.Strong T R s a) :
    r.delay T R s a = (r.center T R).J a - (r.spot T R).J s := by
  rw [delay, center, spot,
    Site.J_zoom _ (inv_ne_zero p.ne') (Site.c_pos _ u.back p le_rfl).ne',
    Site.J_zoom _ (inv_ne_zero p.ne') (Site.c_pos _ u.live p v.b).ne']
  rarith

def coeff := ((r.spot T R).u^2 + (r.spot T R).r^2 - (r.spot T R).b)/2 +
  (r.spot T R).u * r.q * R⁻¹

def beta := (-(r.spot T R).u / r.coeff T R) * R⁻¹

theorem D_angle (c : r.coeff T R ≠ 0) :
    (r.spot T R).D = r.coeff T R * (r.z - r.beta T R * r.x) := by
  have z : (r.spot T R).z = r.z := rfl
  have h : (r.spot T R).h = (r.x+r.q*r.z)*R⁻¹ := rfl
  rw [Site.D,z,h,beta,mul_sub,← mul_assoc,← mul_assoc,← mul_assoc, mul_div_cancel₀ _ c, coeff]
  rarith

variable {r T R s a} in
theorem Strong.angles (u : r.Strong T R s a) (p : 0 < R) (c : 0 < r.coeff T R) :
    0 ≤ a*r.z ∧ 0 ≤ s*(r.z - r.beta T R * r.x) := by
  constructor
  · have h : 0 ≤ a*(r.comp T R).D := by rw [u.back.2]; exact abs_nonneg _
    simp only [comp,Site.D,sub_zero,mul_zero,add_zero] at h
    rw [← mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h (by positivity)
  · have e : (r.spot T R).Active s := Site.active_zoom _ _ u.live
    have h : 0 ≤ s*(r.spot T R).D := by rw [e.2]; exact abs_nonneg _
    rw [r.D_angle _ _ c.ne', mul_left_comm] at h
    exact nonneg_of_mul_nonneg_right h c

end Ray

/-! ## The two switch cases

Real inequalities used for chambers on a much larger scale.
The angular test after rescaling sees the same sign graph at two
nearby angles z and z − β x (compensator and field).

* If both signs are the same, we pay using the axial and tilted
  angles; the tilt is *between* the two tests.
* If opposite, both angles are tiny; we'll gain on the angular
  derivative discrepancy instead. Precisely here the derivative
  of the height term is favorable, as is the cutoff variation.

The `toll` below measures the gain which survives *both* cases
and so accumulates from all these chambers. It tests the cusp scale
even in height (via the tiny tilt).
-/

namespace Dial

def aperture (d : Dial) (r : Ray) := max (|r.z|/2) (d.κ * |r.x|)

def toll (d : Dial) (r : Ray) :=
  |r.z| + d.τ * d.χ r * (d.damp (d.tilt r))^2 * |d.sign (d.aperture r)| * r.w

theorem χ_nonneg (d : Dial) (r : Ray) : 0 ≤ d.χ r := sq_nonneg _

theorem sign_pay {a x : ℝ} (p : |a| = 1) (h : 0 ≤ a*x) : a*x = |x| :=
  calc a*x = |a*x| := (abs_of_nonneg h).symm
       _ = |x| := by rw [abs_mul,p,one_mul]

namespace OK

variable {d : Dial} (ok : d.OK)
include ok

theorem rad_sq (x : ℝ) : (d.ρ x)^2 = x^2 + d.ε^2 :=
  Real.sq_sqrt (ok.pos x).le

theorem sign_mono {x y : ℝ} (h : |x| ≤ |y|) :
    |d.sign x| ≤ |d.sign y| := by
  apply sq_le_sq.mp
  rw [sign,sign,div_pow,div_pow]
  apply (div_le_div_iff₀ (pow_pos (ok.rad_pos _) _) (pow_pos (ok.rad_pos _) _)).mpr
  rw [ok.rad_sq,ok.rad_sq]
  rarith [mul_le_mul_of_nonneg_right (sq_le_sq.mpr h) (sq_nonneg d.ε)]

theorem paid {a x : ℝ} (p : |a| = 1) (h : 0 ≤ a*x) :
    a * d.sign x = |d.sign x| := by
  apply sign_pay p
  rw [sign, ← mul_div_assoc]
  exact div_nonneg h (ok.rad_pos _).le

theorem sign_le (x : ℝ) : |d.sign x| ≤ 1 := by
  rw [sign, abs_div, abs_of_pos (ok.rad_pos x), div_le_one (ok.rad_pos x)]
  apply le_of_sq_le_sq _ (ok.rad_pos x).le
  rw [sq_abs,ok.rad_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {r : Ray}

theorem matched {β a : ℝ} (w : 0 ≤ r.w)
    (b : 2*d.κ ≤ β) (p : |a| = 1) (z : 0 ≤ a*r.z)
    (h : 0 ≤ a*(r.z - β*r.x)) :
    d.toll r ≤ a*r.z + a*d.g r*r.w := by
  have second : 0 ≤ a*(r.z - 2*d.κ*r.x) := by
    rcases le_total (a*r.x) 0 with s|s
    · rarith [z, mul_nonpos_of_nonneg_of_nonpos ok.k.le s]
    · rarith [h,mul_le_mul_of_nonneg_right b s]
  have t : 0 ≤ a*d.tilt r := by unfold tilt; rarith [z,second]
  have g : |d.aperture r| ≤ |d.tilt r| := by
    rw [aperture, abs_of_nonneg (le_max_of_le_left (by positivity)), ← sign_pay p t,
      ← sign_pay p z]
    have e : |r.x| = |a*r.x| := by rw [abs_mul,p,one_mul]
    rw [e,show d.κ*|a*r.x| = |d.κ*(a*r.x)| by rw [abs_mul d.κ,abs_of_pos ok.k]]
    unfold tilt
    exact max_le (by rarith [second]) (abs_le.mpr ⟨by rarith [z],by rarith [second]⟩)
  have sg := ok.sign_mono g
  rw [← ok.paid p t] at sg
  rw [toll,sign_pay p z,Dial.g]
  rw [mul_left_comm a (_ * _ * _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sg
    (mul_nonneg (mul_nonneg ok.t.le (χ_nonneg _ _)) (sq_nonneg _))) w)

theorem timegood (v : r.Valid) : 0 ≤ (d.kick r).t := by
  change 0 ≤ d.τ^2 * (4 * max (d.L-r.Y) 0 * d.core r.z r.x)
  rcases le_total d.L r.Y with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero,zero_mul,mul_zero]
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by rarith) (le_max_right ..))
      (ok.nonneg (v.x.trans h) _))

theorem mismatched {β a R swing : ℝ} (v : r.Valid)
    (b : 0 < β) (b1 : β ≤ 1) (q : β*r.q ≥ -1)
    (p : |a| = 1) (z : 0 ≤ a*r.z) (h : a*(r.z - β*r.x) ≤ 0)
    (sep : 2*d.κ ≤ d.τ)
    (boost : 4 ≤ R*swing*a*d.τ) :
    d.toll r ≤ |r.z| - a*d.g r*r.w + 2*(R*(swing*r.dz (d.kick r))) := by
  have band : a*r.z ≤ β*(a*r.x) := by rarith [h]
  have x : 0 ≤ a*r.x := nonneg_of_mul_nonneg_right (z.trans band) b
  have th : 0 ≤ a*r.h := by
    apply nonneg_of_mul_nonneg_right _ b
    unfold Ray.h
    rarith [band,mul_le_mul_of_nonneg_right q z]
  have zx : a*r.z ≤ a*r.x := band.trans (mul_le_of_le_one_left x b1)
  have ap : |d.aperture r| ≤ |r.x| := by
    rw [aperture, abs_of_nonneg (le_max_of_le_left (by positivity)),
      ← sign_pay p z, ← sign_pay p x]
    exact max_le (by rarith [x,zx]) (mul_le_of_le_one_left x ok.small)
  have tilt : |d.tilt r| ≤ |r.x| := by
    have e : |d.tilt r| = |a*d.tilt r| := by rw [abs_mul,p,one_mul]
    rw [e, ← sign_pay p x, Dial.tilt, abs_le]
    exact ⟨by rarith [z,mul_le_of_le_one_left x ok.small],
      by rarith [zx,mul_nonneg ok.k.le x]⟩
  let P := d.τ * d.χ r * |d.sign r.x|
  have c := mul_nonneg ok.t.le (χ_nonneg d r)
  have pp : 0 ≤ P := mul_nonneg c (abs_nonneg _)
  have cmp (y) (l : |y| ≤ |r.x|) :
      d.τ * d.χ r * (d.damp (d.tilt r))^2 * |d.sign y| ≤ P := by
    refine mul_le_mul (mul_le_of_le_one_right c ?_) (ok.sign_mono l) (abs_nonneg _) c
    exact (pow_le_pow_left₀ (ok.damp_pos _).le (ok.damp_le _) 2).trans_eq (one_pow _)
  have g : |a*d.g r| ≤ P := by
    rw [abs_mul,p,one_mul,Dial.g,abs_mul, abs_of_nonneg (mul_nonneg c (sq_nonneg _))]
    exact cmp _ tilt
  have k : d.τ * P ≤ 2*a*(d.kick r).k := by
    have bad := mul_le_mul_of_nonneg_left (abs_le.mp g).1 ok.k.le
    have err := mul_le_mul_of_nonneg_right sep pp
    simp only [kick]
    unfold P at bad err ⊢
    rarith [bad, err, (ok.paid p x) * (d.τ^2 * d.χ r)]
  have ang : d.τ * P * r.w ≤ 2*a*r.dz (d.kick r) := by
    unfold Ray.dz
    rarith [mul_le_mul_of_nonneg_right k v.w, mul_nonneg th (ok.timegood v)]
  have good : 2*P*r.w ≤ 2*R*swing*r.dz (d.kick r) := by
    have pos : 0 ≤ R*swing*a := nonneg_of_mul_nonneg_left (by rarith [boost]) ok.t
    have sq : a^2 = 1 := by rw [← sq_abs,p,one_pow]
    rarith [mul_le_mul_of_nonneg_left ang pos,
      mul_le_mul_of_nonneg_right (show 2 ≤ R*swing*a*d.τ by rarith [boost]) (mul_nonneg pp v.w),
      sq * (R*swing*r.dz (d.kick r))]
  unfold toll
  rarith [good,mul_le_mul_of_nonneg_right (abs_le.mp g).2 v.w,
    mul_le_mul_of_nonneg_right (cmp _ ap) v.w]

end OK
end Dial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue
