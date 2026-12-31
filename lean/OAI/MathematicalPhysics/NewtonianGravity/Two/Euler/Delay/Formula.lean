module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Defs

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay

/-- Extra operations on the scalars: square root, signed cube root,
and division with result clamped to specified bounds. -/
class Extra (R : Type) where
  root : R → R
  cbrt : R → R
  clipDiv : R → R → R → R → R

export Extra (root cbrt clipDiv)

noncomputable instance : Extra ℝ where
  root := Real.sqrt
  cbrt x := Classical.epsilon fun y => y^3 = x
  clipDiv lo hi x y := min hi (max lo (x/y))

/-- Parameters a, δ (V.1). -/
structure Param (R : Type) where
  a : R
  δ : R

namespace Param

variable {R : Type} [Zero R] [One R] [NatCast R] [Add R] [Sub R] [Neg R]
  [Mul R] [Div R] [Pow R ℕ] [Extra R] [Max R] [Min R] (p : Param R)

/-! ## Mass normalization; Jacobi slope coordinate s -/

def b := 1 - p.a

-- D = 1/(c δ³)
def den :=
  let w := 1 - p.δ
  1 + w * (1 + w)
def num := (1 - p.δ)^3 * (1 + p.a*p.δ*(1+p.δ)) - p.b*p.δ^3
def D := p.den / p.num
def ci := p.δ^3 * p.D
def σ := p.b * p.ci

/-- cos² and sin² of the opening. -/
def A := p.a / (1 + p.σ)
def B := 1 - p.A
def AB := 1/4 - (1/2 - p.A)^2
def Q := root p.AB

-- α = 1−s at Euler; rho = α/δ
def rho := 1 + p.σ * (1 - p.δ) / (1 + p.σ * p.δ)
def α := p.δ * p.rho
def s0 := 1 - p.α
def g := 1 - p.B * p.α

-- L = A+B s² is the squared metric scale.
def L (s : R) := 1 - p.B * (1 - s^2)
def f (s : R) := root (p.L s)
def f0 := p.f p.s0

-- Tangents of the Euler angles from walls A and B
def tanA := p.B * p.s0 / p.Q
def β := p.Q * p.α / p.g

-- Potential perturbation over AB α², written using r = α/(1-s).
def H := p.D / p.rho * (1 + p.σ * p.δ)^2
def C := p.D / p.rho^3 / p.B
def pressure (s r : R) :=
  p.H*r + p.α*p.C * (1 + p.σ + p.b*(1-s)) / (1 + p.σ*s)
def pressure0 := p.pressure p.s0 1

-- γ: Euler reference speed in the modified units. Γ its deviation
-- from 1 over AB α².
def gTerm :=
  1/p.s0 + (1+p.B*p.α/p.s0)/(p.g+p.f0) + p.f0*p.pressure0
def γ := root (1 + p.AB * p.α^2 * p.gTerm)
def Γ := p.gTerm / (1 + p.γ)

/-- Conversion factor: γ of V = lambda × γ here. -/
def lambda := root (1 - p.a * p.ci / (1 + p.ci))

/-! ## Local chart and early arc -/

-- q=z²−1 near Euler. J is the smooth remainder encoding the
-- normalized potential: (V/V*−1) z² = (β q)² J.
def distSq (q : R) := 1 + (p.β * q)^2

-- Gap ratios in projection are 1−uA q, 1+q, 1+uC q.
def rProj := (p.s0 - p.σ * p.A / p.B) / (1 + p.σ * p.s0)
def uA := p.A * p.α / (p.g * p.s0)
def uC := p.α / p.g * p.B * p.rProj

-- Weights after using stationarity
def w0 := p.f0 / p.γ^2
def wA := p.w0 * p.A / p.s0^3
def wB := p.w0 * p.g^2 * p.H
def wC := p.w0 * p.rProj^2 * p.B * (1 + p.σ*p.δ) * (1 + p.ci)

def J (z : R) :=
  let q := z^2 - 1
  let d := root (p.distSq q)
  z^2 / (1+d) + d * (p.wB + z^2 * (p.wA/(1 - p.uA*q) + p.wC/(1 + p.uC*q)))

-- Early arc: z = z0+x; dependent variables (M,N)
def earlyP := 1/2 + root (1/4 + 4 * p.J 1)
def earlyInit : R × R :=
  (p.earlyP / 2, 3/4 * (1 + (3/2) / (p.earlyP - 3/2)))

def earlyV (x M : R) := (p.β*x)^2 * M - 1
def earlyW (z0 x M : R) :=
  let z := z0 + x
  root ((z+z0)^2 * p.J z + z^2 * (1 - p.earlyV x M) * M)

def earlyField (z0 x : R) (r : R × R) : R × R :=
  let z := z0 + x
  let d := p.distSq (z^2-1)
  let W := p.earlyW z0 x r.1
  (W / (2*d), 3/2 * z^2 * (r.1 - p.earlyV x r.1 * r.2) / (W*d))

/-! ## Far arc -/

-- m=A+B u; n=A s+B
def m (u : R) := 1 - p.B * (1-u)
def n (s : R) := 1 - p.A * (1-s)

-- Entry at z=3/2. tE=(1−sE)/α; eE=(1−uE)/α; kE=(1−uE³)/α.
def tE := (9/4) / (1 + p.B * p.s0 * p.α / p.g * (5/4))
def sE := 1 - p.α * p.tE
def uE := root p.sE
def eE := p.tE / (1 + p.uE)
def kE := p.eE + p.uE * p.tE
def yE := cbrt (1/p.kE)
def fE := p.f p.sE
def Zv :=
  (p.eE^2 + p.tE^2/(p.fE + p.m p.sE)) / (p.m p.uE + root p.fE)
def Zt :=
  ((1 - p.B*(p.α*p.kE))*p.Zv - p.eE*p.kE) / root p.fE

/-- Transform (M,N) at the early endpoint to (ξ,η). -/
def enter (x : R) (r : R × R) : R × R :=
  (p.yE * (root p.fE * (p.γ*x^2*r.1/p.g^2 - p.Γ) - p.Zv),
    (p.fE * root p.fE / p.γ * (x^2*r.2/p.g^2 + p.Γ) + p.Zt) / p.kE)

-- Return
def uF := -root p.s0
def kF := 1 - p.s0 * p.uF
def yF := cbrt (p.α/p.kF)

-- y falls from yE to yF. k=1−u³, y³=α/k.
-- The clamps let us use known bounds on k, u and α/(1−s).
def u (y : R) :=
  min p.uE (max p.uF (cbrt (1 - clipDiv 0 2 p.α (y^3))))

def kk (y : R) := 3/4 + (p.u y + 1/2)^2
def ratio (y : R) := clipDiv 0 1 (y^3 * p.kk y) (1 + p.u y)

def d0 (y ξ : R) :=
  let u := p.u y
  1 + y^3 * p.m u * u^2 * (y^2*ξ)
def F (y ξ : R) :=
  let s := (p.u y)^2
  p.pressure s (p.ratio y) - p.n s * (y^2*ξ)^2
def d (y ξ : R) :=
  let s := (p.u y)^2
  root ((p.d0 y ξ)^2 + s * p.L s * (y^3)^2 * p.F y ξ)
def denom (y ξ : R) := p.d0 y ξ + p.d y ξ
def G (y ξ : R) := p.F y ξ / p.denom y ξ

/-- Field with sign for decreasing y. -/
def farField (y : R) (r : R × R) : R × R :=
  let u := p.u y
  let s := u^2
  let G := p.G y r.1
  let h := ((1+u)*r.1 - s*y*G) / p.kk y -
    y^3 * (p.n s * r.1 + s*p.m u*y*G) * r.2
  (G, 3*y*h / p.d y r.1)

/-! ## Last arc and delay -/

-- Decode the far endpoints as (v,Y).
def vDen := p.γ * root p.f0
def vBase := -p.m p.uF / p.vDen
def vTerm := p.kF * p.Q * p.g * p.yF^2 / p.vDen
def tBase :=
  p.g / p.Q * ((p.B/p.s0 + p.AB*p.α*p.pressure0)*p.vBase +
    p.γ*p.B*p.uF/(p.f0 * root p.f0))
def tTerm := p.kF * p.Q * p.g * p.γ / (p.f0 * root p.f0)
def farV (ξ : R) := p.vBase + p.β*p.vTerm*ξ
def farY (r : R × R) := p.tBase + p.tTerm*r.2 - p.vTerm*r.1

-- Last arc: z from −1 to 1, variables (adv,Y)
def lastV (vA adv : R) := vA + p.β * adv
def lastJ (z : R) := (p.β * (z^2-1))^2 * p.J z
def lastW (z v : R) := root (z^2 * (1-v^2) + p.lastJ z)

def lastField (vA z : R) (r : R × R) : R × R :=
  let v := p.lastV vA r.1
  let d := p.distSq (z^2-1)
  let W := p.lastW z v
  let j := p.lastJ z
  let Wj := clipDiv 0 (root j) j W
  let Wz := (W - Wj)/(1-v^2)
  (W/d, (2*W - 3*(Wj + Wz*p.β*v*r.2))/d)

/-- Test for s = 0 as a = aStar (same sign test: s > 0 iff a < aStar).
Arguments are sum of ξ's at Euler return, and adv at final endpoint. -/
def aStar (ξ adv : R) :=
  let e := 1 - p.uF
  (1+p.σ)*(1/2 + p.α * (p.Q/p.g * p.vDen * (p.vTerm*ξ + adv) - 1/e)/(2*e))

/-- When s=0: delay at middle V-radius 1 (in V time units), divided by δ,
from sum of final Y values. -/
def delay (Y : R) := (2 * p.Q * p.rho)/(3 * p.g * p.γ * p.lambda) * Y

/-! ## Extra coefficient check -/

-- Reference velocity of V at Euler return
def ur := -root (1 - p.δ)
def fr := root (p.a + p.b * (1-p.δ)^2)
def refV := -(p.a + p.b*p.ur) / root p.fr

-- Differences per δ³ between the two reference prescriptions
def dLam := -p.a * p.D / ((1+p.ci) * (1+p.lambda))
def dA := -p.A * p.b * p.D
def dAlpha := p.δ * p.b * p.D * (1-p.δ) / (1+p.σ*p.δ)
def dM := p.dA*(1-p.ur) + p.B * p.dAlpha / (-p.uF-p.ur)
def dF := (p.dA * (1 - (1-p.δ)^2) - p.B * (p.s0 + (1-p.δ)) * p.dAlpha) /
    ((p.f0+p.fr) * (root p.f0 + root p.fr))
def dV := (-p.dM - p.dLam * p.m p.uF - p.refV*p.dF) / root p.f0

/-- C of V from sum of ξ's. -/
def coeff (ξ : R) :=
  2*p.δ*cbrt p.δ*p.dV +
    p.lambda * p.AB * cbrt (p.kF*p.rho^5) * ξ / root p.f0

/-! ## Angular tests -/

def halfTan (x : R) := x / (1 + root (1 + x^2))
def test (u v : R) :=
  (1-p.tanA^2)*(1-u*v) - 2*p.tanA*(u+v)
def test4 := p.test (halfTan p.β) 0
def test5 := p.test p.β (halfTan p.tanA)

end Param

noncomputable section

/-! ## Actual tours -/

open Set
abbrev Plane := ℝ × ℝ

/-- Early arc length in x. -/
def xe (D : Wall) := 3/2 - D.sgn

variable {p : Param ℝ}

structure Tour (p : Param ℝ) where
  early : Wall → ℝ → Plane
  far : Wall → ℝ → Plane
  last : ℝ → Plane

namespace Tour
variable (t : Tour p)

def ξ (D : Wall) := (t.far D p.yF).1
def adv := (t.last 1).1

def vB := p.earlyV 2 (t.early .B 2).1
def vA := p.farV (t.ξ .A)
def vBA := p.farV (t.ξ .B)
def vAB := p.lastV t.vA t.adv

def YBA := p.farY (t.far .B p.yF)
def YAB := (t.last 1).2

def sum := t.ξ .A + t.ξ .B
def aStar := p.aStar t.sum t.adv
def delay := p.delay (t.YAB + t.YBA)
def coeff := p.coeff t.sum

structure Valid : Prop where
  early_cont (D) : ContinuousOn (t.early D) (Icc 0 (xe D))
  far_cont (D) : ContinuousOn (t.far D) (Icc p.yF p.yE)
  last_cont : ContinuousOn t.last (Icc (-1) 1)

  early_init (D) : t.early D 0 = p.earlyInit
  far_init (D) : t.far D p.yE = p.enter (xe D) (t.early D (xe D))
  last_init : t.last (-1) = (0, p.farY (t.far .A p.yF))

  early_deriv (D) {x} (hx : x ∈ Ioo 0 (xe D)) :
    HasDerivAt (fun x => x^2 • t.early D x)
      ((2*x) • p.earlyField D.sgn x (t.early D x)) x
  far_deriv (D) {y} (hy : y ∈ Ioo p.yF p.yE)
      (safe : 0 < p.denom y (t.far D y).1) :
    HasDerivAt (t.far D) (-p.farField y (t.far D y)) y
  last_deriv {z} (hz : z ∈ Ioo (-1) 1) :
    HasDerivAt t.last (p.lastField t.vA z (t.last z)) z

/-- Some full-trajectory bounds for the asymptotic analysis. -/
structure Bounds : Prop where
  early (D) {x} (hx : x ∈ Icc 0 (xe D)) : (t.early D x).1 ∈ Icc (1/2) 4
  far (D) {y} (hy : y ∈ Icc p.yF p.yE) :
    let u := (t.far D y).1
    |u| ≤ 5/2 ∧ 0 < p.denom y u ∧ 2/3 ≤ p.d y u ∧ |p.G y u| ≤ 2
  last {z} (hz : z ∈ Icc (-1) 1) : |(t.last z).1| ≤ 2

end Tour

/-! ## Finite calculation interface

Passage trajectories with δ = 0 are of course not needed (no infinite
masses in the claims), although checked rectangles include this edge.
-/

/-- Required facts about the place where we change arc coordinates. -/
def Param.Ready (p : Param ℝ) := 0 < p.sE ∧ p.yF < p.yE

def point (d : ℝ) : Param ℝ := ⟨511/1024, d^4⟩

/-- Interface to the finite checks. -/
structure Verified : Prop where
  main {p : Param ℝ} (ha : p.a ∈ Icc (1/6) (1/2)) (hd : p.δ ∈ Ioc 0 (1/2))
      (hc : 5*p.a * p.δ^3 * p.den < p.num)
      (hang : 0 ≤ p.test4) :
    p.test5 < 0 ∧ p.Ready ∧
    ∀ t : Tour p, t.Valid →
      t.vB + t.vBA < 0 ∧
      (p.a = t.aStar → 63/128 < p.a ∧ p.δ < 1/4 ∧ t.delay ∈ Ioo (1/4) 1)

  sign1 : let p := point (1/4)
          p.Ready ∧ ∀ t : Tour p, t.Valid → p.a < t.aStar
  sign2 : let p := point (5/8)
          p.Ready ∧ ∀ t : Tour p, t.Valid → t.aStar < p.a
  sign3 : let p := point (3/4)
          p.Ready ∧ ∀ t : Tour p, t.Valid → p.a < t.aStar

  small {p : Param ℝ} (ha : p.a ∈ Icc (63/128) (1/2)) (hd : p.δ ∈ Ioc 0 (1 / 2^40)) :
    p.Ready ∧ ∀ t : Tour p, t.Valid → t.Bounds ∧ t.coeff ∈ Icc (-35/64) (-25/64)

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay

/-!
## Signed cube root on ℝ, and other extra operations
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay

open scoped Real

theorem root_eq (x : ℝ) : root x = √x := rfl
theorem root_pos {x : ℝ} (h : 0 < x) : 0 < root x := Real.sqrt_pos.2 h
theorem root_nonneg (x : ℝ) : 0 ≤ root x := Real.sqrt_nonneg _
theorem sq_root {x : ℝ} (h : 0 ≤ x) : root x ^ 2 = x := Real.sq_sqrt h
theorem continuous_root : Continuous (root : ℝ → ℝ) := Real.continuous_sqrt

variable {lo hi x y : ℝ}

theorem clipDiv_eq : clipDiv lo hi x y = min hi (max lo (x/y)) := rfl
theorem clipDiv_of_mem (h : x/y ∈ Set.Icc lo hi) : clipDiv lo hi x y = x/y := by
  rw [clipDiv_eq, max_eq_right h.1, min_eq_right h.2]

theorem cube_strictMono : StrictMono (fun x : ℝ => x ^ 3) :=
  Odd.strictMono_pow ⟨1, rfl⟩

open Filter in
theorem cube_cbrt (x : ℝ) : cbrt x ^ 3 = x := by
  have h : Tendsto (fun x : ℝ => x ^ 3) atTop atTop :=
    tendsto_pow_atTop (by decide)
  have k : Tendsto (fun x : ℝ => x ^ 3) atBot atBot := by
    refine (tendsto_neg_atTop_atBot.comp (h.comp tendsto_neg_atBot_atTop)).congr fun x => ?_
    simp only [Function.comp_apply, (show Odd 3 from ⟨1, rfl⟩).neg_pow, neg_neg]
  exact Classical.epsilon_spec ((continuous_pow _).surjective h k x)

theorem cbrt_cube (x : ℝ) : cbrt (x^3) = x :=
  cube_strictMono.injective (cube_cbrt _)

theorem cbrt_strictMono : StrictMono (cbrt : ℝ → ℝ) := by
  intro x y h
  rw [← cube_strictMono.lt_iff_lt, cube_cbrt, cube_cbrt]
  exact h

theorem continuous_cbrt : Continuous (cbrt : ℝ → ℝ) :=
  cbrt_strictMono.monotone.continuous_of_surjective fun _ => ⟨_, cbrt_cube _⟩

theorem cbrt_pos (h : 0 < x) : 0 < cbrt x := by
  rwa [← cube_strictMono.lt_iff_lt, zero_pow (by decide), cube_cbrt]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Delay
