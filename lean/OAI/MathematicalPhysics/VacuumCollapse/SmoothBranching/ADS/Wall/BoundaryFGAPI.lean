module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryStress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Geodesic defining gauge and stress at the wall

This file is the interface. See `Base`, `Stress` for the basic definitions.

* Eikonal and Gauss coordinates at a timelike conformal boundary.
* Expansion as in the introduction to the marked problem.
* Weyl prescription for stress (ADb4.1), covariance, Ward identities.

We use smooth (or sufficiently regular) solutions up to the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- Coordinates in geodesic defining gauge: depth and foot. -/
abbrev FGStrip : Mfd 4 := line ×ᵐ cyl

/-- A chart from an open part of `FGStrip`, extending across the wall.
The scale change `a` takes the old defining function to the new one by multiplication. -/
structure Collar (M : Mfd 4) where
  D : Set FGStrip
  e : FGStrip → M
  a : FGStrip → ℝ

section

variable {M : Mfd 4}

namespace Collar

variable (c : Collar M) (W : Wall M)

/-- The face of a collar in the cylinder. -/
def base : Set cyl := {q | (0, q) ∈ c.D}

/-- Face parametrization. -/
def edge (q : cyl) : M := c.e (0, q)

/-- Compact metric in this gauge. -/
def h : Lor FGStrip :=
  ⟨fun p => ((W.h.pullback FGStrip c.e).cone p).scale (c.a p ^ 2)⟩

/-- Tangential components of the compact metric. -/
def gamma (q : cyl) (z : ℝ) : Mat 3 3 :=
  ((c.h W).mat (z, q)).submatrix Fin.succ Fin.succ

/-- A valid collar has a regular compact metric in Gauss coordinates, including
across the wall. No global injectivity required. -/
structure Valid (r : ℕ∞ω) (U : Set M) : Prop where
  low : 6 ≤ r
  high : r ≤ ∞
  regular : (c.h W).Regular r c.D
  cd : CdOn FGStrip M (r + 1) c.e c.D
  det : ∀ p ∈ c.D, (jac FGStrip M c.e p).det ≠ 0
  cd_a : CdOn FGStrip line r c.a c.D
  pos : ∀ p ∈ c.D, 0 < c.a p
  depth : ∀ p ∈ c.D, c.a p * W.Ω (c.e p) = p.1
  maps : ∀ p ∈ c.D, (0 : ℝ) ≤ p.1 → c.e p ∈ U
  gauss : ∀ p ∈ c.D, ∀ i, (c.h W).mat p 0 i = if i = 0 then 1 else 0
  param : W.IsParam (r + 1) U c.base c.edge
  gamma_zero : ∀ q ∈ c.base, c.gamma W q 0 = cylMetric q

/-- Locally smoother up to and through the wall wherever the old gauge was
smooth along the depth segment (ADn). -/
def SmoothUpgrade : Prop :=
  ∀ V : Set M, W.Local ∞ V → ∀ (z : ℝ) (q : cyl), 0 ≤ z →
    (∀ t ∈ Icc 0 z, (t, q) ∈ c.D ∧ c.e (t, q) ∈ V) →
    ∀ᶠ p in 𝓝 ((z, q) : FGStrip),
      CdAt FGStrip M ∞ c.e p ∧ CdAt FGStrip line ∞ c.a p

end Collar

/-- The fixed quadratic coefficient. -/
def gammaTwo (q : cyl) : Mat 3 3 :=
  (cyl.scalar cylMetric q / 4) • cylMetric q - cyl.ricci cylMetric q

/-- Second and third order coefficients. -/
structure Collar.Expansion (c : Collar M) (W : Wall M) (q : cyl) : Prop where
  cd : ContDiffAt ℝ 6 (c.gamma W q) 0
  first : deriv (c.gamma W q) 0 = 0
  second : iteratedDeriv 2 (c.gamma W q) 0 = (2 : ℝ) • gammaTwo q
  third : iteratedDeriv 3 (c.gamma W q) 0 = (6 : ℝ) • W.stressIn c.edge q

/-- Smooth multiple in the Hessian identity. -/
def lap (W : Wall M) (x : M) : ℝ :=
  ((W.h.mat x)⁻¹ * (M.hessian W.h.mat W.Ω x +
    W.Ω x • M.schouten W.h.mat x)).trace / 4

end

class FGAPI : Prop where
  hessian_eq {M : Mfd 4} {W : Wall M} {U k}
    (h : W.Local k U) {x} (hx : x ∈ U) :
    M.hessian W.h.mat W.Ω x + W.Ω x • M.schouten W.h.mat x = W.lap x • W.h.mat x
  normal_sq {M : Mfd 4} {W : Wall M} {U k}
    (h : W.Local k U) {x} (hx : x ∈ U) :
    bil (W.h.mat x) (W.normal x) (W.normal x) = 1 + 2 * W.Ω x * W.lap x

  /-- Local collars. -/
  exists_collar {M : Mfd 4} {W : Wall M} {U k} {r : ℕ∞ω}
    (h : W.Local k U) (hr : 6 ≤ r) (hk : r + 8 ≤ k) {x} (hx : x ∈ W.face U) :
    ∃ c : Collar M, c.Valid W r U ∧ InjOn c.e c.D ∧ W.mark x ∈ c.base ∧ c.edge (W.mark x) = x

  /-- Collars on any compact part of the wall. -/
  compact_collar {M : Mfd 4} [Nonempty M] {W : Wall M} {U k} {r : ℕ∞ω}
    (h : W.Good k U) (hr : 6 ≤ r) (hk : r + 8 ≤ k)
    {K : Set cyl} (hK : IsCompact K) (hs : K ⊆ W.dom U) :
    ∃ c : Collar M, c.Valid W r U ∧ InjOn c.e c.D ∧ c.SmoothUpgrade W ∧ K ⊆ c.base

  /-- Collar transition under the same ambient marking (through the wall too). -/
  agree {M : Mfd 4} {W : Wall M} {U k r} {c d : Collar M}
    (hc : c.Valid W r U) (hd : d.Valid W r U) (h : W.Local k U)
    {q} (hqc : q ∈ c.base) (hqd : q ∈ d.base) (he : c.edge q = d.edge q) :
    ∀ᶠ p in 𝓝 ((0, q) : FGStrip), c.e p = d.e p ∧ c.a p = d.a p

  /-- Collar transition under local isometry on the physical side. -/
  map_collar {M N : Mfd 4} {W : Wall M} {X : Wall N} {U V k f r}
    (hf : W.Imm X k U V f) (h : W.Local k U) (h' : X.Local k V)
    {c : Collar M} {d : Collar N}
    (hc : c.Valid W r U) (hd : d.Valid X r V)
    {q} (hqc : q ∈ c.base) (hqd : q ∈ d.base) (he : f (c.edge q) = d.edge q) :
    ∀ᶠ p in 𝓝 ((0, q) : FGStrip), (0 : ℝ) ≤ p.1 → f (c.e p) = d.e p

  /-- Stress via geodesic defining gauge. -/
  expansion {M : Mfd 4} {W : Wall M} {U k r} {c : Collar M}
    (hc : c.Valid W r U) (h : W.Local k U) (hk : 16 ≤ k)
    {q} (hq : q ∈ c.base) :
    c.Expansion W q

  /-- Extension of rescaled Weyl. -/
  weyl_eq {M : Mfd 4} {W : Wall M} {U k}
    (h : W.Local k U) (hk : 16 ≤ k) {x} (hx : x ∈ U) :
    M.weyl W.h.mat x = W.Ω x • W.rWeyl x
  regular_rWeyl {M : Mfd 4} {W : Wall M} {U k} {r : ℕ∞ω}
    (h : W.Local k U) (hk : 16 ≤ k) (hr : r + 3 ≤ k) {x} (hx : x ∈ U)
    {p} (hp : x ∈ (M.chart p).source) :
    ContDiffAt ℝ r (fun y => pull4 (W.rWeyl ((M.chart p).symm y))
      (jac (flat 4) M (M.chart p).symm y)) (M.chart p x)

  /-- Ward identities. -/
  isStressIn {M : Mfd 4} {W : Wall M} {U k D f} {r : ℕ∞ω}
    (h : W.Local k U) (hk : 16 ≤ k) (hr : r + 3 ≤ k)
    (hf : W.IsParam k U D f) :
    IsStress r D (W.stressIn f)

  isStress {M : Mfd 4} {W : Wall M} {U k} {r : ℕ∞ω}
    (h : W.Good k U) (hk : 16 ≤ k) (hr : r + 3 ≤ k) :
    IsStress r (W.dom U) (W.stress U)

  stressIn_eq {M : Mfd 4} {W : Wall M} {U k D f r}
    (h : W.Good k U) (hf : W.IsParam r U D f) {q} (hq : q ∈ D) :
    W.stressIn f q = W.stress U q

  /-- Immersion invariance. -/
  stressIn_comp {M N : Mfd 4} {W : Wall M} {X : Wall N} {U V k f}
    (hf : W.Imm X k U V f) (h : W.Local k U) (h' : X.Local k V)
    (hk : 16 ≤ k) {D p} (hp : W.IsParam k U D p) {q} (hq : q ∈ D) :
    X.stressIn (f ∘ p) q = W.stressIn p q

  stress_eq {M N : Mfd 4} {W : Wall M} {X : Wall N} {U V k f}
    (hf : W.Imm X k U V f) (h : W.Good k U) (h' : X.Good k V)
    (hk : 16 ≤ k) {q} (hq : q ∈ W.dom U) :
    W.stress U q = X.stress V q

  /-- Change of marking. -/
  stress_remark {M : Mfd 4} {W : Wall M} {U k b z}
    (h : W.Good k U) (hb : IsWarp b z) (q : cyl) :
    z q • cyl.pullback cyl b ((W.remark b).stress U) q = W.stress U q

  stress_reverse {M : Mfd 4} {W : Wall M} {U k}
    (h : W.Good k U) (q : cyl) :
    W.reverse.stress U q = cyl.pullback cyl cylRev (W.stress U) q

namespace Local
export FGAPI (hessian_eq normal_sq exists_collar weyl_eq regular_rWeyl isStressIn)
end Local

namespace Good
export FGAPI (compact_collar isStress stressIn_eq stress_remark stress_reverse)
end Good

namespace Collar.Valid
export FGAPI (agree expansion)
end Collar.Valid

namespace Imm
export FGAPI (map_collar stressIn_comp stress_eq)
end Imm

/-! ## Shooting formula in coordinates

For chart constructions, including uniform versions near an exact wall solution.
See `Man.ODE` for conventions on maximal flows through regions.
-/

structure Shoot where
  h : V 4 → Mat 4 4
  Ω : V 4 → ℝ
  /-- Regular multiplier for `|dΩ|² = 1 + 2 Ω s`. -/
  s : V 4 → ℝ
  /-- Parametrization of `Ω=0`. -/
  f : cyl → V 4
  /-- Initial log rescaling of the defining function. -/
  u : cyl → ℝ

namespace Shoot

variable (g : Shoot)

/-- Coordinate partials of Ω. -/
def grad (x : V 4) : V 4 := fun i => pd i g.Ω x

/-- Hamiltonian for the eikonal. -/
def H (x p : V 4) : ℝ :=
  g.s x + bil (g.h x)⁻¹ (g.grad x) p + g.Ω x * bil (g.h x)⁻¹ p p / 2

abbrev State := V 4 × V 4 × ℝ

/-- Augmented Hamilton flow reparametrized by geodesic defining function.
Its scalar component is log scale. -/
def field (r : State) : State :=
  let x := r.1
  let p := r.2.1
  let v : V 4 := fun i => pd i (g.H x) p
  let w : V 4 := fun i => pd i (fun y => g.H y p) x
  Real.exp (-r.2.2) • (v, -w, p ⬝ᵥ v)

def problem : Evolution State :=
  odeC (fun u => g.field u.2)

def induced (q : cyl) : Mat 3 3 :=
  cyl.pullback (flat 4) g.f g.h q

def initial (q : cyl) : State :=
  let x := g.f q
  let v := jac cyl (flat 4) g.f q *ᵥ ((g.induced q)⁻¹ *ᵥ jac cyl line g.u q 0)
  (x, g.h x *ᵥ v - g.s x • g.grad x, g.u q)

def path (p : FGStrip) : State :=
  g.problem.flow 0 (g.initial p.2) p.1

def x (p : FGStrip) : V 4 := (g.path p).1
def a (p : FGStrip) : ℝ := Real.exp (g.path p).2.2

structure Regular (k : ℕ∞ω) (x : V 4) : Prop where
  metric : Coord.IsMetricAt k g.h x
  cd : ContDiffAt ℝ k g.Ω x
  cd_s : ContDiffAt ℝ k g.s x

def Valid (x : V 4) : Prop :=
  bil (g.h x)⁻¹ (g.grad x) (g.grad x) = 1 + 2 * g.Ω x * g.s x

end Shoot

class ShootAPI : Prop where
  shoot (g : Shoot) (z : ℝ) (q : cyl)
    (hf : CdAt cyl (flat 4) 6 g.f q) (hu : CdAt cyl line 6 g.u q)
    (hface : g.Ω ∘ g.f =ᶠ[𝓝 q] 0)
    (hdet : (g.induced q).det ≠ 0)
    (hl : g.problem.Lives 0 (g.initial q) z)
    (hr : ∀ t ∈ uIcc 0 z, g.Regular 6 (g.x (t, q)))
    (hv : ∀ t ∈ uIcc 0 z, ∀ᶠ y in 𝓝 (g.x (t, q)),
      (z < 0 ∨ 0 ≤ g.Ω y) → g.Valid y) :
    g.a (z, q) * g.Ω (g.x (z, q)) = z ∧
    ∀ i : Fin 4,
      g.a (z, q)^2 * FGStrip.pullback (flat 4) g.x g.h (z, q) 0 i =
        if i = 0 then 1 else 0

namespace Shoot
export ShootAPI (shoot)
end Shoot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
