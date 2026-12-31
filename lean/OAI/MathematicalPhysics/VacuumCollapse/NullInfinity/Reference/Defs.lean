module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchFlipData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Defs

/-!
# Reference legs

A coordinate formulation of II def:leg for both principal stability and
principal incoming waves.

* Work with the compactification **off** i⁰; instead of including that
  point explicitly, give the prescribed Schwarzschild end.
* Use single-chart coordinates `p : V 4`. Think of `sp p : V 3` as the label
  traced to the initial slice; `p 0` is flow parameter plus an x-dependent
  shift b (initial slice at `p 0 = b x`). We do *not* require the slices
  spacelike (other than the initial slice itself). We do have a temporal
  function τ.
* Time here points **outwards**, i.e., towards the past for a past leg,
  towards the future for a future leg. Cauchy data are specified using
  future normal.
* We can weaken the vacuum-margin hypotheses: off the static part
  the fields need only solve on the interior. The initial data include
  vacuum constraints on the base, but not necessarily past the edge.
  We'll secure all-around buffers as part of the proof.

This is the *unbent* leg. No result on bending or persistence is part
of its definition; e.g. the optical function around the outgoing face
of a future leg is constructed, not assumed.

We specify only what we need of this type of reference region; e.g., no
separate hypothesis on the generator ranges. And we'll allow lower k
than in the statement of II.B (so also, plenty of room to make the gauge
choices).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- A leg. See `Reference.Past`, `Reference.Future`. -/
structure Reference where
  m : ℝ
  R : ℝ
  K : Set (V 4)
  c : Cartan.Cap
  τ : V 4 → ℝ

namespace Reference

variable (L : Reference)

/-! ## Static model

On the end we use double-null coordinates of `Static.Defs`. Thus on each
vertical the spatial label x (isotropic Cartesian on the initial slice)
is constant as Y decreases from F(x) to 0. `p 0 = B(x) - Y`; here B(x) is
an explicit bending profile which agrees with F(x) on the inner part
(through radius 2R), and reaches Scri at radius 10R. That is, the
coordinates position us to cut at height zero.

Use the gauge with an `edgeWeight` on the conformal factor, making
the latter one near the bottom through radius R.
-/

/-- Bottom height. -/
def b (x) := if L.R ≤ rad x then Static.B L.m L.R x - Static.F L.m x else 0

abbrev bent := Static.bend L.m L.R

abbrev edge := Quiet.edge L.m L.R

/-! ## Vacuum fields -/

/-- The cap fields are g (unphysical), Ω (conformal factor), d (divided Weyl).
The physical metric is Ω^(-2) g where Ω ≠ 0. -/
structure Regular (c : Cartan.Cap) (k : ℕ∞ω) (p : V 4) : Prop where
  lor : Lorentz (c.g p)
  metric : ContDiffAt ℝ k c.g p
  omega : ContDiffAt ℝ k c.Ω p
  divided : ContDiffAt ℝ k c.d p

def Solves (c : Cartan.Cap) (p : V 4) : Prop :=
  p ∈ closure {q | c.Ω q ≠ 0} ∧
  (c.Ω p ≠ 0 → Coord.ricci c.physical p = 0 ∧
    c.d p = c.Ω p • Coord.riemann c.physical p)

/-! ## Orientation -/

def cone (p : V 4) : Cone 4 := Cone.ofTemporal (L.c.g p) (grad L.τ p)

def N : V 4 → V 4 := Coord.gradUp L.c.g L.c.Ω

/-- Inward defining function with outward null gradient, nonzero. -/
def Outflow (f : V 4 → ℝ) (p : V 4) : Prop :=
  let v := Coord.gradUp L.c.g f p
  0 < grad L.τ p ⬝ᵥ v ∧ bil (L.c.g p) v v = 0

/-! ## Common part -/

/-- Use with `S` all of space (past), or a spherical exterior (future).
`d` here uses outward normal on both legs. -/
structure Common (k : ℕ∞ω) (S : Set (V 3)) (d : Data) : Prop where
  mass : 0 < L.m
  size : 2 < L.R
  radius : 20000 * L.m < L.R / 2

  compact (a) : IsCompact (L.K ∩ {p | rad (sp p) ≤ a})
  bottom (x) : tx (L.b x) x ∈ L.K ↔ x ∈ S
  depth {p} : p ∈ L.K → L.b (sp p) ≤ p 0

  -- Gauge for τ: positive, increasing on verticals. We give a
  -- representative already defined monotonically off K as well.
  cd_τ : ContDiff ℝ k L.τ
  positive (p) : 0 < L.τ p
  increasing (p) : 0 < grad L.τ p 0
  temporal {p} : p ∈ L.K → bil (L.c.g p)⁻¹ (grad L.τ p) (grad L.τ p) < 0
  vertical {p} : p ∈ L.K → bil (L.c.g p) (Pi.single 0 1) (Pi.single 0 1) ≤ 0

  fields {p} : p ∈ L.K → ∀ᶠ q in 𝓝 p, Regular L.c k q
  solves {p} : p ∈ interior L.K → Solves L.c p
  solves_outer {p} : p ∈ L.K → L.R / 2 ≤ rad (sp p) → ∀ᶠ q in 𝓝 p, Solves L.c q

  -- Read initial data directly out to (but not necessarily beyond)
  -- radius 2R, where b is zero. On the end we simply specify data by
  -- the explicit static formula below (no need even for slice operators
  -- on graphs).
  initial {x} : x ∈ S → rad x < 2 * L.R →
    Coord.sliceData L.c.physical 0 x = d x
  spacelike {x} : x ∈ S → rad x ≤ L.R → Sliced (L.c.g (tx 0 x))
  -- Use globally extended data (arbitrary smooth-enough extension).
  cd_data : ContDiff ℝ k d
  valid (x) : d.ValidAt x
  constraints {x} : x ∈ S → d.VacAt x
  inner {x} : x ∈ S → rad x ≤ L.R → ∀ᶠ p in 𝓝 (tx 0 x), L.c.Ω p = 1

  static : d.StaticEnd L.m L.R
  outer {p : V 4} : L.R / 2 ≤ rad (sp p) →
    (p ∈ L.K ↔ L.b (sp p) ≤ p 0 ∧ 0 ≤ L.bent p 0)
  far {p} : p ∈ L.K → L.R / 2 ≤ rad (sp p) →
    ∀ᶠ q in 𝓝 p, L.c.g q = L.edge.g q ∧ L.c.Ω q = L.edge.Ω q

/-- Null infinity, including any vertex or cut. -/
def face : Set (V 4) := L.K ∩ {p | L.c.Ω p = 0}

/-- Regular past leg, vertex `v`. Near the Morse vertex we have the
whole cone; select the branch by the gradient. Away from it `K` has
just bottom and null infinity. -/
structure Past (k : ℕ∞ω) (d : Data) (v : V 4) : Prop extends L.Common k univ d.flipK where
  shape {p} : p ∈ L.K → p ≠ v →
    ∀ᶠ q in 𝓝 p, q ∈ L.K ↔ L.b (sp q) ≤ q 0 ∧ 0 ≤ L.c.Ω q
  outflow {p} : p ∈ L.face → p ≠ v → L.Outflow L.c.Ω p
  vertex : v ∈ L.face
  crit : fderiv ℝ L.c.Ω v = 0
  hess : ∃ c : ℝ, c < 0 ∧ Coord.hessian L.c.g L.c.Ω v = c • L.c.g v
  -- Cone branch marked by the sign on the gradient, independent of
  -- which continuous covector field (temporal at v) is used.
  branch (a : V 4 → V 4) : ContinuousAt a v → (L.cone v).temporal (a v) →
    ∀ᶠ p in 𝓝 v, p ∈ L.K ↔ 0 ≤ L.c.Ω p ∧ 0 ≤ a p ⬝ᵥ L.N p

def α (x : V 3) : ℝ := rad x ^ 2 - (1 / 10) ^ 2

/-- The exterior, with edge at radius .1. -/
def exterior : Set (V 3) := {x | 0 ≤ α x}

/-- Regular future leg. Give the face from
the inner edge by an inward defining function `f`, restricting on
the bottom to the chosen defining function α of the edge. -/
structure Future (k : ℕ∞ω) (d : Data) (f : V 4 → ℝ) : Prop
    extends L.Common k exterior d where
  regular {p} : p ∈ L.K → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k f q
  shape {p} : p ∈ L.K →
    ∀ᶠ q in 𝓝 p, q ∈ L.K ↔ L.b (sp q) ≤ q 0 ∧ 0 ≤ L.c.Ω q ∧ 0 ≤ f q
  outflow {p} : p ∈ L.face → L.Outflow L.c.Ω p
  side {p} : p ∈ L.K → f p = 0 → L.Outflow f p
  transverse {p} : p ∈ L.face → f p = 0 →
    bil (L.c.g p) (L.N p) (Coord.gradUp L.c.g f p) < 0
  trace (x) : f (tx (L.b x) x) = α x
  far_off {p} : p ∈ L.K → L.R ≤ rad (sp p) → 0 < f p

end Reference

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity
