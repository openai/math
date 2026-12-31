module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Space
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs

/-!
# Regularized binary collisions: definitions

Papers I–III. In particular Paper II, "Coordinates on an encounter section",
lemma on isolated binary contact. Here we define

* a class of systems (`RegSys`, `RegSys.Valid`), including the various
  presentations of the Newtonian Hamiltonian, with a designated finite collection
  of possible binary collisions;
* coordinates near isolated binary contact;
* the regularized flow, in terms of continuous curves of regularized phase points
  that solve the ordinary equations outside isolated binary contacts.

`R.Pass h x y t` means there is a regularized passage from `x` to `y` with signed
physical time `t`, at energy `h`. Its endpoints are allowed to be contacts.

## Chart at contact

Use a momentum-inversion chart (Moser coordinates) at contacts. If `(q,p)` is
the mass-metric Jacobi pair, this changes `p` to `P=p/‖p‖²` and `q` by
the corresponding cotangent lift:

`Q = ‖p‖² q - 2 ⟪q,p⟫ p`.

The inverse is the same formula. In new coordinates

`‖q‖ = ‖P‖² ‖Q‖`.

As in Levi-Civita or KS coordinates, on a fixed energy level `H=h` we
use the smooth regularized Hamiltonian `K=‖q‖(H-h)`. Using this chart allows us to
do exactly the same thing in all dimensions and not track the KS gauge.

## Organization

* `RegSys ι d Z` is the system data only. `ι` is the (finite) type of contact labels,
  `d` the physical dimension, and `Z` the full ordinary phase space in some linear
  coordinates.
* The Hamiltonian `H` is `h0 - ∑ k_i/‖q_i‖` with positive constants `k_i`.
  `dom` and `h0` are regular across contacts; `ordinary` is `dom`
  intersected with `∀ i, q_i ≠ 0`. To allow singular limits of external fields
  (Paper III), we use a constant Poisson tensor which may be degenerate.
* Global points (including contacts) are represented in a fixed ambient vector space
  `RegPoint ι Z`: homogeneous coordinates (weight, weight times chart coordinates)
  for each of the charts. The weight is positive if the point is in the chart,
  zero otherwise. `RegPoint.Has` tests this; `RegPoint.read` recovers the chart
  coordinates.
* Chart labels are of type `Option ι`. `none` denotes the ordinary chart.
  In chart `some i`, mode `i` reads `(Q,P)` instead of `(q,p)`.
* `R.write c z` embeds chart state `z` into ambient space. `R.Good h` means an
  ambient point is a regularized point at energy `h` (given in some chart, with
  regularized Hamiltonian zero).
* `RegPoint.form Ω` lifts a constant symplectic form to an
  ambient two-form.
* `R.Arc h` for regularized trajectories (physical time);
  `R.Pass`; `R.times` and `R.flow` as in `VF`.

We do calculus using families (maps into the ambient space).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

/-- Momentum inversion on a single pair, as a change of canonical coordinates. -/
def Kepler.invert {d : ℕ} (x : V d × V d) : V d × V d :=
  (‖x.2‖ ^ 2 • x.1 - (2 * ⟪x.1, x.2⟫) • x.2, (‖x.2‖ ^ 2)⁻¹ • x.2)

/-- Data of a system. See module doc and `RegSys.Valid`. -/
structure RegSys (ι : Type) (d : ℕ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  proj : ι → (Z →L[ℝ] V d × V d)
  inj : ι → (V d × V d →L[ℝ] Z)
  k : ι → ℝ
  dom : Set Z
  h0 : Z → ℝ
  pois : (Z →L[ℝ] ℝ) →L[ℝ] Z

/-- Ambient space for regularized points. -/
abbrev RegPoint (ι Z : Type) := Option ι → ℝ × Z

variable {ι Z : Type} {d : ℕ}

namespace RegPoint

def wt (c : Option ι) (x : RegPoint ι Z) : ℝ := (x c).1

/-- Chart c applies. -/
def Has (c : Option ι) (x : RegPoint ι Z) : Prop := 0 < wt c x

/-- Ordinary locus. -/
def Ordinary (x : RegPoint ι Z) : Prop := x.Has none

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Recover chart coordinates. -/
def read (c : Option ι) (x : RegPoint ι Z) : Z :=
  (wt c x)⁻¹ • (x c).2

variable [Fintype ι]

open ContinuousLinearMap in
/-- Differential times squared weight. -/
def readNum (c : Option ι) (x : RegPoint ι Z) : RegPoint ι Z →L[ℝ] Z :=
  ((wt c x) • snd ℝ ℝ Z - (fst ℝ ℝ Z).smulRight (x c).2).comp (proj c)

/-- Lift a (constant) symplectic form to an ambient two-form. Use with
`Ω` compatible with the Poisson tensor. This is a weighted average
of the pullbacks by the chart projections. -/
def form (Ω : Bil Z) (x : RegPoint ι Z) : Bil (RegPoint ι Z) :=
  (∑ c, wt c x ^ 4)⁻¹ • ∑ c, pull Ω (readNum c x)

end RegPoint

namespace RegSys

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (R : RegSys ι d Z)

def q (i : ι) (z : Z) : V d := (R.proj i z).1
def p (i : ι) (z : Z) : V d := (R.proj i z).2

/-- Compatibility conditions. The projections are Jacobi pairs, canonical
even when there is Poisson degeneracy in other directions. Pulling back
a covector for a pair and applying the Poisson tensor gives the injection
of the corresponding vector. `h0` depends on each pair momentum only
via the kinetic term, and `dom` not at all. -/
structure Valid : Prop where
  skew : ∀ a b : Z →L[ℝ] ℝ, a (R.pois b) = -b (R.pois a)
  proj_inj : ∀ i x, R.proj i (R.inj i x) = x
  canonical : ∀ i x, R.pois (((canon (V d)) x).comp (R.proj i)) = R.inj i x
  q_inj : ∀ i j v, R.q i (R.inj j (0, v)) = 0
  k_pos : ∀ i, 0 < R.k i
  isOpen : IsOpen R.dom
  dom_add : ∀ i z v, z ∈ R.dom → z + R.inj i (0, v) ∈ R.dom
  analytic : ∀ z ∈ R.dom, AnalyticAt ℝ R.h0 z
  kinetic : ∀ i z v, z ∈ R.dom →
    R.h0 (z + R.inj i (0, v)) = R.h0 z + ⟪R.p i z, v⟫ + ‖v‖ ^ 2 / 2

/-- Symplectic case. -/
structure Compatible (Ω : Bil Z) : Prop where
  symp : IsSymp Ω
  pois_eq : R.pois = Ω.inverse

/-- Analytic family of valid systems on an open set. -/
structure FamilyOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → RegSys ι d Z) (s : Set E) : Prop where
  isOpen : IsOpen s
  valid : ∀ a ∈ s, (F a).Valid
  proj : ∀ a ∈ s, ∀ i, AnalyticAt ℝ (fun b => (F b).proj i) a
  inj : ∀ a ∈ s, ∀ i, AnalyticAt ℝ (fun b => (F b).inj i) a
  k : ∀ a ∈ s, ∀ i, AnalyticAt ℝ (fun b => (F b).k i) a
  pois : ∀ a ∈ s, AnalyticAt ℝ (fun b => (F b).pois) a
  dom : IsOpen {x : E × Z | x.1 ∈ s ∧ x.2 ∈ (F x.1).dom}
  h0 : ∀ a ∈ s, ∀ z ∈ (F a).dom,
    AnalyticAt ℝ (fun x : E × Z => (F x.1).h0 x.2) (a, z)

/-- Ordinary phase space. -/
def ordinary : Set Z := {z | z ∈ R.dom ∧ ∀ i, R.q i z ≠ 0}

def rest (i : ι) (z : Z) : Z := z - R.inj i (R.proj i z)

def put (i : ι) (z : Z) (x : V d × V d) : Z := R.rest i z + R.inj i x

/-- Change between ordinary coordinates and inverted chart i. -/
def invert (i : ι) (z : Z) : Z := R.put i z (Kepler.invert (R.proj i z))

/-- Physical data with zeroed i-momentum; nonsingular expression on chart i. -/
def base (i : ι) (z : Z) : Z :=
  R.put i z ((Kepler.invert (R.proj i z)).1, 0)

def chartDom : Option ι → Set Z
  | none => R.ordinary
  | some i => {z | R.q i z ≠ 0 ∧ R.base i z ∈ R.dom ∧
      ∀ j, j ≠ i → R.q j (R.base i z) ≠ 0}

def clock : Option ι → Z → ℝ
  | none, _ => 1
  | some i, z => ‖R.p i z‖ ^ 2 * ‖R.q i z‖

variable [Fintype ι]

def H (z : Z) : ℝ := R.h0 z - ∑ i, R.k i / ‖R.q i z‖

open Classical in
def Hrest (i : ι) (z : Z) : ℝ :=
  R.h0 z - ∑ j ∈ Finset.univ.erase i, R.k j / ‖R.q j z‖

def vec (z : Z) : Z := R.pois (fderiv ℝ R.H z)

/-- Regularized Hamiltonian in a chart, with energy parameter h. -/
def K : Option ι → ℝ → Z → ℝ
  | none, h, z => R.H z - h
  | some i, h, z => ‖R.q i z‖ / 2 - R.k i +
      R.clock (some i) z * (R.Hrest i (R.base i z) - h)

/-! ### Embedding in ambient space

The exact choice of embedding is insignificant. What matters:

* `write` embeds each chart analytically (jointly with parameters),
* the `read` projections give analytic inverses,
* on overlap this system of charts gives the correct transition functions,
* the lift `form` of the symplectic form pulls back correctly in each chart.

Weights used here: on the ordinary locus, take

* for the ordinary chart, `∏ r_j`,
* for chart `i`, `r_i ‖p_i‖² (∏_{j ≠ i} r_j)⁵`,

where `r_i = ‖q_i‖`; these extend analytically across contacts. Note `r_i ‖p_i‖²`
is `‖Q_i‖`. The choice 5 ensures vanishing of all the corresponding
weighted coordinates at contacts `j ≠ i`.
-/

open Classical in
def prodRest (i : ι) (z : Z) : ℝ := ∏ j ∈ Finset.univ.erase i, ‖R.q j z‖

/-- Embed ordinary state. -/
@[no_expose] def ofOrd (z : Z) : RegPoint ι Z
  | none =>
    let w := ∏ i, ‖R.q i z‖
    (w, w • z)
  | some i =>
    let w := ‖R.q i z‖ * ‖R.p i z‖ ^ 2 * R.prodRest i z ^ 5
    (w, w • R.invert i z)

theorem ofOrd_none (z : Z) :
    R.ofOrd z none =
      let w := ∏ i, ‖R.q i z‖
      (w, w • z) := by exact Eq.refl _

theorem ofOrd_some (z : Z) (i : ι) :
    R.ofOrd z (some i) =
      let w := ‖R.q i z‖ * ‖R.p i z‖ ^ 2 * R.prodRest i z ^ 5
      (w, w • R.invert i z) := by exact Eq.refl _

open Classical in
@[no_expose] def ofInv (i : ι) (z : Z) : RegPoint ι Z :=
  if R.p i z = 0 then
    let w := ‖R.q i z‖ * R.prodRest i (R.base i z) ^ 5
    fun c => if c = some i then (w, w • z) else 0
  else R.ofOrd (R.invert i z)

/-- Embed a chart state. -/
def write : Option ι → Z → RegPoint ι Z
  | none => R.ofOrd
  | some i => R.ofInv i

theorem write_none : R.write none = R.ofOrd := rfl

open Classical in
theorem write_some_zero (i : ι) (z : Z) (hz : R.p i z = 0) :
    R.write (some i) z =
      let w := ‖R.q i z‖ * R.prodRest i (R.base i z) ^ 5
      fun c => if c = some i then (w, w • z) else 0 := by
  change R.ofInv i z = _
  rw [ofInv, ite_eq_left hz]

theorem write_some_ne (i : ι) (z : Z) (hz : R.p i z ≠ 0) :
    R.write (some i) z = R.ofOrd (R.invert i z) := by
  change R.ofInv i z = _
  rw [ofInv, ite_eq_right hz]

/-- The extended point x is defined and has energy h.
At contact, the same ambient point can be used for every h. -/
def Good (h : ℝ) (x : RegPoint ι Z) : Prop :=
  ∃ c, ∃ z ∈ R.chartDom c, R.K c h z = 0 ∧ R.write c z = x

/-- Solution in physical time. Only isolated binary contacts are allowed,
with continuous regularized data. -/
structure Arc (h : ℝ) (f : ℝ → RegPoint ι Z) (s : Set ℝ) : Prop where
  good ⦃t⦄ : t ∈ s → R.Good h (f t)
  continuous : ContinuousOn f s
  isolated ⦃t⦄ : t ∈ s → ∀ᶠ u in 𝓝[s] t, u ≠ t → (f u).Ordinary
  deriv ⦃t⦄ : t ∈ s → (f t).Ordinary →
    HasDerivWithinAt (fun u => (f u).read none) (R.vec ((f t).read none)) s t

/-- Regularized passage from x to y, in signed physical time t. -/
def Pass (h : ℝ) (x y : RegPoint ι Z) (t : ℝ) : Prop :=
  ∃ f, R.Arc h f (uIcc 0 t) ∧ f 0 = x ∧ f t = y

/-- Domain of regularized times of existence. -/
def times (h : ℝ) (x : RegPoint ι Z) : Set ℝ :=
  {t | ∃ y, R.Pass h x y t}

open Classical in
/-- Value of the regularized flow. -/
@[no_expose] def flow (h t : ℝ) (x : RegPoint ι Z) : RegPoint ι Z :=
  if ht : ∃ y, R.Pass h x y t then ht.choose else x

theorem pass_flow {h t : ℝ} {x : RegPoint ι Z} (ht : t ∈ R.times h x) :
    R.Pass h x (R.flow h t x) t := by
  change ∃ y, R.Pass h x y t at ht
  rw [flow, dite_eq_left ht]
  exact ht.choose_spec

/-- Regularized passage with ordinary endpoints, in ordinary coordinates. -/
def PassOrd (x y : Z) (t : ℝ) : Prop :=
  x ∈ R.ordinary ∧ y ∈ R.ordinary ∧ R.Pass (R.H x) (R.ofOrd x) (R.ofOrd y) t

end RegSys
end OAI.MathematicalPhysics.NewtonianGravity
