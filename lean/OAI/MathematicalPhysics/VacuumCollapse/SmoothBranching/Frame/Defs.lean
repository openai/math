module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FrameRates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Red source, aligned chart, frame equations: definitions

These are used for the cusp construction at the source (Hc4, Hc6),
the optical measurements (Hb), and in the stability analysis including
the shooting system coupled to the wave equation. See also V.F1.

All definitions here are in *I* Eulerian coordinates. Index 0 is time;
the spatial coordinates are split similarly into one longitudinal and
two angular components (so spatial 0 is spacetime 1).

* The `Red` predicate, on a periodic metric `g`, normalized phase `e` and
rates `r`, checks that `e` is periodically recurrent with appropriate
Floquet properties, among other things. It only uses the metric through
two derivatives along the ray.
* The frame equations, on a finite-dimensional slot space, are fitting
both the red ray and certain higher-order data along it. Their solutions
give time-dependent polynomial charts `Slot.X` **from aligned coordinates
to Eulerian**. (No cutoff here.) For example they arrange that the radial
spatial coordinate in the chart nearly solves an optical function equation
on the angular slice through the source. We will only use frames in the
component/branch near diagonal: longitudinal dilation positive and
angular matrix having positive determinant and positive diagonal entries.
* `Aligned`: periodic solution.
* This file also fixes conventions for the linearized equations and some
deterministic readings.

Notation in descriptions: aligned spatial `(v,θ)`, Eulerian spatial
`(x,y)`, slopes `(1,p)` aligned, `(1,q)` Eulerian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

noncomputable section

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

/-! ## Frame slots and spatial charts -/

/-- Slot indices, simultaneously labels for the Floquet modes. -/
inductive Mode (a : ℕ)
  /-- Coefficient of pure angular monomial θ^s/s! in x. -/
  | ang (s : Taylor.through (Fin 2) a)
  /-- Coefficient of v in x. -/
  | scale
  /-- Constant in y. -/
  | move (i : Fin 2)
  /-- Coefficient of θ_j in y_i. -/
  | mat (i j : Fin 2)
  /-- Spin angle. -/
  | spin
  deriving DecidableEq, Fintype

abbrev Slot (a : ℕ) := Mode a → ℝ

variable {a : ℕ}

namespace Mode

def neutral : Mode a → Prop
  | .ang _ | .move _ => False
  | .scale | .spin => True
  | .mat i j => i = j

/-- Ordinary degree (on contact Hamiltonians, with p counted in degree 1). -/
def degree : Mode a → ℕ
  | .ang s => s.val.card
  | .scale | .move _ => 1
  | .mat _ _ => 2
  | .spin => 0

/-- Vector-field weight of a spatial precomposition monomial. -/
def weight (i : Mode a) (r : Rates) : ℝ :=
  match i with
  | .ang s => (s.val.map r.α).sum - 1
  | .scale | .spin => 0
  | .move j => -r.α j
  | .mat k j => r.α j - r.α k

def rate (i : Mode a) (r : Rates) : ℝ :=
  -i.weight r * r.κ

end Mode

/-- Working angular branch. -/
structure Positive (A : Mat 2 2) : Prop where
  det : 0 < A.det
  diag (i : Fin 2) : 0 < A i i

namespace Slot

variable (s : Slot a)

def P : V 2 → ℝ := Taylor.unpack (fun k => s (.ang k))

def c : ℝ := s .scale

def B : V 2 := fun i => s (.move i)

def A : Mat 2 2 := Matrix.of fun i j => s (.mat i j)

def spin : ℝ := s .spin

/-- Make a frame slot; reads off Taylor coefficients of `P`. -/
def mk (P : V 2 → ℝ) (c : ℝ) (B : V 2) (A : Mat 2 2) (spin : ℝ) : Slot a
  | .ang k => Taylor.coeff P k
  | .scale => c
  | .move i => B i
  | .mat i j => A i j
  | .spin => spin

def y (θ : V 2) : V 2 := s.B + s.A *ᵥ θ

/-- Spatial map from aligned to Eulerian. -/
def X (x : V 3) : V 3 :=
  tx (s.P (sp x) + s.c * x 0) (s.y (sp x))

def inv (x : V 3) : V 3 :=
  let θ := s.A⁻¹ *ᵥ (sp x - s.B)
  tx ((x 0 - s.P θ) / s.c) θ

/-- Spatial point with v = 0. -/
def profile (θ : V 2) : V 3 := tx (s.P θ) (s.y θ)

/-- Eulerian angular slope of the aligned v normal. -/
def q (θ : V 2) : V 2 := -(s.A⁻¹ᵀ *ᵥ grad s.P θ)

/-- Eulerian covector corresponding to dv. -/
def normal (θ : V 2) : V 3 := s.c⁻¹ • tx 1 (s.q θ)

def slope : V 2 := s.q 0

/-- Central position and normal. -/
def ray : Phase := (s.X 0, s.normal 0)

def pt (t : ℝ) : V 4 := tx t (s.X 0)

def DX (x : V 3) : Mat 3 3 := jacmat s.X x

/-- Spacetime Jacobian, with instantaneous slot velocity `u`. -/
def Xjet (u : Slot a) (x : V 3) : Mat 4 4 :=
  Matrix.of fun i j =>
    Fin.cases (tx 1 (u.X x) i) (fun k => tx 0 ((s.DX x).col k) i) j

structure OK : Prop where
  c_pos : 0 < s.c
  positive : Positive s.A

/-- Four Euclidean components to use as frame normalizations at the seam;
the first three are positive. -/
def norms : Rates := (s.c, s.A.diag, s.spin)

/-- Precompose by diagonal `d.speed` and shift spin by `d.ω`. -/
def dilate (d : Rates) : Slot a :=
  mk (fun θ => s.P (d.b * θ)) (s.c * d.κ) s.B (s.A * Matrix.diagonal d.b) (s.spin + d.ω)

/-- Write a variation as a precomposition; the corresponding vector field is
`(DX)⁻¹ *ᵥ δX`. -/
def pre (w : Slot a) : Slot a :=
  mk (fun θ => (w.P θ + s.q θ ⬝ᵥ w.y θ) / s.c) (w.c / s.c)
    (s.A⁻¹ *ᵥ w.B) (s.A⁻¹ * w.A) w.spin

end Slot

def Rates.normsOK (d : Rates) : Prop := ∀ i, 0 < d.speed i

def unitNorms : Rates := (1, 1, 0)

/-- Spacetime chart associated to a slot path. -/
def chart (s : ℝ → Slot a) (z : V 4) : V 4 :=
  tx (z 0) ((s (z 0)).X (sp z))

def unchart (s : ℝ → Slot a) (z : V 4) : V 4 :=
  tx (z 0) ((s (z 0)).inv (sp z))

namespace Slot

variable (s u : Slot a) (g : Met) (t : ℝ)

def metric (x : V 3) : Mat 4 4 :=
  pull (g (tx t (s.X x))) (s.Xjet u x)

/-- Hamiltonian in the aligned chart with frame velocity `u`, on slopes. -/
def H (x : V 3) (p : V 2) : ℝ :=
  ham (s.metric u g t x) (tx 1 p)

/-! Auxiliary data on the angular profile v = 0. -/

def h (θ : V 2) : ℝ :=
  ham (g (tx t (s.profile θ))) (tx 1 (s.q θ))

def G (θ : V 2) : V 2 :=
  sp (Bichar.vel (g (tx t (s.profile θ))) (tx 1 (s.q θ)))

/-- Longitudinal derivative of Eulerian Hamiltonian (holding slope fixed). -/
def hv (θ : V 2) : ℝ :=
  -(force g (tx t (s.profile θ)) (tx 1 (s.q θ)) 0)

end Slot

/-! ## Screen convention

Given a spatial slope, use Gram–Schmidt starting with the angular
coordinate fields lifted to the spacetime null conormal's kernel.
Under positive conformal change, frames just renormalize.
-/

def axis (q : V 2) (i : Fin 2) : V 4 :=
  tx 0 (tx (-q i) (Pi.single i 1))

def unitVec (G : Mat 4 4) (v : V 4) : V 4 :=
  (Real.sqrt (bil G v v))⁻¹ • v

/-- Reference screen basis. -/
def basis (G : Mat 4 4) (q : V 2) (i : Fin 2) : V 4 :=
  let a := unitVec G (axis q 0)
  if i = 0 then a else
    let b := axis q 1
    unitVec G (b - bil G b a • a)

/-- Rotate the reference screen by angle φ. -/
def screen (G : Mat 4 4) (q : V 2) (φ : ℝ) (i : Fin 2) : V 4 :=
  if i = 0 then Real.cos φ • basis G q 0 + Real.sin φ • basis G q 1
  else Real.cos φ • basis G q 1 - Real.sin φ • basis G q 0

def Slot.screen (s : Slot a) (G : Mat 4 4) : Fin 2 → V 4 :=
  Frame.screen G s.slope s.spin

def slopeOf (p : V 3) : V 2 := (p 0)⁻¹ • sp p

/-- The components of a parallel screen vector in the reference basis
rotate at this rate: pair the covariant derivative of the second basis
vector against the first. -/
def turnVel (g : Met) (z : V 4) (q : V 2) : ℝ :=
  let p := tx 1 q
  let v := tang (g z) p
  let db := deriv (fun s : ℝ =>
    basis (g (z + s • v)) (slopeOf (p + s • force g z p)) 1) 0
  bil (g z) (db + Coord.christApply g z v (basis (g z) q 1)) (basis (g z) q 0)

/-! ## The slot equations

Match the angular motion through linear terms up to prescribed
diagonal dynamics; match the Hamiltonian on the angular profile
through degree a. Use a separate scale equation to compensate
frequency drift at the base point.
-/

def field (g : Met) (r : Rates) (t : ℝ) (s : Slot a) : Slot a :=
  let B := s.G g t 0
  let A := jacmat (s.G g t) 0 - s.A * Matrix.diagonal r.b
  Slot.mk (fun θ => s.h g t θ - s.q θ ⬝ᵥ (B + A *ᵥ θ))
    (s.c * (s.hv g t 0 - r.κ)) B A
    (turnVel g (s.pt t) s.slope - r.ω)

/-- Linearized field: vary metric by `k`, rates by `d`, slot by `w`. -/
def lin (g : Met) (r : Rates) (t : ℝ) (s : Slot a)
    (k : Met) (d : Rates) (w : Slot a) : Slot a :=
  deriv (fun z : ℝ => field (g + z • k) (r + z • d) t (s + z • w)) 0

/-- Regular point for the slot equation. We include a couple of spare
derivatives. -/
structure Good (g : Met) (t : ℝ) (s : Slot a) : Prop where
  ok : s.OK
  reg : Regular g (s.pt t)
  cd : ContDiffAt ℝ (a + 2 : ℕ) g (s.pt t)

structure Aligned (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) : Prop where
  pos : 0 < P
  periodic_g : Function.Periodic g (tx P 0)
  valid : r.Valid a
  periodic : Function.Periodic s P
  good (t : ℝ) : Good g t (s t)
  hasDerivAt (t : ℝ) : HasDerivAt s (field g r t (s t)) t

/-- Seam phase from an alignment. -/
def seam (s : ℝ → Slot a) : Phase := normed (s 0).ray

/-! ## Low order red criterion and readings

A red phase is an echo-recurring ray with momentum of unit norm at
the seam. The longitudinal momentum should stay positive on the ray,
and the two slow Floquet columns should have good orientation
throughout. The rates are included as data in the predicate.
-/

structure Fixed (P : ℝ) (g : Met) (e : Phase) : Prop where
  lives : Lives g 0 e P
  fixed : pRay g 0 e P = e

def point (g : Met) (e : Phase) (t : ℝ) : V 4 :=
  tx t (ray g 0 e t).1

def turn (g : Met) (e : Phase) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, turnVel g (point g e s) (slopeOf (ray g 0 e s).2)

/-- Matrix of spatial angular projections, as columns. -/
def angular (J : Fin 2 → Phase) : Mat 2 2 :=
  Matrix.of fun i j => sp (J j).1 i

structure Slow (P : ℝ) (g : Met) (e : Phase) (r : Rates) (J : Fin 2 → Phase) : Prop where
  eigen (i : Fin 2) : phaseD (pRay g) 0 e P (J i) = Real.exp (P * r.b i) • J i
  positive (t : ℝ) (ht : t ∈ Icc 0 P) :
    Positive (angular fun i => phaseD (pRay g) 0 e t (J i))

structure Red (a : ℕ) (P : ℝ) (g : Met) (e : Phase) (r : Rates) : Prop extends
    Fixed P g e where
  pos : 0 < P
  periodic : Function.Periodic g (tx P 0)
  valid : r.Valid a
  mult : Bichar.mult g 0 e P = Real.exp (P * r.κ)
  outward (t : ℝ) (ht : t ∈ Icc 0 P) : 0 < (ray g 0 e t).2 0
  slow : ∃ J, Slow P g e r J
  spin : turn g e P = P * r.ω

/-- Higher regularity on the ray. -/
def RayReg (P : ℝ) (g : Met) (e : Phase) (k : ℕ∞ω) : Prop :=
  ∀ t ∈ Icc 0 P, ContDiffAt ℝ k g (point g e t)

/-- Pick a recurrent phase nearest the seed. Used in a regime of unique
nearest, with the relevant segments contained safely in the regular
region. -/
def locate (P : ℝ) (g : Met) (seed : Phase) : Phase :=
  Classical.epsilon fun e => Fixed P g e ∧
    ∀ e', Fixed P g e' → dist e seed ≤ dist e' seed

def read (a : ℕ) (P : ℝ) (g : Met) (e : Phase) : Rates :=
  Classical.epsilon (Red a P g e)

def slow (P : ℝ) (g : Met) (e : Phase) (r : Rates) : Fin 2 → Phase :=
  Classical.epsilon fun J => Slow P g e r J ∧ (angular J).diag = 1

def readSlots (a : ℕ) (P : ℝ) (g : Met) (e : Phase) (d : Rates) : ℝ → Slot a :=
  Classical.epsilon fun s =>
    Aligned P g (read a P g e) s ∧ seam s = e ∧ (s 0).norms = d

/-- Local certificate for the phase computation, in a working domain U.
Used with a red (in particular isolated) fixed phase `e`.
Only the closed ball with radius the distance from `seed` to `e`
needs to be safe: all returns exist and there is no other fixed point.
This avoids locality problems even if the metric is uncontrolled
farther away. -/
def Safe (P : ℝ) (g : Met) (seed e : Phase) (U : Set (V 4)) : Prop :=
  ∀ f : Phase, dist f seed ≤ dist e seed →
    Through g U 0 f P ∧ (Fixed P g f → f = e)

/-! ## Zoom

See Hb2 and V.F1.4. In the far past on the source branch, use the
aligned chart and convert to comoving coordinates by dividing by
the dilation factors `r.dil t`. Keep full phase including frequency.
The comoving momentum is contragredient to the change in position
(to preserve taut); in particular, for red states with the appropriate
frequency scaling, it is bounded, with positive longitudinal component.

Define a **label** as a limiting comoving phase, with positive
longitudinal momentum. Then we can use label positions themselves
as exact comoving coordinates near the red ray, by a prescription
of pure longitudinal label momentum.
-/

/-- Phase dilation (i.e. also acting contragrediently on momentum). -/
def Rates.dilPhase (r : Rates) (t : ℝ) (e : Phase) : Phase :=
  (r.dil t * e.1, (r.dil t)⁻¹ * e.2)

def Slot.push (s : Slot a) (e : Phase) : Phase :=
  (s.X e.1, (s.DX e.1)⁻¹ᵀ *ᵥ e.2)

def Slot.back (s : Slot a) (e : Phase) : Phase :=
  let x := s.inv e.1
  (x, (s.DX x)ᵀ *ᵥ e.2)

section Zoom

variable (g : Met) (r : Rates) (s : ℝ → Slot a)

/-- Comoving phase at a given time. -/
def comoving (t : ℝ) (e : Phase) : Phase :=
  r.dilPhase (-t) ((s t).back e)

def ofComoving (t : ℝ) (l : Phase) : Phase :=
  (s t).push (r.dilPhase t l)

/-- Comoving Hamiltonian for given instantaneous slot and slot velocity. -/
def comovingHam (t : ℝ) (b u : Slot a) (l : Phase) : ℝ :=
  let e := r.dilPhase t l
  ham (b.metric u g t e.1) e.2 - l.2 ⬝ᵥ (r.speed * l.1)

structure Label (t : ℝ) (e l : Phase) : Prop where
  pos : 0 < l.2 0
  lives (u : ℝ) (hu : u ≤ t) : Lives g t e u
  tendsto : Tendsto (fun u => comoving r s u (ray g t e u)) atBot (𝓝 l)

def HasLabel (t : ℝ) (e : Phase) : Prop :=
  ∃ l, Label g r s t e l

def label (t : ℝ) (e : Phase) : Phase :=
  Classical.epsilon (Label g r s t e)

def Reaches (t : ℝ) (l : Phase) : Prop :=
  ∃ e, Label g r s t e l

def ofLabel (t : ℝ) (l : Phase) : Phase :=
  Classical.epsilon fun e => Label g r s t e l

def plain (x : V 3) : Phase := (x, tx 1 0)

def sheet (t : ℝ) (x : V 3) : Phase :=
  ofLabel g r s t (plain x)

def Projects (z : V 4) (x : V 3) : Prop :=
  ∃ p, Label g r s (z 0) (sp z, p) (plain x)

/-- Exact comoving coordinates as in Hb2 (v optical, angular coordinates
constant on its rays). We select the branch of least norm label-position.
Used where there is a unique such projection. -/
def coords (z : V 4) : V 3 :=
  Classical.epsilon fun x => Projects g r s z x ∧
    ∀ y, Projects g r s z y → ‖x‖ ≤ ‖y‖

def optical (z : V 4) : ℝ := coords g r s z 0

end Zoom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
