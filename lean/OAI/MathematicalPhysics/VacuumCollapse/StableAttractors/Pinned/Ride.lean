module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Band
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# WKB launch interface

The same launch rule will work in the microlocal arguments in [V] I2
and M3–4. All variables here are in **aligned** coordinates.
We use an acceleration forcing localized on the *open* launch patch,
with a spacetime plane phase. Its approximate response has negligible
acceleration residual. In applications we launch near a given point in a
direction tending to a given null covector. We don't need two branches for
this test: one branch alone can give the desired forcing.

The launch geometry assumes a tube with a family (parametrized smoothly by
launch time `s`) of base null phases `ψ` and the ability to solve
transport equations on it. For integration we ask that the live part
of the tube (`live`, where we allow nonzero amplitude) has
no loose ends over the open region `area` of interest (`safe`). In
the axis-crossing case `area` is cut to the **interior** of
the wedge; comparisons up to boundary are done separately.

Short user's guide:
* `Ride.Geometry` is the input local geometry; `Tracks` specifies
  availability in families.
* `Ride.Sends` is the output property. For launching on a fixed deck,
  see `Sends`. For varying metrics and passage to lab components,
  see `Switch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wave ER Set

abbrev Field := X 4 → Ten ℂ

def expi (x : ℝ) := Complex.exp (Complex.I * x)

/-- Plane wave forcing. -/
structure Burst where
  /-- wavelength -/
  b : ℋ ℝ
  /-- scaled launch frequency -/
  p : ℋ (X 4)
  /-- acceleration amplitude -/
  a : ℋ Field

def Burst.force (r : Burst) [Cur] : Field := fun x =>
  expi (r.p ⬝ᵥ x / r.b) • r.a x

/-- Power-small wavelength with polynomial reciprocal; smooth subpower amplitude. -/
structure Burst.Fast (r : Burst) (K : Scale) : Prop where
  b : Ev (0 < r.b)
  wave : ¬ K.Lo 0 r.b
  budget : K.Modt (r.b⁻¹)
  bounded : ordinary.Dom r.p 1
  a : ∀ x : ℋ (X 4), K.g.Sym ⊤ r.a x 1 1

/-- Aiming: localization in both position and scaled frequency. -/
structure Burst.Aimed (r : Burst) (K : Scale) (x p : X 4) : Prop extends r.Fast K where
  pos : ∀ y : ℋ (X 4), Ev (y ∈ tsupport r.a) → Cv y x
  freq : Cv r.p p

/-- Transport region with phase; amplitudes vanish on `dark` on the region. -/
structure Ride extends Band where
  /-- Where launch amplitude will vanish. -/
  dark : ℋ (Set Base)
  ψ : ℋ (Base → ℝ)

namespace Ride

variable (R : Ride)

def live [Cur] := R.core \ R.dark

def dψ [Cur] (y : Base) : X 4 := fun j => pd (.inr j) R.ψ y

/-- Principal transport velocity. -/
def bend (A : X 4 → Mat 4) [Cur] (y : Base) : X 4 :=
  (2 : ℝ) • (A y.2).mv (R.dψ y)

/-- The positive-boundary launch multiplier (without factor `i`). -/
def door (A : X 4 → Mat 4) (r : Burst) [Cur] (x : X 4) : ℝ :=
  r.p 0 - R.dψ (start x) 0 + R.bend A (start x) 0

/-- Geometry for launching, including transport solves.
`A` is the reference principal matrix (acceleration normalization). -/
structure Geometry (K : Scale) (A : X 4 → Mat 4) (r : Burst) (m : ℝ)
    (area : Set (X 4)) : Prop extends R.toBand.Valid where
  area_open : IsOpen area
  bounded : ∃ C : ℝ, Ev (∀ y ∈ R.core, ‖y‖ ≤ C)
  dark : Ev (IsOpen R.dark)
  fit : Ev (tsupport r.a ⊆ start ⁻¹' R.live)
  safe : Ev (∀ y ∈ closure R.live, y.2 ∈ area → y ∈ R.core)
  room : ∃ c > 0, Ev (∀ x, start x ∈ R.tail → c ≤ R.rad (start x))
  door : ∃ c > 0, Ev (∀ x ∈ R.diag, c ≤ |R.door A r x|)
  split : R.Split ordinary 1 (m+2) R.ψ
  null : Ev (∀ y ∈ R.core, (A y.2).bil (R.dψ y) (R.dψ y) = 0)
  plane : Ev (∀ x ∈ R.diag, R.ψ (start x) = r.p ⬝ᵥ x)
  phase : R.Transport K.g (m+1) (R.bend A) R.dark
  amplitude : R.Transport K.g m (R.bend A) R.dark

end Ride

/-- A nonstationary test curve, for use around the source passage and also
at a clean terminal end of an ordinary short passage. `calm` is the
open region where coefficient oscillations disappear. The convention for
the moment is multiplication by a test weight times exp(−iqt/b). -/
structure Ride.Slide (R : Ride) (K : Scale) (area : Set (X 4)) (calm : ℋ (Set Base))
    (γ : ℋ (ℝ → X 4)) (q : ℋ ℝ) (bias : ℋ (ℝ → ℂ)) : Prop where
  span : ∃ C : ℝ, Ev (tsupport bias ⊆ Icc (-C) C)
  area : Ev (MapsTo γ (tsupport bias) area)
  curve : ∀ t : ℋ ℝ, Ev (t ∈ tsupport bias) → K.g.Drift ⊤ γ t 1 1
  bias_continuous : Ev (Continuous bias)
  weight : ∃ b : ℝ, ∀ t s : ℋ ℝ, Ev (t ∈ tsupport bias ∧ (s, γ t) ∈ R.live) →
    K.g.Sym ⊤ bias t 1 (K.val ^ b)
  diag : Ev (∀ t ∈ tsupport bias, start (γ t) ∉ R.live)
  clear : Ev (∀ t ∈ tsupport bias, ∀ s, (s, γ t) ∈ R.live → (s, γ t) ∈ calm)
  gap : ∀ t s : ℋ ℝ, Ev (t ∈ tsupport bias ∧ (s, γ t) ∈ R.live) →
    K.Lo 0 (R.dψ (s, γ t) ⬝ᵥ deriv γ t - q)
  cost : ∀ t s : ℋ ℝ, Ev (t ∈ tsupport bias ∧ (s, γ t) ∈ R.live ∩ R.tail) →
    ∀ j : Fin 4, K.g.Drift ⊤ (fun u => γ u j) t 1 (R.rad (s, γ t) ^ R.wt j)

/-- Wave operator in acceleration normalization. -/
def forward (L : LinearEq IdS) (u : Field) : Field :=
  fun x => pds [0, 0] u x - (L x).acc u x

/-- Formal transpose. -/
def adjoint (L : LinearEq IdS) (u : Field) : Field :=
  fun x j =>
    (∑ k, ∑ l, pds [k, l] (fun y => (L y).p.ell k l • u y j) x) +
    (∑ k, ∑ i, pd k (fun y => (L y).low (some k) i j • u y i) x) -
    (∑ i, (L x).low none i j • u x i)

def direction (transpose : Bool) := if transpose then adjoint else forward

/-- Direction and support: retarded for direct equation,
advanced for transpose. -/
def order (transpose : Bool) (s t : ℝ) : Prop :=
  if transpose then t ≤ s else s ≤ t

/-- `u` is an adequate response to the burst forcing: support, polynomial size bounds,
negligible equation error and negligible nonstationary moments. -/
structure Ride.Sends (R : Ride) (K : Scale) (area : Set (X 4)) (calm : ℋ (Set Base))
    (L : ℋ (LinearEq IdS)) (r : Burst) (transpose : Bool) (k : ℕ∞)
    (u : ℋ Field) : Prop where
  support : Ev (∀ x ∈ area, x ∈ tsupport u → ∃ s, (s, x) ∈ R.live ∧ order transpose s (x 0))
  smooth : ∀ x : ℋ (X 4), Ev (x ∈ area) → UCAt ⊤ u x
  size : ∀ w : List (Fin 4), w.length ≤ k →
    ∀ x : ℋ (X 4), Ev (x ∈ area) → K.Modt (pds w u x)
  residual : ∀ x : ℋ (X 4), Ev (x ∈ area) →
    ∀ b : ℝ, K.g.Sym k (direction transpose L u - r.force) x 1 (K.val ^ b)
  quiet : ∀ w : List (Fin 4), w.length ≤ k →
    ∀ (γ : ℋ (ℝ → X 4)) (q : ℋ ℝ) (bias : ℋ (ℝ → ℂ)),
    R.Slide K area calm γ q bias →
    K.Negl (∫ t, (bias t * expi (-(q*t) / r.b)) • pds w u (γ t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
