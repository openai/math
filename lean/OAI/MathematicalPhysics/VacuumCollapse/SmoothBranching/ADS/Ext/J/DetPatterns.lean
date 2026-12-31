module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.JPlane

/-!
# Collision shapes on a circuit

ADS, "Distinguishing the collisions in one circuit."

This module:

* Vocabulary for *events*, i.e., collisions of hard rays. Used both
  in the real model (to check nondegeneracy) and on the plane over
  `K` (phase computations and chirps).
* API for *good templates* for the junction fabric. A good template
  is macroscopic data for an interaction with the properties of
  "Separating events" and extra separation properties needed for
  the long payload and reserve. It has a distinguished target
  event (not necessarily unique) with nonzero symbol. Under
  perturbation (including changing the angle) we can restore the
  collision by changing principal actions.
* Template construction rules used in the layouts. For example,
  `tail` allows a boundary leg to be added to a lock, even if the
  lock legs also need to change to accommodate other vertices or
  partners.

Good templates are over the reals. Keeping all the macroscopic
geometry checks in the real model simplifies both construction and
use.

`Stencil` is an interface: it hides the exact choice of good template
predicate. This predicate is used in preparing a catalogue but isn't
part of any final result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Det

open ZoomCalc
open scoped Topology

/-- Leg index type. There are five *principal* legs. Order matters
for the nesting conclusions. -/
abbrev Quire (N : ℕ) := Fin 5 ⊕ Fin N

namespace Quire

variable {N : ℕ}

def pos : Quire N → ℕ
  | .inl i => i.val
  | .inr i => 5 + i.val

/-- Adding a last leg. -/
def old : Quire N → Quire (N+1)
  | .inl i => .inl i
  | .inr i => .inr i.castSucc

def last : Quire (N+1) := .inr (Fin.last _)

/-- Number of principal legs in a subset. -/
def count (I : Finset (Quire N)) : ℕ :=
  (Finset.univ.filter (fun i : Fin 5 => Sum.inl i ∈ I)).card

end Quire

/-- Macroscopic data for one leg. -/
abbrev Leg (F : Type) := (F × F × F) × F

variable {F : Type} {N : ℕ}

namespace Leg

/-- Signed charge, divided by n. -/
abbrev q (a : Leg F) := a.1.1

/-- Pitch, unchanged by conjugation. -/
abbrev y (a : Leg F) := a.1.2.1

/-- Signed circular polarization label (±1). -/
abbrev spin (a : Leg F) := a.1.2.2

/-- Action (level + 1/2) / |charge| (undivided charge). -/
abbrev I (a : Leg F) := a.2

def dir (a : Leg F) := (a.y, a.I)

def opp [Neg F] (a : Leg F) : Leg F := ((-a.q, a.y, -a.spin), a.I)

def times [Mul F] (a : Leg F) (r : F) : Leg F := ((a.q*r, a.y, a.spin), a.I)

end Leg

/-- Macroscopic data for a word (indexed by its individual legs). -/
abbrev Shape (F : Type) (N : ℕ) := Quire N → Leg F

namespace Shape

def opp [Neg F] (w : Shape F N) : Shape F N := fun i => (w i).opp

def times [Mul F] (w : Shape F N) (r : F) : Shape F N := fun i => (w i).times r

/-- Set principal actions. -/
def setI (w : Shape F N) (I : Fin 5 → F) : Shape F N
  | .inl i => ((w (.inl i)).1, I i)
  | .inr i => w (.inr i)

variable [Field F]

/-- Correct discrete spin labels and exact toric momentum conservation. -/
structure Balanced (w : Shape F N) : Prop where
  spin (i : Quire N) : (w i).spin = 1 ∨ (w i).spin = -1
  charge : ∑ i, (w i).q = 0
  pitch : ∑ i, (w i).q * (w i).y = 0

end Shape

/-- Event parameters: (X=x/ρ, affine angle), and the signed velocities
(picking the branches on the oscillator ovals). Angle is lifted. -/
abbrev Event (F : Type) (N : ℕ) := (F × F) × (Quire N → F)

abbrev Event.X (e : Event F N) := e.1.1
abbrev Event.s (e : Event F N) := e.1.2
abbrev Event.V (e : Event F N) := e.2

/-- Coefficients for the oval, radial momentum and energy. -/
structure Dome (F : Type) where
  d : F → F
  D : F → F
  E : F → F

def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Model.dome (m : Model) : Dome ℝ := ⟨m.d, m.D, m.E⟩
def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Plane.dome [Zoom] (p : Plane) : Dome K := ⟨p.d, p.D, p.E⟩

namespace Dome

variable [Field F] (p : Dome F)

/-- V² on an oval. -/
def rad (a : Leg F) (X s : F) := 2 * a.I - (X - p.d s * a.y)^2

/-- Radial momentum in the moving Floquet variables (per unit charge). -/
def vel (s y V : F) := V + p.D s * y

/-- Reduced Hamiltonian. -/
def ham (s y V : F) := (p.vel s y V ^ 2 + p.E s * y^2) / 2

/-- On the oval, `ham + X²/2 - X d y`. At balance, energy conservation
can use either `ham` or `cost`.

This choice lets us extend the event equations off-balance and
still have critical points: after dropping the terms common or
linear in pitch (in the shear and centering phases), the one-leg
eikonal per unit charge has derivatives `V` and `-cost` with
respect to `X` and `ψ`. -/
def cost (a : Leg F) (s V : F) :=
  a.I + p.D s * a.y * V + a.y^2 / 2 * (p.D s^2 + p.E s - p.d s^2)

/-- Collision equations (at balance). We also use this definition
of the events for intermediate calculations off-balance. -/
structure Hit (w : Shape F N) (e : Event F N) : Prop where
  oval (i : Quire N) : e.V i ^ 2 = p.rad (w i) e.X e.s
  radial : ∑ i, (w i).q * e.V i = 0
  cost : ∑ i, (w i).q * p.cost (w i) e.s (e.V i) = 0

/-- Square of total momentum of the rays of a subset (omitting
a common factor). -/
def mass (w : Shape F N) (e : Event F N) (I : Finset (Quire N)) : F :=
  (∑ i ∈ I, (w i).q * p.vel e.s (w i).y (e.V i))^2 +
    p.E e.s * (∑ i ∈ I, (w i).q * (w i).y)^2 -
    2 * (∑ i ∈ I, (w i).q) *
      ∑ i ∈ I, (w i).q * p.ham e.s (w i).y (e.V i)

/-- Momentum column. -/
def column (s y V : F) : Fin 4 → F := ![1, y, V, p.ham s y V]

/-- Test minor using first four legs. -/
def minor (w : Shape F N) (e : Event F N) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j =>
    p.column e.s (w (.inl j.castSucc)).y (e.V (.inl j.castSucc)) i

end Dome

/-! ## Template API -/

/-- The ovals with these (pitch, action) get arbitrarily wide as
`R > 0` increases. -/
def Spacious (R : ℝ) (z : ℝ × ℝ) : Prop := (R * (1 + |z.1|))^2 < 2 * z.2

/-- Sign pattern for seeds and probes. -/
def Ahead [Zero F] [LT F] (w : Shape F N) : Prop :=
  0 < (w (.inl 0)).q ∧ (w (.inl 1)).q < 0 ∧ 0 < (w (.inl 2)).q ∧
  0 < (w (.inl 3)).q ∧ (w (.inl 4)).q < 0 ∧ ∀ i, 0 < (w (.inr i)).q

/-- A cut avoiding all events, to use in phase calculations. -/
def Cut (m : Model) (w : Shape ℝ N) (c : ℝ) : Prop :=
  ∀ e, m.dome.Hit w e → e.s ≠ c

/-- Some geometric consequences of a good template. -/
structure Arranged (m : Model) (w : Shape ℝ N) : Prop where
  balanced : w.Balanced
  charge (i : Quire N) : (w i).q ≠ 0
  action (i : Quire N) : 0 < (w i).I
  pitch : Function.Injective fun i => (w i).y
  /-- Turns strictly nested. -/
  nest {i j : Quire N} : i.pos < j.pos → ∀ X s,
    0 ≤ m.dome.rad (w i) X s → 0 < m.dome.rad (w j) X s
  /-- Radial momentum half-separations strictly nested for principal
  legs, on every overlap (Reserve). -/
  nest_momentum {i j : Quire N} : i.pos < j.pos → j.pos < 5 → ∀ X s,
    0 ≤ m.dome.rad (w i) X s →
    (w i).q^2 * m.dome.rad (w i) X s < (w j).q^2 * m.dome.rad (w j) X s
  charge_ne (I : Finset (Quire N)) :
    I.Nonempty → Quire.count I ≤ 2 → ∑ i ∈ I, (w i).q ≠ 0
  /-- Momentum sum off the cone at any overlaps (including turns),
  for at least two legs of which at most two are principal. -/
  elliptic (I : Finset (Quire N)) :
    2 ≤ I.card → Quire.count I ≤ 2 → ∀ e : Event ℝ N,
    (∀ i ∈ I, e.V i ^ 2 = m.dome.rad (w i) e.X e.s) → m.dome.mass w e I ≠ 0
  regular {e : Event ℝ N} : m.dome.Hit w e → ∀ i, e.V i ≠ 0
  vel {e : Event ℝ N} : m.dome.Hit w e →
    Function.Injective fun i : Fin 5 =>
      m.dome.vel e.s (w (.inl i)).y (e.V (.inl i))

class Stencil where
  Target (m : Model) {N : ℕ} (w : Shape ℝ N) (e : Event ℝ N) : Prop

export Stencil (Target)

variable [Stencil]

/-- A good macroscopic template. -/
def Template (m : Model) (w : Shape ℝ N) : Prop := ∃ e, Target m w e

/-- Layout services for templates. The symbol, phase and
nondegeneracy properties of these same templates are used
separately. -/
structure PatternKit (m : Model) : Prop where
  arranged {N : ℕ} {w : Shape ℝ N} : Template m w → Arranged m w
  hit {N : ℕ} {w : Shape ℝ N} {e : Event ℝ N} :
    Target m w e → m.dome.Hit w e
  minor {N : ℕ} {w : Shape ℝ N} {e : Event ℝ N} :
    Target m w e → (m.dome.minor w e).det ≠ 0
  /-- Build a template of any size at any angle, putting directions
  in any dense open set (even on all legs). -/
  build (N : ℕ) (s spin R : ℝ) (D : Set (ℝ × ℝ)) :
    (spin = 1 ∨ spin = -1) → IsOpen D → Dense D →
    ∃ (w : Shape ℝ N) (e : Event ℝ N), Target m w e ∧ e.s = s ∧ Ahead w ∧
      (∀ i, (w (.inr i)).spin = spin) ∧
      ∀ i, Spacious R (w i).dir ∧ (w i).dir ∈ D
  opp {N : ℕ} {w : Shape ℝ N} : Template m w → Template m w.opp
  times {N : ℕ} {w : Shape ℝ N} {e : Event ℝ N} {r : ℝ} :
    Target m w e → 0 < r → Target m (w.times r) e
  period {N : ℕ} {w : Shape ℝ N} {e : Event ℝ N} {s : ℝ} :
    Target m w e → Model.SameAngle s e.s →
    Target m w ((e.X, s), e.V)
  persist {N : ℕ} {w : Shape ℝ N} :
    Template m w → ∀ᶠ w' in 𝓝 w, w'.Balanced → Template m w'
  /-- Restore a target at a specified angle by changing only
  principal actions. -/
  restore {N : ℕ} {w : Shape ℝ N} {e : Event ℝ N} :
    Target m w e → ∀ U ∈ 𝓝 w, ∀ᶠ z in 𝓝 (w, e.s), z.1.Balanced →
      ∃ I e', z.1.setI I ∈ U ∧ Target m (z.1.setI I) e' ∧ e'.s = z.2
  /-- A sufficiently wide, generic and weak boundary leg can be
  attached to this template. More precisely, the enlarged template
  is good even after perturbation of the old data, provided balance
  is restored. -/
  tail {N : ℕ} {w : Shape ℝ N} : Template m w →
    ∃ R : ℝ, 0 < R ∧ ∃ D : Set (ℝ × ℝ), IsOpen D ∧ Dense D ∧
      ∀ z ∈ D, Spacious R z → ∃ δ : ℝ, 0 < δ ∧
        ∀ w' : Shape ℝ (N+1), w'.Balanced →
          dist (w' ∘ Quire.old) w < δ →
          dist (w' Quire.last).dir z < δ →
          (w' Quire.last).q ≠ 0 → |(w' Quire.last).q| < δ →
          Template m w'
  cut_dense {N : ℕ} {w : Shape ℝ N} :
    Template m w → Dense { c | Cut m w c }
  cut_persist {N : ℕ} {w : Shape ℝ N} {c : ℝ} :
    Template m w → Cut m w c → ∀ᶠ z in 𝓝 (w, c), Cut m z.1 z.2

class StencilLaw : Prop where
  kit {m : Model} : m.JCond → PatternKit m

end Det
end

namespace Plane

open ZoomCalc

variable [Zoom]

open Classical in
/-- The real model associated to a plane. -/
def model (p : Plane) : Model :=
  if h : ∃ m : Model, m.JCond ∧ p.Models m then h.choose else ⟨0, 0, 0, 0, 0⟩

variable {p : Plane} {w : ℝ}

theorem Valid.model_jcond (h : p.Valid w) : p.model.JCond := by
  rw [model, dite_eq_left h.has_model]
  exact h.has_model.choose_spec.1

theorem Valid.models (h : p.Valid w) : p.Models p.model := by
  rw [model, dite_eq_left h.has_model]
  exact h.has_model.choose_spec.2

end Plane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
