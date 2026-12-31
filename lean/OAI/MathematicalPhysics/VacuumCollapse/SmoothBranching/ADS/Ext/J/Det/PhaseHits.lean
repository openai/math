module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseBeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI

/-!
# Events of a score on the junction screen

See `Patterns`, `Chimes`, `Phase.Beam`; ADS jfabric "Distinguishing
the collisions ...".

This file specifies the geometry and stationarity facts used in
the symbol/variation calculation, and the continuation needed
in recovering tests from the measurements.

The shapes here need not be balanced, and it is always the *stripped*
total phase we differentiate. Time is s, not the Floquet clock,
and the radial variable is X = x/ρ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Beam
open scoped Matrix

namespace Hits

variable [Zoom] {N : ℕ}

abbrev Square := Matrix (Fin 2) (Fin 2) K
abbrev Branch (N : ℕ) := Quire N → Bool

def branches (e : Event K N) : Branch N := fun i => branch (e.V i)

variable (p : Plane)

/-- Flow jet at time s (`ψ` derivatives). -/
def jet (s : K) : FlowJet K :=
  ⟨p.d s, p.D s, p.ρ s ^ 2 * difZ p.D s 1, p.ρ s ^ 2 * difZ p.E s 1⟩

/-- Time Jacobian of the Floquet clock. -/
def rate (s : K) : K := 1 / p.ρ s ^ 2

/-- Derivative of the coordinate map (X,s) ↦ (X,ψ). -/
def map (s : K) : Square := Matrix.diagonal ![1, rate p s]

variable (w : Shape K N)

/-- Gradient in (X,ψ), with velocities given as event data. -/
def coeff (e : Event K N) : Screen :=
  ![∑ i, (w i).q * e.V i, -(∑ i, (w i).q * p.dome.cost (w i) e.s (e.V i))]

/-- Screen Hessian on event data: pull back the block and
add a term with the gradient (zero at a hit). -/
def second (e : Event K N) : Square :=
  map p e.s * (jet p e.s).L w e * map p e.s +
  Matrix.single 1 1 (coeff p w e 1 * (-2 * difZ p.ρ e.s 1 / p.ρ e.s ^ 3))

def field (b : Branch N) (z : Screen) : Event K N :=
  ((z 0,z 1), fun i => V p (w i) (b i) z)

/-- Total stripped phase for one vector of branches. -/
def phi (b : Branch N) (z : Screen) : K :=
  ∑ i, strip p (w i) (b i) z

def grad (b : Branch N) (z : Screen) : Screen :=
  map p (z 1) *ᵥ coeff p w (field p w b z)

def hess (b : Branch N) (z : Screen) : Square :=
  second p w (field p w b z)

/-- Phase on a hit. -/
def value (e : Event K N) : K := phi p w (branches e) (point e)

def regular (z : Screen) : Prop := ∀ i, Interior p (w i) z

def events (c : K) : Set (Event K N) :=
  {e | p.dome.Hit w e ∧ e.s ∈ Set.Ioo c (c + 2 * K.pi)}

structure Calculus (t : ℝ) (b : Branch N) : Prop where
  phase : Slow t (phi p w b) (regular p w)
  gradient : Slow t (grad p w b) (regular p w)
  hessian : Slow t (hess p w b) (regular p w)
  dif_phi {z} : regular p w z → ∀ v, difZ (phi p w b) z v = grad p w b z ⬝ᵥ v
  dif_grad {z} : regular p w z → ∀ v, difZ (grad p w b) z v = hess p w b z *ᵥ v

/-- Nondegenerate stationary property at a hit. -/
structure Station (e : Event K N) : Prop where
  limited : Limited e
  regular : Hits.regular p w (point e)
  unit (i) : Plane.Appreciable (e.V i)
  hessian : Limited (second p w e)
  det : Plane.Appreciable (second p w e).det

/-- Behavior with an angular cut. -/
structure Window (c : K) : Prop where
  finite : (events p w c).Finite
  /-- A hit even infinitesimally near the closed window is in the open one. -/
  clean {e s} : p.dome.Hit w e → s ∈ Set.Icc c (c + 2 * K.pi) → Shadows (s - e.s) 0 →
    e ∈ events p w c
  limited {e} : e ∈ events p w c → Limited e

/-- Facts at a shape `w` shadowing a template `W`. -/
structure Facts (W : Shape ℝ N) : Prop where
  good (i) : Good (w i)
  charge (I : Finset (Quire N)) : I.Nonempty → Quire.count I ≤ 2 →
    Plane.Appreciable (∑ i ∈ I, (w i).q)
  /-- Physical mass ellipticity away from full hits, on any
  combination of branches, even at turns. -/
  mass (I : Finset (Quire N)) : 2 ≤ I.card → Quire.count I ≤ 2 →
    ∀ z (v : Quire N → K), (∀ i ∈ I, Shadows (v i ^ 2 - rad p (w i) z) 0) →
      Plane.Appreciable
        (Tree.sq (p.metric (slice p z)) (∑ i ∈ I, momentum p (w i) z (v i)))
  /-- Infinitesimal total momentum forces a real hit. -/
  total {z} : Limited (z 1) → ∀ v : Quire N → K,
    (∀ i, Shadows (v i ^ 2 - rad p (w i) z) 0) →
    Shadows (∑ i, momentum p (w i) z (v i)) 0 →
    ∃ e, p.model.dome.Hit W e ∧ Shadows ((z 0,z 1), v) e
  station {e} : p.dome.Hit w e → Limited e.s → Station p w e
  unique {e f} : p.dome.Hit w e → Limited e.s → p.dome.Hit w f →
    Shadows (e-f) 0 → e = f
  unique_branch {e f} : p.dome.Hit w e → Limited e.s → p.dome.Hit w f →
    branches e = branches f → Shadows (point e - point f) 0 → e = f
  shadow {e} : p.dome.Hit w e → Limited e.s → ∃ E, p.model.dome.Hit W E ∧ Shadows e E
  capture {z} : Limited (z 1) → (∀ i, 0 ≤ rad p (w i) z) →
    ∀ b {q}, 0 < q → Price q (grad p w b z) →
    ∃ e, p.dome.Hit w e ∧ branches e = b ∧ Price q (z - point e)
  window {c C} : Shadows c C → Cut p.model W C → Window p w c

/-- Continuation of a real hit on the monad, even off balance. -/
structure Continues (t : ℝ) (W : Shape ℝ N) (E : Event ℝ N)
    (a : Shape K N → Event K N) : Prop where
  lifts : LiftsOn a {x | Shadows x W}
  hol {x} : Shadows x W → Hol a (disc t x)
  hit {x} : Shadows x W → p.dome.Hit x (a x)
  shadow {x} : Shadows x W → Shadows (a x) E
  lips {x y q} : Shadows x W → Shadows y W → Price q (x - y) → Price q (a x - a y)

end Hits

open Hits

/-- Interface for hits and phase calculus at the junction. -/
class HitsTheory [Stencil] : Prop where
  calculus [Zoom] {p : Plane} {t} {N : ℕ} {w : Shape K N} :
    p.Valid t → (∀ i, Good (w i)) → ∀ b, Calculus p w t b
  facts [Zoom] {p : Plane} {t} {N : ℕ} {W : Shape ℝ N} {w : Shape K N} :
    p.Valid t → Template p.model W → Shadows w W → Facts p w W
  continues [Zoom] {p : Plane} {t} {N : ℕ} {W : Shape ℝ N} {E : Event ℝ N} :
    p.Valid t → Template p.model W → p.model.dome.Hit W E →
    ∃ a, Continues p t W E a

/-! ## At stationary points -/

namespace Hits

variable [Zoom] {N : ℕ} {p : Plane} {w : Shape K N} {e : Event K N}

theorem second_symm (p : Plane) (w : Shape K N) (e) : (second p w e).IsSymm := by
  rw [Matrix.IsSymm, second, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      (FlowJet.L_symm ..).eq, ← Matrix.mul_assoc]
  simp [map]

theorem field_eq (h : p.dome.Hit w e) : field p w (branches e) (point e) = e :=
  Prod.ext rfl (funext fun i => V_branch (h.oval i))

theorem hess_at (h : p.dome.Hit w e) : hess p w (branches e) (point e) = second p w e :=
  congrArg (second p w) (field_eq h)

theorem coeff_zero (h : p.dome.Hit w e) : coeff p w e = 0 := by
  rw [coeff, h.radial, h.cost, neg_zero]
  funext i
  fin_cases i <;> rfl

theorem grad_zero (h : p.dome.Hit w e) : grad p w (branches e) (point e) = 0 := by
  rw [grad, field_eq h, coeff_zero h, Matrix.mulVec_zero]

theorem field_X (p : Plane) (w : Shape K N) (b z) : (field p w b z).X = z 0 := rfl

theorem field_s (p : Plane) (w : Shape K N) (b z) : (field p w b z).s = z 1 := rfl

theorem field_V (p : Plane) (w : Shape K N) (b z i) :
    (field p w b z).V i = V p (w i) (b i) z := rfl

theorem point_field (p : Plane) (w : Shape K N) (b z) : point (field p w b z) = z := by
  funext i
  fin_cases i <;> rfl

theorem branches_field {z} (hz : regular p w z) (b) :
    branches (field p w b z) = b := funext fun i => branch_V (hz i).pos _

theorem V_at (h : p.dome.Hit w e) (i) : V p (w i) (branches e i) (point e) = e.V i :=
  V_branch (h.oval i)

end Hits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
