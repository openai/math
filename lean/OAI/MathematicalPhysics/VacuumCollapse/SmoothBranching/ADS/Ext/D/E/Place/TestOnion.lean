module

public import Mathlib.Algebra.MvPolynomial.Eval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Shape

/-!
# Simultaneous momentum witnesses

Part of the packet placements, ADS annuli v. F.D3. This file gives the
interface just for **one filler**. It uses interpolation-count
parameters that can be supplied early. The voices are ordinary real;
the actual placements over the ordered field will have tests asking not
just for nonvanishing but for specific prices.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Matrix
namespace Dim

variable (d : Dim)

def Wide : Prop := 10000 * d.base * (10000 * d.freq + 100) ≤ d.order

/-- Lists the weights placed at each participant. -/
inductive Channel
  | head
  | mix
  | knot
  | tick
  | foil (t : d.Tag)
  | bid
  deriving Fintype, DecidableEq

def Holds (p : d.Part) : d.Channel → Prop
  | .foil t => d.sees p t
  | _ => True

instance : DecidableRel d.Holds := by
  intro p γ; cases γ <;> unfold Holds <;> infer_instance

variable (k : Kind)

/-- Moment equations. An extra longitudinal condition on the half for optics. -/
abbrev Row := d.Seat k × Fin 4 ⊕ { _u : Unit // k = .star }

/-- Rows used for chirping through degree 100·10·freq + 1. -/
abbrev Peak := Fin (100 * (10 * d.freq) + 2)
abbrev Beat := (d.Seat k × d.Channel) × d.Peak

/-- Test variable: velocity X/Z, weight, on each leg. -/
abbrev Coord := d.Leg k × Fin 3

structure Voice (R : Type) where
  x : d.Leg k → R
  z : d.Leg k → R
  w : d.Channel → d.Leg k → R

variable {k} {R : Type} [Field R]

def pitch (x z : R) : Fin 4 → R := ![1, -z, -x, (x^2 + z^2) / 2]

/-- Momentum matrix for one channel; masked columns. -/
def moment (x z : d.Leg k → R) (γ : d.Channel) :
    Matrix (d.Row k) (d.Leg k) R :=
  Matrix.of fun r i => if d.Holds (d.part i) γ then
    r.elim
      (fun p => if d.On p.1.val i then pitch (x i) (z i) p.2 else 0)
      (fun _ => if d.part i ∈ d.half then 1 else 0)
    else 0

namespace Voice

variable {d} (v : d.Voice k R)

abbrev m (γ : d.Channel) := d.moment v.x v.z γ

/-- Joint matrix needed to chirp meeting several sets of constraints
with the *same* chirp. Compare `Song.Setup.mat`. -/
def chords : Matrix (d.Beat k) (d.Leg k) R :=
  Matrix.of fun b i =>
    (if d.On b.1.1.val i then v.w b.1.2 i else 0) * (-v.x i) ^ (b.2 : ℕ)

structure Hum : Prop where
  visible (i γ) : ¬ d.Holds (d.part i) γ → v.w γ i = 0
  momentum (γ) : v.m γ *ᵥ v.w γ = 0
  full (γ) : ∃ P : Matrix (d.Leg k) (d.Row k) R, v.m γ * P = 1
  joint : ∃ P : Matrix (d.Leg k) (d.Beat k) R, v.chords * P = 1

def loom (v : d.Lane → d.Voice .square R) : d.Voice .loom R where
  x i := (v i.1).x i.2
  z i := (v i.1).z i.2
  w γ i := (v i.1).w γ i.2

end Voice

/-- Free-velocity probe. -/
abbrev OpenTest := MvPolynomial (d.Point × Fin 2) ℝ

/-- Probe of velocity and head weight for the legs of one stripe. -/
abbrev StripeTest := MvPolynomial (d.Part × Fin 3) ℝ

def stripeMat (v : d.Part × Fin 3 → ℝ) : Matrix (Fin 4) d.Part ℝ :=
  Matrix.of fun j p => pitch (v (p, 0)) (v (p, 1)) j

def Plausible (P : d.StripeTest) : Prop :=
  ∃ v, d.stripeMat v *ᵥ (fun p => v (p, 2)) = 0 ∧
    (∃ A : Matrix d.Part (Fin 4) ℝ, d.stripeMat v * A = 1) ∧ MvPolynomial.eval v P ≠ 0

def Voice.edge {d : Dim} (v : d.Voice .square ℝ) (e : d.Stripe) (c : d.Part × Fin 3) : ℝ :=
  ![v.x, v.z, v.w .head] c.2 (d.atStripe e c.1)

end Dim

/-- Probe a filler with finitely many structural tests over the reals.
Each test has some witness, not necessarily the same for different tests. -/
class Onion : Prop where
  filler (d : Dim) (wide : d.Wide) (S : Finset d.OpenTest) (T : d.Stripe → Finset d.StripeTest) :
    ∃ v : d.Voice .square ℝ,
      v.Hum ∧
      (∀ P ∈ S, P ≠ 0 → MvPolynomial.eval (fun c => ![v.x, v.z] c.2 c.1) P ≠ 0) ∧
      ∀ e, ∀ P ∈ T e, d.Plausible P → MvPolynomial.eval (v.edge e) P ≠ 0

  joint (d : Dim) (v : d.Lane → d.Voice .square ℝ) :
    (∀ i, (v i).Hum) → (Dim.Voice.loom v).Hum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
