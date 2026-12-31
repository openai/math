module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfCylinder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Semi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Basic

/-!
# Interface for the null division ([V] D1.5)

`Divide` proves a general division theorem stated in these terms.
It uses no trilinear estimates. Rather, it takes as input certain
formal rules expressing affordability of a trilinear symbol.
The rules for a given estimate are verified separately in analysis.

We use the semiclassical conventions (with change: here we work in the annular, not
cylinder, chart).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division

set_option autoImplicit false

open Semi Tay.Component
open Torus hiding Slow D
attribute [local instance] Run.curr

abbrev Port := Fin 3
abbrev D := Fin 4
abbrev Key := D × D
abbrev Ticket := Port → Key
abbrev Sheet := Ticket → ℂ
abbrev Freq := Port × D → ℝ
abbrev Desk := X 4 × Freq

/-- Trilinear symbol at three spacetime frequencies, each measured in
**its own scale**. Component indices are viewed as contravariant at
all three ports: two inputs and the dual output.

The frequency variables are completely independent. In the application,
think of evaluating a Fourier coefficient in x where the mode plus the
three actual frequencies sum to zero. -/
abbrev Tri := Desk → Sheet

def freqAt (i : Port) (ξ : Freq) : X 4 := fun n => ξ (i, n)

def move (i : Port) (v : X 4) : Freq :=
  fun p => if p.1 = i then v p.2 else 0

/-- A matrix `M a b` indexed by output, input. -/
abbrev Op := Key → Key → ℂ

/-- Feed M into the slot on port i. -/
def put (i : Port) (s : Sheet) (M : Op) : Sheet :=
  fun p => ∑ a, s (Function.update p i a) * M a (p i)

/-- Multiply by a component of the sum of actual frequencies. -/
def total (t : Port → ℝ) (n : D) (a : Tri) : Tri :=
  fun z => (∑ i, t i * freqAt i z.2 n) • a z

/--
Shift in slot i, summed over a low-frequency coefficient decomposition of
the principal symbol; multiplied by actual frequency scale t.
-/
def shift (S : Finset (Z 4)) (M : Z 4 → X 4 → Op)
    (i : Port) (t : ℝ) (a : Tri) : Tri :=
  fun z => t • ∑ k ∈ S, wave (lat k) z.1 •
    put i (a (z.1, z.2 + move i (t⁻¹ • lat k))) (M k (freqAt i z.2))

def restore (S : Finset (Z 4)) (M : Z 4 → X 4 → Op) (z : Stage) : Op :=
  ∑ k ∈ S, wave (lat k) z.1 • M k z.2

/-- Principal part ℓ on the annular chart. -/
def symbol (g : Met) (z : Stage) : Op :=
  let x := Beam.torCell z.1
  fun a b => (DSS.χBig x * len x ^ 2 * Tay.lsym (g x) z.2 (unit b) a.1 a.2 : ℝ)

/-- Source Q (normalized) with test amplitude. -/
def source (g : Met) (t : Port → ℝ) (T : ℝ) (φ : Desk → ℂ) : Tri :=
  fun z p =>
    let x := Beam.torCell z.1
    φ z * ↑(len x ^ 2 * Tay.qsym (g x)
      ((t 0 / T) • freqAt 0 z.2) (unit (p 0))
      ((t 1 / T) • freqAt 1 z.2) (unit (p 1)) (p 2).1 (p 2).2)

variable [Run]

/-- Good truncated Fourier representation of ℓ. Accuracy in symbol norms
to every power at soft frequencies. -/
structure Restore (g : ℋ Met) (S : ℋ (Finset (Z 4))) (M : ℋ (Z 4 → X 4 → Op)) : Prop where
  card : N.Bd 0 (Nat.cast (R := ℝ) S.card)
  low (k : ℋ (Z 4)) : Ev (k ∈ S) → Soft (lat k)
  coeff (k : ℋ (Z 4)) : Ev (k ∈ S) → Slow 0 (fun z => M k z.2)
  err (e : ℝ) : Slow e (restore S M - symbol g)

/-- Each normalized spacetime frequency is of magnitude 1 up to subpower. -/
def Belt (ξ : ℋ Freq) := ∀ i : Port, N.Mag 0 (freqAt i ξ)

/-- Smooth test amplitude, supported on annulus × normalized frequency shells. -/
structure Test (φ : ℋ (Desk → ℂ)) : Prop where
  calm : Calm 0 φ
  per : Ev (Repeats φ)
  ann : Ev (∀ z, φ z ≠ 0 → len (Beam.torCell z.1) ∈ Set.Icc (1/2) 2)
  belt (z : ℋ Desk) : Ev (φ z ≠ 0) → Belt z.2

/--
The class of easily separated symbols. Angular variable may be an arbitrary
function of the spatial frequency on port 1 plus another on port 2. The
lifted amplitude has uniform symbol estimates including in that variable.
Support conditions give compact frequency cutoffs of at most subpower
radius and with each frequency also away from zero up to subpower.
-/
def Mix (e : ℝ) (a : ℋ Tri) :=
  ∃ b c : ℋ (X 3 → X 3), ∃ A : ℋ (X 4 × (Freq × X 3) → Sheet),
    Calm e A ∧ Ev (Repeats A) ∧
    (∀ z : ℋ (X 4 × (Freq × X 3)), Ev (A z ≠ 0) →
      Belt z.2.1 ∧ Soft z.2.2) ∧
    Ev (∀ z, a z = A (z.1, z.2, b (freqAt 1 z.2).tail + c (freqAt 2 z.2).tail))

/-- Rules for symbol affordability Ω: an additive class containing Mix and
stable in certain ways. In particular two potentially expensive operations on
a Mix symbol are assumed to be affordable: scaling by total frequency
(an integration by parts), or shifting on one port using the ℓ coefficients
(putting in a derivative on that port, paid for by an equation on the port). -/
structure Rules (Ω : (ℋ Tri) → Prop) (t : ℋ (Port → ℝ)) (e : ℝ)
    (S : ℋ (Finset (Z 4))) (M : ℋ (Z 4 → X 4 → Op)) : Prop where
  zero : Ω 0
  congr {a b : ℋ Tri} : Ω a → Ev (a = b) → Ω b
  add {a b : ℋ Tri} : Ω a → Ω b → Ω (a + b)
  neg {a : ℋ Tri} : Ω a → Ω (-a)
  sum {J : Type} [Nonempty J] {s : ℋ (Finset J)} {a : ℋ (J → Tri)} :
    N.Bd 0 (Nat.cast (R := ℝ) s.card) →
    (∀ j : ℋ J, Ev (j ∈ s) → Ω (a j)) →
    Ω (∑ j ∈ s, a j)
  mix {a : ℋ Tri} : Mix e a → Ω a
  total {a : ℋ Tri} (n : D) : Mix e a → Ω (total t n a)
  shift {a : ℋ Tri} (i : Port) : Mix e a → Ω (shift S M i (t i) a)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division
