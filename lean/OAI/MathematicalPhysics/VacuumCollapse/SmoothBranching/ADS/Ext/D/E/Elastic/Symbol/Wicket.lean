module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.TestVoltage

/-!
# Hard-edge tests

For a cut pair select two simultaneous tests:

* a polynomial test giving symbol regularity with price (action
  nonzero, among other things);
* a two-column test encoding the transverse-traceless (TT)
  rank at a receiving null direction.

Also require symbol regularity on cloths. This is before the tests
for the higher-order solve. Compare F D5, D8 and D10.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Place Place.Voltage ZoomCalc
open scoped Matrix

/-! ## The columns

These do not include an overall hard action factor per column.
The denominator is receiver covector against hard ruling.
-/

variable {R L : Type} {d : Dim}

section

variable [CommRing R] [Algebra ℚ R]

/-- Receiver: `some (x,z)` for a previous chord; `none` for ds. -/
def receiver : Option (R × R) → Fin 4 → R
  | none => ![0, 0, 0, 1]
  | some (x,z) => ![1, -z, -x, EE.half * (z^2 + x^2)]

/-- Pattern of the two TT components. -/
def spin (x z : R) : Fin 2 → R :=
  ![z^2 - x^2, 2*z*x]

def pattern (q : Option (R × R)) (s : Sample L R) (i : L) : Fin 2 → R :=
  let w := q.getD (0,0)
  spin (s.x i - w.1) (s.z i - w.2)

end

section

variable [Field R] [CharZero R]

def column [Fintype L] (q : Option (R × R)) (s : Sample L R) : Fin 2 → R :=
  ∑ i, (s.w i / (receiver q ⬝ᵥ s.k i)) • pattern q s i

/-- TT columns, false edge then true edge. -/
def pairCols (q : Option (R × R)) (s : Sample (d.Leg .cut) R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j =>
    ![column q (s.edge false) i, column q (s.edge true) i] j

end

/-! ## Test receipts -/

variable [Request] [Design] [Boards]

section

variable [Forecast] [Zoom] {k : Kind}

/-- Regularity with estimates, used for plane equations. -/
structure Warm (b : Book) (s : Sample (Leg k) K) : Prop where
  price (c) : Price 0 (s c)
  gap (g) : Low (b.i 10) (gap s g)
  action (e w) : Price (-b.i 10) ((s.edge e).action w)
  fuel : Low (b.i 10) (MvPolynomial.aeval s (board dims k).fuel)
  small : k ≠ .loom → Low (b.i 9) (MvPolynomial.aeval s (board dims k).fuel)

theorem Warm.regular {b : Book} {s : Sample (Leg k) K} (h : Warm b s) : Regular s :=
  fun g => (h.gap g).ne_zero

/-- Receiver data has controlled coordinates. -/
def Supported : Option (K × K) → Prop
  | none => True
  | some (x,z) => Price 0 x ∧ Price 0 z

structure Pair (b : Book) (q : Option (K × K)) (s : Sample (Leg .cut) K) : Prop where
  dot (i) : Low (b.i 10) (receiver q ⬝ᵥ s.k i)
  det : Low (b.i 10) (pairCols q s).det

end

/-- Probe contract on the hard and filler tests.
A sufficiently close perturbation of the tested configuration
(e.g., replacing the pilot by an actual weight) gives the stated bounds. -/
class Wicket where
  squareProbe [Zoom] : Surface .square 2
  cutProbe [Zoom] : Option (K × K) → Surface .cut 2
  square_valid [Zoom] : squareProbe.Valid
  cut_valid [Zoom] (q) : (cutProbe q).Valid
  cut_read [Zoom] : Surface.Readable (cutProbe ∘ some)
  square [Forecast] [Zoom] {b : Book} {s s' : Sample (Leg .square) K} :
    squareProbe.Tuned b s → (∀ c, Price 0 (s c)) →
    (∀ c, Price (b.i 11) (s' c - s c)) → Warm b s'
  cut [Forecast] [Zoom] {b : Book} {q} {s s' : Sample (Leg .cut) K} :
    Supported q → (cutProbe q).Tuned b s → (∀ c, Price 0 (s c)) →
    (∀ c, Price (b.i 11) (s' c - s c)) → Warm b s' ∧ Pair b q s'
  loom [Forecast] [Zoom] {b : Book} {s : Sample (Leg .loom) K} :
    (∀ f, Warm (k := .square) b (s.fiber f)) → Warm b s

export Wicket (squareProbe cutProbe)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol
