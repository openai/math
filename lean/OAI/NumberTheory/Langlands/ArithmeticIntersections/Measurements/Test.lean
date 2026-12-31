module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitsProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Upgrade

/-!
# Reading tests

A test is a state, including an initial record and testing spectral depth.

* `(c.test a t r f).pull x` tests a symbol `x : L → X` in local scene `c`
  (reading `r : Reading p X`; depth profile target `f : Plane → ℝ`).
* We use `IsDepth f`: lower semicontinuity of the positive part. Off zero is
  what matters (can always put a zero value at 0).

We also give shorthand for the ultrafilter setting (gap limit, state spectrum,
symbols held) using a window. You needn't use this to work with tests; see the
one-scene API. See `TestAPI` for the laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter MeasureTheory
open scoped ENNReal

/-- A sequence of local scenes, all at one prime, on the same book. -/
structure Window (p : ℕ) [Fact p.Prime] (N : Type) where
  c : ℕ → LocalScene p N
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop

variable {p : ℕ} [Fact p.Prime] {N L X : Type} [Finite L] [Finite X]

namespace Window
variable (w : Window p N)

abbrev State (L : Type) [Finite L] := ∀ n, Measurements.State (w.c n).D.data L

def pull (f : L → X) (s : w.State X) : w.State L :=
  fun n => (s n).pull f

def record (site : Book N) (x : L → X) : w.State L :=
  fun n => (w.c n).D.record site x

abbrev gap (s t : w.State L) := State.gapLim w.U s t
abbrev Free (s t : w.State L) := State.Free w.U s t

/-- Bits held in the spectrum of a state. -/
abbrev holds (s : w.State L) := Measurements.holds w.U w.c s

abbrev Held (s : w.State L) (site : Book N) (x : L → X) : Prop :=
  Bits (w.holds s) site x

/-- Spectrum at state `s`. -/
def spectrum [VerticalSystem] [Nontrivial N] [Nonempty L] (s : w.State L) :
    Spectrum p (w.holds s) :=
  VerticalSystem.spectrum w.U w.hU w.c s

end Window

namespace LocalScene

variable (c : LocalScene p N)

/-- Constant-sequence window. -/
def window : Window p N where
  c _ := c
  U := Ultrafilter.of atTop
  hU := Ultrafilter.of_le _

def holds (s : State c.D.data L) :=
  c.window.holds (fun _ => s)

abbrev Held (s : State c.D.data L) (site : Book N) (x : L → X) :=
  Bits (c.holds s) site x

variable [VerticalSystem] [Nontrivial N]

/-- Spectrum via a constant sequence. -/
def spectrum [Nonempty L] (s : State c.D.data L) : Spectrum p (c.holds s) :=
  c.window.spectrum (fun _ => s)

open Classical in
/-- Test on a symbol alphabet, includes a record there. -/
@[no_expose] def test (a : Apt N) (t : ℝ) (r : Reading p X)
    (f : Plane → ℝ) : State c.D.data X :=
  ⨅ s : State c.D.data X,
    ⨅ (_ : ∀ _ : Nonempty X, (c.spectrum s).Accepts a t id r f), s

theorem test_def (a : Apt N) (t : ℝ) (r : Reading p X) (f) :
    c.test a t r f = ⨅ s : State c.D.data X,
      ⨅ (_ : ∀ _ : Nonempty X, (c.spectrum s).Accepts a t id r f), s := by rfl

end LocalScene

namespace Window
variable (w : Window p N) [VerticalSystem] [Nontrivial N]

/-- Pointwise test. -/
def test (a : Apt N) (t : ℝ) (r : Reading p X)
    (f : Plane → ℝ) : w.State X :=
  fun n => (w.c n).test a t r f

/-- The test depth is integrable, relative to some depth already paid for. -/
def Affordable (s : w.State L) (a : Apt N) (t : ℝ) (x : L → X)
    (r : Reading p X) (f : Plane → ℝ) : Prop :=
  ∃ g : Plane → ℝ, IsDepth g ∧ w.Free s (w.pull x (w.test a t r g)) ∧
    Integrable (fun q => (f q - (g q)⁺)⁺) (Λ Plane)

end Window
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
