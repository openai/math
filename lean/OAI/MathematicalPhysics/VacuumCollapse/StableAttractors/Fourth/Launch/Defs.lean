module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunBook
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Launch problem on one short patch (ELaunch)

We launch onto the seam at time `s = y.t + d` for a source centered at
`y`. A short retarded solve until that seam will hand off to the Start
atoms and leave one slow residual. Everything input-independent about
those atoms is in the `Run.Book`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch

set_option autoImplicit false

open Ep (K)
open Run MeasureTheory

variable [Epoch] {R : Region} {k : Shape}

/-- A generous loss price for the launch. -/
def fee (R : Region) (n : ℕ) (x : ℝ) : ℝ :=
  100000 * (x + n * R.base)

/-- Slow residual cap. -/
def slow (R : Region) : ℝ := 1.5 * R.base

/-- We use complex fields but the source coming in must be real. -/
structure Source (c : Clock) (R : Region) (C : ℋ (Coupler k)) (n : ℕ) (x b : ℝ)
    (y : ℋ (X 4)) (f : ℋ k.Field) : Prop where
  safe : Ev (R.safeAt c.δ y)
  clear : Ev (Set.EqOn (C.op R) (C.back R) (Metric.closedBall y (√c.d)))
  coupled (z : ℋ (X 4)) : Ev (dist z y ≤ √c.d) → K.Tame z R.mesh 0 C.host
  support : Ev (∀ z, f z ≠ 0 → dist z y ≤ c.d ^ 3)
  real : Ev (star f = f)
  smooth : Ev (COn ⊤ f Set.univ)
  band : (View.all K (X 4)).Band n x b f

structure Output [Cur] (R : Region) (k : Shape) where
  u : k.Field
  low : k.Field
  atoms : Finset (Atom R k)
  coeff : Atom R k → ℂ
deriving Inhabited

/-- Source projection for an atom. Test by an incoming (negative frequency)
test wave, traveling on the same tube. -/
def Projects (c : Clock) (x : ℝ) (f : ℋ k.Field) (a : ℋ (Atom R k)) (z : ℋ ℂ) : Prop :=
  ∃ v : ℋ k.Field, WKB.Amp K (a.lot c.d) R.mesh (100*x) v ∧
    K.Negl (z - ∫ p, (f p) ⬝ᵥ (WKB.wave a.φ (-a.M) v p))

/-- Response to a localized source. At the seam (one step after the
source patch) `D.u` ends; the `D.coeff` give the Start atoms to take over.
Use `D.low` as delayed residual. -/
structure Launched (c : Clock) (C : ℋ (Coupler k)) (n : ℕ) (x b g : ℝ)
    (B : ℋ (Book R k)) (y : ℋ (X 4)) (f : ℋ k.Field)
    (D : ℋ (Output R k)) : Prop where
  smooth : Ev (COn ⊤ D.u Set.univ ∧ COn ⊤ D.low Set.univ)
  band : (View.all K (X 4)).Band n x (b + fee R n x) D.u
  low : (View.all K (X 4)).Band 0 (slow R) (b + fee R n x) D.low
  equation : Ev ((C.op R).act D.u + (∑ a ∈ D.atoms,
      (D.coeff a • B.J C a + star (D.coeff a • B.J C a))) = f + D.low)
  support : Ev (∀ p, D.u p ≠ 0 → dist p y ≤ √c.d ∧ p 0 ≤ y 0 + c.d + R.h)
  past : Ev (∀ t, (∀ p, p 0 < t → f p = 0) → ∀ p, p 0 < t → D.u p = 0)
  delay : Ev (∀ p, D.low p ≠ 0 →
      dist p y ≤ √c.d ∧ p 0 ∈ Set.Icc (y 0 + c.d) (y 0 + c.d + R.h))
  card : K.Bd (10*x) (D.atoms.card : ℋ ℝ)
  atoms : Ev (∀ a ∈ D.atoms, a.Start ∧ a.s = y 0 + c.d ∧
      dist a.pt y ≤ √c.d ∧ K.val ^ R.base ≤ a.M ∧ a.M ≤ K.val ^ (x+g))
  size (a : ℋ (Atom R k)) : Ev (a ∈ D.atoms) →
      K.Bd (b + fee R n x) (a.M ^ n * ‖D.coeff a‖)
  projects (a : ℋ (Atom R k)) : Ev (a ∈ D.atoms) →
      Projects c x f a (D.coeff a)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch
