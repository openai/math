module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# Interfaces for the consequences of retained propagation

Predicates `Sharp`, `Reduce`, `Improve` are the abstract estimates.
Used in Outer, EUltra, EXUltra and ERough.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Slab
variable {ι : Type} [Fintype ι]

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

section Local
variable {E}

/-- Barrier margin: minimum derivative on future characteristics per unit time. -/
def rise (G : Medium ι) (w : St ℝ) (y : X 4) : ℝ :=
  pd 0 w y + Wave.root (G y).p false (fun j => pd j.succ w y)

def Barrier (K : ℝ) (G : Medium ι) (w : St ℝ) : Prop :=
  ∀ y, |w y| ≤ margin K → margin K ≤ rise G w y

def OutflowAt (K : ℝ) (s : Setup ι) (times : Set ℝ) : Prop :=
  ∀ y, y 0 ∈ times → |s.outlet y| ≤ margin K → -margin K ≤ s.inlet y →
    margin K ≤ rise s.base s.outlet y

/-- Interior case: strict outflow, no inlet. -/
def Outflow (K : ℝ) (s : Setup ι) : Prop :=
  Barrier K s.base s.outlet ∧ ∀ y, 1 ≤ s.inlet y

/-- Agreement on the slice domain (possibly shifted in outlet). -/
def Agree (s : Setup ι) (t a : ℝ) (p q : Data E) : Prop :=
  ∀ x, s.outlet (X.cons t x) < a → atPt x p = atPt x q

def Solves (s : Setup ι) (times : Set ℝ) (G : Medium ι) (u f : St (ι → E)) : Prop :=
  ∀ y, y 0 ∈ times → s.outlet y < 0 → op G u y = f y

end Local

/-- Rule II. At the tip of every uniformly controlled past prefix with
band forcing (up to a negligible error), the physical data themselves
admit a representative in the same band. Hypotheses are at a common
prefactor b for convenience; the negligible errors only involve a finite
order. The representative captures the full level n.

Use with sharp Rays, decay at n, x ≥ C, outflow. -/
def Sharp (k : Scale) (s : ℋ (Setup ι)) (n d : ℕ) (l : Lane) (C x : ℝ) : Prop :=
  ∀ (t : ℋ ℝ) (G : ℋ (Medium ι)),
    (∀ A, Admissible k n d A s.base (Set.Iic t) G) →
    ∀ (u f g : ℋ (St (ι → E))) (b : ℝ),
    Ev (Solves s (Set.Iic t) G u (f+g)) →
    (∀ r : ℋ ℝ, Ev (r ≤ t) → k.Bd b (Y n (data r u))) →
    (∀ r : ℋ ℝ, Ev (r ≤ t) → ∀ m : ℕ, k.Bd (b + x*m) (H m (slice r f))) →
    (∀ r : ℋ ℝ, Ev (r ≤ t) → k.Negl (H (n-1) (slice r g))) →
    ∃ p q : ℋ (Data (ι → E)),
      Ev (Agree s t 0 (data t u) (p+q)) ∧
      YBand k x (b + l.cost (C+x) n) p ∧
      k.Negl (Y n q)

section Bounds
variable {E}

def Periodic (T : ℝ) (u : St E) : Prop := Function.Periodic u (X.cons T 0)

def Starts (s : Setup ι) (u : St E) : Prop := ∀ y, s.inlet y < 0 → u y = 0

/-- Acceleration cost with low-order spacetime bounds. -/
def SourceBd (k : Scale) (n : ℕ) (b : ℝ) (f : ℋ (St E)) : Prop :=
  (∀ t : ℋ ℝ, k.Bd b (H (n-1) (slice t f))) ∧
    (View.all k _).Low (n-5) b f

/-- Response cost with low-order spacetime bounds. -/
def FieldBd (k : Scale) (n : ℕ) (b : ℝ) (u : ℋ (St E)) : Prop :=
  (∀ t : ℋ ℝ, k.Bd b (Y n (data t u))) ∧
    (View.all k _).Low (n-4) b u

end Bounds

/-- Reduction to band forcing plus small error (EXUltra). C is a common
cost and cap, L the requested smallness parameter (error exponent -L),
A the required perturbation tolerance exponent. Take a unit forcing f,
periodic and on the allowed side of inlet. We find u solving on a
restricted outlet domain after adding errors g (band) and r (small)
to the forcing. The solution and both errors are themselves periodic
and respect inlet support (for g with a margin). -/
def Reduce (k : Scale) (s : ℋ (Setup ι)) (n : ℕ) (C L A : ℝ) : Prop :=
  ∀ T : ℋ ℝ,
    Ev (T ∈ Set.Icc 1 k.val ∧ Periodic T s.base ∧ Periodic T s.inlet ∧ Periodic T s.outlet) →
  ∀ G : ℋ (Medium ι),
    Ev (Periodic T G) →
    Admissible k n (n-4) A s.base Set.univ G →
  ∀ f : ℋ (St (ι → E)),
    Ev (Periodic T f ∧ Starts s f) →
    SourceBd k n 0 f →
    ∃ u g r : ℋ (St (ι → E)),
      Ev (Periodic T u ∧ Starts s u) ∧
      Ev (Periodic T g ∧ Starts s g) ∧
      Ev (Periodic T r ∧ Starts s r) ∧
      Ev (∀ y, s.outlet y ≤ -margin k.val → op G u y = f y + g y + r y) ∧
      Ev (∀ y, s.inlet y < k.val ^ (-10 : ℝ) → g y = 0) ∧
      FieldBd k n C u ∧
      (View.all k _).Band 0 C C g ∧
      SourceBd k n (-L) r

/-- Finite-window Rule I in powers, without perturbation; variant
supporting spatially local ray hypotheses. The hypothesis on the pairs p
only requires agreement a bit inside the domain; at the start we require
full agreement. The conclusion improves the *high* norm of an extension,
given a bound on the *low* norm of extensions.

W caps the duration in units log k. -/
def Improve (k : Scale) (s : ℋ (Setup ι)) (n : ℕ) (l : Lane) (C W : ℝ) : Prop :=
  ∀ a t : ℋ ℝ, Ev (t - a ∈ Set.Icc 0 (W * Real.log k.val)) →
    Ev (OutflowAt k.val s (Set.Icc a t)) →
  ∀ (u f : ℋ (St (ι → E))) (p : ℋ (ℝ → Data (ι → E))) (b : ℝ),
    Ev (Solves s (Set.Icc a t) s.base u f) →
    Ev (∀ r ∈ Set.Icc a t, ∀ x, s.inlet (X.cons r x) < margin k.val →
      atPt x (p r) = 0 ∧ f (X.cons r x) = 0 ∧
        (s.outlet (X.cons r x) < 0 → atPt x (data r u) = 0)) →
    Ev (∀ r ∈ Set.Icc a t, Agree s r (-(k.val ^ (-2 : ℝ))) (data r u) (p r)) →
    Ev (Agree s a 0 (data a u) (p a)) →
    k.Bd b (Y n (p a)) →
    (∀ r : ℋ ℝ, Ev (r ∈ Set.Icc a t) →
      k.Bd b (H (n-1) (slice r f)) ∧
      k.Bd b (Y 1 (p r)) ∧
      k.Modt (Y n (p r))) →
    ∃ q : ℋ (Data (ι → E)),
      Ev (Agree s t 0 (data t u) q) ∧
      k.Bd (b + l.cost C n + max 0 (l.rate n) * W) (Y n q)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
