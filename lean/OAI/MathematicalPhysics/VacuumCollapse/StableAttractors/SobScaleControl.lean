module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Uniform and power estimates on Sobolev scales

Bounds on individual data or entire operators, with possible dependence
of the underlying scales on the current index. Levels are real scalars,
norm bounds gauge-relative. Conditions through all levels mean each
fixed level (not uniform in level); a bound includes membership at that level.

We include possible all-level variants `BandH`, `CapH`, `NullH` for completeness;
the focus here is the single-level basic estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {E F : ℋ (Type)}
  [∀ [Cur], AddCommGroup E] [∀ [Cur], Module ℂ E]
  [∀ [Cur], AddCommGroup F] [∀ [Cur], Module ℂ F]

namespace Gauge

variable (G : Gauge)

/-- Bound on a sequence in (possibly varying) Sobolev scales. -/
structure Control (S : ℋ (HScale E)) (s : ℝ) (x : ℋ E) (r : ℋ ℝ) : Prop where
  has : Ev (S.Has s x)
  dom : G.Dom (S.norm s x) r

/-- Bound on operators between specified levels of Sobolev scales. -/
def Op (S : ℋ (HScale E)) (s : ℝ) (T : ℋ (HScale F)) (t : ℝ)
    (f : ℋ (E → F)) (r : ℋ ℝ) : Prop :=
  ∃ C : ℋ ℝ, G.Dom C r ∧ Ev (S.Op s T t f C)

end Gauge

namespace Scale

variable (K : Scale) (S : ℋ (HScale E))

/-- Growth bound at a specified level. -/
def BdH (s b : ℝ) (u : ℋ E) : Prop :=
  K.g.Control S s u (K.val ^ b)

/-- Some polynomial growth bound at a specified level. -/
def ModtH (s : ℝ) (u : ℋ E) : Prop :=
  ∃ b, K.BdH S s b u

/-- Negligible at a specified level (not necessarily all levels). -/
def NeglH (s : ℝ) (u : ℋ E) : Prop :=
  ∀ b, K.BdH S s b u

/-- Multi-level. Anchor level `s`; growth exponent `b` there;
add `max x 0` per additional level.
Formulated at integer increments; intermediate bounds follow by interpolation. -/
def BandH (s x b : ℝ) (u : ℋ E) : Prop :=
  ∀ n : ℕ, K.BdH S (s + n) (b + n * max x 0) u

/-- Band bound with unspecified starting exponent. -/
def CapH (x : ℝ) (u : ℋ E) : Prop :=
  ∃ b, K.BandH S 0 x b u

/-- Negligible at all levels. -/
def NullH (u : ℋ E) : Prop :=
  ∀ s, K.NeglH S s u

/-- Negligible operator between two levels. -/
def NeglOp (s : ℝ) (T : ℋ (HScale F)) (t : ℝ) (f : ℋ (E → F)) : Prop :=
  ∀ b : ℝ, K.g.Op S s T t f (K.val ^ b)

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
