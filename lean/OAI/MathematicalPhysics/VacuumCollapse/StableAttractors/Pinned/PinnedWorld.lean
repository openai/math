module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedPrepared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ride
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Threshold
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

/-!
# The hypothetical dual [V M2]

Here are the definitions shared by the different parts of spectral
exclusion. We need only short intervals in testing the wave front; we
call the test operation `listen`. An `Active` point admits data supported
infinitesimally, at some infinitesimally close time; with this convention
one shouldn't assume the active set closed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

@[expose] public section
noncomputable section

open Focus Aug Set
variable {c : Source.Config} {j : Job c}
  {K : Scale} {p : ℋ (Play c)}

/-- Situation for spectral exclusion (we'll also use `[c.Ready]`).
The numerical threshold in order 1 is for energy bounds (L). -/
structure World (v : j.Venue) (K : Scale) (p : ℋ (Play c)) : Prop
    extends Presented v K p where
  size : j.order = 1 → Robust.required ≤ c.r

/-- A polynomial test at a state level. -/
structure Test (K : Scale) (k : ℕ) (y : ℋ (State c)) : Prop where
  has : Ev (y.Has k)
  norm : K.Modt (y.norm k)

/-- Standard clean points. -/
def clean (j : Job c) : Set (X 4) := interior j.arena \ j.lines

/-- Feed representing aligned force, lab components (as in
`Play.alignedEqn`). -/
def give (p : Play c) (f : Field) : Feed ℂ := .ofForce (f ∘ p.psi)

/-- Putative dual, extended algebraically for convenience. -/
structure Shade (j : Job c) (K : Scale) (p : ℋ (Play c)) where
  w : ℋ ℂ
  ℓ : ℋ (ℝ → State c →ₗ[ℂ] ℂ)

namespace Shade

variable (D : Shade j K p)

/-- Test the dual on an acceleration by sending it forward to the
terminal state via free linearized evolution. -/
def listen [Cur] (a b : ℝ) (f : Field) : ℂ :=
  D.ℓ b (p.prop true a b (give p f) 0)

/-- An approximate dual mode with multiplier `w` in the closed unit
disk. Bounded polynomially at `work` at bounded times; detectable
even on a `workHi` polynomial test at time 0. It's respected by
short *free* propagation (settings frozen), up to negligible
error. It can't hear smooth, infinitesimally localized, subpower
acceleration pulses off the axis (on short intervals). -/
structure Valid (v : j.Venue) : Prop extends World v K p where
  disk : Ev (D.w ≠ 0 ∧ ‖D.w‖ ≤ 1)
  lower : K.Modt (D.w⁻¹)
  twist : Ev (∀ t, D.ℓ (t + j.root.L) = D.w • D.ℓ t)
  agree : Ev (∀ (t : ℝ) (y z : State c), y.Has (work c) → z.Has (work c) →
    Snap.Agree (j.base.slice t) y.decode z.decode → D.ℓ t y = D.ℓ t z)
  bound {t : ℋ ℝ} : ordinary.Dom t 1 →
    ∃ r : ℋ ℝ, K.Modt r ∧ Ev (∀ y : State c,
      y.Has (work c) → ‖D.ℓ t y‖ ≤ r * y.norm (work c))
  witness : ∃ y : ℋ (State c), Test K (workHi c) y ∧ ¬ K.Negl (D.ℓ 0 y)
  move {a b : ℋ ℝ} {y : ℋ (State c)} :
    ordinary.Dom a 1 → Ev (a ≤ b ∧ b ≤ a + j.root.L) →
    Test K (work c) y → K.Negl (D.ℓ b (p.freeProp a b y) - D.ℓ a y)
  smooth {a b : ℝ} {x : X 4} {f : ℋ Field} :
    x ∈ j.arena → a < x 0 → x 0 < b → b < a + j.root.L →
    Ev (COn ⊤ f univ) →
    (∀ y : ℋ (X 4), K.g.Sym ⊤ f y 1 1) →
    (∀ y : ℋ (X 4), Ev (y ∈ tsupport f) → Cv y x) →
    K.Negl (D.listen a b f)

/-- Detection on a pure-wave test supported infinitesimally,
at the given time. -/
abbrev Tapped (x : X 4) (t : ℋ ℝ) : Prop :=
  ∃ y : ℋ (State c),
    Cv t (x 0) ∧ Test K (workHi c) y ∧ Ev (y.slots = 0) ∧
    (∀ z : ℋ (X 3), Ev (z ∈ j.base.slice t ∧ y.decode.pair z ≠ 0) →
      Cv z (X.tail x)) ∧
    ¬ K.Negl (D.ℓ t y)

/-- Where the dual can be detected on pure-wave data supported
infinitesimally, with polynomial bound even at `workHi`. -/
def Active (x : X 4) : Prop :=
  x ∈ j.arena ∧ ∃ t : ℋ ℝ, D.Tapped x t

/-- Wave front: a localized packet heard by the dual, with given
rescaled frequency. We allow this test even at points not yet
known clean. -/
def WF (x ξ : X 4) : Prop :=
  x ∈ j.arena ∧ ξ ≠ 0 ∧ ∃ (a b : ℝ) (r : Burst),
    a < x 0 ∧ x 0 < b ∧ b < a + j.root.L ∧ r.Aimed K x ξ ∧
    ¬ K.Negl (D.listen a b r.force)

end Shade

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
