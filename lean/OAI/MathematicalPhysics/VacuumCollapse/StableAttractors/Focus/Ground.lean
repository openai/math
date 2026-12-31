module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck

/-!
# Hypotheses on the ground geometry for the focused construction
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section

/-- Hypotheses on the base station, geometry and box. -/
structure Ground {c : Source.Config} (j : Job c) : Prop where
  deck : j.root.Deck j.D
  scene : j.Scene
  cover : tsupport j.root.profile ⊆ j.box

/-! ### Two simultaneous regularity tests

The focal recurrence works with internal smoothness and exact
internal coefficient equations. We use even internal tail estimates:
in addition to our usual subpower estimates at every standard derivative
order, we insist (internally) on all-order estimates for individual worlds.

As histories need not be periodic here (in the pinned linear recursion),
we have to be careful about any global-in-time bounds we assert!
These internal all-order estimates need apply only through any given
time, i.e., below any `lid`.
-/

open Set

def Lid (I : Set ℝ) : Prop := I = univ ∨ ∃ l : ℝ, I = Iio l

/-- All finite lids. Test the regularity condition with ordinary
gauge on a *constant* family; thus still using hyperpoints etc., but
for testing the single object `a`. We can then apply this test inside
`Ev`.

E.g. `CAt ⊤` regularity (to each finite order in some neighborhood, even
at boundary points) of regular fields, through the whole time range,
can be checked one lid at a time. -/
def ClassicalTests {A : Type*} (P : Gauge → Set ℝ → (ℋ A) → Prop)
    (a : A) : Prop := ∀ l : ℝ, P ordinary (Iio l) a

/-- Simultaneous subpower estimates and internal classical tests.
With `now` there's no time cutoff; with `classic` the estimate constants
needn't be uniform in either lid or frequency. -/
structure Both {A : Type*} (K : Scale) (P : Gauge → Set ℝ → (ℋ A) → Prop)
    (x : ℋ A) : Prop where
  now : P K.g univ x
  classic : Ev (ClassicalTests P x)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
