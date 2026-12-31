module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords

/-!
# Chronological tests

We test sending signals with strictly timelike polygonal chains,
in one chart or going from interior to exterior. These definitions
are on whole cylinders (not restricted to e.g. launch time slabs).
Chains may reach cylinder boundaries.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

/-- A straight segment in tube 1, future timelike including the ends. -/
structure Step (g : GField) (x y : X 4) : Prop where
  start : x ∈ tube 1
  stop : y ∈ tube 1
  time : ∀ t ∈ Set.Icc (0 : ℝ) 1, Timelike (g (x + t • (y-x))) dtCov (y-x)

/-- A nonempty polygonal chain. -/
def Ch (g : GField) := Relation.TransGen (Step g)

/-- Send from interior x to exterior y via overlap point z
(giving interior coordinates of z first). The interior leg may
be absent if clear of the lower end of the overlap: this allows
x to be on the cylinder boundary while keeping the test of
sending (via *some* point) relatively open for regular metrics.
Keeping the witness explicit is useful for time control on slabs. -/
structure SendVia (g : Pair) (x z y : X 4) : Prop where
  via : z ∈ over
  first : Ch (g .inner) x z ∨ x = z ∧ 0.5 < rad x
  second : Ch (g .outer) (cross .inner z) y

def Send (g : Pair) (x y : X 4) := ∃ z, SendVia g x z y

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
