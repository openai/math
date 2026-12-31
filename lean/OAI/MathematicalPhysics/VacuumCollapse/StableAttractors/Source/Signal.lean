module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Slots

/-!
# Spatial word signals [V] F2
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Cyl

/-- Word budget sufficient for subtraction. -/
def Word.Small (w : Word) (c : Config) : Prop :=
  w.cost ≤ 3 * c.D ∧ w.order ≤ 3 * c.D

/-- Comoving derivative operator. -/
def carry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Rates) (f : X 4 → E) (x : X 4) : E :=
  pd 0 f x + ∑ i, dilator v (X.tail x) i • pd i.succ f x

/-- Word signal in aligned coordinates. -/
abbrev Signal := Word → X 4 → X 2

/-- Single pulse. -/
def single (c : Config) (v : Rates) (φ : Profile) (b : ℝ) : Signal :=
  fun w x => pulse c v φ w (x 0 - b) (X.tail x)

/-- Schedule. -/
def total (c : Config) (v : Rates) (L : ℝ) (φ : Schedule) : Signal :=
  fun w x => message c v L φ w (x 0) (X.tail x)

/-- At-point signal rules. -/
structure Signal.Law (c : Config) (v : Rates) (f : Signal) (x : X 4) : Prop where
  reg : ∀ {w : Word}, w.Small c → CAt 2 (f w) x
  mul : ∀ i {w}, Word.Small (.mul i :: w) c →
    f (.mul i :: w) x = (X.tail x - focus) i • f w x
  diff : ∀ i {w}, Word.Small (.diff i :: w) c →
    pd i.succ (f w) x = f (.diff i :: w) x
  prim : ∀ {w}, Word.Small (.prim :: w) c →
    pd 1 (f (.prim :: w)) x = f w x
  transport : ∀ {w : Word}, w.Small c →
    carry v (f w) x = gen v (w.gain v) (f w x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
