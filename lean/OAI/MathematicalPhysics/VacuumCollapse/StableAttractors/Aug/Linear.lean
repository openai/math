module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.State

/-!
# More notation for the linear flow estimates

Free flow (frozen readings) has no preferred initial time. Fully
coupled flow requires starting at a block endpoint to have an evolution,
unless one tracks past readings separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set
open Source (Config)

variable {c : Config}

namespace State

variable (v : State c)

abbrev Has (k : ℕ) := (level c).Has k v
abbrev Bd (k : ℕ) := (level c).Bd k v
abbrev norm (k : ℕ) := (level c).norm k v

def bar := (level c).bar v
def Real := v.bar = v

end State

/-- A projected state representing a fields snapshot. -/
structure Stage.Holds (s : Stage) (k : ℕ) (t : ℝ) (σ : Snap c ℂ) (v : State c) : Prop where
  has : v.Has k
  fixed : s.project t v = v
  agree : Snap.Agree (s.slice t) σ v.decode

/-- Shift to a later observation block. -/
def Feed.shift {E : Type} (u : Feed E) (τ : ℝ) : Feed E :=
  (u.speed, u.profile, ER.shift τ u.force)

def Run.shift {E : Type} (x : Run c E) (τ : ℝ) : Run c E :=
  (ER.shift τ x.g, fun t => x.slots (t+τ))

namespace Play

variable (p : Play c)

/-- A short flow interval (require `a ≤ b` or `a < b` separately). -/
structure Window (free : Bool) (a b : ℝ) : Prop where
  short : b ≤ a + p.L
  start : free = false → a = 0

/-- Allowed and sufficiently regular variations. -/
structure Admits (k : ℕ) (u : Feed ℝ) : Prop extends u.Reg (k+500) where
  turn : u.speed = 0 ∨ p.CanTune

def AdmitsC (k : ℕ) (u : Feed ℂ) : Prop :=
  p.Admits k u.re ∧ p.Admits k u.im

/-- Bounds in the fixed and moving regimes. -/
def Cost (move : Bool) (B : Set (X 3)) (k : ℕ) (M : ℝ) : Prop :=
  ∀ (free : Bool) (a b : ℝ), p.Window free a b → a ≤ b →
    ∀ (u : Feed ℂ) (v : State c) (r : ℝ),
      u.RegC (k+500) → u.Allowed move → u.Bound c B (k+500) r → v.Bd k r →
        (p.prop free a b u v).Bd k (M*r) ∧
        (a < b → ‖p.linTraceC p.toStage (Icc a b) (4*c.W)
          (p.response free a b u v)‖ ≤ M*r)

def propR (free : Bool) (a b : ℝ) (u : Feed ℝ) :=
  p.prop free a b u.ofReal

def stepR (u : Feed ℝ) := p.step u.ofReal

end Play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
