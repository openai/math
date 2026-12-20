module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Fields
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

/-- Color: all, or one on an indicated field. -/
inductive Color (E : Curve)
  | all
  | single (k : ℕ) (σ : Gal((E.packetField k)/ℚ))

/-- Simplex generator. Points in **horizontal** convention (on full
color σ the vertical point is σ⁻¹ P). Axis-age score penalty is `c i *
(y_i / R)`. Use zero coefficient for an omitted axis. -/
@[ext (flat := false)]
structure Sim (E : Curve) (g : ℕ) where
  box : Box
  color : Color E
  P : Fin g → E.Point KB
  c : Fin g → ℝ

/-- Operations providing simplex and digit flags. -/
structure Tuner (E : Curve) (g : ℕ) (X : Type*) where
  sim : Sim E g → X
  digit : Nat.Primes → X

variable {E : Curve} {g : ℕ}

namespace Color

def depth : Color E → ℕ
  | .all => 0
  | .single k _ => k

def degree : Color E → ℝ
  | .all => 1
  | .single k _ => Module.finrank ℚ (E.packetField k)

/-- Set of horizontal colors. -/
def colors : Color E → Set Gal(KB/ℚ)
  | .all => Set.univ
  | .single k σ => {τ | τ.restrictNormal (E.packetField k) = σ}

def act (τ : Gal(KB/ℚ)) : Color E → Color E
  | .all => .all
  | .single k σ => .single k (τ.restrictNormal (E.packetField k) * σ)

end Color

namespace Sim

variable (s : Sim E g)

/-- Valid in a component on packetField k, width W. -/
structure Valid (W : ℝ) (k : ℕ) : Prop where
  pos : 0 < s.box.h
  mass : s.box.mass ≤ W
  depth : s.color.depth ≤ k
  rational (i) : s.P i ∈ E.rational (E.packetField k)
  coeff (i) : 0 ≤ s.c i

/-- The fixed simplex generators used in the theorem: on one fixed
color, points labeled already on that color field. -/
structure Fixed (W : ℝ) : Prop where
  valid : s.Valid W s.color.depth
  single : s.color ≠ .all

/-- Translation by t and left action by τ. -/
def translate (t : ℝ) (τ : Gal(KB/ℚ)) : Sim E g :=
  { s with box := s.box.translate t, color := s.color.act τ, P := fun i => E.gal τ (s.P i) }

/-- Change one point. -/
def changePoint (i : Fin g) (p : E.Point KB) : Sim E g :=
  { s with P := Function.update s.P i p }

/-- Height budget per trace and upper frequency, in a component. -/
def budget (R W C : ℝ) (k : ℕ) : ℝ :=
  W + R * (∑ i, E.height (s.P i)) +
    C * (s.box.h * ((k + 1) * Real.log (2 / s.box.ell))
      + ∑ i, let b := R / max (s.c i) 1; b * (1 + Real.log (R / b)))

end Sim

end OAI.NumberTheory.BSD.RADCOM.Find
