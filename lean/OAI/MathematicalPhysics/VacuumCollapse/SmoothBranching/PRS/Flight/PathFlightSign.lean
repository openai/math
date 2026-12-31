module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardPlace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Signs for ray flights

Definitions for steering ray packets (PRS IV).
Use outward coordinates always except in reaching through to the Course definitions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight

set_option autoImplicit false
@[expose] public section
noncomputable section

open Cyl Stab.Port Ultra
open scoped Matrix

variable (g : Fabric) (b : Bool)

/-- Launch on a good axis (not necessarily the central one). -/
structure OK (u : Sky) : Prop where
  track : Track g b (sp u.1)
  ne : u.2 ≠ 0

structure Chord (z z' : V 4) : Prop where
  track : Track g b (sp z)
  track' : Track g b (sp z')
  lt : z 0 < z' 0
  timelike : ∀ w ∈ segment ℝ z z', (Cone.ofSlice (gout b g w)).time (z'-z)

/-- Ordered by a chain of strict timelike chords. -/
def Earlier (z z' : V 4) : Prop :=
  Relation.TransGen (Chord g b) z z'

/-- Unit slice of the ray of the sink ("final direction"). -/
def finalDir (t : ℝ) : Sky :=
  let e := (sheet g b).phase (-t) (sink g b (-t))
  (tx t e.1, -e.2)

def selfLabel (u : Sky) : V 3 :=
  (sheet g b).label (shrink b g) (-u.t) (turnSky u).phase

/-- Ray chosen away from the poles. The two future ends move toward the final
directions; the home crossing of the sheet avoids the final direction. -/
structure Safe (u : Sky) : Prop extends OK g b u where
  self_ne : selfLabel g b u ≠ src g b (-u.t)
  away_ne : awayLabel g b (turnSky u) (-u.t) ≠ src g (!b) (-u.t)
  avoids : ∀ t, cross g b b u radius ≤ t → (sky g b b u t).1 ≠ (finalDir g b t).1

/-- Two through-rays meet. `d` is the chamber of the contact. -/
structure Meet (c d : Bool) (u v : Sky) (t : ℝ) : Prop where
  left : cross g b d u radius ≤ t
  right : cross g c d v radius ≤ t
  eq : (sky g b d u t).1 = (sky g c d v t).1

/-- Meeting in the common chamber of origin. -/
abbrev Hit := Meet g b b b

def launch (a : Node) : Sky := a.spot (gout b g) 0

@[simp] theorem launch_event (a : Node) : (launch g b a).1 = a.event := by
  simp [launch, Node.spot]

@[simp] theorem launch_t (a : Node) : (launch g b a).t = a.time := by
  rw [Sky.t, launch_event]; rfl

structure SafeNode (a : Node) : Prop where
  valid : a.Valid (gout b g)
  safe : Safe g b (launch g b a)

def InSlot (i : UnitID) (a : Node) : Prop :=
  a.time - Cyl.shift i.slot ∈ Set.Ioo 0.2 (Real.log 2 - 0.2)

/-- Layout with no contacts remaining. -/
structure Clear (n : ℕ) (g : Fabric) (f : UnitID → Node) : Prop where
  node {i : UnitID} : i.Active n → SafeNode g i.origin (f i)
  slot {i : UnitID} : i.Active n → InSlot i (f i)
  earlier {i j : UnitID} : i.Active n → j.Active n → i.origin = j.origin → i < j →
    Earlier g i.origin (f i).event (f j).event
  disjoint {i j : UnitID} : i.Active n → j.Active n → i ≠ j → ∀ d t,
    ¬Meet g i.origin j.origin d (launch g i.origin (f i)) (launch g j.origin (f j)) t

def Repeat (n p : ℕ) (f : UnitID → Node) : Prop :=
  ∀ ⦃i : UnitID⦄, i.Active n → ∀ k : ℤ,
    f (i.shift (k*p)) = Node.shift (Cyl.shift (k*p)) (f i)

/-- Away from weak transfers, use strong metric convergence with fixed period.
For higher derivative estimates also assume regularity `k` of the limit. -/
structure Drift (k p : ℕ) (f : Hy Fabric) (g : Fabric) : Prop where
  echo : Ev (Echo p f)
  tendsto : (cdGauge k).Tendsto (@f) uf g

variable {g b} {x y z : V 4}

theorem Chord.earlier (h : Chord g b x y) : Earlier g b x y := .single h

theorem Earlier.trans (h : Earlier g b x y) (k : Earlier g b y z) : Earlier g b x z :=
  Relation.TransGen.trans h k

theorem Earlier.lt (h : Earlier g b x y) : x 0 < y 0 := by
  induction h with
  | single h => exact h.lt
  | tail _ h ih => exact ih.trans h.lt

theorem Earlier.track (h : Earlier g b x y) : Track g b (sp x) := by
  induction h with
  | single h => exact h.track
  | tail _ _ ih => exact ih

theorem Earlier.track' (h : Earlier g b x y) : Track g b (sp y) := by
  cases h with
  | single h => exact h.track'
  | tail _ h => exact h.track'

variable {c d : Bool} {u v : Sky} {t : ℝ}

theorem Meet.symm (h : Meet g b c d u v t) : Meet g c b d v u t :=
  ⟨h.right, h.left, h.eq.symm⟩

theorem SafeNode.track {a : Node} (h : SafeNode g b a) : Track g b (sp a.event) := by
  rw [← launch_event g b]
  exact h.safe.track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight
