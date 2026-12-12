module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Iterate

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

/-!
# Limited-cost DSL

Bounding quantities uniformly as a discrete index m varies.
-/

/-- Unary growth bill. -/
inductive GrowthTerm
  | base
  | const (value : ℕ)
  | join (a b : GrowthTerm)
  | rise
  | chain (outer inner : GrowthTerm)
  | repeatUp (a : GrowthTerm)

def GrowthTerm.eval : GrowthTerm → ℕ → ℕ
  | base => id
  | const k => fun _ => k
  | join a b => fun m => max (a.eval m) (b.eval m)
  | rise => fun m => (m+2) ^ (m+2)
  | chain a b => a.eval ∘ b.eval
  | repeatUp a => fun m => (fun n => max n (a.eval n))^[m] m

/-- LegendreExistence scale for analytic magnitude estimates. -/
abbrev Scale := {b : ℝ // 2 ≤ b}

def Scale.two : Scale := ⟨2, le_rfl⟩

theorem Scale.two_le (b : Scale) : two ≤ b := b.property

/-- Input m and exists_legendre scale. -/
structure ThermalInput where
  m : ℕ
  scale : Scale := Scale.two

open Function

theorem GrowthTerm.mono (t : GrowthTerm) : Monotone t.eval := by
  induction t with
  | base => rw [eval]; exact monotone_id
  | const => rw [eval]; exact monotone_const
  | join _ _ a b =>
    rw [eval]
    exact fun _ _ h => max_le_max (a h) (b h)
  | rise =>
    rw [eval]
    intro n m h
    have s : n + 2 ≤ m + 2 := by omega
    exact (Nat.pow_le_pow_left s _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) s)
  | chain _ _ a b =>
    rw [eval]
    exact a.comp b
  | repeatUp t ih =>
    rw [eval]
    let f n := max n (t.eval n)
    have hid : id ≤ f := fun _ => le_max_left ..
    have hf : Monotone f := fun _ _ h => max_le_max h (ih h)
    exact fun n m h => (hf.iterate n h).trans (monotone_iterate_of_id_le hid h m)

universe u v

class HeightBound (X : Type u) where
  withinBound : Scale → ℕ → X → Prop
  extend {b b' : Scale} {m m' : ℕ} {x : X}
    (h : withinBound b m x) (hs : b ≤ b') (hm : m ≤ m') : withinBound b' m' x
  exists_height (x : X) : ∃ m, withinBound .two m x

/-- Quantity `x` has growth bill `t` in setting `r`. -/
def WithinBound (r : ThermalInput) {X : Type u} [HeightBound X] (x : X) (t : GrowthTerm) :=
  HeightBound.withinBound r.scale (t.eval r.m) x

variable {X : Type u} [HeightBound X] {x : X} {r : ThermalInput} {t s : GrowthTerm}

/-- Growth bill for one fixed value. -/
def GrowthTerm.fixed (x : X) : GrowthTerm := .const (HeightBound.exists_height x).choose

namespace WithinBound

theorem extend {r' : ThermalInput} (h : WithinBound r x t) (hs : r.scale ≤ r'.scale)
    (h' : t.eval r.m ≤ s.eval r'.m) : WithinBound r' x s :=
  HeightBound.extend h hs h'

theorem widen (h : WithinBound r x t) (h' : t.eval r.m ≤ s.eval r.m) : WithinBound r x s :=
  h.extend le_rfl h'

theorem rescale (h : WithinBound r x t) (b : Scale) (hs : r.scale ≤ b) :
    WithinBound ⟨r.m, b⟩ x t :=
  h.extend hs le_rfl

theorem fixed {x : X} : WithinBound r x (.fixed x) := by
  unfold WithinBound GrowthTerm.fixed
  rw [GrowthTerm.eval]
  exact HeightBound.extend (HeightBound.exists_height x).choose_spec r.scale.two_le le_rfl

theorem of_left (h : WithinBound r x t) : WithinBound r x (t.join s) :=
  h.widen (by rw [GrowthTerm.eval]; exact le_max_left ..)

theorem of_right (h : WithinBound r x t) : WithinBound r x (s.join t) :=
  h.widen (by rw [GrowthTerm.eval]; exact le_max_right ..)

/-- Case split, allowing separate bounds. -/
theorem split (p : Prop) (h : p → WithinBound r x t) (k : ¬p → WithinBound r x s) :
    WithinBound r x (t.join s) := by
  by_cases hp : p
  · exact (h hp).of_left
  · exact (k hp).of_right

end WithinBound

/-- There is a growth bill working uniformly. -/
def BoundExists (P : GrowthTerm → Prop) := ∃ t, P t

namespace BoundExists

variable {P : GrowthTerm → Prop}

def bill (h : BoundExists P) : GrowthTerm := Exists.choose h

theorem pay (h : BoundExists P) : P h.bill := Exists.choose_spec h

theorem intro {t : GrowthTerm} (h : P t) : BoundExists P := ⟨t,h⟩

end BoundExists

/-- Begin a proof of BoundExists, with bill inferred in due course. -/
macro "start_ticket" : tactic => `(tactic| apply BoundExists.intro)
