module
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Rect
variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
variable (R : Rect L M P) (D : Degree L) (E : Degree M) (F : Degree P)

def penalty (p : Penalty L) (q : Penalty M) : Penalty P :=
  p.push R.left + q.push R.right

/-- Convolution at all penalties. -/
def Tilted : Prop :=
  ∀ p q, (F.penalize (R.penalty p q)).law =
    (D.penalize p).law * (E.penalize q).law

/-- Upper call bound at all penalties. -/
def TiltedUpper : Prop :=
  ∀ p q, (F.penalize (R.penalty p q)).call ≤
    ((D.penalize p).law * (E.penalize q).law).call

/-- Convolution on regular cells. -/
def CellConv : Prop :=
  ∀ ⦃a x b y⦄, a ≤ x → b ≤ y → D.reg a → D.reg x → E.reg b → E.reg y →
    F.lawBetween (R.corner a x b y) (R.box x y) =
      D.lawBetween a x * E.lawBetween b y

/-- Upper call bound on regular cells. -/
def CellUpper : Prop :=
  ∀ ⦃a x b y⦄, a ≤ x → b ≤ y → D.reg a → D.reg x → E.reg b → E.reg y →
    F.callBetween (R.corner a x b y) (R.box x y) ≤
      (D.lawBetween a x * E.lawBetween b y).call

/-- Degree lower bound on cylinders. -/
structure CylLower : Prop where
  left {x} : D.reg x → F.reg (R.left x) ∧
    D.d x * total M + len x * E.d ⊤ ≤ F.d (R.left x)
  right {y} : E.reg y → F.reg (R.right y) ∧
    D.d ⊤ * len y + total L * E.d y ≤ F.d (R.right y)

open Penalty

@[simp] theorem penalty_zero_right (p) : R.penalty p 0 = p.push R.left := by simp [penalty]

@[simp] theorem penalty_zero_left (q) : R.penalty 0 q = q.push R.right := by simp [penalty]

theorem penalty_scale (p q c) : (R.penalty p q).scale c = R.penalty (p.scale c) (q.scale c) := by
  simp [penalty, scale_push]

theorem penalize_penalty (p p' q q') :
    (F.penalize (R.penalty p q)).penalize (R.penalty p' q') =
      F.penalize (R.penalty (p + p') (q + q')) := by
  rw [← Degree.penalize_add]
  apply Degree.penalize_congr
  intro _ _
  simp only [penalty, add_push, add_cost]
  exact add_add_add_comm ..

@[simp] theorem penalize_penalty_swap (q p) :
    F.penalize (R.swap.penalty q p) = F.penalize (R.penalty p q) :=
  F.penalize_comm ..

variable {R D E F}

theorem Tilted.whole (h : R.Tilted D E F) : F.law = D.law * E.law := by
  simpa using h 0 0

theorem TiltedUpper.whole (h : R.TiltedUpper D E F) :
    F.call ≤ (D.law * E.law).call := by
  simpa using h 0 0

theorem Tilted.swap (h : R.Tilted D E F) : R.swap.Tilted E D F := by
  intro q p
  rw [penalize_penalty_swap, h, mul_comm]

theorem TiltedUpper.swap (h : R.TiltedUpper D E F) : R.swap.TiltedUpper E D F := by
  intro q p
  rw [penalize_penalty_swap, mul_comm]
  exact h p q

theorem Tilted.penalize (h : R.Tilted D E F) (p q) :
    R.Tilted (D.penalize p) (E.penalize q) (F.penalize (R.penalty p q)) := by
  intro p' q'
  rw [penalize_penalty, ← D.penalize_add, ← E.penalize_add]
  exact h _ _

theorem TiltedUpper.penalize (h : R.TiltedUpper D E F) (p q) :
    R.TiltedUpper (D.penalize p) (E.penalize q) (F.penalize (R.penalty p q)) := by
  intro p' q'
  rw [penalize_penalty, ← D.penalize_add, ← E.penalize_add]
  exact h _ _

theorem CellConv.swap (h : R.CellConv D E F) : R.swap.CellConv E D F := by
  intro b y a x hb ha rb ry ra rx
  rw [swap_corner, swap_box, mul_comm]
  exact h ha hb ra rx rb ry

theorem CellUpper.swap (h : R.CellUpper D E F) : R.swap.CellUpper E D F := by
  intro b y a x hb ha rb ry ra rx
  rw [swap_corner, swap_box, mul_comm]
  exact h ha hb ra rx rb ry

theorem CylLower.swap (h : R.CylLower D E F) : R.swap.CylLower E D F where
  left ry := ⟨(h.right ry).1, le_trans (le_of_eq (by ring)) (h.right ry).2⟩
  right rx := ⟨(h.left rx).1, le_trans (le_of_eq (by ring)) (h.left rx).2⟩

theorem Grid.cylLower (h : R.Grid D E F) : R.CylLower D E F where
  left rx := ⟨h.reg_left rx, (h.d_left rx).ge⟩
  right ry := ⟨h.reg_right ry, (h.d_right ry).ge⟩

variable {a x : L} {b y : M}

namespace CellConv
variable (h : R.CellConv D E F)
include h

theorem left (hx : a ≤ x) (ra : D.reg a) (rx : D.reg x) :
    F.lawBetween (R.left a) (R.left x) = D.lawBetween a x * E.law := by
  simpa using h hx bot_le ra rx E.reg_bot E.reg_top

theorem right (hy : b ≤ y) (rb : E.reg b) (ry : E.reg y) :
    F.lawBetween (R.right b) (R.right y) = D.law * E.lawBetween b y := by
  simpa using h bot_le hy D.reg_bot D.reg_top rb ry

theorem box (rx : D.reg x) (ry : E.reg y) :
    F.lawOn (R.box x y) = D.lawOn x * E.lawOn y := by
  simpa using h bot_le bot_le D.reg_bot rx E.reg_bot ry

theorem cross (rx : D.reg x) (ry : E.reg y) :
    F.lawBetween (R.cross x y) ⊤ = D.lawBetween x ⊤ * E.lawBetween y ⊤ := by
  simpa using h le_top le_top rx D.reg_top ry E.reg_top

theorem whole : F.law = D.law * E.law := by
  simpa using h.box D.reg_top E.reg_top

end CellConv
end OAI.NumberTheory.BSD.Rect
