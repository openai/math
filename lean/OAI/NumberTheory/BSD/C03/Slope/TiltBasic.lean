module
public import OAI.NumberTheory.BSD.C03.Slope.Tilt
public import OAI.NumberTheory.BSD.C03.Slope.Diamond
import OAI.NumberTheory.BSD.C03.Slope.DiamondCall

/-!
# Grid penalties and whiskers

* The grid conditions and the weaker cylinder condition persist with
  cylindrical penalties.
* A canonical cell is diamond-transpose to a "whisker" from a cross
  to its join with the upper box. So `CellConv` also gives whisker
  convolution.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD
open Penalty

namespace Degree.Diamond

variable {L : Type*} [RankLat L] {D : Degree L} {a b : L}

/-- Penalties preserve a diamond if all their references distribute
against the join. -/
theorem penalize (h : D.Diamond a b) (p : Penalty L)
    (split : ∀ x ∈ p, (a ⊔ b) ⊓ x = (a ⊓ x) ⊔ (b ⊓ x)) :
    (D.penalize p).Diamond a b := by
  refine ⟨h.left, h.right, ?_⟩
  rw [D.d_penalize h.left, D.d_penalize h.right, D.d_penalize h.inf,
    D.d_penalize h.sup, ← add_sub_add_comm, ← add_sub_add_comm, h.eq]
  simp only [sub_right_inj, cost, ← sum_add]
  refine p.sum_congr fun x hx => ?_
  have e : (a ⊓ x) ⊓ (b ⊓ x) = (a ⊓ b) ⊓ x := by
    rw [inf_inf_inf_comm, inf_idem]
  rw [gap_eq, gap_eq, gap_eq, gap_eq, split x hx, ← e, ← add_sub_add_comm,
    ← add_sub_add_comm, len_val a b, ← len_val (a ⊓ x)]

theorem penalize_split (h : D.Diamond a b) (p : Penalty L)
    (split : ∀ x ∈ p, x = (x ⊓ a) ⊔ (x ⊓ b)) :
    (D.penalize p).Diamond a b := by
  refine h.penalize p fun x hx => ?_
  rw [inf_comm a, inf_comm b, ← split x hx]
  exact inf_eq_right.mpr ((split x hx).le.trans (sup_le_sup inf_le_right inf_le_right))

end Degree.Diamond

namespace Rect
variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  (R : Rect L M P)

theorem cost_push_left (p : Penalty L) (x y) :
    (p.push R.left).cost (R.box x y) = p.cost x * len y := by
  rw [push_cost, cost, ← sum_mul]
  refine p.sum_congr fun a _ => ?_
  simpa [gap, len_bot] using R.gap_box_cross x y a ⊥

theorem cost_push_right (q : Penalty M) (x y) :
    (q.push R.right).cost (R.box x y) = len x * q.cost y :=
  (R.swap.cost_push_left q y x).trans (mul_comm ..)

theorem cost_penalty_box (p q x y) :
    (R.penalty p q).cost (R.box x y) = p.cost x * len y + len x * q.cost y := by
  rw [penalty, add_cost, cost_push_left, cost_push_right]

theorem cost_penalty_left (p q x) :
    (R.penalty p q).cost (R.left x) = p.cost x * total M + len x * q.cost ⊤ := by
  rw [← box_top_right]
  exact R.cost_penalty_box ..

theorem cost_penalty_right (p q y) :
    (R.penalty p q).cost (R.right y) = p.cost ⊤ * len y + total L * q.cost y := by
  rw [← box_top_left]
  exact R.cost_penalty_box ..

theorem penalty_distrib (p q x y) :
    ∀ z ∈ R.penalty p q,
      (R.left x ⊔ R.right y) ⊓ z = (R.left x ⊓ z) ⊔ (R.right y ⊓ z) := by
  intro z hz
  rw [penalty, mem_add, mem_push, mem_push] at hz
  rw [← cross_eq_sup]
  rcases hz with ⟨a,_,rfl⟩ | ⟨b,_,rfl⟩
  · rw [cross_inf_left_cyl, inf_comm a, map_inf, box_eq_inf, inf_comm (R.right _)]
  · rw [cross_inf_right_cyl, inf_comm b, map_inf, box_eq_inf, sup_comm]

variable {R} {D : Degree L} {E : Degree M} {F : Degree P}
  {a x : L} {b y : M}

theorem CylLower.penalize (h : R.CylLower D E F) (p q) :
    R.CylLower (D.penalize p) (E.penalize q) (F.penalize (R.penalty p q)) where
  left rx := by
    obtain ⟨r,g⟩ := h.left rx
    refine ⟨r, ?_⟩
    rw [F.d_penalize r, cost_penalty_left, D.d_penalize rx, E.d_penalize E.reg_top,
      sub_mul, mul_sub, ← add_sub_add_comm]
    exact sub_le_sub_right g _
  right ry := by
    obtain ⟨r,g⟩ := h.right ry
    refine ⟨r, ?_⟩
    rw [F.d_penalize r, cost_penalty_right, D.d_penalize D.reg_top, E.d_penalize ry,
      sub_mul, mul_sub, ← add_sub_add_comm]
    exact sub_le_sub_right g _

namespace Grid
variable (g : R.Grid D E F)
include g

theorem diamondLR (rx : D.reg x) (ry : E.reg y) :
    F.Diamond (R.left x) (R.right y) := by
  refine ⟨g.reg_left rx, g.reg_right ry, ?_⟩
  rw [← box_eq_inf, ← cross_eq_sup, g.d_cross rx ry, add_sub_cancel]

theorem penalize (p q) : R.Grid (D.penalize p) (E.penalize q)
    (F.penalize (R.penalty p q)) where
  reg_box := g.reg_box
  d_box rx ry := by
    rw [F.d_penalize (g.reg_box rx ry), D.d_penalize rx, E.d_penalize ry,
      g.d_box rx ry, cost_penalty_box, sub_mul, mul_sub, ← add_sub_add_comm]
  d_cross rx ry := by
    rw [((g.diamondLR rx ry).penalize _ (R.penalty_distrib p q _ _)).eq,
      box_eq_inf, add_sub_cancel_left]
    rfl

theorem diamondCrossBox (hx : a ≤ x) (hy : b ≤ y)
    (ra : D.reg a) (rx : D.reg x) (rb : E.reg b) (ry : E.reg y) :
    F.Diamond (R.cross a b) (R.box x y) := by
  rw [cross_eq_sup, box_eq_inf]
  exact (g.diamondLR ra ry).braid (g.diamondLR rx rb).symm (R.left_mono hx) (R.right_mono hy)

end Grid

namespace CellConv
variable (h : R.CellConv D E F) (g : R.Grid D E F)
include h g

theorem whisker (hx : a ≤ x) (hy : b ≤ y)
    (ra : D.reg a) (rx : D.reg x) (rb : E.reg b) (ry : E.reg y) :
    F.lawBetween (R.cross a b) (R.cross a b ⊔ R.box x y) =
      D.lawBetween a x * E.lawBetween b y := by
  rw [← h hx hy ra rx rb ry, R.corner_eq_inf hx hy, sup_comm]
  exact F.lawBetween_congr (funext (g.diamondCrossBox hx hy ra rx rb ry).symm.call).symm

theorem cross_left (hx : a ≤ x) (ra : D.reg a) (rx : D.reg x) (rb : E.reg b) :
    F.lawBetween (R.cross a b) (R.cross x b) = D.lawBetween a x * E.lawBetween b ⊤ := by
  rw [← h.whisker g hx le_top ra rx rb E.reg_top,
    box_top_right, sup_comm, left_sup_cross, sup_eq_left.mpr hx]

theorem cross_right (hy : b ≤ y) (ra : D.reg a) (rb : E.reg b) (ry : E.reg y) :
    F.lawBetween (R.cross a b) (R.cross a y) = D.lawBetween a ⊤ * E.lawBetween b y := by
  rw [← h.whisker g le_top hy ra D.reg_top rb ry,
    box_top_left, sup_comm, right_sup_cross, sup_eq_left.mpr hy]

omit g in
theorem box_left (hx : a ≤ x) (ra : D.reg a) (rx : D.reg x) (rb : E.reg b) :
    F.lawBetween (R.box a b) (R.box x b) = D.lawBetween a x * E.lawOn b := by
  simpa using h hx bot_le ra rx E.reg_bot rb

omit g in
theorem box_right (hy : b ≤ y) (ra : D.reg a) (rb : E.reg b) (ry : E.reg y) :
    F.lawBetween (R.box a b) (R.box a y) = D.lawOn a * E.lawBetween b y := by
  simpa using h bot_le hy D.reg_bot ra rb ry

end CellConv
end Rect
end OAI.NumberTheory.BSD
