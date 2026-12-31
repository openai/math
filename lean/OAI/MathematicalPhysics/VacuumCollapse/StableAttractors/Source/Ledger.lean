module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Signal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Tree order and gain arithmetic [V] F3

Charge each primitive and vertical multiplier `0.1 α`; subtract to get
the net word gain.
* Each edge still gains at least `0.4 α`. The primitive contributes
  `1 − 0.1 α`; each multiplier contributes at least the smaller
  angular weight, or `1 − 0.1 α` for vertical multipliers. So e.g. even
  a second vertical derivative is affordable: it occurs only paired
  with enough multiplier gain (many angular multipliers, or a vertical
  multiplier together with some other multiplier). This arithmetic is
  why we define `Term.keep` as we do.
* Thus every non-root path gains at least `0.4 α`, and nodes near
  the pruning threshold have especially high total gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

public section
noncomputable section

open scoped Price

open Cyl
variable {c : Config}

theorem Node.cost (n : Node c) : n.word.cost ≤ c.D := n.property

theorem Op.dx_length (o : Op) : o.dx.length ≤ 2 := by cases o <;> simp [Op.dx]

theorem Term.order (i : Term c) : i.word.order ≤ 2 := by
  simpa [Term.word, Word.order, Letter.order, Function.comp_def] using i.1.dx_length

-- begin internal

open Wedge

private def gainNet (c : Config) (v : Rates) (w : Word) : ℝ :=
  w.gain v - 0.1 * c.α * w.cost

private theorem net_cons (v : Rates) (i : Letter) (w : Word) :
    gainNet c v (i :: w) = gainNet c v w + (i.gain v - 0.1 * c.α * i.cost) := by
  simp only [gainNet, Word.gain, Word.cost, List.map_cons, List.sum_cons]
  price

private theorem net_append (v : Rates) (u w : Word) :
    gainNet c v (u ++ w) = gainNet c v u + gainNet c v w := by
  simp only [gainNet, Word.gain, Word.cost, List.map_append, List.sum_append]
  price

private theorem net_diff (v : Rates) (l : List (Fin 3)) :
    gainNet c v (l.map Letter.diff) = - (l.map (wt v)).sum := by
  simp [gainNet, Word.gain, Word.cost, Function.comp_def, Letter.gain, Letter.cost, List.sum_neg]

section
variable {v : Rates} (h : Good c v)
include h

private theorem angular {i : Fin 3} (hi : i ≠ 0) :
    v.α 0 ≤ wt v i ∧ wt v i ≤ 1.001 * c.α := by
  fin_cases i
  · contradiction
  · exact ⟨le_refl (v.α 0), (h.α_bounds 0).2⟩
  · have a : v.α 0 ≤ v.α 1 := by price only [h.gap, c.α_pos]
    exact ⟨a, (h.α_bounds 1).2⟩

private theorem mul_cash (l : List (Fin 3)) :
    v.α 0 * l.length ≤ gainNet c v (l.map Letter.mul) ∧
    (0 ∈ l → v.α 0 * l.length + (1 - 0.1 * c.α - v.α 0) ≤
      gainNet c v (l.map Letter.mul)) := by
  induction l with
  | nil => simp [gainNet, Word.gain, Word.cost]
  | cons i l ih =>
    rw [List.length_cons, List.map_cons, net_cons, Letter.gain, Letter.cost]
    split
    next hi =>
      subst i
      rw [show wt v 0 = 1 from rfl]
      price +props only [ih.1, h.α_small, h.α_range 0]
    next hi =>
      constructor
      · price only [ih.1, angular h hi]
      · intro hmem
        price only [ih.2 ((List.mem_cons.mp hmem).resolve_left (Ne.symm hi)), angular h hi]

omit h in
private theorem length_two {l : List (Fin 3)} (hm : 0 ∈ l) (hn : l ≠ [0]) : 2 ≤ l.length := by
  match l with
  | [] => contradiction
  | [_] => exact (hn (by rw [List.mem_singleton.mp hm])).elim
  | _ :: _ :: _ => simp

set_option backward.isDefEq.respectTransparency.types false in
private theorem edge_cash (e : Edge c) :
    0.4 * c.α ≤ gainNet c v e.word := by
  rcases e with ⟨⟨op, t⟩, hkeep⟩
  let l := t.val
  obtain ⟨base, bonus⟩ := mul_cash h l
  have angularMin := h.α_bounds 0
  have window := h.window₁ 0
  change _ ≤ gainNet _ _ (.prim :: (_ ++ _))
  rw [net_cons, Letter.gain, Letter.cost, net_append, net_diff]
  change _ ≤ gainNet c v (l.map _) + -(op.dx.map _).sum + _
  have α0 := c.α_pos
  have α1 := h.α_small
  have w0 : wt v 0 = 1 := rfl
  cases op with
  | time | time2 | value =>
    simp only [Op.dx, List.map_nil, List.sum_nil]
    price
  | mixed i | space i =>
    simp only [Op.dx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases hi : i = 0
    · subst i
      have : l ≠ [] := by simpa [Term.keep, Term.vars] using hkeep
      price [List.length_pos_iff.mpr this]
    · price [angular h hi]
  | space2 i j =>
    simp only [Op.dx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases both : i = 0 ∧ j = 0
    · rcases both with ⟨rfl, rfl⟩
      have keep : (0 ∉ l → c.N + 1 < l.length) ∧ l ≠ [0] := by
        simpa only [Term.keep, Term.vars, and_self, ite_true,
          Bool.not_eq_iff, ne_eq, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, beq_iff_eq, not_or, not_and, not_le] using hkeep
      by_cases hmem : 0 ∈ l
      · price [bonus hmem, length_two hmem keep.2]
      · price [keep.1 hmem]
    by_cases either : i = 0 ∨ j = 0
    · have keep : 0 ∉ l → c.N < l.length := by
        simpa only [Term.keep, Term.vars, ite_eq_right both,
          Bool.not_eq_iff, ne_eq, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, beq_iff_eq, either, true_and, not_and,
          not_le] using hkeep
      have hg : 0.9 ≤ gainNet c v (l.map Letter.mul) := by
        by_cases hmem : 0 ∈ l
        · price [bonus hmem]
        · price [keep hmem]
      rcases either with rfl | rfl
      · price only [hg, α1, w0, angular h (show j ≠ 0 by simpa using both)]
      · price only [hg, α1, w0, angular h (show i ≠ 0 by simpa using both)]
    · obtain ⟨hi, hj⟩ := not_or.mp either
      price [angular h hi, angular h hj]

private theorem path_cash (l : List (Edge c)) :
    0 ≤ gainNet c v (pathWord l) ∧
    (l ≠ [] → 0.4 * c.α ≤ gainNet c v (pathWord l)) := by
  induction l with
  | nil => simp [pathWord, gainNet, Word.cost, Word.gain]
  | cons i l ih =>
    rw [show pathWord (i :: l) = i.word ++ pathWord l from rfl]
    rw [net_append]
    price +props only [ih.1, edge_cash h i, c.α_pos]

end

private theorem order_app (u w : Word) :
    Word.order (u ++ w) = u.order + w.order := by
  simp only [Word.order, List.map_append, List.sum_append]

private theorem edge_order (e : Edge c) : e.word.order ≤ 2 := by
  simpa only [Edge.word, Word.order, List.map_cons, List.sum_cons, Letter.order, zero_add]
    using e.val.order

private theorem path_order (l : List (Edge c)) :
    (pathWord l).order ≤ 2 * l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    change Word.order (_ ++ _) ≤ _
    rw [order_app, List.length_cons, add_comm l.length, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (edge_order _) ih

-- end internal

theorem Node.order (n : Node c) : n.word.order ≤ 2 * c.D := /-impl-/ by
  exact (path_order n.val).trans (Nat.mul_le_mul_left _ n.length_le)

theorem Node.small (n : Node c) : n.word.Small c := /-impl-/ by
  constructor <;> price only [n.order, n.cost]

theorem Node.gain {v : Rates} (h : Good c v) (n : Node c) :
    0.1 * c.α * n.word.cost ≤ n.word.gain v := /-impl-/ by
  exact sub_nonneg.mp (path_cash h n.val).1

theorem Node.gain_pos {v : Rates} (h : Good c v) {n : Node c} (hn : n ≠ root c) :
    0.4 * c.α ≤ n.word.gain v := /-impl-/ by
  have cash := (path_cash h n.val).2 (fun he => hn (Node.ext he))
  exact cash.trans (sub_le_self _ (by price only [c.α_pos]))

theorem Node.gain_nonneg {v : Rates} (h : Good c v) (n : Node c) :
    0 ≤ n.word.gain v := /-impl-/ by
  exact le_trans (by price only [c.α_pos]) (n.gain h)

theorem Edge.gain {v : Rates} (h : Good c v) (e : Edge c) :
    max (0.1 * c.α * e.word.cost) (0.4 * c.α) ≤ e.word.gain v := /-impl-/ by
  have cash := edge_cash h e
  unfold gainNet at cash
  price only [cash, c.α_pos]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
