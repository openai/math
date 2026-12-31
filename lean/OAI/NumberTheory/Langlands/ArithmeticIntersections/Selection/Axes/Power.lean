module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Axes.Chart
public import OAI.NumberTheory.Langlands.GridPrint
public import OAI.NumberTheory.Langlands.RegMul

/-! # Powers in chart expansions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Axes
open Lab Filter

variable {K L : LabelKit} (g : Grid K L)
    {C : Ac} [Tensor C] [Rows C]
    (F : SGFun L.groupoid (Row.core C)) {S : LMS C}
    {A : Lab K}
    (x : ∀ t : Time, S (F.row (g.part t A)))

/-- Power of one leaf state. -/
def tiled (t : Time) : (cs : List Cut) → S (F.row (block g A t cs))
| [] => x t
| _ :: cs => S.regMul F (tiled t.half cs) (tiled t.half cs)

/-- The arithmetic point is an identical power in this chart. -/
def Power (t : Time) (cs : List Cut) : Prop :=
  S.act (F.iso (glue g A t cs)) (tiled g F x t cs) = x t

lemma power (t : Time) (cs : List Cut)
    (h : ∀ e ∈ cs, ∀ s, g.Combines F x (slice e s)) : Power g F x t cs := by
  induction cs generalizing t with
  | nil =>
    change S.act (F.iso (.id _)) _ = _
    rw [F.iso_id, S.act_refl]
    rfl
  | cons e cs ih =>
    let k : @GA L.groupoid (block g A t.half cs) (g.part t.half A) := glue g A t.half cs
    have p := ih t.half (fun c hc => h c (List.mem_cons_of_mem _ hc))
    change S.act (F.iso k) _ = _ at p
    change S.act (F.iso ((k.tensor k).seq (join g A t e))) (S.regMul F _ _) = _
    rw [F.iso_seq, S.act_trans, S.act_regMul, p, LMS.regMul, ← S.act_trans]
    cases e <;> exact h _ (List.mem_cons_self ..) t

/-- Outside a countable exceptional set of spare axes, every chart
through the good axes gives powers. -/
theorem powers (hx : g.Coherent F x) :
    ∃ s : Set Axis, sᶜ.Countable ∧ ∀ t m l, (∀ i ∈ l, i ∈ s) →
      Power g F x t (route m l) := by
  refine ⟨{i | ∀ t, g.Combines F x (.half i t)}, mem_cocountable.mp (Slice.tests_half hx), ?_⟩
  intro t m l hl
  apply power
  intro e he u
  cases e with
  | none => exact Slice.tests_plus hx ..
  | some i =>
    have : i ∈ l := by simpa [route] using he
    exact hl i this u

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Axes
