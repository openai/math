module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Fuel

/-!
# Checking global charges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

namespace Engine

variable (E : Engine)

attribute [local oom_hint] Job.base_large bases baseD baseA baseN basedenom baseCoin cellWidth
  hw hb higher logX power cover mark mass

/-- Scaled amount net of counters. -/
def cash (k : E.Code) : ℤ :=
  (∑ a, ((k.width a).val : ℤ) * E.M.coin a) -
    ((E.M.denom * E.N * (k.lo.val + k.hi.val) : ℕ) : ℤ)

lemma cash_le (k : E.Code) :
    (E.cash k : ℝ) ≤ E.M.denom * E.T.reserve ↔
    charges E.M k ≤ E.T.reserve + E.N * (k.lo.val + (k.hi.val : ℝ)) := by
  have pos : (0 : ℝ) < E.M.denom := by exact_mod_cast E.M.denom_pos
  unfold cash charges
  push_cast
  rw [sub_le_iff_le_add, mul_assoc, ← mul_add,
    ← mul_le_mul_iff_right₀ pos (b := ∑ a, ((k.width a).val : ℝ) * (E.M.cost a : ℝ)),
    Finset.mul_sum]
  simp only [Market.coin_eq, mul_left_comm]

/-- Amount with a bound. -/
def amount (k : E.Code) : Signed (E.X * E.Y ^ 5) :=
  ⟨E.cash k, by unfold cash; oom⟩

/-- Amount meets charge ceiling. -/
def accept (z : Signed (E.X * E.Y ^ 5)) : Prop :=
  (z.val : ℝ) ≤ E.M.denom * E.T.reserve

@[local wire_rule] lemma accept_wire : Gates E.accept (E.X * E.Y ^ 12) :=
  (Gates.truth _).le (by oom)

@[local wire_rule] lemma amount_wire : Gates E.amount (E.X * E.Y ^ 12) := by
  unfold amount
  refine (Signed.build (x := E.cash) (k := E.X * E.Y ^ 10) ?_ (fun k => (E.amount k).bound)).le ?_
  · unfold cash
    wire; oom
  · oom

lemma valid_wire : Gates E.valid (E.X * E.Y ^ 40) := by
  refine Gates.congr (f := fun k =>
    (∀ a, E.head a ≤ (k.width a).val) ∧
    ∑ a, (k.width a).val ≤ E.N * E.r.mass ∧
    marked E.M k ≤ E.r.mark ∧
    E.accept (E.amount k)) ?_ ?_
  · unfold marked
    wire; oom
  · intro k; simp only [valid, accept, amount, cash_le]

end Engine

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
