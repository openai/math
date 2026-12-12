module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Growth

/-!
# Drawing on a budget

This follows FlagGeneration.GrowthBounds DSL.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open FlagGeneration.GrowthBounds

def CostControl (m K : ℕ) (t : GrowthTerm) := t.eval m ≤ K

def Generous (P : ℕ → ℕ → Prop) := BoundExists fun t => ∀ m K, CostControl m K t → P m K

variable {m K : ℕ} {t : GrowthTerm}

lemma access (t : GrowthTerm) {s : GrowthTerm} (w : CostControl m K (t.join s)) : t.eval m ≤ K :=
  (le_max_left _ _).trans (by simpa [CostControl,GrowthTerm.eval] using w)

lemma carry {s : GrowthTerm} (w : CostControl m K (t.join s)) : CostControl m K s :=
  (le_max_right _ _).trans (by simpa [CostControl,GrowthTerm.eval] using w)

/-- Allow drawing up to n tickets in this proof of Generous,
postponing/filling slots by unification. Close extra slots as desired. -/
macro "start_wallet " n:num : tactic =>
  `(tactic|(
    start_ticket
    rotate_right
    iterate $n
      apply GrowthTerm.join
      rotate_left
    exact GrowthTerm.base))

def Slot (a t : GrowthTerm) := ∀ {m K}, CostControl m K t → CostControl m K a

lemma Slot.here {s} : Slot t (t.join s) := fun w => access _ w

lemma Slot.there {a s} (h : Slot a s) : Slot a (t.join s) :=
  fun w => h (carry w)

macro "find_slot" : tactic => `(tactic|(
    repeat first | apply Slot.here | apply Slot.there
  ))

lemma CostControl.get (w : CostControl m K t) (a : GrowthTerm) (s : Slot a t := by find_slot) :
    a.eval m ≤ K :=
  s w

lemma Generous.use {P} (h : Generous P) (w : CostControl m K t)
    (s : Slot (BoundExists.bill h) t := by find_slot) : P m K :=
  BoundExists.pay h _ _ (s w)

lemma Generous.atBill {P} (h : Generous P) (m) :
    P m ((BoundExists.bill h).eval m) := BoundExists.pay h _ _ le_rfl

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
