module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paygrade.Shoal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-! The original handle of the clew, with arbitrary orbital input. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Wall

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}


namespace Paygrade

open AG Space Cyclic MarkCH

lemma symbol_zero (l : g.setup.Scope p) :
    symbolList l (g.d.highFold 0) = g.d.low ++ g.d.high := by
  change g.d.order.map (g.d.turned l.perm (g.d.highOnly 0)) = _
  rw [g.d.highOnly_zero]
  exact (g.d.initial l.perm).word

variable [BM (Space l.ground.k)] [Biv (Space l.ground.k)]
variable [Good (pt l.ground.k)] [MarkActionLaws p l.ground.k g.n g.setup.Emb]
variable [Crossing p l.ground.k g.n g.setup.Emb]
variable {roots : g.setup.Emb → Fin g.n → ℂˣ}

lemma clew_initial (t : States l roots) :
    clew t (g.d.highFold 0) =
      transfer (l.setting Unit).wtRep (word_cast _ _ (symbol_zero l)) ∘ₗ
        t.state (g.d.initial l.perm) :=
  stateAt_eq t _ (g.d.initial l.perm) _ (word_cast _ _ (symbol_zero l)) rfl
    g.d.highOnly_zero

lemma clew_zero (t : States l roots) (z : t.orbit.V) (v : Ticket l)
    (hv : ∃ e, transfer (l.setting Unit).wtRep e (t.state (g.d.initial l.perm) z) = v) :
    ∃ e, clew t (g.d.highFold 0) z = transfer (l.setting Unit).wtRep e v := by
  obtain ⟨e, rfl⟩ := hv
  refine ⟨e.symm.trans (word_cast _ _ (symbol_zero l)), ?_⟩
  rw [clew_initial, LinearMap.comp_apply, transfer_twice]

end Paygrade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
