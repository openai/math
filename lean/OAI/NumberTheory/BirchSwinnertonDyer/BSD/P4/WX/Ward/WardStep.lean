module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiRear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiRows

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable {W U : WX C}

open scoped ObjLinear
namespace Ward
variable {ps : List (Cut W.T)} {x : W.I} {c : ℝ}

theorem step_rowRear (h : W.Ward ps x c)
    (s : W.Step U) {rs} (k : U.Ward rs (s.e x) c)
    (m : (ps.map s.tm.cut).Perm rs) (r : W.Rear)
    (V : Primary) (p : Nat.Primes) (l : Module.Dual ℚ_[p] (V.dR p)) :
    (s.slotTxnG
      (h.orderly.blank (r.voice_ok V x c h.toHolster.light) (.towerPlus _ p))
      (k.orderly.blank ((s.rear r).voice_ok V (s.e x) c k.toHolster.light) _) ⟨s.rear_voice r,m⟩).NatRel
    (s.slotTxnG (h.orderly.blank r.valid _) (k.orderly.blank (s.rear r).valid _) ⟨s.rear_word r,m⟩)
    ((h.jetRear r V p).row l) ((k.jetRear (s.rear r) V p).row l) := by
  exact step_rowRear_impl h s k m r V p l

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
