module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.PayLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Harbor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Hired.Earn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Reader.Hired.SyncBack

/-!
# Activating timed paychecks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

theorem Vice.PayLaw.proved : Vice.PayLaw := by
  have := motionKit
  exact {
    start f h s := h.admit s f Service.deep_harbor
    paid w h := {
      toHired := h
      pays := h.earns w
      replays l := h.sync_back w l
    }
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas
