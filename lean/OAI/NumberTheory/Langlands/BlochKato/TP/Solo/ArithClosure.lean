module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Supply
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.Furnish
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.PP
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.XP
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.MK

/-!
# Supplying solo rotor data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Arith

variable [PeriodRings] [LocalWDData]

theorem supply [AnalyticOrders] : Supply := by
  exact furnish nf_exists pp xp_exists resultMK

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
