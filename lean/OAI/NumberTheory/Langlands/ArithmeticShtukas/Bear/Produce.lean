module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.PressLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Guild
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Drain

/-! Joint unary row issuance. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Salaire

theorem pressLaw [Guild] [Salaire.Law]
    (lot : ∀ [Serre.Available.{0}], Bonanza) : PressLaw where
  press a b l left right Ω v := by
    have := lot
    obtain ⟨R,i,g⟩ := (pair_shifts a b l left right).issue Ω v
    refine ⟨R,i,fun q w => g q w.1 w _ ?_⟩
    exact Hold.meal_id.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
