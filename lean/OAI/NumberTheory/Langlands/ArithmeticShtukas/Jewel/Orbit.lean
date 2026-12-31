module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Shines.Orbit
public import OAI.NumberTheory.Langlands.Lee
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sweet.Weathervane
import OAI.NumberTheory.Langlands.Luna
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.SummerLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.SnapClose

/-!
# Lights for moon moves
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open LatticeModifications PIT Emission

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S} {F : Supply.Face}
    {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ}

theorem gale (h : x.Grown U p s F m) : x.Windward U F m .direct := by
  have := Years.SummerLaw.proved
  have := Rollout.tools
  obtain ⟨_, h⟩ := h
  exact h.sweet.windward _

theorem shines (h : x.Grown U p s F m) : Rod.Shines U x F m := by
  have := snapLaw
  exact ⟨moon_step h (gale h)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
