module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Fleet.Guild

/-!
# YearR ABI
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas


open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)

abbrev remote := (W.T.levelLock g.S₀).prod (Option Unit)
abbrev FarFleet := Dawnfold.Fleet W.tree W.remote

variable [VelocityKit.{0}]

structure YearReady : Prop where
  guide : Camp.Guide _ _ W.good
  fleet : ∃ S : W.FarFleet, S.Prepared W.good W.f.tuner

variable {W}

lemma YearReady.treesTrue (h : W.YearReady) : W.TreesTrue := by
  obtain ⟨S,hS⟩ := h.fleet
  exact ⟨hS.located, hS.fertile h.guide⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
