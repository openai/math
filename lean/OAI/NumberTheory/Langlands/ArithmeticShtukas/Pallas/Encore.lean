module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Concert
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Grant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YearLaw

/-! # Issuing the shows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}]

namespace Pallas

variable (W : Pallas g)

class EncoreLaw : Prop extends W.ConcertLaw where
  briefYear (S) : g.S₀ ⊆ S → (W.pit S).BriefShow W.gears (W.box S) W.f.tuner

theorem briefYear [W.EncoreLaw] (S) :
    g.S₀ ⊆ S → (W.pit S).BriefShow W.gears (W.box S) W.f.tuner :=
  EncoreLaw.briefYear S

variable [W.Physical] [W.Funded]

theorem tuned (S) : (W.pit S).Tuned W.gears (W.box S) W.f.tuner where
  sponsor := by
    refine ⟨W.active, ?_, W.sponsor⟩
    rintro _ ⟨d, h, hs⟩ _
    exact Atrium.active.mk d.p d.eval
  const := by
    refine ⟨W.f.sky.gen.pull (W.R 1), ?_⟩
    rintro _ ⟨d, h, hs⟩
    exact (W.calibrated d.p).thermal 1 d.eval
  valid := by
    rintro _ ⟨d, h, hs⟩
    exact (W.member d.p d.eval).toValid

theorem encore [YearLaws]
    (cert : ∀ S, g.S₀ ⊆ S → (W.pit S).Certified (W.box S)) :
    W.EncoreLaw where
  certified := cert
  showYear S h := (YearLaws.play (cert S h) (W.tuned S)).1
  briefYear S h := (YearLaws.play (cert S h) (W.tuned S)).2

end Pallas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
