module

public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.SuitableInk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Athena.Credible
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Music
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Encore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Engaged
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Excellent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.SampleTour

/-! # A remarkable world -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [HaveStabilizers]

namespace Olympus

variable (W : Olympus g)

/-- Portrait and guitar at the *same* sources that match the
battery label. Portrait stated via transport along the equality
between the sample's projection and the deployed cast. -/
def harmony [W.Excellent] : Prop :=
  ∀ (d : Donor W.T.K) (h : d.p ∉ g.S₀),
    letI := W.center d.p
    let r := W.toPalace.root d.p d.eval
    (∃ t : Still W.T.D.sub.sys r.s.projection, r.s.Portrays t ∧ HEq t (W.still d h)) ∧
    ∃ v : (W.cantata d h).Virtuoso r.D,
      (W.t d h).pod = ((W.cantata d h).guitar v.toFingered).pod

/-- Shared palette across all actual donors. -/
def MixesWith [W.Excellent] (m : Marking W.B) : Prop :=
  ∀ (d : Donor W.T.K) (h : d.p ∉ g.S₀),
    letI := W.center d.p
    W.mixer d h = ((W.toPalace.root d.p d.eval).s.tour m).mixer

class Remarkable : Prop where
  excellent : W.Excellent
  tower : W.T.Valid
  credible : letI := excellent; letI := tower; W.Credible
  musical : W.Musical
  encore : W.EncoreLaw
  engaged : W.Engaged
  harmonic : letI := excellent; W.harmony
  inTune : letI := excellent; ∃ m, W.f.SuitableInk m ∧ W.MixesWith m

attribute [instance] Remarkable.excellent Remarkable.tower Remarkable.credible
  Remarkable.musical Remarkable.encore Remarkable.engaged

theorem harmonic [W.Remarkable] : W.harmony :=
  Remarkable.harmonic

theorem inTune [W.Remarkable] : ∃ m, W.f.SuitableInk m ∧ W.MixesWith m :=
  Remarkable.inTune

end Olympus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
