module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Convoy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Concert

/-!
# Annual insertion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas


open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)

variable [VelocityKit.{0}] [W.ConcertLaw] [ScopeAPI W.T]
    [RankQuotients.{0}] [W.T.SecantLaws]
    [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K] [HaveDiagFlat]
    [HaveKinematics]

lemma yearFold
    (A : W.T.Atlas) [A.Valid]
    (edge : ∀ {I : Type} (U : UFrame I), g.EdgeLaw g.S₀ U.f)
    (hf : ∀ d h, Chorus d (W.still d h) (W.cantata d h))
    (hd : W.Diurnal)
    (guide : Camp.Guide _ _ W.good) : W.YearReady := by
  have H : W.Hymnal :=
    { theta := g.scope_theta W.P
      edge := edge
      rep := ⟨1,map_one _,by rw [map_one, map_one, inv_one]⟩
      serves := W.showYear g.S₀ (fun _ h => h) }
  obtain ⟨S,c⟩ := W.commissioned A hf hd
  have : W.T.unary.Independent := (W.T.axis ()).independent
  have : W.T.unary.Attained := by
    apply (W.T.axis ()).attained
    intro Y x _
    exact W.T.axis_surjective () x
  exact ⟨guide,S,H.prepared c⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
