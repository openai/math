module

public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Flare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed.FixedRaw

/-!
# Assembly endpoint
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Fixed.Bright (S : Fixed K) : Prop where
  ready : S.stage.Ready
  air {s κ} (T : Point.Transfer (fun _ => S.E) uf.ultra s κ) (U : ℕ → Coef) {I} :
    QBatch I → (S.raw T U).Air I

class StageAPI : Prop where
  bright : ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    {R : Rates K} [R.Valid] {S : Fixed K}, S.Decorated R → S.Bright

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
