module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.RawSharp

/-!
# Exhausting sharpness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.Valid] {T : Tower B} [SecondCountableTopology T.K]
  [Stabilizers T.K] [HasContact T.K]

/-- Raw sharpness, including detection by strict readings. -/
def Flare (R : Rates T.K) : Prop :=
  ∀ {I : Type} {U : UFrame I} {d : I → Desire T},
    Desire.Rises U.f d → ∀ {x y : ∀ i, Deck (d i).q},
    (∀ i, (x i).w = Pole.width (d i).M) →
    (∀ i, (y i).w = Pole.width (d i).M) →
    R.catalog.RawSharp U.f
      (fun i p ↦ (((d i).raw (x i)).w (Pole.large (p false))).tensor
        (((d i).raw (y i)).w (Pole.large (p true))))
      (fun i ↦ (x i).J (y i))

end OAI.NumberTheory.Langlands.BlochKato.TP
