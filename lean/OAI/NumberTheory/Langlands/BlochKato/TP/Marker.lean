module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Stage

/-!
# Marker deck interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve

/-- Supply the marker bands over an exhaustion. -/
def MarkerTorque : Prop :=
  ∀ {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {I : Type} {U : UFrame I} {d : I → Desire T}, Desire.Rises U.f d →
    ∀ (μ : Type) [Finite μ] [Nonempty μ],
      ∃ x : ∀ i, Deck (d i).markerLevel, (∀ i, (x i).w = Pin.width (d i).pin) ∧
        Join.StageLooks U.f (fun i ↦ (d i).N) μ (Shutters T.K) (fun _ ↦ rk)
          (fun i ↦ ((d i).rawMarker (x i)).w)

end OAI.NumberTheory.Langlands.BlochKato.TP
