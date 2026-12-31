module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.TollLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Basic
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions

/-! # Probe tolls at high mode: the discount ratio -/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ChamberPackets.Toll

open Analysis.AsymptoticField Set

variable [p : Params] [Scale]

/-- Interpretation of the raw weight ratio as the KH discount. -/
def Reads (focus : 𝓡 → 𝓡) (w : RepresentativeSequence (Fin 6 → Weight))
    (a b : RepresentativeSequence ℝ) : Prop :=
  ∀ {S T Z : RepresentativeSequence ℝ} {M : RepresentativeSequence ℕ}
    {s t z m : 𝓡}, Represents S s → Represents T t → Represents Z z →
    Represents (fun i => (M i : ℝ)) m →
    (Ev i, a i ≤ S i ∧ S i ≤ T i ∧ T i ≤ b i ∧ 2 ≤ M i) →
    ∀ J : RepresentativeSequence (Fin 6),
      Represents (fun i => w i (J i) (T i) (Z i) (M i) / w i (J i) (S i) (Z i) (M i))
        (cexp (ShearAmplifier.Λ *
          (ShearAmplifier.bump m (focus z) t - ShearAmplifier.bump m (focus z) s)))

/-- Col geometry needed on the raw active zone. No hypotheses elsewhere except
global regularity and a coarse derivative bound for the focus clock. -/
structure Focus (focus : 𝓡 → 𝓡) (A : RepresentativeSequence (Set R3)) : Prop where
  reg : Regular focus
  bound (z) : ‖dirDerivWithin univ 1 focus z‖ ≤ Real.exp (p.B 811.9)
  flat (X : RepresentativeSequence R3) (h : Ev i, X i ∈ A i) :
    ∃ z, Represents (fun i => X i 2) z ∧
    ∀ y, ‖y - z‖ ≤ Real.exp (-p.B 811.9) → focus y = focus z

end PressureFeedback.ChamberPackets.Toll

end

end OAI.MathematicalPhysics.NavierStokes
