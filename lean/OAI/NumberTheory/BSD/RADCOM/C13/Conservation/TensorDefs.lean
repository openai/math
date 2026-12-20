module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.EnergyDefs

/-!
# Consequences of the tensor hypothesis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {W : Coh}
variable {d : ℕ} (M : Marks d) (A H B : Pen T W.C)

/-- Tensor consequences on the original ambient. -/
structure TensorFacts (ta tw : ℚ) (Q : HMat ℕ) : Prop where
  raw {ν ε P} : Good M A H B ta tw ν ε P →
    RawGood M B ta tw Q ν ε P
  len {X X'} : Lift A H B X X' → ∀ ⦃x⦄, x ∈ A.dom →
    len (X' x) = len (X x)
  meet {X X' Y Y'} : Lift A H B X X' → Lift A H B Y Y' →
    A.gen.FlatCut (X ⊓ Y) → Lift A H B (X ⊓ Y) (X' ⊓ Y')

/-- Spectator action preserves the raw phase hypothesis and primariness. -/
structure SpectatorFacts [W.Linear KB] (ta tw : ℚ) : Prop where
  seq {Q ν P S} : RawSeq M B ta tw Q ν P → W.Neutral S →
    ∃ P', RawSeq M (B.tensR S) ta tw Q ν P'
  primary {S K X} : W.Neutral S → W.Reg S K → Amp.Primary M B ta tw X →
    Amp.Primary M (B.tensR S) ta tw
      (fun x => X x * (W.η.ob S).full ⊔ B.gen.full x * K)

class TensorService : Prop where
  tensor {T : Tower} [T.Laws] {W : Coh}
      [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
      {d : ℕ} {M : Marks d} {A H B : Pen T W.C} {ta tw Q} :
    Base M A H B ta tw Q → TensorFacts M A H B ta tw Q
  spectator {T : Tower} [T.Laws] {W : Coh}
      [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
      {d : ℕ} {M : Marks d} {B : Pen T W.C} {ta tw} :
    Ambient M B ta tw → SpectatorFacts M B ta tw

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
