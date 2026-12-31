module

public import OAI.NumberTheory.Langlands.Calibration.CleftAPI

@[expose] public section

namespace OAI.NumberTheory.Langlands.Calibration

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {C : TriCat.{0}} {S : ActionA C.ac A}

def Spread (P : Price C) (r t : Region S) : Prop :=
  ∃ a b c d e f g, Pad P r a ∧ Pad P a b ∧ Pad P b c ∧ Pad P c d ∧
    Pad P d e ∧ Pad P e f ∧ Pad P f g ∧ Pad P g t

inductive VibratoTree (P : Price C) (g : C → ℝ) : Region S → Prop
  | leaf {r t : Region S} {f : C → ℝ} : Spread P r t → f ∈ dir S P →
      (∀ X, t X → g X = f X) → VibratoTree P g r
  | fork {r t l e : Region S} : Spread P r t → Split P t l e →
      VibratoTree P g l → VibratoTree P g e → VibratoTree P g r

class VibratoAPI (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  root {C : TriCat.{0}} {S : ActionA C.ac A} {P : Price C} {g : C → ℝ} {r : Region S} :
    Regular S → Lit S P → P.Complete → IsCharge g → (∃ K, Bound P g K) →
    VibratoTree P g r → (∀ X, r X) → g ∈ dir S P

end OAI.NumberTheory.Langlands.Calibration
