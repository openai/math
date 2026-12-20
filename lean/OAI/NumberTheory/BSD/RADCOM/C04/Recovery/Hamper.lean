module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Standard
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery
open FA

/-- A wall system carrying tape cone data. Use width shift to model
identity padding (shift by `-HMat.diagId s` when working on `s`). -/
structure Hamper (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P] (E : Curve)
    extends WallRep (W.R P) ℤ where
  cone : HMat ℕ → QRow ℕ → E.Point KB → ℝ → Box → ℝ → W.G.Cut

namespace Hamper

variable {W : Coh} {P : GoodSet} {E : Curve}

section
variable [W.Here] [W.RRegular P] (H : Hamper W P E)

/-- Deck at one width. -/
def deck (A : HMat ℕ) : Deck W E where
  fam := W.rf (H.X A)
  cone := H.cone A

def shift (B : HMat ℕ) : Hamper W P E where
  toWallRep := H.toWallRep.shift B
  cone A := H.cone (B + A)

end

variable [W.Zonal] [W.RRegular P] (H : Hamper W P E)

/-- System on axes `s`, with common rate constant `C`. -/
structure Valid (s : Finset ℕ) (C : ℝ) : Prop where
  wall : H.toWallRep.IsRat s 1
  triangle : H.toWallRep.Triangle s
  nonneg : 0 ≤ C
  good {p} : p ∈ P → E.Good p
  basis {A} : (WallDom.rat s).Valid A → A.PosDefOn s →
    (H.deck A).Basis P C s A
  along {A v} {p : Wall ℤ} :
    (WallDom.rat s).Valid A → A.PosDefOn s → Probe s v → (WallDom.rat s).Step p →
    (H.deck A).Along v (H.deck (A + p.wt))
      (fun w => (W.vertex P (.tape w)).arr (H.d p A))
  clear {A v t} :
    (WallDom.rat s).Valid A → A.PosDefOn s → Probe s v →
    RatReal t → 0 < t → t < A.span s v →
      (H.deck A).Clear P v (A.span s v) t
        (fun w => (W.vertex P (.tape w)).arr (H.into ⟨v, 0, t⟩ A))

/-- Global condition using shifts through all arities. -/
def Family (C : ℝ) : Prop :=
  ∀ s, (H.shift (-HMat.diagId s)).Valid s C

end Hamper
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery
