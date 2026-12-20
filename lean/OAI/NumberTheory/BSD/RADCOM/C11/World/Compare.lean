module
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {L : Type*} [RankLat L]

def Compare (d h : Deg L ℝ) (vis : Set L) (β c : ℝ) : Prop :=
  ∀ {A T H : F L}, d.FinReg A → SimpleOn vis T → h.FinReg H →
  ∀ {t ε : ℝ}, 0 < t → t < 1 → 0 < ε →
  ∃ P : F L, d.FinReg P ∧
    t * d.fd A + t * c + h.fd H - dist H T ^ 2 / (4 * β * t) -
        dist A T ^ 2 / (2 * (1-t)) - ε ≤
      (1+t) * (d.fd P - dist P A ^ 2 / 2)

end OAI.NumberTheory.BSD.RADCOM.Deg
