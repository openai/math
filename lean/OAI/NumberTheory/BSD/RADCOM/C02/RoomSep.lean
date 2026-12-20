module
public import OAI.NumberTheory.BSD.RADCOM.C02.Listen
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMetric

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

variable {F : Frame} [Copies F] {S : Signals F} {σ : Type*}

def RoomSep (D₀ : ℕ → ℕ) (r : σ → Room S) : Prop :=
  ∀ q : Sep.Request, D₀ q.p ≤ q.D →
    ∃ (A : F) (J : Slots) (x : J → S.Var (F.copy (Sep.slots q.D) ▣ A)),
    (∀ i, S.cost (x i) ≤ 0) ∧ ∀ (a : σ) (t : ℝ), 0 < t → t ≤ 1 →
      let X := Finset.univ.sup' Finset.univ_nonempty (fun i => (r a).play (x i) t)
      anchor (-20 * t) ≤ X ∧ X ≤ anchor (20 * t) ∧
      Sep.Meets q (fun k _ g => Sep.displ X k g / t)

end OAI.NumberTheory.BSD.RADCOM.C02
