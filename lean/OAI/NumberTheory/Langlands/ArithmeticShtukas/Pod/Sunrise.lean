module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots

/-! # Slot goal and a separation condition -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open Filter Topology

variable {B : Cloud} {D : DiskChart}

/-- Rotated patches can be nearly isomorphically distinguished. -/
def Pod.Separates (P : Pod B D) : Prop :=
  ∀ (n : ℕ) (g h : D.Spin), g ∈ D.patch n → h ∈ D.patch n → g ≠ h →
    ∀ (d ε r R : ℝ), 0 < d → 0 < ε → 0 < r →
    ∃ (X Y : B.N) (f : D.Pt → B.W.Mat X Y), P.At n f ∧
      0 < B.W.rank X ∧ B.W.rank X = B.W.rank Y ∧
      ∀ z, r ≤ D.val z → D.val z ≤ R →
        (d-ε) * B.W.rank X ≤ B.W.crk d (f (D.rot g z) - f (D.rot h z))

/-- Output of slot construction. -/
def Pod.HasSlots [Serre.Available.{0}] [Brew] [B.Central] {I : Type}
    (P : Pod B D) (U : UFrame I) : Prop :=
  ∃ S : Slots B D U, S.Valid P ∧
    ∀ {X Y : B.N} {f : D.Pt → B.W.Mat X Y}, P.At 0 f → S.GoodThin f

end OAI.NumberTheory.Langlands.ArithmeticShtukas
