module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Spread
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.Send
public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower.Rungs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch

/-! # Digitization bridge -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open scoped TargetRingTC

namespace Scale.Digit

/-- General digitization law for finite batches of rectangles. -/
def Viaduct : Prop :=
  ∀ {E : Point} (T : TanShift E) (U : Zoom T.target) (I : Batch)
    (S : ℕ → BellTower E) (A : ∀ n, ProLattice E (S n).Full)
    (low : ∀ n, (S n).Banks)
    {X : Type} [AddCommGroup X] [Module (T.zoom U).target.R X]
    {B : Ball (T.zoom U).target.R ((T.zoom U).Obj (fun n => I n → (S n).V (mg n)))}
    (W : Window B X) {C : ℕ},
    (∀ n, (S n).Rungs (A n) (low n)) →
    (∀ n, (A n).C = C) →
    QP' (fun n => (A n).v) →
    B.hz = (T.zoom U).hz _ →
    (∀ {r}, 1 ≤ r → ∀ v, v ∈ B.b r ↔
      (T.zoom U).Smudge (fun n s => {v : I n → (S n).V (mg n) | ∀ i, v i ∈ low n (mg n) s}) r v) →
    OnPitch W (U.ice (tray I (fun n => (A n).cloud T))) (T.spread U I A)
      ((T.zoom U).lin fun n => LinearMap.piMap fun _ : I n => (S n).proj (mg n))
      (U.hz _)

end Scale.Digit
end OAI.NumberTheory.Langlands.BlochKato.TP
