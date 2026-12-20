module

public import OAI.NumberTheory.BSD.RADCOM.C12.Nearest.Core
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Strong
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pin

/-! # Nearest clear under strong extension and neutral tensoring -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W V : Coh} [W.Metric] [V.Metric] {A : W.C.Ob} {X : W.G.Cut}

private theorem transfer {B : V.C.Ob} {Y : V.G.Cut} {c : ℝ}
    (hA : W.Neutral A) (hB : V.Bundle B) (dB : V.d B = 0) (hc : 0 ≤ c)
    (he : ∀ t : ℝ, 0 ≤ t → (V.D B).pinCost Y t t = c * (W.D A).pinCost X t t) :
    V.clearDist B Y = c * W.clearDist A X := by
  have PA : 0 ≤ (W.D A).pinCost X 0 0 := by
    apply hA.bundle.good.feasible.le_pinCost_diag_iff.mpr
    intro U hU
    simpa using hA.le hU
  have PB : 0 ≤ (V.D B).pinCost Y 0 0 := by rw [he 0 le_rfl]; exact mul_nonneg hc PA
  have nB : V.Neutral B := neutral_iff.mpr
    ⟨hB, dB, fun U hU => by simpa using hB.good.feasible.le_pinCost_diag_iff.mp PB U hU⟩
  exact W.clearDist_of_pinCost hA nB hc fun t ht => he t ht.le

variable [W.Strict] [V.Strict]

theorem Strong.clearDist_map (F : W.Strong V) (hA : W.Neutral A)
    (hx : X ≤ (W.η.ob A).full) :
    V.clearDist (F.c.ob A) (F.g.cut X) = W.clearDist A X := by
  rw [← one_mul (W.clearDist ..)]
  apply transfer hA (F.bundle hA.bundle) ((F.d A).trans hA.eq) zero_le_one
  intro t ht
  rw [one_mul, F.pinCost hA.bundle hx (add_nonneg ht ht)]

variable [W.TiltCompat] [TensorPressureTheory] {B : W.C.Ob}

theorem clearDist_mul_full (hA : W.Neutral A) (hB : W.Neutral B)
    (hx : X ≤ (W.η.ob A).full) :
    W.clearDist (A * B) (X * (W.η.ob B).full) = W.r B * W.clearDist A X :=
  transfer hA (hA.bundle.mul hB.bundle) (by simp [W.d_mul hA.bundle, hA.eq, hB.eq])
    (W.r_nonneg B) fun _ ht =>
      (hA.bundle.facts_mul_full hB.bundle hx).pinCost hB (add_nonneg ht ht)

theorem clearDist_full_mul (hB : W.Neutral B) (hA : W.Neutral A)
    (hx : X ≤ (W.η.ob A).full) :
    W.clearDist (B * A) ((W.η.ob B).full * X) = W.r B * W.clearDist A X :=
  transfer hA (hB.bundle.mul hA.bundle) (by simp [W.d_mul hB.bundle, hA.eq, hB.eq])
    (W.r_nonneg B) fun _ ht =>
      (hB.bundle.facts_full_mul hA.bundle hx).pinCost hB (add_nonneg ht ht)

end OAI.NumberTheory.BSD.RADCOM.Coh
