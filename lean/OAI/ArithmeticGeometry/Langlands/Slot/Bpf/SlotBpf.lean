module

public import OAI.ArithmeticGeometry.Langlands.Slot

/-!
# A base-point propagation bound

In a rational-width slot suppose we have an arrow whose target has
small low tail on a width interval, whose source has zero low tail
from some interior width onwards, and which almost generates at that
width (as measured by the unit-window charge projection on the cone).
We require that it keeps almost generating as we move to the right,
with loss depending on relative distance. This is a convenient
consequence/variant of P4 `windows:bpf`.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Slot

structure Bpf (X : RatSlot) (cost : ℝ → ℝ) : Prop where
  pos : ∀ R, 0 < cost R
  propagate {A B K} {l : ℝ} {t u : ℚ} {R f e : ℝ} :
    X.Act.ext A B K → l < t → t ≤ u → (u : ℝ) - t ≤ R * (t - l) →
    (∀ s, t ≤ s → s ≤ u → X.Q.High f ((X.Γ s).obj A)) →
    (∀ s : ℚ, l ≤ s → s ≤ u → X.Q.mass (X.Q.lower f ((X.Γ s).obj B)) ≤ e) →
    X.Q.r f ((X.Γ t).obj K) ≤ e →
    X.Q.r f ((X.Γ u).obj K) ≤ cost R * e

end OAI.ArithmeticGeometry.Langlands.Slot
