module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Tent

/-!
# Extraction: sensor coverage hypotheses

An eventual version of the multiplicative fundamental-domain covering
condition in the Frobenius read lemma.
-/

@[expose] public section
open Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/-- All sites (slopes) of the sensor lie on a bounded segment. -/
def Tent.Small (t : Tent) (C : ℝ) : Prop :=
  |t.row.a| ≤ C ∧ (∀ i, |(t.head i).a| ≤ C) ∧ (∀ j, |(t.side j).a| ≤ C)

namespace Sensors
variable {R L : Type}

/-- Every sufficiently large point on the positive axis is covered
by a Frobenius dilate of some sensor's good region.
Used for copying a signal mod the prime `q`. -/
def Covers (S : Sensors R L) (z : L → R) (q : ℕ) (v : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (t : Tent),
    S.Has z t ∧ v * (s / (q : ℝ) ^ n) ≤ t.W (s / (q : ℝ) ^ n)

/-- Like `Covers`, using only sensors with bounded sites.
Used for copying exact signals via an auxiliary prime. -/
def CoversSmall (S : Sensors R L) (z : L → R) (q : ℕ) (v C : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (t : Tent),
    S.Has z t ∧ t.Small C ∧ v * (s / (q : ℝ) ^ n) ≤ t.W (s / (q : ℝ) ^ n)

variable {S T : Sensors R L} {z : L → R} {q : ℕ} {v C : ℝ}

/-- Coverage persists as more sensors are appended. -/
theorem Covers.mono (h : S.Covers z q v)
    (hST : ∀ ⦃z t⦄, S.Has z t → T.Has z t) :
    T.Covers z q v := by
  filter_upwards [h] with s hs
  obtain ⟨n, t, h, h'⟩ := hs
  exact ⟨n, t, hST h, h'⟩

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
