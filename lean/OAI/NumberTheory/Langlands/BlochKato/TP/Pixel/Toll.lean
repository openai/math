module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era

/-!
# Pixel: stamp basic lemmas

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


open Classical

variable (S : Finset (Place ℚ)) (a : ℝ)

lemma stamp_apply (x : PinPoint) :
    stamp S a x = if x.rational ∈ S then a else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [stamp]
  | @insert v S h ih =>
    rw [stamp, Finset.sum_insert h]
    change (a • Pin.base v) x + stamp S a x = _
    rw [ih]
    by_cases e : x.rational = v
    · simp [e,h]
    · simp [e]

lemma stamp_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ stamp S a := by
  intro x
  rw [stamp_apply]
  change 0 ≤ _
  split <;> simp [ha]

@[simp] lemma stamp_singleton (v) : stamp {v} a = a • Pin.base v := by simp [stamp]

@[simp] lemma stamp_width : Pin.width (stamp S a) = S.card * a := by
  simp [stamp]

theorem Toll.stamp {S l u h a b} (hab : ∀ v ∈ S, debt l u h v a ≤ b) :
    Toll l u h (stamp S a) (stamp S b) := by
  intro x hp y e
  rw [stamp_apply] at hp
  split at hp
  · next hx => simpa [stamp_apply, e, hx] using hab _ hx
  · exact (lt_irrefl _ hp).elim

theorem Toll.single {v l u h a b} (hab : debt l u h v a ≤ b) :
    Toll l u h (a • Pin.base v) (b • Pin.base v) := by
  rw [← stamp_singleton, ← stamp_singleton]
  exact Toll.stamp (by simpa)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
