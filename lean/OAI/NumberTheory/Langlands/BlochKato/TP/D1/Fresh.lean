module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Floor
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Fresh places
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Filter

variable (K) in
def freshPole (v : Place ℚ) (t : ℝ) : Pole K := Pole.pin K (t • Pin.base v)

lemma fresh_nn (v) {t} (h : 0 ≤ t) : 0 ≤ freshPole K v t :=
  (Pole.pin_nonneg ..).mpr fun _ => mul_nonneg h (Pin.base_nonneg v _)

@[simp] lemma fresh_width (v t) : Pole.width (freshPole K v t) = t := by simp [freshPole]

lemma fresh_many {P : Pole K} (n : 0 ≤ P) :
    ∀ᶠ v in cofinite, ∀ t : ℝ, 0 ≤ t → freshPole K v t ⊓ P = 0 := by
  filter_upwards [Pin.finite P.1] with v h t ht
  apply le_antisymm _ (le_inf (fresh_nn _ ht) n)
  refine ⟨fun z => ?_, inf_le_left⟩
  rcases eq_or_ne z.rational v with e|e
  · exact le_trans inf_le_right (h z e).le
  · exact le_trans inf_le_left (show t * Pin.base v z ≤ 0 by simp [e])

lemma fresh {P Q : Pole K} (p : 0 ≤ P) (q : 0 ≤ Q) {t} (ht : 0 ≤ t) :
    ∃ X : Pole K, 0 ≤ X ∧ Pole.width X = t ∧ X ⊓ P = 0 ∧ X ⊓ Q = 0 := by
  obtain ⟨v,h,k⟩ := ((fresh_many p).and (fresh_many q)).exists
  exact ⟨_,fresh_nn v ht,fresh_width ..,h t ht,k t ht⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
