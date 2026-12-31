module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass

/-!
# Strait covers at varying heights

Same thresholds as `Tune.strait` and `Tune.high`, variable height.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Cuisine Tide

namespace Sign

variable (s : Sign)

abbrev band (j : ℚ) (l : ℝ) : Strait s.pair :=
  ⟨s.left.val.2, s.right.val.2, l * j⟩

variable {j : ℚ} {l h : ℝ}

lemma covers (jpos : 0 < j) (le : l ≤ h) :
    (s.band j l).Covers (s.band j h) :=
  .of_le rfl rfl (mul_le_mul_of_nonneg_right le (by positivity))

private lemma coordinate {f : Face} {x} (h : f.slots = {x}) (c : f) :
    (x, c.val.2) ∈ f := by
  have : c.val.1 ∈ f.slots := Finset.mem_image_of_mem _ c.property
  rw [h, Finset.mem_singleton] at this
  rw [← this]; exact c.property

lemma sound (pair : s.pair.Good) (jpos : 0 < j) (nn : 0 ≤ l) :
    (s.band j l).Sound :=
  ⟨pair, coordinate pair.left s.left, coordinate pair.right s.right,
    mul_nonneg nn (by positivity)⟩

lemma sound_raise (jpos : 0 < j) (sound : (s.band j l).Sound) (le : l ≤ h) :
    (s.band j h).Sound :=
  ⟨sound.good,sound.left,sound.right,sound.nonneg.trans
    (mul_le_mul_of_nonneg_right le (by positivity))⟩

end Sign

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
