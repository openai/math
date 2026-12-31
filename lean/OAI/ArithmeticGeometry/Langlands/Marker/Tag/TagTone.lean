module

public import OAI.ArithmeticGeometry.Langlands.Marker.Tag
public import OAI.NumberTheory.Langlands.BlochKato.Tone

/-!
# Associated tone for a thermal tag

Negative on the cold subgroup, positive on the hot quotient.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Marker.Tag

open NumberTheory.Langlands.BlochKato
open scoped Classical

variable {ι R : Type} [Finite ι] [AddCommGroup R] [Finite R]

/-- Thermal tone: `a` units of heat on hot quotient, cool on cold subgroup. -/
def tone (u : Tag ι R) (a : ℝ) : Tone (.ofFinite (ι → R)) :=
  fun (x y : ι → R) =>
    if x = y then 0 else if x - y ∉ u.T then a else if x - y ∉ u.S then 0 else -a

lemma smul_tone (u : Tag ι R) (a b : ℝ) : b • u.tone a = u.tone (b * a) := by
  funext x y
  erw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  unfold tone
  split_ifs <;> simp

@[simp] lemma tone_zero (u : Tag ι R) : u.tone 0 = 0 :=
  (by simpa only [zero_smul, zero_mul] using (u.smul_tone 0 0).symm)

end OAI.ArithmeticGeometry.Langlands.Marker.Tag
