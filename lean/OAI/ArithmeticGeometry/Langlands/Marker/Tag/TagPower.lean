module

public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.TagParts
public import OAI.NumberTheory.Langlands.PosReal
import OAI.ArithmeticGeometry.Langlands.Marker.Tag.AmpBasic
public import OAI.NumberTheory.Langlands.EN.Physical

/-!
# Unit tones on powers of tagged alphabets
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Marker.Tag

open NumberTheory.Langlands

open BlochKato EN Lab

variable {ι R : Type} [Finite ι] [AddCommGroup R] [Finite R]
  (u : Tag ι R) (M : ℕ) (d : PosReal)

omit [Finite ι] [Finite R] in
/-- Power tag. -/
def power : Tag (Fin M) (ι → R) :=
  ⟨.pi Set.univ (fun _ => u.S), .pi Set.univ (fun _ => u.T)⟩

omit [Finite ι] [Finite R] in
lemma Valid.power {u : Tag ι R} (h : u.Valid) : (u.power M).Valid :=
  fun _ h' i hi => h (h' i hi)

/-- Tone of the power tag normalized for a single stage (scale d / √M). -/
def pilot : Tone (.ofFinite (Fin M → ι → R)) :=
  (u.power M).tone (d.val / √(2*M))

lemma good_pilot : (u.pilot M d).Good :=
  good_tone _ (div_nonneg d.property.le (Real.sqrt_nonneg _))

lemma pilot_state {u : Tag ι R} (hu : u.Valid)
    (hd : d.val ^ 2 * Real.log (Nat.card R) = 1)
    {G : Geo finiteKit} (hr : HasRate G 1) :
    (u.pilot M d).state G = u.amp G M 1 := by
  rw [pilot, tone_state G (hu.power M) (div_nonneg d.property.le (Real.sqrt_nonneg _))]
  unfold amp temp power
  apply congrArg

  have e : d.val * denominator G R M = √(2*M) := by
    rw [← sq_eq_sq₀ (mul_nonneg d.property.le (denominator_nonneg ..)) (Real.sqrt_nonneg _),
      mul_pow, denominator_sq, hr, Real.sq_sqrt (by positivity)]
    change _ * (_ * (_ * (1 * Real.log (Nat.card R)))) = _
    linear_combination 2 * (M:ℝ) * hd
  rw [← e, ← div_div, div_self d.property.ne']

end OAI.ArithmeticGeometry.Langlands.Marker.Tag
