module

public import OAI.NumberTheory.Langlands.CorrInput
import OAI.Analysis.Langlands.Age.VarLE.Variation

/-!
# Correlation inputs from variation certificates
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
  {v : ℝ → ℝ} {B : ℝ}

private lemma monotone_aux (h : ∀ x y, x ≤ y → ‖f y - f x‖ ≤ v y - v x) : Monotone v :=
  fun _ _ hxy => sub_nonneg.mp ((norm_nonneg _).trans (h _ _ hxy))

private lemma dist_aux (h : ∀ x y, x ≤ y → ‖f y - f x‖ ≤ v y - v x) (x y) :
    dist (f x) (f y) ≤ dist (v x) (v y) := by
  wlog hyx : y ≤ x generalizing x y
  · simpa only [dist_comm _ (f y), dist_comm _ (v y)] using this y x (le_of_not_ge hyx)
  rw [dist_eq_norm, Real.dist_eq]
  exact (h y x hyx).trans (le_abs_self _)

/-- Shift bound from a total-variation certificate. -/
lemma shift_le_certificate (hb : ∀ x, v x ∈ Icc 0 B)
    (h : ∀ x y, x ≤ y → ‖f y - f x‖ ≤ v y - v x) (t : ℝ) :
    ∫ x, ‖f (x+t) - f x‖ ≤ B * |t| := by
  obtain ⟨hi, hle⟩ := (Age.VarLE.of_monotone (monotone_aux h) hb).delta t
  refine le_trans (integral_mono_of_nonneg (.of_forall fun x => norm_nonneg _) hi ?_) hle
  refine .of_forall fun x => ?_
  simpa only [dist_eq_norm, Real.norm_eq_abs] using dist_aux h (x+t) x

lemma stronglyMeasurable_of_certificate
    (h : ∀ x y, x ≤ y → ‖f y - f x‖ ≤ v y - v x) : StronglyMeasurable f := by
  choose r hr using fun z : range v => z.property
  let g : range v → E := fun z => f (r z)
  have hd (x) (z : range v) : dist (f x) (g z) ≤ dist (v x) (z : ℝ) := by
    simpa only [hr z] using dist_aux h x (r z)
  have hlip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun w z => by
    simpa only [hr w, NNReal.coe_one, one_mul] using! hd (r w) z
  let V (x : ℝ) : range v := ⟨v x, mem_range_self _⟩
  have he : f = g ∘ V := by
    ext x
    apply dist_le_zero.mp
    simpa [V] using hd x (V x)
  rw [he]
  exact hlip.continuous.stronglyMeasurable.comp_measurable
    ((monotone_aux h).measurable.subtype_mk)

theorem IsCorrInput.of_certificate (hc : HasCompactSupport f)
    (hb : ∀ x, v x ∈ Icc 0 B)
    (h : ∀ x y, x ≤ y → ‖f y - f x‖ ≤ v y - v x) : IsCorrInput f := by
  apply of_small (M := B + ‖f 0‖) (B := B) hc
    (stronglyMeasurable_of_certificate h).aestronglyMeasurable
  · intro x
    have hd : dist (v x) (v 0) ≤ B := by
      rw [Real.dist_eq, abs_le]
      obtain ⟨_, _⟩ := hb x
      obtain ⟨_, _⟩ := hb 0
      constructor <;> linarith
    simpa using (dist_triangle (f x) (f 0) 0).trans
      (add_le_add ((dist_aux h x 0).trans hd) le_rfl)
  · intro t ht
    simpa only [abs_of_nonneg ht.1] using shift_le_certificate hb h t

end OAI.NumberTheory.Langlands
