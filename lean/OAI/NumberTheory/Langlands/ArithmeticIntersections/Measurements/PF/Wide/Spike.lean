module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Data
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitsProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Geometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window

/-!
# Detecting profiles by sensors

Any profile (lsc positive part) is attained off zero as a supremum of valid
sensor profiles, in positive part. Single site at zero.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

/-- Five clauses beyond the affine head. -/
abbrev SpikeWalls := Option (Bool × Bool)

/-- A spike controlled by `f`. -/
structure Spike (f : Plane → ℝ) where
  m : Model Unit SpikeWalls Unit
  valid : m.Valid
  le : ∀ q, m.f () q ≤ (f q)⁺

lemma Spike.center {f} (s : Spike f) : s.m.w () = 0 := by
  obtain ⟨_, e⟩ := s.valid.zero_mem
  exact e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
end

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Spike
open MeasureTheory
open scoped RealInnerProductSpace

def axis : SpikeWalls → Plane
  | none => 0
  | some (false, false) => 1
  | some (false, true) => -1
  | some (true, false) => Complex.I
  | some (true, true) => -Complex.I

lemma axis_bound {w : Plane} {δ : ℝ} (h : ∀ j, ⟪axis j, w⟫ < δ / 2) :
    ‖w‖ < δ := by
  have hr : |w.re| < δ / 2 := abs_lt.mpr ⟨by
      simpa [axis, Complex.inner] using neg_lt_neg (h (some (false, true))), by
      simpa [axis, Complex.inner] using h (some (false, false))⟩
  have hi : |w.im| < δ / 2 := abs_lt.mpr ⟨by
      simpa [axis, Complex.inner] using neg_lt_neg (h (some (true, true))), by
      simpa [axis, Complex.inner] using h (some (true, false))⟩
  exact (Complex.norm_le_abs_re_add_abs_im w).trans_lt (by linarith)

variable (q : Plane) (b K : ℝ)

def tent : Model Unit SpikeWalls Unit where
  w _ := 0
  point := ((b + 1) / ‖q‖ ^ 2) • q
  h _ := -1
  side _ j _ := ((-K) • axis j, b + K * ⟪axis j, q⟫)

lemma clause (j z) :
    (tent q b K).clause () j z = b - K * ⟪axis j, z - q⟫ := by
  simp [Model.clause, tent, inner_sub_right]
  ring

lemma guard (j z) : (tent q b K).f () z ≤ b - K * ⟪axis j, z - q⟫ := by
  rw [← clause]
  exact (min_le_right _ _).trans (ciInf_le (Finite.bddBelow_range _) j)

lemma cap (z) : (tent q b K).f () z ≤ b := by
  simpa [axis] using guard q b K none z

lemma apex (hq : q ≠ 0) : (tent q b K).f () q = b := by
  have e : (tent q b K).head () q = b := by
    simp only [Model.head, tent, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hq))]
    ring
  simp [Model.f, e, clause]

lemma tent_valid : (tent q b K).Valid := by
  let m := tent q b K
  have hn : m.h () < 0 := neg_neg_of_pos one_pos
  refine ⟨⟨(), rfl⟩, fun _ => hn, fun _ => ?_⟩
  refine (lintegral_mono (g := (m.contact () 0).indicator (fun _ => ENNReal.ofReal b))
    ?_).trans_lt ?_
  · intro z
    by_cases hz : z ∈ m.contact () 0
    · rw [Set.indicator_of_mem hz]
      have hg : (tent q b K).g z = 0 := by simp [Model.g, tent]
      exact ENNReal.ofReal_le_ofReal (by rw [hg, sub_zero]; exact cap ..)
    have hh : ¬ m.g z ≤ m.f () z + 0 := hz
    rw [add_zero] at hh
    exact le_trans (ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (lt_of_not_ge hh).le)).le zero_le
  · rw [lintegral_indicator (m.measurableSet_contact ..), setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (m.contact_lt (by simpa using hn))

public lemma attain {f : Plane → ℝ} (hf : IsDepth f)
    {q : Plane} (hq : q ≠ 0) {b : ℝ} (hb : 0 ≤ b) (hbf : b < f q) :
    ∃ s : Spike f, s.m.f () q = b := by
  obtain ⟨δ, hd, h⟩ := Metric.isOpen_iff.mp (IsDepth.iff_isOpen.mp hf b hb) q hbf
  let k := (b + 1) / (δ / 2)
  have hk : 0 < k := by unfold k; positivity
  have e : k * (δ / 2) = b + 1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨⟨_, tent_valid q b k, fun z => ?_⟩, apex _ _ _ hq⟩
  rcases le_or_gt ((tent q b k).f () z) 0 with hz|hz
  · exact hz.trans (posPart_nonneg _)
  have near : dist z q < δ := by
    rw [dist_eq_norm]
    refine axis_bound fun j => lt_of_mul_lt_mul_left ?_ hk.le
    rw [e]
    exact (sub_pos.mp (hz.trans_le (guard _ _ _ j z))).trans (lt_add_one _)
  have hh : b < f z := h near
  exact (cap ..).trans (hh.le.trans (le_posPart _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Spike
