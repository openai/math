module

public import OAI.NumberTheory.Langlands.Bose.Moment
import OAI.NumberTheory.Langlands.Bose.Uniqueness
import OAI.NumberTheory.Langlands.Bose.Representation

/-! # Consequences of the Bose calls -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {μ : Measure E}

/-- If all calls have the Euclidean formula, one integrates against Bose measure. -/
public theorem Hits.formula {b : ℝ} (hb : 0 < b) {q}
    (h : Hits μ (fun v c => psi q ‖v‖ (c/b))) {f : E → ℝ} (hz : f 0 = 0) :
    ∫ z, f z ∂μ = ∫ z, f z ∂cutNu E b q := by
  have hi (v : E) : Integrable (fun z => ⟪v, z⟫ ^ 2) (nu E b) := by
    refine integrable_of_ofReal (by fun_prop) (fun _ => sq_nonneg _) ?_
    rw [nu_sq hb]; exact ENNReal.ofReal_lt_top
  have e := h.unique (cutNu_hits hb q) (fun v => (hi v).mono_measure (cutNu_le hb q))
  have hs : ∀ z ∉ ({0}ᶜ : Set E), f z = 0 := by simpa
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, e,
    setIntegral_eq_integral_of_forall_compl_eq_zero hs]

omit [FiniteDimensional ℝ E] in
/-- Without Euclidean hypothesis, a gap realized by Bose calls must obey parallelogram. -/
public theorem Hits.parallelogram {d : E → ℝ} (hn : ∀ v, 0 ≤ d v) (he : ∀ v, d (-v) = d v)
    (h : Hits μ (fun v c => segFee (d v) c)) (x y : E) :
    d (x+y) ^ 2 + d (x-y) ^ 2 = 2 * d x ^ 2 + 2 * d y ^ 2 := by
  let C := 2 * boseSecond
  have hc : 0 < C := mul_pos (by norm_num) boseSecond_pos
  have lw (v : E) : ∫⁻ z, ENNReal.ofReal (⟪v, z⟫ ^ 2) ∂μ =
      ENNReal.ofReal (C * d v ^ 2) := by
    have k : Hits (nu ℝ 1) (fun v => segFee ‖v‖) := by
      simpa using nu_hits (E := ℝ) zero_lt_one
    have hz := Real.norm_of_nonneg (hn v)
    rw [h.lintegral k (w := d v) (f := fun x => ENNReal.ofReal (x^2)) (by rw [hz])
      (by rw [he, norm_neg, hz]) (by fun_prop) (by simp), nu_sq zero_lt_one, hz, mul_one]
  have hi (v) : Integrable (fun z => ⟪v, z⟫ ^ 2) μ := by
    refine integrable_of_ofReal (by fun_prop) (fun _ => sq_nonneg _) ?_
    rw [lw]; exact ENNReal.ofReal_lt_top
  have eq (v) : (∫ z, ⟪v, z⟫ ^ 2 ∂μ) = C * d v ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (by exact ae_of_all _ fun _ => sq_nonneg _) (hi v).1,
      lw, ENNReal.toReal_ofReal (by positivity)]
  apply mul_left_cancel₀ hc.ne'
  rw [mul_add, mul_add, mul_left_comm C 2, mul_left_comm C 2 (d y ^ 2)]
  simp only [← eq]
  rw [← integral_add (hi _) (hi _), ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi _).const_mul _) ((hi _).const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun _ => ?_
  simp only [inner_add_left, inner_sub_left]; ring

/-- A set of quotes for some profiles. When adding segments to them, the quoted
prices must move by the Bose fee. -/
public structure Appraisal (d : E → ℝ) (b : ℝ) (q : ℕ) where
  quoted : (E → ℝ) → ℝ → Prop
  zero : quoted 0 0
  gain : ∀ {f a}, quoted f a → ∀ (v : E) {c}, 0 < c →
    quoted (f + hinge v c) (a + psi q (d v) (c/b))
  compare : ∀ {f g a b}, quoted f a → quoted g b → f ≤ g → a ≤ b

namespace Appraisal

private theorem rep {d : E → ℝ} (hd : ∀ v, 0 ≤ d v)
    (hs : ∀ t v, d (t • v) = |t| * d v)
    {b q} (hb : 0 < b) (A : Appraisal d b q)
    {f a} (ha : A.quoted f a) (hn : 0 ≤ f) (hf : IsPL f)
    (hz : f =ᶠ[𝓝 0] 0) :
    ∃ μ, Hits μ (fun v c => psi q (d v) (c/b)) ∧ ∫ z, f z ∂μ = a := by
  have H : SegmentLaw A.quoted (fun v c => psi q (d v) (c/b)) := by
    refine ⟨A.zero, @A.gain, @A.compare, ?_⟩
    intro v _ _ _ ht
    rw [hs, abs_of_pos ht, mul_div_assoc, psi_mul ht.le]
  obtain ⟨K, hK⟩ := hf.exists_lipschitz
  have bound z : f z ≤ K * ‖z‖ := by
    have h := hK.dist_le_mul z 0
    rw [hz.self_of_nhds, Pi.zero_apply, dist_zero_right, dist_zero_right] at h
    exact (le_abs_self _).trans h
  obtain ⟨μ, h, _, e⟩ := H.represents (fun v =>
    (psi_tendsto q (hd v)).comp (tendsto_id.atTop_div_const hb))
    ha hn hf.continuous hz K.prop bound
  exact ⟨μ, h, e⟩

public theorem integral {b q} (A : Appraisal (fun v : E => ‖v‖) b q)
    (hb : 0 < b) {f a} (ha : A.quoted f a) (hn : 0 ≤ f) (hf : IsPL f)
    (hz : f =ᶠ[𝓝 0] 0) : ∫ z, f z ∂cutNu E b q = a := by
  obtain ⟨_, h, e⟩ := A.rep (fun _ => norm_nonneg _) (fun t v => norm_smul t v) hb ha hn hf hz
  exact (h.formula hb hz.self_of_nhds).symm.trans e

omit [MeasurableSpace E] [BorelSpace E] in
public theorem parallelogram {d : E → ℝ} (A : Appraisal d 1 0) (hd : ∀ v, 0 ≤ d v)
    (hs : ∀ t v, d (t • v) = |t| * d v) (x y : E) :
    d (x+y) ^ 2 + d (x-y) ^ 2 = 2 * d x ^ 2 + 2 * d y ^ 2 := by
  borelize E
  obtain ⟨μ, h, _⟩ := A.rep hd hs zero_lt_one A.zero le_rfl .zero .rfl
  simp only [psi_null, div_one] at h
  exact h.parallelogram hd (fun v => by simpa using hs (-1) v) x y

end Appraisal
end OAI.NumberTheory.Langlands.Bose
