module

public import OAI.NumberTheory.Langlands.IsCorrInput.CorrInputDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

/-- Integrability criterion for raw bounded compact functions. -/
lemma integrable_of_compactSupport_bound (hc : HasCompactSupport f)
    (hm : AEStronglyMeasurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) : Integrable f := by
  have hs : Function.support f ⊆ tsupport f := subset_closure
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact IntegrableOn.of_bound hc.isCompact.measure_lt_top hm.restrict B (.of_forall hb)

/-- Support radius criterion. -/
lemma compactSupport_radius {A : Type*} [Zero A] (g : ℝ → A) :
    HasCompactSupport g ↔ ∃ R > 0, ∀ x, g x ≠ 0 → |x| ≤ R := by
  constructor
  · intro hc
    obtain ⟨C, h⟩ := hc.isCompact.exists_bound_of_continuousOn continuousOn_id
    refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x hx => ?_⟩
    have hx' : x ∈ tsupport g := subset_closure hx
    exact (h x hx').trans (le_max_right ..)
  · rintro ⟨R, -, h⟩
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R) isCompact_Icc
    intro x hx
    exact abs_le.mp (h x hx)

namespace IsCorrInput

lemma radius (h : IsCorrInput f) : ∃ R > 0, ∀ x, f x ≠ 0 → |x| ≤ R :=
  (compactSupport_radius _).mp h.hasCompactSupport

lemma integrable (h : IsCorrInput f) : Integrable f := by
  obtain ⟨_, _, hb⟩ := h.bounded
  exact integrable_of_compactSupport_bound h.hasCompactSupport h.aestronglyMeasurable hb

end IsCorrInput

lemma integral_shift_pair (f : ℝ → E) (u v : ℝ) :
    ∫ x, ‖f (x+u) - f (x+v)‖ = ∫ x, ‖f (x+(u-v)) - f x‖ := by
  simpa only [add_assoc, add_sub_cancel] using
    (integral_add_right_eq_self (μ := volume) (fun x => ‖f (x+(u-v)) - f x‖) v)

lemma integral_shift_neg (f : ℝ → E) (t : ℝ) :
    ∫ x, ‖f (x + -t) - f x‖ = ∫ x, ‖f (x+t) - f x‖ := by
  have h := (integral_shift_pair f 0 t).symm
  simpa only [zero_sub, add_zero, norm_sub_rev (f _) (f (_ + t))] using h

lemma integral_shift_abs (f : ℝ → E) (t : ℝ) :
    ∫ x, ‖f (x + |t|) - f x‖ = ∫ x, ‖f (x+t) - f x‖ := by
  rcases le_total 0 t with h | h
  · simp only [abs_of_nonneg h]
  · simp only [abs_of_nonpos h, integral_shift_neg]

lemma integral_shift_le_mass (hf : Integrable f) (t : ℝ) :
    ∫ x, ‖f (x+t) - f x‖ ≤ 2 * ∫ x, ‖f x‖ := by
  calc
    _ ≤ ∫ x, ‖f (x+t)‖ + ‖f x‖ :=
        integral_mono ((hf.comp_add_right t).sub hf).norm
          ((hf.comp_add_right t).norm.add hf.norm) (fun _ => norm_sub_le ..)
    _ = _ := by
      rw [integral_add (hf.comp_add_right t).norm hf.norm, two_mul,
          integral_add_right_eq_self (fun x => ‖f x‖)]

namespace IsCorrInput

lemma shift_pair (h : IsCorrInput f) :
    ∃ B > 0, ∀ u v, ∫ x, ‖f (x+u) - f (x+v)‖ ≤ B * |u-v| := by
  simp only [integral_shift_pair]
  obtain ⟨B, hB, h⟩ := h.shift
  exact ⟨B, hB, fun u v => h _⟩

/-- Only small nonnegative shifts are needed. -/
lemma of_small (hc : HasCompactSupport f) (hm : AEStronglyMeasurable f)
    {M B : ℝ} (hb : ∀ x, ‖f x‖ ≤ M)
    (hs : ∀ t ∈ Icc 0 1, ∫ x, ‖f (x+t) - f x‖ ≤ B * t) :
    IsCorrInput f := by
  refine ⟨hc, hm, ?_, ?_⟩
  · exact ⟨max 1 M, zero_lt_one.trans_le (le_max_left ..),
      fun x => (hb x).trans (le_max_right ..)⟩
  let C := max B (max 1 (2 * ∫ x, ‖f x‖))
  have hC : 0 < C :=
    zero_lt_one.trans_le ((le_max_left ..).trans (le_max_right ..))
  refine ⟨C, hC, fun t => ?_⟩
  rcases le_total |t| 1 with ht | ht
  · rw [← integral_shift_abs]
    exact (hs _ ⟨abs_nonneg _, ht⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
  · have hi := integrable_of_compactSupport_bound hc hm hb
    have hiC : 2 * ∫ x, ‖f x‖ ≤ C :=
      (le_max_right ..).trans (le_max_right ..)
    exact (integral_shift_le_mass hi t).trans (hiC.trans (le_mul_of_one_le_right hC.le ht))

lemma lipschitz_comp (h : IsCorrInput f) {F : Type*} [NormedAddCommGroup F]
    {g : E → F} {C : NNReal} (hg : LipschitzWith C g) (hg0 : g 0 = 0) :
    IsCorrInput (fun x => g (f x)) := by
  obtain ⟨M, -, hM⟩ := h.bounded
  obtain ⟨B, -, hB⟩ := h.shift
  apply of_small (M := C * M) (B := C * B)
    (h.hasCompactSupport.comp_left hg0)
    (hg.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
  · intro x
    have h0 := hg.norm_sub_le (f x) 0
    rw [hg0, sub_zero, sub_zero] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (hM _) C.coe_nonneg)
  · intro t ht
    calc
      _ ≤ ∫ x, C * ‖f (x+t) - f x‖ :=
        integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
          (((h.integrable.comp_add_right _).sub h.integrable).norm.const_mul _)
          (.of_forall fun _ => hg.norm_sub_le ..)
      _ ≤ _ := by
        specialize hB t
        rw [abs_of_nonneg ht.1] at hB
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hB C.coe_nonneg

end IsCorrInput
end OAI.NumberTheory.Langlands
