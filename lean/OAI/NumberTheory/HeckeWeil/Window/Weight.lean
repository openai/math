module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import OAI.NumberTheory.HeckeWeil.Window.DirectionLemmas

/-!
# Gaussian quadratic weight of homogeneous PL functions (vertical segment: 1/2)
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win.Phys

open OAI.NumberTheory.Transcendence.Tensor

open ProbabilityTheory MeasureTheory

variable {B C D : Orb}

lemma weight_nonneg (B) : 0 ≤ weight B := integral_nonneg fun _ => sq_nonneg _

lemma weight_smul (t : ℝ) (B) : weight (t • B) = t ^ 2 * weight B := by
  simp [weight, mul_pow, integral_const_mul]

@[simp] lemma weight_zero : weight 0 = 0 := by simp [weight]

lemma weight_linear (φ : Plane →L[ℝ] ℝ) : weight φ = ‖φ‖ ^ 2 := by
  rw [← variance_dual_stdGaussian φ, variance_eq_integral φ.continuous.aemeasurable,
    integral_strongDual_stdGaussian]
  simp [weight]

lemma weight_inner (z : Plane) : weight (fun x => inner ℝ z x) = ‖z‖ ^ 2 := by
  have := weight_linear (InnerProductSpace.toDual ℝ Plane z)
  rw [LinearIsometryEquiv.norm_map] at this
  exact this

lemma HP.memLp_two (hB : HP B) : MemLp B 2 (stdGaussian Plane) :=
  hB.pl.exists_lipschitz.choose_spec.comp_memLp hB.eq_zero
    (show MemLp id 2 (stdGaussian Plane) from IsGaussian.memLp_two_id)

lemma HP.integrable_sq (hB : HP B) :
    Integrable (fun z => B z ^ 2) (stdGaussian Plane) :=
  hB.memLp_two.integrable_sq

lemma weight_flipped (hB : HP B) : weight (fun z => B (-z)) = weight B := by
  let i := LinearIsometryEquiv.neg ℝ (E := Plane)
  unfold weight
  conv_rhs =>
    rw [← stdGaussian_map i, integral_map (f := fun z => B z ^ 2) i.continuous.aemeasurable
      ((hB.continuous.pow 2).aestronglyMeasurable)]
  rfl

lemma weight_coord (i) : weight (fun z => z i) = 1 := by
  simpa [EuclideanSpace.inner_single_left] using weight_inner (EuclideanSpace.single i 1)

lemma weight_posPart {B} (hB : HP B) (hodd : Function.Odd B) :
    weight (B ⊔ 0) = weight B / 2 := by
  have hf : (fun z => (B ⊔ 0) (-z)) = ((-B) ⊔ 0) := by ext z; simp [hodd _]
  have e := weight_flipped (hB.sup .zero)
  rw [hf] at e
  have : weight (B ⊔ 0) + weight ((-B) ⊔ 0) = weight B := by
    unfold weight
    rw [← integral_add (hB.sup .zero).integrable_sq (hB.neg.sup .zero).integrable_sq]
    congr 1
    ext z
    simp only [Pi.sup_apply, Pi.zero_apply, Pi.neg_apply]
    rcases le_total (B z) 0 with h | h <;> simp [h]
  linarith

lemma weight_seg : weight seg = 1 / 2 :=
  (weight_posPart (.coord 1) (fun _ => rfl)).trans (by rw [weight_coord])

lemma weight_mono (hB : HP B) (hC : HP C) (h : 0 ≤ B) (h' : B ≤ C) :
    weight B ≤ weight C :=
  integral_mono hB.integrable_sq hC.integrable_sq
    (fun z => pow_le_pow_left₀ (h z) (h' z) _)

lemma Direction.weight_ge (h : Direction D) : 1 / 2 ≤ weight D :=
  weight_seg ▸ weight_mono seg_hp h.toHP seg_nonneg h.le

lemma Direction.weight_pos (h : Direction D) : 0 < weight D :=
  lt_of_lt_of_le (by norm_num) h.weight_ge

lemma continuous_weight (hB : HP B) (hC : HP C) :
    Continuous fun t : ℝ => weight (B + t • C) := by
  let u := ∫ z, B z * C z ∂stdGaussian Plane
  have : (fun t : ℝ => weight (B + t • C)) =
      (fun t => weight B + t ^ 2 * weight C + 2 * t * u) := by
    ext t
    rw [← weight_smul]
    unfold weight u
    rw [← integral_add hB.integrable_sq (hC.smul t).integrable_sq, ← integral_const_mul,
      ← integral_add (by exact hB.integrable_sq.add (hC.smul t).integrable_sq)
        (by exact (hB.memLp_two.integrable_mul hC.memLp_two).const_mul _)]
    congr 1
    ext
    simp
    ring
  rw [this]; fun_prop

end OAI.NumberTheory.HeckeWeil.Win.Phys
