module

public import OAI.NumberTheory.Langlands.PriceArchAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Quadratic intercept

For the spectral energy on a finite dual. We express it by a
symmetric form whenever the individual sample squares are integrable.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
open _root_.MeasureTheory Real TimeGroup Filter
open scoped NNReal ENNReal ComplexConjugate

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (f g : Profile Gal(K/ℚ)) (ρ : UDual Gal(K/ℚ))

local notation "G" => Gal(K/ℚ)
local notation "M" => modeMeasure (ramPrimes K) (frobLaw K)

def batch (t : ℝ) := sample (fun z => f.signal z) ρ t
def bill (t : ℝ) := hsSq (batch f ρ t)
def IntegrableBills := ∀ ρ, Integrable (bill f ρ) (M ρ)

def halfBill (t : ℝ) : ℝ :=
  ∑ i, ∑ j, (batch f ρ t i j * conj (batch g ρ t i j)).re

section
omit [IsGalois ℚ K]

lemma halfBill_self : halfBill f f ρ = bill f ρ := by
  ext t
  simp only [halfBill,bill,hsSq,Complex.mul_conj,Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma halfBill_swap : halfBill f g ρ = halfBill g f ρ := by
  ext t
  simp [halfBill, mul_comm]

lemma halfBill_bound (t : ℝ) : |halfBill f g ρ t| ≤ bill f ρ t + bill g ρ t := by
  unfold halfBill bill hsSq
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖batch f ρ t i j‖ - ‖batch g ρ t i j‖)]

lemma continuous_halfBill : Continuous (halfBill f g ρ) := by
  have h (f : Profile G) : Continuous (batch f ρ) :=
    continuous_sample f.signal.isSignal.integrable.ofReal _
  unfold halfBill
  fun_prop

lemma halfBill_add_left (k : Profile G) :
    halfBill (f+g) k ρ = halfBill f k ρ + halfBill g k ρ := by
  ext t
  have e : batch (f+g) ρ t = batch f ρ t + batch g ρ t := by
    unfold batch
    refine Eq.trans ?_ (sample_add f.signal.isSignal.integrable.ofReal g.signal.isSignal.integrable.ofReal ρ t)
    apply sample_congr
    filter_upwards; simp
  simp only [halfBill,e,Matrix.add_apply,Pi.add_apply,add_mul,Complex.add_re,Finset.sum_add_distrib]

lemma halfBill_smul_left (c : ℝ≥0) :
    halfBill (c • f) g ρ = (c : ℝ) • halfBill f g ρ := by
  ext t
  have e : batch (c • f) ρ t = ((c:ℝ):ℂ) • batch f ρ t := by
    unfold batch
    rw [← sample_smul]
    apply sample_congr
    filter_upwards; simp
  simp only [halfBill,e,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,
    Complex.re_ofReal_mul,Finset.mul_sum]

variable {ι : Type} [Fintype ι]

lemma halfBill_span (k : ι → Profile G) (a : ι → ℝ≥0) :
    halfBill (∑ i, a i • k i) f ρ = ∑ i, (a i : ℝ) • halfBill (k i) f ρ := by
  let L : Profile G →+ (ℝ → ℝ) :=
    .mk' (fun g => halfBill g f ρ) (fun _ _ => halfBill_add_left ..)
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun _ _ => halfBill_smul_left ..)

lemma bill_span (k : ι → Profile G) (a : ι → ℝ≥0) :
    bill (∑ i, a i • k i) ρ = ∑ i, ∑ j, ((a i : ℝ) * a j) • halfBill (k i) (k j) ρ := by
  rw [← halfBill_self,halfBill_span]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [halfBill_swap,halfBill_span,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [halfBill_swap,smul_smul]

end

lemma IntegrableBills.pair (hf : IntegrableBills f) (hg : IntegrableBills g) :
    Integrable (halfBill f g ρ) (M ρ) :=
  ((hf ρ).add (hg ρ)).mono' (continuous_halfBill f g ρ).aestronglyMeasurable
    (.of_forall fun t => by rw [Real.norm_eq_abs]; exact halfBill_bound ..)

/-- Expansion and integrability. -/
lemma span_integral {ι : Type} [Fintype ι] (k : ι → Profile G)
    (hk : ∀ i, IntegrableBills (k i)) (a : ι → ℝ≥0) :
    Integrable (bill (∑ i, a i • k i) ρ) (M ρ) ∧
    ∫ t, bill (∑ i, a i • k i) ρ t ∂(M ρ) =
      ∑ i, ∑ j, (a i : ℝ) * a j * ∫ t, halfBill (k i) (k j) ρ t ∂(M ρ) := by
  have h (i j) := ((hk i).pair _ _ ρ (hk j)).const_mul ((a i : ℝ) * a j)
  rw [bill_span]
  constructor
  · exact integrable_finsetSum' _ fun i _ => integrable_finsetSum' _ fun j _ => h i j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ (fun j _ => h i j)]
    simp only [integral_const_mul]

omit [IsGalois ℚ K] in
lemma bill_nonneg (t : ℝ) : 0 ≤ bill f ρ t := by
  unfold bill hsSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

variable [Fintype (UDual Gal(K/ℚ))]

lemma IntegrableBills.energy (hf : IntegrableBills f) :
    energy K f.signal =
      ENNReal.ofReal (∑ ρ : UDual G, (1/(4*π)) * ρ.dim * ∫ t, bill f ρ t ∂(M ρ)) := by
  rw [Price.energy,spectralEnergy,tsum_fintype,Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal (hf ρ)
      (.of_forall fun _ => bill_nonneg ..), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast,mul_assoc]
    rfl
  · exact fun _ _ => mul_nonneg (by positivity) (integral_nonneg (fun _ => bill_nonneg ..))

lemma IntegrableBills.finite (hf : IntegrableBills f) : Price.energy K f.signal ≠ ⊤ := by
  rw [hf.energy]; exact ENNReal.ofReal_ne_top

lemma IntegrableBills.real_energy (hf : IntegrableBills f) :
    (Price.energy K f.signal).toReal =
      ∑ ρ : UDual G, (1/(4*π)) * ρ.dim * ∫ t, bill f ρ t ∂(M ρ) := by
  rw [hf.energy, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (integral_nonneg (fun _ => bill_nonneg ..))

lemma quadratic_intercept {ι : Type} [Fintype ι] (k : ι → Profile G)
    (hk : ∀ i, IntegrableBills (k i)) :
    ∃ Q : ι → ι → ℝ, (∀ i j, Q i j = Q j i) ∧ ∀ a : ι → ℝ≥0,
      intercept K (∑ i, a i • k i) = ∑ i, ∑ j, (a i : ℝ) * a j * Q i j := by
  let c (ρ : UDual G) := (1/(4*π)) * ρ.dim
  let B i j := (∑ ρ, c ρ * ∫ t, halfBill (k i) (k j) ρ t ∂(M ρ)) - (k i).mass * (k j).moment
  refine ⟨fun i j => (B i j + B j i)/2, fun i j => by beta_reduce; rw [add_comm], ?_⟩
  intro a
  have e : (∑ i, ∑ j, (a i : ℝ) * a j * B j i) = ∑ i, ∑ j, (a i : ℝ) * a j * B i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      by rw [mul_comm (a j : ℝ)]
  simp only [← mul_div_assoc,mul_add, ← Finset.sum_div,Finset.sum_add_distrib]
  rw [e,add_self_div_two]
  have h : IntegrableBills (∑ i, a i • k i) := fun ρ => (span_integral ρ k hk a).1
  rw [intercept,h.real_energy]

  simp only [B,mul_sub,Finset.sum_sub_distrib]
  congr 1
  · simp only [(span_integral _ k hk a).2,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · have em : (∑ i, a i • k i).moment = ∑ i, (a i • k i).moment :=
      map_sum (AddMonoidHom.mk' Profile.moment Profile.moment_add) _ _
    rw [em,Profile.mass_sum,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [Profile.moment_smul,Profile.mass_smul,mul_mul_mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
