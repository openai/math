module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OrbitBounds
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Symmetry and linearity of overlap

Expressed as a finite sum over relative displacements. Symmetry uses
right translation. Also a bound by mass if one leg is fixed.
-/

public noncomputable section

open MeasureTheory Real
open scoped NNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open TimeGroup

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (v : FinPlace K) (a b : Profile Gal(K/ℚ))

local notation "G" => Gal(K/ℚ)

lemma contact_hop (x : TimeGroup G) (i : ℤ × G) :
    contact v x (x * hop v i) = exp x.1.toAdd * coeff v i.1 1 i.2 := by
  have hc : coeff v i.1 x.2 (x.2 * i.2) = coeff v i.1 1 i.2 := by
    have hm : Matched v i.1 x.2 (x.2 * i.2) ↔ Matched v i.1 1 i.2 := by simp [Matched]
    unfold coeff
    split <;> rename_i h
    · rw [ite_eq_left (hm.mp h)]
      simp
    · rw [ite_eq_right (hm.not.mp h)]
  exact (contact_eq (x := x) (y := x * hop v i) (i := i.1) rfl).trans (congrArg _ hc)

/-- A single term in the overlap sum. -/
@[expose] def hopBill (i : ℤ × G) (x : TimeGroup G) : ℝ :=
  a x * (b (x * hop v i) * contact v x (x * hop v i))

lemma integrable_hopBill (i : ℤ × G) : Integrable (hopBill v a b i) (kappa G) := by
  have h := (a.weight 1).isSignal.mul (b.right (hop v i)⁻¹).isSignal
  convert! (h.integrable (μ := kappa G)).mul_const (coeff v i.1 1 i.2) using 1
  ext x
  simp only [hopBill, contact_hop, Pi.mul_apply, Profile.weight_apply,
    one_mul, Profile.right_apply, inv_inv]
  ring

lemma exists_hopBill_sum : ∃ s : Finset (ℤ × G),
    (∀ i ∉ s, hopBill v a b i = 0) ∧
    (fun x => a x * potential v b x) = fun x => ∑ i ∈ s, hopBill v a b i x := by
  classical
  obtain ⟨s, hs⟩ := exists_hops v a b
  refine ⟨s, ?_, ?_⟩
  · intro i hi
    ext x
    rw [hopBill, Pi.zero_apply]
    by_cases ha : a x = 0
    · rw [ha, zero_mul]
    · rw [not_ne_iff.mp (mt (hs i x ha) hi), zero_mul, mul_zero]
  · ext x
    unfold hopBill
    rw [← Finset.mul_sum]
    by_cases ha : a x = 0
    · simp [ha]
    have hs' (y) (ho : Orbit v x y) (hy : b y ≠ 0) :
        y ∈ s.image (fun i => x * hop v i) := by
      obtain ⟨i, rfl⟩ := ho.exists_hop
      exact Finset.mem_image.mpr ⟨i, hs i x ha hy, rfl⟩
    rw [potential_eq_sum hs', Finset.sum_image (fun i _ j _ h => hop_injective v (mul_left_cancel h))]

lemma integrable_overlap : Integrable (fun x => a x * potential v b x) (kappa G) := by
  obtain ⟨s, _, he⟩ := exists_hopBill_sum v a b
  rw [he]
  exact integrable_finsetSum _ (fun i _ => integrable_hopBill ..)

lemma overlap_integral :
    overlap v a b = ∫ x, a x * potential v b x ∂kappa G := rfl

lemma hasSum_hopBill : HasSum (fun i => ∫ x, hopBill v a b i x ∂kappa G) (overlap v a b) := by
  obtain ⟨s, hz, he⟩ := exists_hopBill_sum v a b
  rw [overlap_integral, he, integral_finsetSum _ (fun i _ => integrable_hopBill ..)]
  exact hasSum_sum_of_ne_finset_zero (fun i hi => by simp [hz i hi])

lemma integral_hopBill_swap (i : ℤ × G) :
    ∫ x, hopBill v a b i x ∂kappa G =
      ∫ x, hopBill v b a (-i.1, i.2⁻¹) x ∂kappa G := by
  rw [← integral_mul_right_eq_self (hopBill v b a _) (hop v i)]
  apply integral_congr_ae
  filter_upwards with x
  rw [hopBill, hopBill, hop_inv, mul_inv_cancel_right, contact_comm]
  ring

lemma overlap_comm : overlap v a b = overlap v b a := by
  rw [← (hasSum_hopBill v a b).tsum_eq, ← (hasSum_hopBill v b a).tsum_eq,
    ← ((Equiv.neg ℤ).prodCongr (Equiv.inv G)).tsum_eq (fun i => ∫ x, hopBill v b a i x ∂kappa G)]
  exact tsum_congr (integral_hopBill_swap v a b)

@[simp] lemma overlap_zero_left : overlap v 0 b = 0 := by simp [overlap_integral]
@[simp] lemma overlap_zero_right : overlap v a 0 = 0 := by rw [overlap_comm, overlap_zero_left]

lemma overlap_smul_left (c : ℝ≥0) :
    overlap v (c • a) b = (c : ℝ) * overlap v a b := by
  simp only [overlap_integral, Profile.smul_apply, mul_assoc, integral_const_mul]

lemma overlap_smul_right (c : ℝ≥0) :
    overlap v a (c • b) = (c : ℝ) * overlap v a b := by
  rw [overlap_comm, overlap_smul_left, overlap_comm]

variable (c : Profile Gal(K/ℚ))

lemma overlap_add_left : overlap v (a + b) c = overlap v a c + overlap v b c := by
  simp only [overlap_integral, Profile.add_apply, add_mul]
  exact integral_add (integrable_overlap ..) (integrable_overlap ..)

lemma overlap_add_right : overlap v a (b + c) = overlap v a b + overlap v a c := by
  rw [overlap_comm, overlap_add_left, overlap_comm v b, overlap_comm v c]

lemma overlap_sum_left {ι : Type*} (s : Finset ι) (f : ι → Profile G) :
    overlap v (∑ i ∈ s, f i) b = ∑ i ∈ s, overlap v (f i) b := by
  let L : Profile G →+ ℝ :=
    ⟨⟨fun a => overlap v a b, overlap_zero_left ..⟩, fun _ _ => overlap_add_left ..⟩
  exact map_sum L f s

lemma overlap_sum_right {ι : Type*} (s : Finset ι) (f : ι → Profile G) :
    overlap v a (∑ i ∈ s, f i) = ∑ i ∈ s, overlap v a (f i) := by
  rw [overlap_comm, overlap_sum_left]
  exact Finset.sum_congr rfl (fun _ _ => overlap_comm ..)

lemma overlap_mono_left : Monotone (fun a => overlap v a b) := by
  intro a a' ha
  dsimp only
  rw [overlap_integral, overlap_integral]
  exact integral_mono (integrable_overlap ..) (integrable_overlap ..) (fun x =>
    mul_le_mul_of_nonneg_right (ha x) (potential_nonneg ..))

lemma overlap_mono_right : Monotone (overlap v a) := by
  intro b b' hb
  rw [overlap_comm, overlap_comm v a b']
  exact overlap_mono_left v a hb

/-- Uniform Lipschitz bound in one argument, when the other is bounded by
a fixed profile. -/
lemma overlap_lipschitz (B : Profile G) :
    ∃ C, ∀ b ≤ B, LipschitzWith C (overlap v b) := by
  obtain ⟨C, hc, hC⟩ := potential_bounded v B
  refine ⟨⟨C, hc⟩, fun b hb => LipschitzWith.of_dist_le_mul ?_⟩
  have h (a a' : Profile G) : overlap v b a - overlap v b a' ≤ C * dist a a' := by
    calc
      _ ≤ overlap v b (a - a') := by
          rw [sub_le_iff_le_add, ← overlap_add_right]
          exact overlap_mono_right v b le_tsub_add
      _ ≤ overlap v B (a - a') := overlap_mono_left v _ hb
      _ ≤ C * (a - a').mass := by
          rw [overlap_comm, overlap_integral, Profile.mass, mul_comm, ← integral_mul_const]
          exact integral_mono (integrable_overlap ..) ((a - a').integrable.mul_const C)
            (fun x => mul_le_mul_of_nonneg_left (hC x) ((a - a').nonneg x))
      _ ≤ _ := mul_le_mul_of_nonneg_left (Profile.mass_sub_le_dist ..) hc
  intro a a'
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h a a', dist_comm a' a ▸ h a' a⟩

open Filter Topology

lemma overlap_tendsto {ι : Type*} {l : Filter ι} {p q : ι → Profile G} {a b c}
    (ha : Tendsto p l (𝓝 a)) (hb : Tendsto q l (𝓝 b)) (hc : ∀ᶠ i in l, p i ≤ c) :
    Tendsto (fun i => overlap v (p i) (q i)) l (𝓝 (overlap v a b)) := by
  obtain ⟨C, hC⟩ := overlap_lipschitz v c
  obtain ⟨D, hD⟩ := overlap_lipschitz v b
  rw [tendsto_iff_dist_tendsto_zero] at ha hb ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun i => C * dist (q i) b + D * dist (p i) a) l (𝓝 0) from by
      simpa using (hb.const_mul (C : ℝ)).add (ha.const_mul (D : ℝ)))
  filter_upwards [hc] with i hi
  exact (dist_triangle _ (overlap v (p i) b) _).trans (add_le_add
    ((hC _ hi).dist_le_mul ..)
    (by rw [overlap_comm, overlap_comm v a]; exact (hD _ le_rfl).dist_le_mul ..))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
