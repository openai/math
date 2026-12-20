module

public import OAI.NumberTheory.HeckeWeil.AR.Charge
public import OAI.NumberTheory.HeckeWeil.AR.ConeCost

/-!
# Augmentation with local and generic references

Basic properties independent of the height axioms, e.g. the
four-point bound and manipulations of augmented inequalities,
including reducing weights via bounds over all places subsets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

section
variable {ι : Type*} (ν : ι → ℝ)
  {X : Type*} [Cone X] {Y : ι → Type*} [∀ i, Cat (Y i)]
  (R : ∀ i, X → Y i) (hR : ∀ i, IsSolar (R i)) (h : X → WithTop ℝ)
  (s : Finset ι) (z w : ∀ i, Y i) (f g x y : X)

lemma aug_add_reward :
    aug ν R h s z f x + ↑(reward ν R s z f x) = h x :=
  WT.add_cancel' ..

lemma reward_zero_ref :
    reward ν R s z 0 x = ∑ i ∈ s, ν i * charge (R i) x (z i) := by
  rw [reward, pair_zero_right, zero_add]

lemma aug_zero_ref :
    aug ν R h s z 0 x = h x + ↑(-(∑ i ∈ s, ν i * charge (R i) x (z i)) : ℝ) := by
  rw [aug, reward_zero_ref]

lemma aug_pair :
    aug ν R h s z f = fun x => aug ν R h s z 0 x + ↑(-pair x f : ℝ) := by
  funext x
  rw [aug, reward, aug_zero_ref, neg_add_rev, WithTop.coe_add, add_assoc]

lemma aug_empty : aug ν R h ∅ z 0 = h := by
  funext x
  simp [aug_zero_ref]

variable {R}
include hR

lemma reward_zero : reward ν R s z f 0 = 0 := by
  simp [reward, fun i => (hR i).charge_zero_left]

lemma reward_zero_local : reward ν R s 0 f x = pair x f := by
  simp [reward, fun i => (hR i).charge_zero_right]

lemma aug_zero_local :
    aug ν R h s 0 f x = h x + ↑(-pair x f : ℝ) := by
  rw [aug, reward_zero_local ν hR]

lemma aug_zero : aug ν R h s 0 0 = h := by
  funext x
  rw [aug_zero_local ν hR, pair_zero_right, neg_zero, WithTop.coe_zero, add_zero]

lemma reward_dil {t : ℝ} (ht : 0 ≤ t) :
    reward ν R s z f (dil t x) = t * reward ν R s z f x := by
  rw [reward, reward, pair_dil_left ht, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [(hR i).charge_dil ht, mul_left_comm]

lemma continuous_reward {J : Type*} [TopologicalSpace J]
    {z : J → ∀ i, Y i} {f x : J → X}
    (hz : Continuous z) (hf : Continuous f) (hx : Continuous x) :
    Continuous (fun j => reward ν R s (z j) (f j) (x j)) :=
  (hx.pair hf).add (continuous_finsetSum _ fun i _ => continuous_const.mul
    ((hR i).continuous_charge hx ((continuous_apply i).comp hz)))

lemma lsc_aug (hl : LowerSemicontinuous h) :
    LowerSemicontinuous (aug ν R h s z f) :=
  hl.add (WithTop.continuous_coe.comp (continuous_reward ν hR s
    continuous_const continuous_const continuous_id).neg).lowerSemicontinuous

variable {h}

lemma ConeHomog.aug (hh : ConeHomog h) :
    ConeHomog (aug ν R h s z f) := by
  intro t ht x
  rw [AR.aug, AR.aug, hh ht, reward_dil ν hR _ _ _ _ ht, ← mul_neg, WithTop.coe_mul, WT.mul_add]

lemma aug_convex_iff (hh : ConeHomog h) :
    GeoConvex (aug ν R h s z 0) ↔ ∀ x y,
      h (cadd x y) +
        ↑(∑ i ∈ s, ν i * (charge (R i) x (z i) + charge (R i) y (z i) -
          charge (R i) (cadd x y) (z i)) : ℝ) ≤
        h x + h y := by
  rw [(hh.aug ν hR s z 0).convex_iff]
  refine forall₂_congr fun x y => ?_
  rw [aug_zero_ref, aug_zero_ref, aug_zero_ref,
    add_add_add_comm, ← WithTop.coe_add, WT.le_slide, add_assoc, ← WithTop.coe_add]
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring_nf

variable {ν}

lemma four_point_reward (hν : ∀ i, 0 ≤ ν i) :
    reward ν R s z f x + reward ν R s w g y -
        reward ν R s z f y - reward ν R s w g x ≤
      dist x y * (dist f g + ∑ i ∈ s, ν i * dist (z i) (w i)) := by
  have h := Finset.sum_le_sum (s := s) (fun i _ => mul_le_mul_of_nonneg_left
    ((hR i).four_point_charge x y (z i) (w i)) (hν i))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_left_comm _ (dist x y), ← Finset.mul_sum] at h
  unfold reward
  linarith [four_point x y f g]

lemma abs_reward (hν : ∀ i, 0 ≤ ν i) :
    |reward ν R s z f x| ≤ size x * (size f + ∑ i ∈ s, ν i * size (z i)) := by
  rw [reward, mul_add, Finset.mul_sum]
  refine (abs_add_le ..).trans (add_le_add (abs_pair_le ..)
    ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)))
  rw [abs_mul, abs_of_nonneg (hν i), mul_left_comm (size x)]
  exact mul_le_mul_of_nonneg_left ((hR i).abs_charge ..) (hν i)

end

lemma sum_restrict {ι : Type*} {μ ν : ι → ℝ} (hμ : 0 ≤ μ) (h : μ ≤ ν) {s : Finset ι}
    {x y : WithTop ℝ} {f : ι → ℝ}
    (hg : ∀ t ⊆ s, x + ↑(∑ i ∈ t, ν i * f i : ℝ) ≤ y) :
    x + ↑(∑ i ∈ s, μ i * f i : ℝ) ≤ y := by
  apply le_trans _ (hg (s.filter fun i => 0 ≤ f i) (Finset.filter_subset ..))
  apply add_le_add le_rfl
  rw [WithTop.coe_le_coe, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi
  · exact mul_le_mul_of_nonneg_right (h i) hi
  · exact mul_nonpos_of_nonneg_of_nonpos (hμ i) (le_of_not_ge hi)

end OAI.NumberTheory.HeckeWeil.AR
