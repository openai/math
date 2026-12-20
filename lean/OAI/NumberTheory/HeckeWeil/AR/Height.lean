module

public import OAI.NumberTheory.HeckeWeil.AR.Augment

/-!
# Good heights and zero-height alignment

Consequences of convexity of all augmentations (the lattice-free
setting `GoodHeight`). Includes Lipschitz stability of HN with
respect to reference motion: apply support inequalities and the
four-point bound. Call a point *clean* if of height zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open scoped unitInterval

namespace GoodHeight

variable {ι : Type*} {ν : ι → ℝ}
  {X : Type*} [AxialCone X] {Y : ι → Type*} [∀ i, Axial (Y i)]
  {R : ∀ i, X → Y i} {h : X → WithTop ℝ}
  (H : GoodHeight ν R h)
  (s : Finset ι) (z w : ∀ i, Y i) (f g x y : X)

include H

lemma isSolar (i) : IsSolar (R i) := (H.solar i).toIsSolar

lemma aug_cost : ConeCost (aug ν R h s z f) where
  convex := by rw [aug_pair]; exact (H.aug_convex s z).add (neg_pair_cost _).convex
  lsc := lsc_aug ν H.isSolar _ _ _ _ H.lsc
  homog := H.homog.aug ν H.isSolar ..

lemma coneCost : ConeCost h := by
  rw [← aug_empty ν R h 0]
  exact H.aug_cost ..

lemma zero : h 0 = 0 := H.homog.zero
lemma convex : GeoConvex h := H.coneCost.convex

lemma cadd_le : h (cadd x y) ≤ h x + h y := H.coneCost.cadd ..

lemma shift_eq (t : ℝ) : h (shift x t) = h x := by
  simpa using H.coneCost.shift_eq (a := 0) (by simp [H.anchor]) x t

lemma cadd_bound :
    h (cadd x y) +
        ↑(∑ i ∈ s, ν i * (charge (R i) x (z i) + charge (R i) y (z i) -
          charge (R i) (cadd x y) (z i)) : ℝ) ≤
        h x + h y :=
  (aug_convex_iff ν H.isSolar s z H.homog).mp (H.aug_convex s z) x y

lemma restrict {μ : ι → ℝ} (hμ : 0 ≤ μ) (hle : μ ≤ ν) :
    GoodHeight μ R h :=
  { H with
    weights := hμ
    aug_convex := fun s z =>
      (aug_convex_iff μ H.isSolar s z H.homog).mpr fun _ _ =>
        sum_restrict hμ hle (fun _ _ => H.cadd_bound ..) }

lemma aug_support :
    ↑(reward ν R s z f x - pair x (hn (aug ν R h s z f)) : ℝ) ≤ h x := by
  have h := (H.aug_cost s z f).support x
  rwa [aug, WT.le_slide, neg_neg, ← WithTop.coe_add,
    add_comm, ← sub_eq_add_neg] at h

lemma hn_value : let p := hn (aug ν R h s z f)
    h p = ↑(reward ν R s z f p - size p ^ 2 : ℝ) := by
  intro p
  calc
    _ = _ := (aug_add_reward ν R h s z f p).symm
    _ = _ := by
      rw [show aug ν R h s z f p = _ from (H.aug_cost s z f).value,
        ← WithTop.coe_add, add_comm, ← sub_eq_add_neg]

lemma hn_bound : let p := hn (aug ν R h s z f)
    size p ^ 2 ≤ reward ν R s z f p := by
  intro p
  exact sub_nonneg.mp (WithTop.coe_nonneg.mp ((H.nonneg p).trans_eq (H.hn_value s z f)))

lemma hn_size :
    size (hn (aug ν R h s z f)) ≤ size f + ∑ i ∈ s, ν i * size (z i) := by
  have h := (H.hn_bound s z f).trans
    (abs_le.mp (abs_reward H.isSolar s z f _ H.weights)).2
  have hg : 0 ≤ size f + ∑ i ∈ s, ν i * size (z i) :=
    add_nonneg (size_nonneg _) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (H.weights _) (size_nonneg _))
  nlinarith

lemma hn_firm :
    let p := hn (aug ν R h s z f)
    let q := hn (aug ν R h s w g)
    dist p q ^ 2 ≤ reward ν R s z f p + reward ν R s w g q -
      reward ν R s z f q - reward ν R s w g p := by
  intro p q
  have h1 := WithTop.coe_le_coe.mp ((H.aug_support s z f q).trans_eq (H.hn_value s w g))
  have h2 := WithTop.coe_le_coe.mp ((H.aug_support s w g p).trans_eq (H.hn_value s z f))
  rw [pair_comm] at h1
  rw [dist_sq_eq]
  linarith

lemma hn_dist :
    dist (hn (aug ν R h s z f)) (hn (aug ν R h s w g)) ≤
      dist f g + ∑ i ∈ s, ν i * dist (z i) (w i) := by
  have h := (H.hn_firm s z w f g).trans
    (four_point_reward H.isSolar s z w f g _ _ H.weights)
  have hg : 0 ≤ dist f g + ∑ i ∈ s, ν i * dist (z i) (w i) :=
    add_nonneg dist_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (H.weights _) dist_nonneg)
  nlinarith

lemma reward_shift_left (t : ℝ) :
    reward ν R s z f (shift x t) = reward ν R s z f x +
      t * (len f + ∑ i ∈ s, ν i * len (z i)) := by
  simp only [reward, pair_shift_left, fun i => (H.solar i).charge_shift_left, mul_add,
    Finset.sum_add_distrib, mul_left_comm _ t, ← Finset.mul_sum]
  ring

lemma reward_shift_ref (t : ι → ℝ) (b : ℝ) :
    reward ν R s (fun i => shift (z i) (t i)) (shift f b) x =
      reward ν R s z f x + (b + ∑ i ∈ s, ν i * t i) * len x := by
  simp only [reward, pair_shift_right, fun i => (H.solar i).charge_shift_right, mul_add,
    Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

lemma aug_shift (t : ℝ) :
    aug ν R h s z f (shift x t) = aug ν R h s z f x +
      ↑(t * (-(len f + ∑ i ∈ s, ν i * len (z i))) : ℝ) := by
  rw [aug, aug, H.reward_shift_left, H.shift_eq, neg_add, WithTop.coe_add, mul_neg, add_assoc]

lemma hn_len :
    len (hn (aug ν R h s z f)) = len f + ∑ i ∈ s, ν i * len (z i) := by
  rw [← neg_neg (len f + _)]
  exact (H.aug_cost s z f).len_hn fun t => by
    rw [AR.anchor, H.aug_shift, (H.aug_cost ..).zero, zero_add]

lemma hn_shift (t : ι → ℝ) (b : ℝ) :
    hn (aug ν R h s (fun i => shift (z i) (t i)) (shift f b)) =
      shift (hn (aug ν R h s z f)) (b + ∑ i ∈ s, ν i * t i) := by
  apply (H.aug_cost ..).hn_eq
  · rw [aug, H.reward_shift_ref, H.reward_shift_left, H.shift_eq,
      H.hn_value s z f, ← WithTop.coe_add, WithTop.coe_le_coe, size_sq_shift, len_shift, H.hn_len]
    linarith
  · intro x
    rw [aug, WT.le_slide, neg_neg, H.reward_shift_ref, pair_shift_right, ← WithTop.coe_add,
      neg_add, add_add_add_comm, neg_add_cancel, add_zero, add_comm, ← sub_eq_add_neg]
    exact H.aug_support ..

lemma hn_zero : hn h = 0 :=
  H.coneCost.hn_eq (by simp [H.zero]) fun _ => by simpa using H.nonneg _

lemma hn_recover {a : ℝ} (hx : h x ≤ a) :
    let m := ∑ i ∈ s, ν i
    dist (hn (aug ν R h s (fun i => R i x) 0)) (dil m x) ^ 2 ≤ 2 * m * a := by
  intro m
  let z := fun i => R i x
  let p := hn (aug ν R h s z 0)
  change dist p _ ^ 2 ≤ _
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => H.weights _
  have h1 : size p ≤ m * size x := by
    simpa only [z, size_zero, zero_add, fun i => (H.solar i).size, ← Finset.sum_mul]
      using H.hn_size s z 0
  have h2 := WithTop.coe_le_coe.mp ((H.aug_support s z 0 x).trans hx)
  simp only [reward_zero_ref, z, fun i => (H.solar i).charge_self, ← Finset.sum_mul] at h2
  change m * size x ^ 2 - pair x p ≤ a at h2
  rw [dist_sq_eq, size_dil hm, pair_comm, pair_dil_left hm]
  linarith only [pow_le_pow_left₀ (size_nonneg _) h1 2, mul_le_mul_of_nonneg_left h2 hm]

/-- For clean x, HN exactly recovers scaled x from the solar images. -/
lemma hn_clean (hx : h x = 0) :
    hn (aug ν R h s (fun i => R i x) 0) = dil (∑ i ∈ s, ν i) x := by
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  simpa only [mul_zero, sq] using H.hn_recover s x (a := 0) hx.le

/-- Fee budget at a clean direction: by support, height pays for the sum
of the (nonnegative) charge excesses over pairing. -/
lemma fee (hy : h y = 0) :
    ↑(∑ i ∈ s, ν i * (charge (R i) x (R i y) - pair x y) : ℝ) ≤ h x := by
  have h := H.aug_support s (fun i => R i y) 0 x
  rw [H.hn_clean _ _ hy, reward_zero_ref, pair_dil_right (Finset.sum_nonneg
    fun _ _ => H.weights _)] at h
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

variable {x y}

lemma charge_clean (hx : h x = 0) (hy : h y = 0) {i} (hi : 0 < ν i) :
    charge (R i) x (R i y) = pair x y := by
  refine le_antisymm ?_ ((H.isSolar i).pair_le_charge ..)
  have g := WithTop.coe_le_coe.mp ((H.fee {i} x y hy).trans_eq
    (show h x = ↑(0 : ℝ) from hx))
  rw [Finset.sum_singleton] at g
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right g hi)

lemma dist_clean (hx : h x = 0) (hy : h y = 0) {i} (hi : 0 < ν i) :
    dist (R i x) (R i y) = dist x y := by
  refine le_antisymm ((H.isSolar i).dist_le ..) ?_
  have g := (H.isSolar i).four_point_charge x y (R i x) (R i y)
  rw [(H.isSolar i).charge_self, (H.isSolar i).charge_self, H.charge_clean hx hy hi,
    H.charge_clean hy hx hi, pair_comm y] at g
  nlinarith [dist_sq_eq x y, dist_nonneg (x := R i x) (y := R i y)]

lemma dil_clean (hx : h x = 0) (t : ℝ) : h (dil t x) = 0 := by
  rcases le_total 0 t with ht | ht
  · rw [H.homog ht, hx, mul_zero]
  · rw [dil_nonpos ht, H.zero]

lemma cadd_clean (hx : h x = 0) (hy : h y = 0) : h (cadd x y) = 0 :=
  le_antisymm ((H.cadd_le ..).trans (by rw [hx, hy, add_zero])) (H.nonneg _)

lemma isClosed_clean : IsClosed {x | h x = 0} := by
  have w x : h x ≤ 0 ↔ h x = 0 := ⟨fun hx => hx.antisymm (H.nonneg _), le_of_eq⟩
  simpa only [Set.preimage, Set.mem_Iic, w] using H.lsc.isClosed_preimage 0

end GoodHeight

end OAI.NumberTheory.HeckeWeil.AR
