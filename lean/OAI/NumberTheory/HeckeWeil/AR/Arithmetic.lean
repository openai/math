module

public import OAI.NumberTheory.HeckeWeil.AR.BTCost
public import OAI.NumberTheory.HeckeWeil.AR.Height

/-!
# Arithmetic costs and HN order

In the lattice setting, augmentations have decreasing differences
(variable / references). Together with their submodularity this implies
monotonicity of HN in the references.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

section
variable {X Y : Type*}

lemma rayPair_supermod [WBT X] (D : Tits X) (x y : X) :
    rayPair D x + rayPair D y ≤ rayPair D (x ⊓ y) + rayPair D (x ⊔ y) := by
  apply le_of_tendsto_of_tendsto
    ((tendsto_rayPair ..).add (tendsto_rayPair ..))
    ((tendsto_rayPair ..).add (tendsto_rayPair ..))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := dist_sq_sort (D t) (D t) x y
  rw [inf_idem, sup_idem] at h
  linarith

lemma IsSolar.charge_supermod [Cone X] [WBT Y] {R : X → Y} (hR : IsSolar R)
    (x : X) (z w : Y) :
    charge R x z + charge R x w ≤ charge R x (z ⊓ w) + charge R x (z ⊔ w) :=
  rayPair_supermod (hR.dir x) z w

lemma OrderedSolar.charge_mono_diff [BTCone X] [WBT Y] {R : X → Y} (hR : OrderedSolar R)
    {x y : X} {z w : Y} (hx : x ≤ y) (hz : z ≤ w) :
    charge R y z - charge R x z ≤ charge R y w - charge R x w := by
  apply le_of_tendsto_of_tendsto
    ((hR.tendsto_pair ..).sub (hR.tendsto_pair ..))
    ((hR.tendsto_pair ..).sub (hR.tendsto_pair ..))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (pair_mono_diff (hR.mono (dil_mono _ hx)) hz) ht.le

end

section
variable {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [WBTCone X] {Y : ι → Type*} [∀ i, Cat (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ)
    (s : Finset ι) (z : ∀ i, Y i)

/-- Sort-loss budget. -/
lemma aug_submod_iff :
    Submod (aug ν R h s z 0) ↔
    ∀ x y, h (x ⊓ y) + h (x ⊔ y) +
      ↑(∑ i ∈ s, ν i * (charge (R i) x (z i) + charge (R i) y (z i) -
        charge (R i) (x ⊓ y) (z i) - charge (R i) (x ⊔ y) (z i)) : ℝ) ≤
      h x + h y := by
  refine forall₂_congr fun x y => ?_
  simp only [aug_zero_ref, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [add_add_add_comm, add_add_add_comm (h x), ← WithTop.coe_add, ← WithTop.coe_add,
    WT.le_slide, add_assoc, ← WithTop.coe_add]
  ring_nf

lemma submod_aug_of_zero (f : X) (hz : Submod (aug ν R h s z 0)) :
    Submod (aug ν R h s z f) := by
  rw [aug_pair]
  exact hz.add (submod_neg_pair f)

end

namespace Arithmetic

variable {ι : Type*} {ν : ι → ℝ}
    {X : Type*} [BTCone X] {Y : ι → Type*} [∀ i, WBT (Y i)]
    {R : ∀ i, X → Y i} {h : X → WithTop ℝ}
    (H : Arithmetic ν R h)
    (s : Finset ι) (z w : ∀ i, Y i) (f g x y : X)
include H

lemma ordered (i) : OrderedSolar (R i) := ⟨H.solar i, H.mono i⟩

lemma restrict {μ : ι → ℝ} (hμ : 0 ≤ μ) (hle : μ ≤ ν) :
    Arithmetic μ R h :=
  ⟨H.toGoodHeight.restrict hμ hle, H.mono, fun _ z =>
    (aug_submod_iff ..).mpr fun x y => sum_restrict hμ hle
      (fun t _ => (aug_submod_iff ..).mp (H.aug_submod t z) x y)⟩

lemma aug_bt : BTCost (aug ν R h s z f) :=
  ⟨H.aug_cost .., submod_aug_of_zero _ _ _ _ _ _ (H.aug_submod s z),
    _, H.aug_shift s z f⟩

lemma btCost : BTCost h := by
  rw [← aug_empty ν R h 0]
  exact H.aug_bt ..

lemma submod : Submod h := H.btCost.submod

lemma sort_bound : h (x ⊓ y) + h (x ⊔ y) +
      ↑(∑ i ∈ s, ν i * (charge (R i) x (z i) + charge (R i) y (z i) -
        charge (R i) (x ⊓ y) (z i) - charge (R i) (x ⊔ y) (z i)) : ℝ) ≤
      h x + h y :=
  (aug_submod_iff ..).mp (H.aug_submod s z) x y

variable {z w f g x y}

lemma reward_mono_diff (hz : ∀ i ∈ s, z i ≤ w i) (hf : f ≤ g) (hx : x ≤ y) :
    reward ν R s z f y - reward ν R s z f x ≤ reward ν R s w g y - reward ν R s w g x := by
  unfold reward
  simp only [add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub]
  exact add_le_add (pair_mono_diff hx hf) (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left ((H.ordered i).charge_mono_diff hx (hz i hi)) (H.weights i))

lemma hn_mono (hz : ∀ i ∈ s, z i ≤ w i) (hf : f ≤ g) :
    hn (aug ν R h s z f) ≤ hn (aug ν R h s w g) := by
  apply (H.aug_cost ..).hn_le (H.aug_cost ..)
  intro x y
  have he := H.reward_mono_diff s hz hf (show y ≤ x ⊔ y from le_sup_right)
  have hg := (H.aug_bt s z f).submod x y
  rw [aug, aug, aug, aug, add_add_add_comm, add_add_add_comm (h x),
    ← WithTop.coe_add, ← WithTop.coe_add, WT.le_slide, add_assoc,
    ← WithTop.coe_add] at hg ⊢
  exact (add_le_add le_rfl (WithTop.coe_le_coe.mpr (by linarith))).trans hg

lemma hn_anchor (t : ι → ℝ) (b : ℝ) :
    hn (aug ν R h s (fun i => AR.anchor (t i)) (AR.anchor b)) =
      AR.anchor (b + ∑ i ∈ s, ν i * t i) := by
  simpa only [aug_zero ν H.isSolar, H.toGoodHeight.hn_zero, AR.anchor, Pi.zero_apply]
    using H.hn_shift s 0 0 t b

lemma hn_inCap {l u : ι → ℝ} {a b : ℝ}
    (hz : ∀ i ∈ s, InCap (l i) (u i) (z i)) (hf : InCap a b f) :
    InCap (a + ∑ i ∈ s, ν i * l i) (b + ∑ i ∈ s, ν i * u i) (hn (aug ν R h s z f)) :=
  ⟨(H.hn_anchor ..).ge.trans (H.hn_mono s (fun i hi => (hz i hi).1) hf.1),
    (H.hn_anchor s u b).symm.ge.trans' (H.hn_mono s (fun i hi => (hz i hi).2) hf.2)⟩

end Arithmetic

end OAI.NumberTheory.HeckeWeil.AR
