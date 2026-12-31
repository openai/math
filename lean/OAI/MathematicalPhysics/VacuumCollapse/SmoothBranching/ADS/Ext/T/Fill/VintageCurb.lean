module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Crossing a band

One-dimensional comparison principle over the zoom field for testing
level geometries (for instance the contour used to return to quiet in
ADS, `tprivate`). A sign on the derivative *in a band only* suffices.
We do not argue by first-hit times in the order topology: post-compose
with a cutoff, use mean values, narrow the band arbitrarily.

`antitone_curb`, `Curb.Band` and consequences below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter Set
variable [Zoom] {a b c d x y : K} {f : K → K}
namespace Curb
open scoped KArith

theorem eventually_posZ {ι : Type} {l : Filter ι} {g : ι → K} (h : LimZ l g x) (hx : 0 < x) :
    ∀ᶠ i in l, 0 < g i := by
  obtain ⟨q, hq⟩ := exists_low hx.ne'
  filter_upwards [h.high q] with i hi
  have ht := hi.abs_lt hq
  rw [abs_of_pos hx, abs_lt] at ht
  karith [ht.1]

theorem belowZ {ι : Type} {l : Filter ι} {g : ι → K} (h : LimZ l g x) (hx : x < b) :
    ∀ᶠ i in l, g i < b := (eventually_posZ ((LimZ.const b).sub h) (sub_pos.mpr hx)).mono (fun _ => sub_pos.mp)

theorem aboveZ {ι : Type} {l : Filter ι} {g : ι → K} (h : LimZ l g x) (hx : a < x) :
    ∀ᶠ i in l, a < g i := (eventually_posZ (h.sub (.const a)) (sub_pos.mpr hx)).mono (fun _ => sub_pos.mp)

theorem nearIccZ (hx : x ∈ Ioo a b) : NearZ x (Icc a b) :=
  ((aboveZ .id hx.1).and (belowZ .id hx.2)).mono fun _ h => ⟨h.1.le, h.2.le⟩

theorem nonneg_path (hf : Monotone f) (h : HasDifZ f x 1 d) : 0 ≤ d := by
  by_contra! hn
  obtain ⟨t, ht⟩ := (belowZ h.limZ hn).exists
  rw [smul_eq_mul, smul_eq_mul, mul_one] at ht
  apply ht.not_ge
  rcases le_total 0 t with hs | hs
  · exact mul_nonneg (inv_nonneg.mpr hs)
      (sub_nonneg.mpr (hf (le_add_of_nonneg_right hs)))
  · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs)
      (sub_nonpos.mpr (hf (add_le_of_nonpos_right hs)))

variable [IntegrationTheory]

theorem segment_upper {w : K} (h : a ≤ b) (hl : LiftsOn f (Icc a b))
    (hm : ∀ t ∈ Ioo a b, ∃ z ≤ w, HasDifZ f t 1 z) :
    f b - f a ≤ w * (b - a) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  choose! d hd hd' using hm
  obtain ⟨x, hx, e⟩ := mean_valueZ h hl hd'
  rw [e]
  exact mul_le_mul_of_nonneg_right (hd x hx) (sub_nonneg.mpr h.le)

variable [ArcTheory] [ElemTheory]

theorem barrier (hl : LiftsOn f (Icc a b)) (hab : a ≤ b)
    (hm : ∀ t ∈ Ioo a b, f t ∈ Ioo c d → ∃ z ≤ 0, HasDifZ f t 1 z)
    {p q : K} (hcp : c < p) (hpq : p < q) (hqd : q < d) (hfa : f a ≤ p) (hfb : q ≤ f b) : False := by
  let k := (q - p)⁻¹
  have hk : 0 ≤ k := inv_nonneg.mpr (sub_nonneg.mpr hpq.le)
  let g (x : K) := k * (f x - p)
  let F (x : K) := K.smoothTransition (g x)
  have bot (x : K) (hx : f x ≤ p) : F x = 0 := K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hx))
  have top (x : K) (hx : q ≤ f x) : F x = 1 := by
    apply K.smoothTransition.one_of_one_le
    calc
      1 = k * (q - p) := (inv_mul_cancel₀ (sub_pos.mpr hpq).ne').symm
      _ ≤ g x := mul_le_mul_of_nonneg_left (sub_le_sub_right hx _) hk
  have fl : LiftsOn F (Icc a b) :=
    ((LiftsOn.const k).mul (hl.sub (.const p))).smoothTransition
  suffices F b - F a ≤ 0 * (b - a) by
    rw [top b hfb, bot a hfa, sub_zero, zero_mul] at this
    exact not_le_of_gt zero_lt_one this
  apply segment_upper hab fl
  intro x hx
  have hc : LimZ (nhdsZ x) f (f x) := limZ_iff.mpr (hl.tendsto (nearIccZ hx))
  rcases lt_or_ge c (f x) with hx1 | hx1
  swap
  · exact ⟨0, le_rfl, (HasDifZ.const 0).congr
      ((belowZ hc (hx1.trans_lt hcp)).mono fun y hy => (bot y hy.le).symm)⟩
  rcases lt_or_ge (f x) d with hx2 | hx2
  swap
  · exact ⟨0, le_rfl, (HasDifZ.const 1).congr
      ((aboveZ hc (hqd.trans_le hx2)).mono fun y hy => (top y hy.le).symm)⟩
  obtain ⟨z, hz, df⟩ := hm x hx ⟨hx1, hx2⟩
  have dg : HasDifZ g x 1 (k * (z - 0)) := (df.sub (.const p)).const_smul k
  have ho : HolAt K.smoothTransition (g x) := ⟨_, hol_smoothTransition _⟩
  refine ⟨_, ?_, dg.comp ho⟩
  rw [ho.difZ_eq_smul, smul_eq_mul, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk hz)
    (nonneg_path K.smoothTransition.monotone (ho.hasDifZ _))

end Curb

/-- Comparison when passing a band; the clamped value is nonincreasing. -/
theorem antitone_curb [IntegrationTheory] [ArcTheory] [ElemTheory]
    (hl : LiftsOn f (Icc a b))
    (hm : ∀ t ∈ Ioo a b, f t ∈ Ioo c d → ∃ z ≤ 0, HasDifZ f t 1 z) :
    AntitoneOn (fun t => max c (min d (f t))) (Icc a b) := by
  intro x hx y hy h
  by_contra! hn
  obtain ⟨q, hq, hq'⟩ := exists_between hn
  obtain ⟨p, hp, hpq⟩ := exists_between hq
  obtain ⟨hcp, hu⟩ := max_lt_iff.mp hp
  have hgy : q < min d (f y) := (lt_max_iff.mp hq').resolve_left (hcp.trans hpq).not_gt
  obtain ⟨hqd, hfy⟩ := lt_min_iff.mp hgy
  have hfx : f x < p := (min_lt_iff.mp hu).resolve_left (hpq.trans hqd).not_gt
  exact Curb.barrier (hl.mono (Icc_subset_Icc hx.1 hy.2)) h
    (fun t ht => hm t (Ioo_subset_Ioo hx.1 hy.2 ht)) hcp hpq hqd hfx.le hfy.le

namespace Curb

/-- Quantitative band crossing with a derivative upper bound. -/
structure Band (a b c d w : K) (f : K → K) : Prop where
  lift : LiftsOn f (Icc a b)
  slope : ∀ t ∈ Ioo a b, f t ∈ Ioo c d → ∃ z ≤ w, HasDifZ f t 1 z
  nonpos : w ≤ 0

namespace Band

variable [IntegrationTheory] [ArcTheory] [ElemTheory]
  {w : K} (S : Band a b c d w f)
include S

theorem curb : AntitoneOn (fun t => max c (min d (f t))) (Icc a b) := by
  refine antitone_curb S.lift (fun t ht hg => ?_)
  obtain ⟨z, hz, hd⟩ := S.slope t ht hg
  exact ⟨z, hz.trans S.nonpos, hd⟩

theorem compare (hcd : c < d) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : x ≤ y)
    (lo : c < f y) (hi : f x < d) :
    f y - f x ≤ w * (y - x) := by
  apply segment_upper h (S.lift.mono (Icc_subset_Icc hx.1 hy.2))
  intro t ht
  have ht' := Ioo_subset_Ioo hx.1 hy.2 ht
  have he := Ioo_subset_Icc_self ht'
  apply S.slope t ht'
  have l := S.curb he hy ht.2.le
  have u := S.curb hx he ht.1.le
  have lower := lt_of_lt_of_le (lt_min hcd lo) ((le_max_right _ _).trans l)
  have higher := lt_of_le_of_lt ((le_max_right _ _).trans u)
    (max_lt hcd ((min_le_right _ _).trans_lt hi))
  exact ⟨((lt_max_iff.mp lower).resolve_left (lt_irrefl _)).trans_le (min_le_right _ _),
    (min_lt_iff.mp higher).resolve_left (lt_irrefl _)⟩

theorem compare_abs (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (fx : f x ∈ Ioo c d) (fy : f y ∈ Ioo c d) :
    -w * |y - x| ≤ |f y - f x| := by
  have hcd := fx.1.trans fx.2
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), neg_mul]
    exact (neg_le_neg (S.compare hcd hx hy h fy.1 fx.2)).trans (neg_le_abs _)
  · rw [abs_sub_comm y, abs_of_nonneg (sub_nonneg.mpr h), neg_mul, abs_sub_comm]
    exact (neg_le_neg (S.compare hcd hy hx h fx.1 fy.2)).trans (neg_le_abs _)

theorem lt_forward (hw : w < 0) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : x < y) (fx : f x ∈ Ioo c d) :
    f y < f x := by
  rcases lt_or_ge c (f y) with lo | lo
  · exact sub_neg.mp ((S.compare (fx.1.trans fx.2) hx hy h.le lo fx.2).trans_lt
      (mul_neg_of_neg_of_pos hw (sub_pos.mpr h)))
  · exact lo.trans_lt fx.1

theorem lt_backward (hw : w < 0) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : x < y) (fy : f y ∈ Ioo c d) :
    f y < f x := by
  rcases lt_or_ge (f x) d with hi | hi
  · exact sub_neg.mp ((S.compare (fy.1.trans fy.2) hx hy h.le fy.1 hi).trans_lt
      (mul_neg_of_neg_of_pos hw (sub_pos.mpr h)))
  · exact fy.2.trans_le hi

end Band
end Curb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill
