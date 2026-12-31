module

public import OAI.NumberTheory.Langlands.BLine.Line
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Topology and geometry of the affine line -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

theorem embedding : IsEmbedding (toFun (K := K)) :=
  ⟨⟨rfl⟩, toFun_injective⟩

@[fun_prop]
theorem continuous_eval (a : K) : Continuous (fun x : BLine K => x a) :=
  (continuous_apply a).comp embedding.continuous

theorem closedEmbedding : IsClosedEmbedding (toFun (K := K)) := by
  refine ⟨embedding, ?_⟩
  have e : range (toFun (K := K)) =
    {x | ∀ a, 0 ≤ x a} ∩
    ({x | ∀ a b, x a ≤ max (x b) (dist b a)} ∩ {x | ∀ a b, dist a b ≤ max (x a) (x b)}) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact ⟨y.nonneg,y.le_max,y.dist_le⟩,
        fun ⟨h,g,j⟩ => ⟨⟨x,h,g,j⟩,rfl⟩⟩
  rw [e]
  simp only [ofPred_forall]
  refine (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
    ((isClosed_iInter fun a => isClosed_iInter fun b => ?_).inter
      (isClosed_iInter fun a => isClosed_iInter fun b => ?_))
  · exact isClosed_le (continuous_apply a) ((continuous_apply b).max continuous_const)
  · exact isClosed_le continuous_const ((continuous_apply a).max (continuous_apply b))

instance : T2Space (BLine K) := embedding.t2Space

theorem compact_eval_le (a : K) (r : ℝ) : IsCompact {x : BLine K | x a ≤ r} := by
  have h : IsCompact (univ.pi (fun b => Icc 0 (max r (dist a b)))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply (closedEmbedding.isCompact_preimage h).of_isClosed_subset
    (isClosed_le (continuous_eval a) continuous_const)
  intro x hx b _
  exact ⟨x.nonneg _, (x.le_max b a).trans (max_le_max hx le_rfl)⟩

instance : WeaklyLocallyCompactSpace (BLine K) where
  exists_compact_mem_nhds x := by
    obtain ⟨r, hr⟩ := exists_gt (x 0)
    exact ⟨_, compact_eval_le 0 r, (continuous_eval 0).continuousAt (ge_mem_nhds hr)⟩

theorem tendsto_iff {α : Type*} {f : α → BLine K} {l : Filter α} {x} :
    Tendsto f l (𝓝 x) ↔ ∀ a, Tendsto (fun i => (f i) a) l (𝓝 (x a)) :=
  embedding.tendsto_nhds_iff.trans tendsto_pi_nhds

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → BLine K} :
    Continuous f ↔ ∀ a, Continuous (fun i => (f i) a) :=
  embedding.continuous_iff.trans continuous_pi_iff

variable {a b : K} {x : BLine K} {r s : ℝ}

theorem dist_of_lt (h : x a < x b) : dist a b = x b := by
  apply le_antisymm ((x.dist_le _ _).trans (max_le h.le le_rfl))
  exact (le_max_iff.mp (x.le_max _ _)).resolve_left h.not_ge

theorem dist_of_ne (h : x a ≠ x b) : dist a b = max (x a) (x b) := by
  rcases h.lt_or_gt with h | h
  · rw [max_eq_right h.le, dist_of_lt h]
  · rw [max_eq_left h.le, dist_comm, dist_of_lt h]

theorem eval_of_lt_dist (h : x a < dist a b) : x b = dist a b :=
  le_antisymm ((x.le_max _ _).trans (max_le h.le le_rfl))
    ((le_max_iff.mp (x.dist_le _ _)).resolve_left h.not_ge)

theorem eval_of_dist_lt (h : dist a b < x a) : x b = x a :=
  le_antisymm ((x.le_max _ _).trans (max_le le_rfl h.le))
    ((le_max_iff.mp (x.le_max _ _)).resolve_right (by rwa [dist_comm,not_le]))

def rad (x : BLine K) := ⨅ a, x a

theorem rad_nonneg (x : BLine K) : 0 ≤ x.rad :=
  le_ciInf x.nonneg

theorem rad_le (x : BLine K) (a : K) : x.rad ≤ x a :=
  ciInf_le ⟨0, forall_mem_range.mpr x.nonneg⟩ _

theorem exists_eval_lt (h : x.rad < r) : ∃ a, x a < r := by
  by_contra! h'
  exact h.not_ge (le_ciInf h')

@[simp] theorem expand_apply : x.expand r a = max (x a) r := rfl

theorem expand_left (h : r ≤ x.rad) : x.expand r = x :=
  ext fun _ => max_eq_left (h.trans (x.rad_le _))

@[simp] theorem expand_zero (x : BLine K) : x.expand 0 = x :=
  expand_left x.rad_nonneg

@[fun_prop]
theorem continuous_expand (x : BLine K) : Continuous x.expand :=
  continuous_iff.mpr fun _ => continuous_const.max continuous_id

variable [IsUltrametricDist K]

theorem expand_gauss (h : x a ≤ r) : x.expand r = gauss a r :=
  ext fun b => le_antisymm
    (max_le ((x.le_max b a).trans (max_le (h.trans (le_max_right _ _)) (le_max_left _ _)))
      (le_max_right _ _))
    (max_le ((x.dist_le a b).trans (max_le (h.trans (le_max_right _ _)) (le_max_left _ _)))
      (le_max_right _ _))

theorem eq_gauss (hr : r ≤ x.rad) (h : x a ≤ r) : x = gauss a r :=
  (expand_left hr).symm.trans (expand_gauss h)

theorem gauss_self (a : K) (hr : 0 ≤ r) : gauss a r a = r := by
  rw [gauss_apply, dist_self, max_eq_right hr]

theorem rad_gauss (a : K) (hr : 0 ≤ r) : (gauss a r).rad = r :=
  le_antisymm (((gauss a r).rad_le a).trans (gauss_self _ hr).le)
    (le_ciInf fun _ => le_max_right _ _)

theorem gauss_congr (h : dist a b ≤ r) : gauss a r = gauss b r :=
  expand_gauss (x := pt a) h

@[fun_prop]
theorem continuous_gauss (a : K) : Continuous (gauss a) :=
  continuous_expand (pt a)

theorem eq_pt_iff : x = pt a ↔ x a = 0 :=
  ⟨by rintro rfl; simp, fun h => (eq_gauss x.rad_nonneg h.le).trans (expand_zero _)⟩

theorem pt_injective : Function.Injective (pt (K := K)) :=
  fun _ _ h => dist_eq_zero.mp (eq_pt_iff.mp h)

@[fun_prop]
theorem continuous_pt : Continuous (pt (K := K)) :=
  continuous_iff.mpr fun _ => continuous_id.dist continuous_const

theorem tendsto_pt_cn (x : BLine K) : Tendsto pt x.cn (𝓝 x) :=
  tendsto_comap

theorem cn_pt (a : K) : (pt a).cn = 𝓝 a := by
  refine le_antisymm ?_ continuous_pt.continuousAt.le_comap
  suffices Tendsto id (pt a).cn (𝓝 a) by simpa
  rw [tendsto_iff_dist_tendsto_zero]
  simpa using tendsto_iff.mp (tendsto_pt_cn (pt a)) a

theorem isEmbedding_pt : IsEmbedding (pt (K := K)) :=
  ⟨isInducing_iff_nhds.mpr (fun _ => (cn_pt _).symm), pt_injective⟩

variable [IsAlgClosed K]

omit [IsUltrametricDist K] in
theorem exists_norm_between (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]
    (hr : 0 ≤ r) (h : r < s) : ∃ a : K, r < ‖a‖ ∧ ‖a‖ < s := by
  obtain ⟨t,ht,ht'⟩ := exists_between h
  have ht0 := hr.trans_lt ht
  obtain ⟨z,hz⟩ := NontriviallyNormedField.non_trivial (α := K)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖z‖ ((one_lt_div ht0).mpr ht')
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hz.not_ge (by simpa using hn.le))
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hn0
  rw [norm_pow] at hn hz
  have hx : 1 < ‖x‖ := lt_of_not_ge fun h => hz.not_ge (pow_le_one₀ (norm_nonneg _) h)
  have hx0 := zero_lt_one.trans hx
  have hxt : ‖x‖ < s / t := lt_of_not_ge fun h => hn.not_ge
    (pow_le_pow_left₀ (div_nonneg (ht0.trans ht').le ht0.le) h _)
  obtain ⟨m, hm₁, hm₂⟩ := exists_mem_Ico_zpow ht0 hx
  refine ⟨x ^ (m+1), ?_⟩
  rw [norm_zpow]
  refine ⟨ht.trans hm₂, ?_⟩
  rw [zpow_add₀ hx0.ne', zpow_one, mul_comm]
  exact (mul_le_mul_of_nonneg_left hm₁ hx0.le).trans_lt ((lt_div_iff₀ ht0).mp hxt)
omit [IsUltrametricDist K] in
theorem exists_eval_between (hx : x.rad ≤ r) (h : r < s) :
    ∃ a, r < x a ∧ x a < s := by
  obtain ⟨b,hb,hb'⟩ := exists_norm_between K (x.rad_nonneg.trans hx) h
  obtain ⟨c,hc⟩ := exists_eval_lt (hx.trans_lt hb)
  have e : dist c (c+b) = ‖b‖ := by simp [dist_eq_norm]
  exact ⟨c+b, by rw [eval_of_lt_dist (hc.trans_eq e.symm), e]; exact ⟨hb,hb'⟩⟩

instance (x : BLine K) : x.cn.NeBot := by
  obtain ⟨s, hs, hs'⟩ := exists_seq_strictAnti_tendsto x.rad
  choose a ha ha' using fun n => exists_eval_between (le_refl x.rad) (hs'.1 n)
  have haT : Tendsto (fun n => x (a n)) atTop (𝓝 x.rad) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs'.2
      (fun n => (ha n).le) (fun n => (ha' n).le)
  suffices Tendsto a atTop x.cn from this.neBot
  rw [cn, tendsto_comap_iff, tendsto_iff]
  intro b
  rcases (x.rad_le b).eq_or_lt with h | h
  · rw [←h]
    apply haT.congr
    intro n
    exact ((dist_comm (a n) b).trans (dist_of_lt (h.symm.trans_lt (ha n)))).symm
  · exact tendsto_const_nhds.congr'
      ((haT.eventually (gt_mem_nhds h)).mono fun n hn => (dist_of_lt hn).symm)

theorem denseRange_pt : DenseRange (pt (K := K)) :=
  fun x => isClosed_closure.mem_of_tendsto (tendsto_pt_cn x)
    (Eventually.of_forall fun z => subset_closure ⟨z,rfl⟩)
end OAI.NumberTheory.Langlands.BLine
