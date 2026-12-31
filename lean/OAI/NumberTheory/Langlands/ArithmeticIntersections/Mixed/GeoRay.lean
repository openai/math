module

import OAI.NumberTheory.Langlands.BTIntervalCompleteness
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.BLine.Convex
import OAI.NumberTheory.Langlands.Study.StudyWittBasic
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.PrismGeo
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Visible streams are geodesics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Langlands

open Langlands.BTMetric Arith Langlands.BLine Set _root_.Filter Topology

section

/-- Wedge criterion for a geodesic via harmonic tests. -/
private theorem interp_test
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [BT.Flat X]
    (f : ℝ → X)
    (bd : ∃ x y, ∀ t ∈ Icc (0:ℝ) 1, x ≤ f t ∧ f t ≤ y)
    (rk_test : ∀ (p : BLine K) u, HarmAt p u → extend u p ∈ Icc (0:ℝ) 1 →
      HarmAt p (fun z => rk (f (u z))))
    (gap_test : ∀ (p : BLine K) u, HarmAt p u → extend u p ∈ Icc (0:ℝ) 1 →
      ∀ (a b : ℝ) y, WPSHAt p (fun z => gap (shift (f (u z)) (a + b * u z)) y))
    {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    f t = interp (f 0) (f 1) t := by

  obtain ⟨lo,hi,h⟩ := bd
  have test (g : ℝ → ℝ) (hb : ∃ C, ∀ z ∈ Icc (0:ℝ) 1, g z ≤ C)
      (hk : ∀ (x : BLine K) u, HarmAt x u → extend u x ∈ Icc (0:ℝ) 1 → WPSHAt x (g ∘ u)) :
      g t ≤ (1-t) * g 0 + t * g 1 := by
    simpa using (convexOn_of_wpsh (convex_Icc ..) hb hk).2 (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) (sub_nonneg.mpr ht') ht (sub_add_cancel ..)
  apply eq_of_le_of_rk_ge
  · apply (BT.isGLB_interp _ _ ht ht').2
    rintro _ ⟨s, rfl⟩
    let y := shift (f 0) (t*s) ⊔ shift (f 1) (t*s-s)
    let g r := gap (shift (f r) (t*s + -s*r)) y
    have h₀ : g 0 = 0 := gap_eq_zero.mpr (by simpa using show shift (f 0) (t*s) ≤ y from le_sup_left)
    have h₁ : g 1 = 0 := gap_eq_zero.mpr (by rw [mul_one, ← sub_eq_add_neg]; exact le_sup_right)
    have h₂ : g t = gap (f t) y := by dsimp [g]; rw [show t*s + -s*t = 0 by ring, shift_zero]
    have hb : ∃ C, ∀ z ∈ Icc (0:ℝ) 1, g z ≤ C := by
      obtain ⟨M,hM⟩ := ((@isCompact_Icc ℝ _ _ _ 0 1).image
        (show Continuous (fun r => t*s + -s*r) by fun_prop)).bddAbove
      exact ⟨gap (shift hi M) y, fun z hz =>
        gap_mono_left (shift_mono (h _ hz).2 (hM (mem_image_of_mem _ hz))) y⟩
    have ht := test g hb (fun _ _ ha hb => gap_test _ _ ha hb _ _ _)
    rw [h₂, h₀, h₁, mul_zero, mul_zero, add_zero] at ht
    exact gap_eq_zero.mp (le_antisymm ht (gap_nonneg ..))
  · rw [BT.rk_interp _ _ ht ht']
    have ht := test (fun t => -rk (f t)) ⟨-rk lo, fun _ hz => neg_le_neg (rk_mono (h _ hz).1)⟩
      (fun _ _ ha hb => (rk_test _ _ ha hb).neg.wpshAt)
    rwa [mul_neg, mul_neg, ← neg_add, neg_le_neg_iff] at ht

private theorem ray_test
    (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [BT.Flat X]
    (f : ℝ → X)
    (bd : ∀ t, 0 ≤ t → f 0 ≤ f t ∧ f t ≤ shift (f 0) t)
    (test : ∀ (p : BLine K) u, HarmAt p u → 0 < extend u p →
      HarmAt p (fun z => rk (f (u z))) ∧
      ∀ a, HarmAt p a → ∀ y, WPSHAt p (fun z => gap (shift (f (u z)) (a z)) y)) :
    IsGeoRay f := by
  have := BT.cat X
  have seg {s t r} (hs : 0 < s) (ht : s < t) (hr : r ∈ Icc s t) :
      f r = interp (f s) (f t) ((r-s)/(t-s)) := by
    let g u := s + (t-s)*u
    have hc := sub_pos.mpr ht
    have hg {p : BLine K} {u} (hu : HarmAt p u) (hx : extend u p ∈ Icc (0:ℝ) 1) :
        HarmAt p (fun z => g (u z)) ∧ 0 < extend (fun z => g (u z)) p := by
      refine ⟨(harmAt_const _).add (hu.const_mul _), ?_⟩
      dsimp [g]
      rw [(harmAt_const _).extend_add (hu.const_mul _), extend_const, hu.extend_const_mul]
      exact add_pos_of_pos_of_nonneg hs (mul_nonneg hc.le hx.1)
    have e : g ((r-s)/(t-s)) = r := by dsimp [g]; rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel]
    have z := interp_test K (f ∘ g)
      ⟨f 0, shift (f 0) t, fun u hu => by
        have h : 0 ≤ g u := add_nonneg hs.le (mul_nonneg hc.le hu.1)
        refine ⟨(bd _ h).1, (bd _ h).2.trans (shift_mono_right _ ?_)⟩
        dsimp [g]
        linarith only [mul_le_mul_of_nonneg_left hu.2 hc.le]⟩
      (fun _ _ hu hx => (test _ _ (hg hu hx).1 (hg hu hx).2).1)
      (fun _ _ hu hx _ _ _ => (test _ _ (hg hu hx).1 (hg hu hx).2).2 _
        ((harmAt_const _).add (hu.const_mul _)) _)
      (div_nonneg (sub_nonneg.mpr hr.1) hc.le)
      ((div_le_one hc).mpr (sub_le_sub_right hr.2 _))
    rw [Function.comp_apply, e] at z
    simpa [g] using z
  have i : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    have hi : Tendsto (fun x => √(BT.mass X) * |x|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using i.abs.const_mul (√(BT.mass X))
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hi
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← dist_shift_self (f 0), dist_comm (shift _ _)]
    exact dist_le_of_mem_Icc (bd t (le_of_lt ht)) ⟨le_rfl, le_shift _ (le_of_lt ht)⟩
  intro s t hs ht
  obtain ⟨H,hH⟩ := exists_gt (max 1 (max s t))
  have h₁ := (le_max_left ..).trans_lt hH
  have hp := zero_lt_one.trans h₁
  have e {r} (hr : 0 ≤ r) (hr' : r ≤ H) : f r = interp (f 0) (f H) (r/H) := by
    rcases hr.eq_or_lt with h|h
    · simp [← h]
    have hu := (i.const_sub r).div (i.const_sub H) (by simpa using hp.ne')
    rw [sub_zero, sub_zero] at hu
    apply tendsto_nhds_unique _ (hf.interp tendsto_const_nhds hu)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, i.eventually (gt_mem_nhds h)] with t ht ht'
    exact seg ht (ht'.trans_le hr') ⟨ht'.le,hr'⟩
  obtain ⟨hs',ht'⟩ := max_le_iff.mp ((le_max_right ..).trans hH.le)
  rw [e hs hs', e ht ht', e zero_le_one h₁.le,
    dist_interp_interp _ _ (by positivity) ((div_le_one hp).mpr hs') (by positivity)
      ((div_le_one hp).mpr ht'),
    dist_interp_left _ _ (by positivity) ((div_le_one hp).mpr h₁.le),
    ← sub_div, abs_div, abs_of_pos hp]
  ring

end

variable [LMS.RevalueAPI.{0}] {p : Nat.Primes}

namespace Stream

variable {R : Arith} {v : R.Place} {X : R.Bundle}

variable (s : Stream p v X) (e : v.Eval) (hx : 0 < X.rank)

theorem act_zero (y : AinfC p) : s.act e hx y 0 = 0 := by simp [act]

theorem act_nonneg (y : AinfC p) {t} (ht : 0 ≤ t) : 0 ≤ s.act e hx y t := by
  rw [act, ← e.pt_zero]
  exact e.pt_mono (s.nonneg y ht)

theorem act_upper (y : AinfC p) (t) : s.act e hx y t ≤ shift 0 t := by
  rw [act, ← e.pt_scalarLat]
  exact e.pt_mono (s.upper y t)

theorem display_zero (y : AinfC p) : s.display e hx y 0 = 0 := by ext; exact s.act_zero ..

variable {s e hx} [BT.AptAPI.{0}]

theorem act_ray
    (hS : ∃ S : Study (Tilt p (Cp p)), S.Domain univ)
    {m} (h : ∀ a, s.Visible e hx a m)
    (j : ∀ ⦃S U⦄, Study.Domain S U → Jensen.On e.system U (m S U))
    {y} (hy : IsRoot y) :
    IsGeoRay (s.act e hx y) := by
  have := BTMetric.rankCC (e.system (X.row hx))
  apply ray_test (Tilt p (Cp p))
  · intro t ht
    rw [s.act_zero]
    exact ⟨s.act_nonneg _ _ y ht, s.act_upper ..⟩
  intro z u hu hx
  obtain ⟨S,hS⟩ := hS
  obtain ⟨δ,hd,hy⟩ := hy
  obtain ⟨H,hH⟩ := exists_gt (extend u z)
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp
    (hu.eventually.and (hu.continuousAt.eventually (Ioo_mem_nhds hx hH)))
  have hdU := hS.mono ho (subset_univ U)
  let a : Scope := ⟨δ, hd, H, hx.trans hH, ∅⟩
  let c : Cue p := ⟨fun _ => y, u⟩
  have hc : c.Good S U a := by
    refine ⟨Study.wRegOn_const _, fun _ hz => (hU hz).1, fun _ => hy, ?_⟩
    intro z hz
    show u z ∈ Icc 0 H
    rw [← (hU hz).1.extend_pt]
    exact Ioo_subset_Icc_self (hU hz).2
  have hm := h a hdU hc
  exact ⟨(j hdU).rank hm z hz, fun b hb => (j hdU).test hz (.shift hb (.var hm))⟩

theorem display_ray
    (hS : ∃ S : Study (Tilt p (Cp p)), S.Domain univ)
    {m} (h : ∀ a, s.Visible e hx a m)
    (j : ∀ ⦃S U⦄, Study.Domain S U → Jensen.On e.system U (m S U))
    {y} (hy : IsRoot y) :
    IsGeoRay (s.display e hx y) :=
  (act_ray hS h j hy).weight _

end Stream

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
