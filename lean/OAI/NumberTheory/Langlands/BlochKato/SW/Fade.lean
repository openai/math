module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Profile
import OAI.Analysis.Langlands.Age.Mask
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.Analysis.Langlands.Age.Convolve

/-!
# A tapered masked profile has a bounded spectral kernel
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test
open Analysis.Langlands.Age TimeGroup Set Multiplicative

namespace Fade

open Analysis.Langlands MeasureTheory.Langlands

def overlap (d w x : ℝ) := max (min w x - max 0 (x - (d-w))) 0

def taper (d w x : ℝ) := overlap d w x / w

lemma properties {d φ} (hd : 0 < d) (hp : 0 < φ) : Taper d φ (taper d (φ*d)) := by
  have h := mul_pos hp hd
  constructor
  · unfold taper overlap; fun_prop
  · intro x
    exact ⟨div_nonneg (le_max_right ..) h.le, (div_le_one h).mpr
      (max_le ((sub_le_self _ (le_max_left ..)).trans (min_le_left ..)) h.le)⟩
  · rintro x ⟨l,u⟩
    rw [taper,overlap,min_eq_left l,max_eq_left (sub_nonpos.mpr u),sub_zero,
      max_eq_left h.le, div_self h.ne']

lemma off {d w x} (hx : x ∉ Ico 0 d) : taper d w x = 0 := by
  rw [taper, overlap,max_eq_right,zero_div]
  by_cases h : 0 ≤ x
  · have u : d ≤ x := le_of_not_gt fun i => hx ⟨h,i⟩
    exact sub_nonpos.mpr ((min_le_left ..).trans
      (le_trans (by linarith : w ≤ x - (d - w)) (le_max_right ..)))
  · exact sub_nonpos.mpr ((min_le_right ..).trans
      ((le_of_not_ge h).trans (le_max_left ..)))

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] (C : Reel K)

def blank : Set C.base.G := C.paint ⁻¹' {1}

lemma clopen : IsClopen (blank C) :=
  (isClopen_discrete {1}).preimage C.paint.continuous

def vol : ℝ := (haarProb C.base.G).real (blank C)

lemma vol_pos : 0 < vol C := by
  refine ENNReal.toReal_pos ((clopen C).isOpen.measure_pos _ ?_).ne' (measure_ne_top _ _)
  exact ⟨1,map_one C.paint⟩

variable (w t : ℝ)

def web : Age C.base.G :=
  (box (1/2) 0 w).mask (clopen C)

def smooth : Age C.base.G :=
  (box (-1/2) (-t) 0).check.mask (clopen C)

lemma web_eq (z) : web C w z =
    if C.paint z.2 = 1 ∧ z.1.toAdd ∈ Ioc 0 w then 1 else 0 := by
  by_cases h : C.paint z.2 = 1 <;> simp [web,mask_apply,blank,h,box_apply]

lemma smooth_eq (z) : smooth C t z =
    if C.paint z.2 = 1 ∧ z.1.toAdd ∈ Ico 0 t then 1 else 0 := by
  by_cases h : C.paint z.2 = 1
  · simp [smooth,mask_apply,blank,h, check_apply,box_apply,u,and_comm, ← Real.exp_add]
    ring_nf
    simp
  · simp [smooth,mask_apply,blank,h]

lemma web_compact : (web C w).Compact := by
  refine ⟨|w|, fun z hz => ?_⟩
  rw [web_eq,ite_eq_right]
  rintro ⟨_,l,u⟩
  exact hz ⟨(by simp : - |w| ≤ 0).trans l.le,u.trans (le_abs_self _)⟩

lemma smooth_compact : (smooth C t).Compact := by
  refine ⟨|t|, fun z hz => ?_⟩
  rw [smooth_eq,ite_eq_right]
  rintro ⟨_,l,u⟩
  exact hz ⟨(by simp : - |t| ≤ 0).trans l,u.le.trans (le_abs_self _)⟩

lemma mask_interval (l r : ℝ) :
    let s := (toAdd ⁻¹' Ioc l r) ×ˢ blank C
    (∫ z, s.indicator (fun _ => (1:ℝ)) z ∂kappa C.base.G) =
      max (r-l) 0 * vol C := by
  intro s
  have hs : MeasurableSet s :=
    (measurableSet_Ioc.preimage preserving_toAdd.measurable).prod
      (clopen C).isOpen.measurableSet
  rw [integral_indicator hs,setIntegral_const,kappa]
  simp [Measure.real,s,preserving_toAdd.measure_preimage measurableSet_Ioc.nullMeasurableSet,
    Real.volume_Ioc,ENNReal.toReal_ofReal',vol]

variable (d : ℝ)

def loom : Age C.base.G :=
  (w * vol C)⁻¹ • (web C w).convolve (smooth C (d-w))

lemma loom_apply (z) : loom C w d z =
    if C.paint z.2 = 1 then taper d w z.1.toAdd else 0 := by
  rw [loom,Age.smul_apply,convolve_apply (web_compact ..) (smooth_compact ..)]
  split
  next h =>
    unfold taper overlap
    have finish (x : ℝ) : (w * vol C)⁻¹ * (x * vol C) = x / w := by
      rw [mul_inv, mul_assoc,mul_left_comm (vol C)⁻¹,
        inv_mul_cancel₀ (vol_pos C).ne', mul_one, inv_mul_eq_div]
    rw [← finish, ← mask_interval]
    congr 2
    funext y
    by_cases hy : C.paint y.2 = 1
    · simp [web_eq,smooth_eq,h,hy,indicator,blank]
      simp only [sub_lt_iff_lt_add]
      split_ifs <;> tauto
    · simp [web_eq,hy,blank]
  next h =>
    convert mul_zero _ using 1
    have : (fun y => web C w y * smooth C (d-w) (y⁻¹ * z)) = (fun _ => 0) := by
      funext y
      rw [web_eq]
      split
      next hy => simp [smooth_eq,hy.1,h]
      exact zero_mul _
    rw [this,integral_zero]

lemma test (r : Roll K) : (C.baseScore r).Test (loom C w d) :=
  ((C.baseScore_valid r).toSound.test_convolve (web_compact ..) (smooth_compact ..)).smul _

variable (b a : ℝ)

def dial : Age C.base.G :=
  let x := ((ofAdd b,1) : TimeGroup C.base.G)
  (a * rt x) • (loom C w d).left x

lemma dial_apply (z) : dial C w d b a z =
    if C.paint z.2 = 1 then a * taper d w (z.1.toAdd - b) else 0 := by
  dsimp only [dial]
  rw [Age.smul_apply,left_apply,mul_assoc,mul_inv_cancel_left₀ (rt_pos _).ne',loom_apply]
  simp [sub_eq_neg_add]

lemma dial_test (r : Roll K) : (C.baseScore r).Test (dial C w d b a) :=
  ((test C w d r).left (C.baseScore_valid r).toSound _).smul _

lemma fees (r : Roll K) : ∃ tax ≥ 1, ∀ b a, a ∈ Ioc 0 2 →
    ∀ z : TimeGroup C.base.G, 0 ≤ z.1.toAdd - b → |(C.baseScore r).K (dial C w d b a) z| ≤ rt z * tax := by
  obtain ⟨u,hu⟩ := (C.baseScore r).bounded_K (loom C w d)
  refine ⟨max 1 (2*u), le_max_left .., fun b a ha z hz => ?_⟩
  let x := ((ofAdd b,1) : TimeGroup C.base.G)
  have h := test C w d r
  have s := (C.baseScore_valid r).toSound
  dsimp only [dial]
  rw [(h.left s x).K_smul s,Pi.smul_apply,h.K_left s,smul_eq_mul,
    abs_mul,abs_of_pos (mul_pos ha.1 (rt_pos x)),mul_comm a,mul_assoc]
  have l : rt x ≤ rt z := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (sub_nonneg.mp hz) (by norm_num))
  exact mul_le_mul l ((mul_le_mul ha.2 (hu _) (abs_nonneg _) (by norm_num)).trans
    (le_max_right ..)) (mul_nonneg ha.1.le (abs_nonneg _)) (rt_pos _).le

lemma depth (e σ k) (z : Patch.rel.X C k) :
    let s := cell (taper d w) d e b a σ
    s.depth .rel z = s.h z.1.toAdd *
      (if C.paint (C.blur k z).2 = 1 then a * taper d w (e.pitch z.1.toAdd - b) else 0) := by
  intro s
  split
  next h =>
    by_cases l : e.pitch z.1.toAdd - b ∈ Ico 0 d
    · exact Seat.depth_of ⟨rfl,l,h⟩
    · rw [Seat.depth_off (fun i => l i.2.1), off l, mul_zero,mul_zero]
  next h => rw [Seat.depth_off (fun i : z ∈ s.life .rel => h i.2.2),mul_zero]

end Fade

open Fade in
public theorem profileLaw : ProfileLaw := by
  intro K _ _ _ C r d hd φ hf
  let w := φ*d
  obtain ⟨tax,pay,bill⟩ := fees C w d r
  have ht := le_trans zero_le_one pay
  refine ⟨tax,pay,_,properties hd hf.1, ?_⟩
  intro e b a σ ha
  have t := dial_test C w d b a r
  have h := (C.baseScore_valid r).toSound
  cases e
  · refine ⟨_,t.check h,fun k z => ?_,fun z _ hz => ?_⟩
    · change (dial C w d b a).check (C.blur k z) = _
      rw [check_apply,dial_apply,depth]
      simp only [Prod.snd_inv,map_inv,inv_eq_one]
      rfl
    · rw [abs_mul,abs_of_pos (rt_pos _), t.K_check h]
      refine le_trans (mul_le_mul_of_nonneg_left (bill b a ha _ hz.1) (rt_pos _).le) ?_
      rw [rt_inv, mul_inv_cancel_left₀ (rt_pos _).ne']
      exact le_mul_of_one_le_right ht (le_add_of_nonneg_right (u_pos _).le)
  · refine ⟨_,t,fun k z => ?_,fun z _ hz => ?_⟩
    · change dial C w d b a (C.blur k z) = _
      rw [dial_apply,depth]
      exact (one_mul _).symm
    · rw [abs_mul,abs_of_pos (rt_pos _)]
      refine le_trans (mul_le_mul_of_nonneg_left (bill b a ha _ hz.1) (rt_pos _).le) ?_
      rw [← mul_assoc,rt_mul_rt,mul_comm _ tax]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ht

end OAI.NumberTheory.Langlands.BlochKato.SW
