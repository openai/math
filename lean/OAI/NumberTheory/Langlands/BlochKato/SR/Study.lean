module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Edges
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Looking down an admissible ultrafilter

Interior envelope limits, doubling and trace conservation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Filter Set
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Study (R : Spectrum ι) where
  I : Type
  U : Ultrafilter I
  K : ℝ
  hk : 0 < K
  claim : ℝ
  i : ℝ
  z : I → Shot R K
  adm : Admiss claim i (U : Filter I) z

namespace Study

variable {R : Spectrum ι} (S : Study R)

abbrev l : Filter S.I := S.U

def H (s : ℝ) := limUnder S.l fun n => (S.z n).H s
def V (r : ℝ) := limUnder S.l fun n => (S.z n).V r

variable [Nonempty ι]

def flip : Study R :=
  { S with z := fun n => (S.z n).flip, adm := S.adm.flip }

lemma flip_H : S.flip.H = S.V := by
  funext r
  exact congrArg (limUnder S.l) (funext fun n => (S.z n).flip_H r)

omit [Nonempty ι] in
lemma wide (s : ℝ) : ∀ᶠ n in S.l, -(S.z n).B ≤ s :=
  (S.adm.width.eventually (eventually_ge_atTop (-s))).mono fun _ h =>
    neg_le.mp h

omit [Nonempty ι] in
lemma compact {X : Type*} [TopologicalSpace X] {f : S.I → X} {s : Set X}
    (hc : IsCompact s) (h : ∀ᶠ n in S.l, f n ∈ s) :
    ∃ x ∈ s, Tendsto f S.l (𝓝 x) :=
  hc.ultrafilter_le_nhds (S.U.map f) (le_principal_iff.mpr h)

lemma rim_H :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, s < 0 →
      ∀ᶠ n in S.l, (S.z n).H s ∈ Icc 0 (C/rim (-s)) := by
  obtain ⟨C,hc,h⟩ := S.adm.edges S.hk.le
  refine ⟨C,hc,fun s hs => ?_⟩
  filter_upwards [h,S.wide (4*s)] with n edge wide
  constructor
  · exact (S.z n).H_nn (by linarith)
  · have pos := neg_pos.mpr hs
    rw [le_div_iff₀' (rim_pos pos)]
    simpa only [neg_neg] using (edge (-s) pos (by linarith)).1

variable {s t : ℝ}

lemma h_limit (hs : s < 0) : Tendsto (fun n => (S.z n).H s) S.l (𝓝 (S.H s)) := by
  obtain ⟨_,_,g⟩ := S.rim_H
  obtain ⟨x,_,hx⟩ := S.compact isCompact_Icc (g _ hs)
  rwa [H,hx.limUnder_eq]

lemma mono_h : MonotoneOn S.H (Iio 0) :=
  fun _ hs _ ht le => le_of_tendsto_of_tendsto' (S.h_limit hs) (S.h_limit ht)
    fun n => (S.z n).mono_H le

lemma nn_h (hs : s < 0) : 0 ≤ S.H s :=
  ge_of_tendsto (S.h_limit hs) ((S.wide s).mono fun n => (S.z n).H_nn)

lemma convex_h : ConvexOn ℝ (Iio 0) S.H := by
  have cv : Convex ℝ (Iio (0:ℝ)) := convex_Iio (0:ℝ)
  refine ⟨cv,fun x hx y hy a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (S.h_limit (cv hx hy ha hb hab))
    (((S.h_limit hx).const_smul a).add ((S.h_limit hy).const_smul b))
    fun n => (S.z n).convex_H.2 (mem_univ _) (mem_univ _) ha hb hab

lemma cont_h (hs : s < 0) : ContinuousAt S.H s :=
  (S.convex_h.continuousOn isOpen_Iio).continuousAt (Iio_mem_nhds hs)

lemma left_h : Tendsto S.H atBot (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := S.rim_H
  have grow : Tendsto (fun s => rim (-s)) atBot atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_neg_atBot_atTop (G := ℝ)).atTop_div_const (by norm_num : (0:ℝ)<64))
    filter_upwards [eventually_le_atBot (-1)] with s hs
    have pos : 0 < -s := by linarith
    rw [rim,div_le_div_iff₀ (by norm_num) (by positivity)]
    calc
      _ ≤ -s * (2*(-s))^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) pos.le
      _ = _ := by ring
  apply squeeze_zero' _ _ (grow.const_div_atTop C)
  · exact (eventually_lt_atBot 0).mono fun _ => S.nn_h
  · filter_upwards [eventually_lt_atBot 0] with s hs
    exact (isClosed_Icc.mem_of_tendsto (S.h_limit hs) (h s hs)).2

private lemma left_rat {b} (hs : s < 0) (hb : b < S.H s) :
    ∃ t : ℚ, (t:ℝ) < s ∧ b < S.H t := by
  obtain ⟨u,v,⟨hu,hv⟩,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (S.cont_h hs (Ioi_mem_nhds hb))
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hu
  exact ⟨t,ht',g ⟨ht,ht'.trans hv⟩⟩

private lemma right_rat {b} (hs : s < 0) (hb : S.H s < b) :
    ∃ t : ℚ, s < (t:ℝ) ∧ (t:ℝ) < 0 ∧ S.H t < b := by
  obtain ⟨u,v,⟨hu,hv⟩,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (S.cont_h hs (Iio_mem_nhds hb))
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (lt_min hv hs)
  obtain ⟨tv,tz⟩ := lt_min_iff.mp ht'
  exact ⟨t,ht,tz,g ⟨hu.trans ht,tv⟩⟩

private lemma slide' {l : Filter S.I}
    (rat : ∀ t : ℚ, (t:ℝ) < 0 → Tendsto (fun n => (S.z n).H t) l (𝓝 (S.H t)))
    {x : S.I → ℝ} (hs : s < 0) (hx : Tendsto x l (𝓝 s)) :
    Tendsto (fun n => (S.z n).H (x n)) l (𝓝 (S.H s)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨t,ht,hb'⟩ := S.left_rat hs hb
    filter_upwards [(rat t (ht.trans hs)).eventually (lt_mem_nhds hb'),
      hx.eventually (le_mem_nhds ht)] with n hu le
    exact hu.trans_le ((S.z n).mono_H le)
  · intro b hb
    obtain ⟨t,ht,hz,hb'⟩ := S.right_rat hs hb
    filter_upwards [(rat t hz).eventually (gt_mem_nhds hb'),
      hx.eventually (ge_mem_nhds ht)] with n hu le
    exact ((S.z n).mono_H le).trans_lt hu

lemma h_slide {x : S.I → ℝ} (hs : s < 0) (hx : Tendsto x S.l (𝓝 s)) :
    Tendsto (fun n => (S.z n).H (x n)) S.l (𝓝 (S.H s)) :=
  S.slide' (fun _ => S.h_limit) hs hx

omit [Nonempty ι] in
lemma theta_band (hs : s < 0) (t : ℝ) :
    ∃ c, ∀ᶠ n in S.l, ThetaBand (S.z n).B c t s := by
  refine ⟨max 1 ((-s)^8)⁻¹, ?_⟩
  filter_upwards [S.wide t] with n ht
  refine .of_weight ht hs.le (le_max_left ..) ?_
  have pos : 0 < -s := by linarith
  calc
    _ = ((-s)^8)⁻¹ * (-s)^8 := (inv_mul_cancel₀ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

lemma double_slide {x : S.I → ℝ} (hs : s < 0) (hx : Tendsto x S.l (𝓝 s)) :
    Tendsto (fun n => (S.z n).double (x n)) S.l (𝓝 (S.H s)) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => ?_, fun b hb =>
    ((S.h_slide hs hx).eventually (gt_mem_nhds hb)).mono fun n =>
      lt_of_le_of_lt ((S.z n).double_le _)⟩
  obtain ⟨q,hq,hq'⟩ := S.left_rat hs hb
  obtain ⟨t,qt,ts⟩ := exists_between hq
  obtain ⟨c,band⟩ := S.theta_band (ts.trans hs) q
  have low : ∀ᶠ n in S.l, b < (S.z n).H q - (c * (S.z n).doubling)/(t-q) := by
    apply ((S.h_limit (hq.trans hs)).sub
      ((S.adm.doubling.const_mul c).div_const (t-q))).eventually
    simp only [mul_zero,zero_div,sub_zero]
    exact lt_mem_nhds hq'
  filter_upwards [low,band,hx.eventually (le_mem_nhds ts)] with n hn bd ge
  obtain ⟨v,hv,fee⟩ := bd.low qt.le (S.z n).continuous_DH (S.z n).DH_nn
  have paid := (le_div_iff₀' (sub_pos.mpr qt)).mpr
    (fee.trans (mul_le_mul_of_nonneg_left (S.z n).arθ_DH bd.nn))
  rw [(S.z n).DH_eq] at paid
  linarith only [hn, paid, (S.z n).mono_H hv.1,
    (S.z n).mono_double (hv.2.trans ge)]

lemma dh_slide {x : S.I → ℝ} (hs : s < 0) (hx : Tendsto x S.l (𝓝 s)) :
    Tendsto (fun n => (S.z n).DH (x n)) S.l (𝓝 0) := by
  simp_rw [Shot.DH_eq]
  simpa using (S.h_slide hs hx).sub (S.double_slide hs hx)

lemma cont_v (hs : s < 0) : ContinuousAt S.V s := S.flip_H ▸ S.flip.cont_h hs
lemma nn_v (hs : s < 0) : 0 ≤ S.V s := S.flip_H ▸ S.flip.nn_h hs
lemma left_v : Tendsto S.V atBot (𝓝 0) := S.flip_H ▸ S.flip.left_h

lemma v_slide {x : S.I → ℝ} (hs : s < 0) (hx : Tendsto x S.l (𝓝 s)) :
    Tendsto (fun n => (S.z n).V (x n)) S.l (𝓝 (S.V s)) := by
  simp_rw [Shot.V_eq]
  rw [← S.flip_H]
  exact S.flip.h_slide hs hx

lemma dv_slide {x : S.I → ℝ} (hs : s < 0) (hx : Tendsto x S.l (𝓝 s)) :
    Tendsto (fun n => (S.z n).DV (x n)) S.l (𝓝 0) := by
  simp_rw [Shot.DV_eq]
  exact S.flip.dh_slide hs hx

private lemma integrand_bound :
    ∃ C : ℝ, ∀ᶠ n in S.l, ∀ t ∈ Icc (-1) 0, ‖-(8*t^7) * (S.z n).H t‖ ≤ C := by
  obtain ⟨C,hc,h⟩ := S.adm.edges S.hk.le
  refine ⟨512*C,?_⟩
  filter_upwards [h,S.wide (-4)] with n hn wide
  rintro t ⟨lo,hi⟩
  rcases hi.eq_or_lt with eq|lt
  · simp [eq,hc]
  have pos : 0 < -t := by linarith
  have off := (hn _ pos (by linarith)).1
  rw [neg_neg, rim, div_mul_eq_mul_div,
    div_le_iff₀ (show 0 < (1+ -t)^6 by positivity)] at off
  rw [Real.norm_eq_abs,show -(8*t^7) = 8*(-t)^7 by ring]
  have nn := (S.z n).H_nn (by linarith : -(S.z n).B ≤ t)
  rw [abs_of_nonneg (by positivity)]
  have up : (1+ -t)^6 ≤ (2:ℝ)^6 := pow_le_pow_left₀ (by positivity) (by linarith) _
  linear_combination 8 * off + 8*C * up

private lemma tendsto_tip {I : Type} {f : I → ℝ → ℝ} {l : Filter I} {g : ℝ → ℝ}
    (ct : ∀ n, Continuous (f n)) {C : ℝ}
    (h : ∀ᶠ n in l, ∀ t ∈ Icc (-1) 0, ‖-(8*t^7) * f n t‖ ≤ C)
    (tend : ∀ t, t < 0 → Tendsto (fun n => f n t) l (𝓝 (g t)))
    (lift : ∀ L : Filter I,
      (∀ t : ℚ, (t:ℝ) < 0 → Tendsto (fun n => f n t) L (𝓝 (g t))) →
      ∀ t, t < 0 → Tendsto (fun n => f n t) L (𝓝 (g t))) :
    Tendsto (fun n => tip (f n)) l (𝓝 (tip g)) := by
  -- Factor through a countably generated filter, preserving
  -- convergence at negative rationals and the uniform bound.
  let B := {n | ∀ t ∈ Icc (-1) 0, ‖-(8*t^7) * f n t‖ ≤ C}
  let L := 𝓟 B ⊓ ⨅ t : {t : ℚ // (t:ℝ) < 0},
    comap (fun n => f n (t:ℚ)) (𝓝 (g (t:ℚ)))
  have le : l ≤ L :=
    le_inf (le_principal_iff.mpr h) (le_iInf fun t =>
      map_le_iff_le_comap.mp (tend _ t.2))
  have rat : ∀ t : ℚ, (t:ℝ) < 0 → Tendsto (fun n => f n t) L (𝓝 (g t)) :=
    fun t ht => map_le_iff_le_comap.mpr (le_trans inf_le_right (iInf_le (fun x : {x : ℚ // (x:ℝ) < 0} =>
      comap (fun n => f n (x:ℚ)) (𝓝 (g (x:ℚ)))) ⟨t,ht⟩))
  refine Tendsto.mono_left ?_ le
  unfold tip
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun n =>
      (((continuous_const.mul (continuous_id'.pow 7)).neg).mul
        (ct n)).aestronglyMeasurable
  · have : ∀ᶠ n in L, n ∈ B := le_principal_iff.mp inf_le_left
    filter_upwards [this] with n hn
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    exact Eventually.of_forall fun t ht => hn t ⟨ht.1.le,ht.2⟩
  · exact intervalIntegrable_const
  · rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    refine Eventually.of_forall fun t ht => ?_
    rcases ht.2.eq_or_lt with eq|lt
    · simpa [eq] using (tendsto_const_nhds (x := (0:ℝ)) (f := L))
    · exact (lift L rat _ lt).const_mul _

lemma tip_H : Tendsto (fun n => tip (S.z n).H) S.l (𝓝 (tip S.H)) := by
  obtain ⟨C,h⟩ := S.integrand_bound
  exact tendsto_tip (fun n => (S.z n).continuous_H) h (fun _ => S.h_limit)
    fun _ rat _ ht => S.slide' rat ht tendsto_const_nhds

lemma tip_V : Tendsto (fun n => tip (S.z n).V) S.l (𝓝 (tip S.V)) := by
  rw [← S.flip_H]
  simp_rw [Shot.V_eq]
  exact S.flip.tip_H

lemma trace : S.i = 2 * (tip S.H + tip S.V) := by
  refine tendsto_nhds_unique S.adm.trace ?_
  simp_rw [Shot.trace_eq]
  exact (S.tip_H.add S.tip_V).const_mul _

end Study
end OAI.NumberTheory.Langlands.BlochKato.SR
