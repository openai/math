module

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import OAI.Analysis.Calculus.JointSpatial.Calculus

/-! # Inverse function theorem with a parameter

We do *not* assume differentiability in the parameter. From `SpatialContDiffOn` regularity
(spatial smoothness, with joint continuity of spatial derivatives) we get a
local family of inverses also of class `SpatialContDiffOn`. A version for an already
defined inverse on larger sets needs pointwise uniqueness but does not assume
continuity of the inverse.

* `Calculus.JointSpatial.InverseEstimate.of_close`: single map, quantitative estimate.
* `Calculus.JointSpatial.SpatialContDiffOn.exists_patch`: local bijectivity.
* `Calculus.JointSpatial.SpatialContDiffOn.inverse` and `Calculus.JointSpatial.SpatialContDiffOn.inverseOn`: regularity.
* `Calculus.JointSpatial.SpatialContDiffOn.exists_localInverse`: existence of a regular local inverse.
-/

open OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public section

namespace JointSpatial

open Set Metric Filter
open scoped Topology ContDiff NNReal

section Quantitative

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Quantitative inverse estimates with a single loss `K`. -/
structure InverseEstimate (f : E → F) (s : Set E) (K : ℝ) : Prop where
  lower : ∀ {x x'}, x ∈ s → x' ∈ s → ‖x - x'‖ ≤ K * ‖f x - f x'‖
  cover : ∀ {x y r}, closedBall x r ⊆ s → K * dist y (f x) ≤ r →
    y ∈ f '' closedBall x r

variable {f : E → F} {s : Set E} {K : ℝ}

lemma InverseEstimate.injOn (h : InverseEstimate f s K) : InjOn f s := by
  intro _ hx _ hx' he
  simpa [he, sub_eq_zero] using h.lower hx hx'

variable [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ F]

/-- It suffices that the derivatives, after fixed preconditioning, are close to I. -/
lemma InverseEstimate.of_close (hs : Convex ℝ s)
    (A : F →L[ℝ] E) (hi : Function.Injective A) (hn : 4 * ‖A‖ ≤ K)
    (hd : ∀ x ∈ s, ∃ D : E →L[ℝ] E, HasFDerivAt (A ∘ f) D x ∧ ‖D - 1‖ ≤ 3 / 4) :
    InverseEstimate f s K := by
  have ha : ApproximatesLinearOn (A ∘ f) (1 : E →L[ℝ] E) s (3 / 4) := by
    intro x hx x' hx'
    apply hs.norm_image_sub_le_of_norm_fderiv_le' _ _ hx' hx
    · intro z hz
      exact (hd z hz).choose_spec.1.differentiableAt
    · intro z hz
      obtain ⟨D, hD, hD'⟩ := hd z hz
      simpa [hD.fderiv]
  have hA (y y') : 4 * ‖A y - A y'‖ ≤ K * ‖y - y'‖ := by
    rw [← map_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (by norm_num)
  constructor
  · intro x x' hx hx'
    refine le_trans ?_ (hA _ _)
    have h := ha x hx x' hx'
    change ‖A (f x) - A (f x') - (x - x')‖ ≤ _ at h
    rw [norm_sub_rev] at h
    push_cast at h
    linarith [(norm_sub_norm_le _ _).trans h]
  · intro x y r hb hy
    rw [dist_eq_norm] at hy
    have hy' := (hA y (f x)).trans hy
    let e : (1 : E →L[ℝ] E).NonlinearRightInverse := ⟨id, 1, by simp, fun _ => rfl⟩
    have hr : 0 ≤ r := le_trans (by positivity) hy'
    have he := ha.surjOn_closedBall_of_nonlinearRightInverse e hr hb
    have hmem : A y ∈ (A ∘ f) '' closedBall x r := by
      apply he
      rw [mem_closedBall, dist_eq_norm, Function.comp_apply]
      simp only [e, NNReal.coe_one, inv_one]
      push_cast
      linarith
    obtain ⟨z, hz, he⟩ := hmem
    exact ⟨z, hz, hi he⟩

end Quantitative

variable {T E F : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {I : Set T} {U : Set E} {V : Set F}
  {f : T → E → F} {g : T → F → E} {k : ℕ∞ω}

local notation "Dx" => _root_.fderiv ℝ

lemma SpatialContDiffOn.exists_patch (hf : SpatialContDiffOn 1 f (I ×ˢ U))
    {t x} (ht : t ∈ I) (hx : U ∈ 𝓝 x) (hi : (Dx (f t) x).IsInvertible) :
    ∃ J ∈ 𝓝[I] t, J ⊆ I ∧ ∃ S ⊆ U, x ∈ S ∧ IsOpen S ∧
    ∃ V, f t x ∈ V ∧ IsOpen V ∧
      ∀ s ∈ J, InjOn (f s) S ∧ SurjOn (f s) S V ∧
        ∀ z ∈ S, (Dx (f s) z).IsInvertible := by
  have hx' := mem_of_mem_nhds hx
  obtain ⟨A, hA⟩ := hi
  let B : F →L[ℝ] E := A.symm
  let K := 4 * ‖B‖
  -- On a smaller product, the derivative condition holds uniformly.
  have hev : ∀ᶠ p in 𝓝[I] t ×ˢ 𝓝 x,
      (Dx (f p.1) p.2).IsInvertible ∧
      ‖B.comp (Dx (f p.1) p.2) - 1‖ ≤ 3 / 4 := by
    have hcont : Tendsto (fun p => Dx (f p.1) p.2) (𝓝[I] t ×ˢ 𝓝 x) (𝓝 (A : E →L[ℝ] F)) := by
      rw [hA]
      have h := (hf.continuousOn_fderiv le_rfl (t, x) ⟨ht, hx'⟩).tendsto
      rwa [nhdsWithin_prod_eq, nhdsWithin_eq_nhds.mpr hx] at h
    have hB : Continuous (fun d : E →L[ℝ] F => B.comp d) := continuous_const.clm_comp continuous_id
    have h := (hB.tendsto _).comp hcont
    rw [show B.comp (A : E →L[ℝ] F) = 1 from ContinuousLinearMap.ext
      (fun z => A.symm_apply_apply z)] at h
    filter_upwards [hcont A.nhds, h (closedBall_mem_nhds _ (show (0 : ℝ) < 3 / 4 by norm_num))]
      with p hp hp' using ⟨hp, mem_closedBall_iff_norm.mp hp'⟩
  obtain ⟨J, hJ, W, hW, hJW⟩ := mem_prod_iff.mp hev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hW hx)
  -- On a still smaller product, the target is reached.
  have hev' : ∀ᶠ p in 𝓝[I] t ×ˢ 𝓝 (f t x), K * dist p.2 (f p.1 x) ≤ r / 2 := by
    have htend : Tendsto (fun s => f s x) (𝓝[I] t) (𝓝 (f t x)) :=
      (hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun s hs => ⟨hs, hx'⟩)) t ht
    exact ((tendsto_snd.dist (htend.comp tendsto_fst)).const_mul K)
      (Iic_mem_nhds (by simpa using half_pos hr))
  obtain ⟨J', hJ', V, hV, hJV⟩ := mem_prod_iff.mp hev'
  refine ⟨(J ∩ J') ∩ I, inter_mem (inter_mem hJ hJ') self_mem_nhdsWithin, inter_subset_right,
    ball x r, fun _ hz => (hball hz).2, mem_ball_self hr, isOpen_ball,
    interior V, mem_interior_iff_mem_nhds.mpr hV, isOpen_interior, ?_⟩
  rintro s ⟨⟨hs, hs'⟩, hsI⟩
  have hd (z) (hz : z ∈ ball x r) := @hJW (s, z) ⟨hs, (hball hz).1⟩
  have he : InverseEstimate (f s) (ball x r) K :=
    .of_close (convex_ball ..) B A.symm.injective le_rfl (fun z hz =>
      ⟨_, B.hasFDerivAt.comp z (hf.diff le_rfl ⟨hsI, (hball hz).2⟩).hasFDerivAt, (hd z hz).2⟩)
  refine ⟨he.injOn, ?_, fun z hz => (hd z hz).1⟩
  intro y hy
  have hsml := closedBall_subset_ball (x := x) (half_lt_self hr)
  exact image_mono hsml (he.cover hsml (@hJV (s, y) ⟨hs', interior_subset hy⟩))

lemma SpatialContDiffOn.tendsto_inverse (hf : SpatialContDiffOn 1 f (I ×ˢ U))
    {t x} (ht : t ∈ I) (hx : U ∈ 𝓝 x) (hi : (Dx (f t) x).IsInvertible)
    {B : Type*} {l : Filter B} {p : B → T} {z : B → E} {y : B → F}
    (hp : Tendsto p l (𝓝[I] t)) (hy : Tendsto y l (𝓝 (f t x)))
    (hz : ∀ᶠ b in l, ∀ u ∈ U, f (p b) u = y b → u = z b) :
    Tendsto z l (𝓝 x) := by
  intro D hD
  obtain ⟨J, hJ, _, S, hS, _, _, V, hV, hVo, h⟩ :=
    (hf.mono (prod_mono .rfl inter_subset_left)).exists_patch ht (inter_mem hx hD) hi
  change ∀ᶠ b in l, z b ∈ D
  filter_upwards [hp hJ, hy (hVo.mem_nhds hV), hz] with b hb hy hz
  obtain ⟨u, hu, he⟩ := (h _ hb).2.1 hy
  exact (hz u (hS hu).1 he) ▸ (hS hu).2

lemma SpatialContDiffOn.inverse_of_continuousOn {D : Set (T × E)} {S : Set (T × F)}
    (hf : SpatialContDiffOn k f D) (hk : k ≤ ∞) (hS : ∀ t, IsOpen {y | (t, y) ∈ S})
    (hc : ContinuousOn (fun p => g p.1 p.2) S)
    (hm : MapsTo (fun p => (p.1, g p.1 p.2)) S D)
    (hfg : ∀ t y, (t, y) ∈ S → f t (g t y) = y)
    (hi : ∀ t y, (t, y) ∈ S → (Dx (f t) (g t y)).IsInvertible) :
    SpatialContDiffOn k g S := by
  have hd (hk₁ : 1 ≤ k) (t y) (hy : (t, y) ∈ S) :
      HasFDerivAt (g t) (Dx (f t) (g t y)).inverse y := by
    obtain ⟨A, hA⟩ := hi t y hy
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    have hny := (hS t).mem_nhds hy
    apply HasFDerivAt.of_local_left_inverse
    · exact (hc.comp (continuousOn_const.prodMk continuousOn_id)
        (show MapsTo (fun y => (t, y)) _ _ from fun _ hz => hz)).continuousAt hny
    · rw [hA]
      exact (hf.diff hk₁ (hm hy)).hasFDerivAt
    · filter_upwards [hny] with z hz using hfg t z hz
  have hind (n : ℕ) (hn : (n : ℕ∞ω) ≤ k) : SpatialContDiffOn n g S := by
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact (cxOn_zero_iff hS).mpr hc
    | succ n ih =>
      rw [Nat.cast_succ] at hn ⊢
      have hk₁ : 1 ≤ k := le_trans le_add_self hn
      refine (cxOn_succ_iff hS (by simp)).mpr
        ⟨hc, fun t y hy => (hd hk₁ t y hy).differentiableAt, ?_⟩
      have h := ((hf.fderiv hn).comp (ih (le_trans le_self_add hn)) hm).postcompAt _
        (fun t y hy => (hi t y hy).contDiffAt_map_inverse)
      apply h.congr
      intro t y hy
      filter_upwards [(hS t).mem_nhds hy] with z hz using (hd hk₁ t z hz).fderiv
  cases k using WithTop.recTopCoe with
  | top => simp at hk
  | coe k =>
    cases k using ENat.recTopCoe with
    | top => exact cxOn_infty_iff.mpr fun n => hind n (nat_le_infty n)
    | coe k => exact hind k le_rfl

lemma SpatialContDiffOn.inverseOn {S : Set (T × F)}
    (hf : SpatialContDiffOn k f (I ×ˢ U)) (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (hU : IsOpen U) (hS : ∀ t, IsOpen {y | (t, y) ∈ S})
    (hm : MapsTo (fun p => (p.1, g p.1 p.2)) S (I ×ˢ U))
    (hfg : ∀ t y, (t, y) ∈ S → f t (g t y) = y)
    (hi : ∀ t y, (t, y) ∈ S → (Dx (f t) (g t y)).IsInvertible)
    (huniq : ∀ t y, (t, y) ∈ S → ∀ x ∈ U, f t x = y → x = g t y) :
    SpatialContDiffOn k g S := by
  refine hf.inverse_of_continuousOn hk' hS ?_ hm hfg hi
  rintro ⟨t, y⟩ hy
  refine (hf.of_le hk).tendsto_inverse (hm hy).1 (hU.mem_nhds (hm hy).2)
    (hi t y hy) (p := Prod.fst) (y := Prod.snd) ?_ ?_ ?_
  · exact continuousWithinAt_fst.tendsto_nhdsWithin fun _ hz => (hm hz).1
  · rw [hfg t y hy]
    exact continuousWithinAt_snd
  · filter_upwards [self_mem_nhdsWithin] with p hp using huniq _ _ hp

lemma SpatialContDiffOn.inverse
    (hf : SpatialContDiffOn k f (I ×ˢ U)) (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (hU : IsOpen U) (hV : IsOpen V)
    (hfg : ∀ t ∈ I, ∀ y ∈ V, g t y ∈ U ∧ f t (g t y) = y)
    (hi : ∀ t ∈ I, ∀ y ∈ V, (Dx (f t) (g t y)).IsInvertible)
    (hinj : ∀ t ∈ I, InjOn (f t) U) :
    SpatialContDiffOn k g (I ×ˢ V) := by
  refine hf.inverseOn hk hk' hU ?_
    (fun _ hp => ⟨hp.1, (hfg _ hp.1 _ hp.2).1⟩)
    (fun t y hy => (hfg t hy.1 y hy.2).2)
    (fun t y hy => hi t hy.1 y hy.2)
    (fun t y hy _ hx h => hinj t hy.1 hx (hfg t hy.1 y hy.2).1
      (h.trans (hfg t hy.1 y hy.2).2.symm))
  intro t
  by_cases ht : t ∈ I <;> simp [ht, hV]

lemma SpatialContDiffOn.exists_localInverse
    (hf : SpatialContDiffOn k f (I ×ˢ U)) (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {t x} (ht : t ∈ I) (hx : U ∈ 𝓝 x) (hi : (Dx (f t) x).IsInvertible) :
    ∃ J ∈ 𝓝[I] t, J ⊆ I ∧ ∃ V, f t x ∈ V ∧ IsOpen V ∧
      ∃ g, SpatialContDiffOn k g (J ×ˢ V) ∧ g t (f t x) = x ∧
        ∀ s ∈ J, ∀ y ∈ V, g s y ∈ U ∧ f s (g s y) = y := by
  obtain ⟨J, hJ, hJI, S, hSU, hxS, hSo, V, hV, hVo, H⟩ :=
    (hf.of_le hk).exists_patch ht hx hi
  have ex : ∀ s ∈ J, ∀ y ∈ V, ∃ z ∈ S, f s z = y :=
    fun s hs _ hy => (H s hs).2.1 hy
  choose! g hg using ex
  have hc : SpatialContDiffOn k g (J ×ˢ V) :=
    (hf.mono (prod_mono hJI hSU)).inverse hk hk' hSo hVo hg
      (fun s hs y hy => (H s hs).2.2 _ (hg s hs y hy).1)
      (fun s hs => (H s hs).1)
  have ht' := mem_of_mem_nhdsWithin ht hJ
  refine ⟨J, hJ, hJI, V, hV, hVo, g, hc,
    (H t ht').1 (hg t ht' _ hV).1 hxS (hg t ht' _ hV).2, ?_⟩
  exact fun s hs y hy => ⟨hSU (hg s hs y hy).1, (hg s hs y hy).2⟩

end JointSpatial

end

end OAI.Analysis.Calculus
