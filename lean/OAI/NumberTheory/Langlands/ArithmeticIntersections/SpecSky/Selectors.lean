module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.RealGrid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SkyBasic
import OAI.Analysis.Langlands.FourierBasic
import OAI.Analysis.Langlands.AngularFourierInversion
import OAI.Analysis.Langlands.LaplaceConvolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Selectors via smooth long windows
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate



namespace SpecSky

open Analysis.Langlands

open Multiplicative
open scoped Frobenius Topology ContDiff ComplexOrder Classical

private structure Window where
  u : ℕ → ℝ → ℂ
  smooth (n) : ContDiff ℝ ∞ (u n)
  compact (n) : HasCompactSupport (u n)
  nonneg (n) : 0 ≤ u n
  limit (t) : Tendsto (fun n ↦ angFT (u n) t) atTop (𝓝 (if t=0 then 1 else 0))
  envelope : ∃ v : ℝ → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
    ∀ n t, ‖angFT (u n) t‖ ≤ ‖angFT v t‖

private lemma window : Nonempty Window := by
  obtain ⟨b,bd,bk,bn,_,bm⟩ := smooth_prob (U := Set.univ) univ_mem
  let v := fun x ↦ (b x:ℂ)
  have vd : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp bd
  have vk : HasCompactSupport v := bk.comp_left (by simp : ((0:ℝ):ℂ) = 0)
  have vi : Integrable v := vd.continuous.integrable_of_hasCompactSupport vk
  have vn (x) : 0 ≤ v x := by unfold v; exact_mod_cast (show 0 ≤ b x from bn x)
  let r (n : ℕ) : ℝ := n+1
  have rp (n) : 0 < r n := by dsimp [r]; positivity
  let w n := fun x ↦ (((r n)⁻¹:ℝ):ℂ) * v ((r n)⁻¹ * x)
  have wn (n x) : 0 ≤ w n x :=
    mul_nonneg (by exact_mod_cast (inv_pos.mpr (rp n)).le) (vn _)
  have wk (n) : HasCompactSupport (w n) :=
    (vk.comp_homeomorph (Homeomorph.mulLeft₀ _ (inv_ne_zero (rp n).ne'))).mul_left
  have wi (n) : Integrable (w n) :=
    (continuous_const.mul (vd.continuous.comp (continuous_const.mul continuous_id))
      ).integrable_of_hasCompactSupport (wk _)
  let u n := convolution (w n) v (ContinuousLinearMap.mul ℝ ℂ) volume
  have hu (n t) : angFT (u n) t = angFT v (t*r n) * angFT v t := by
    refine (angFT_mul_convolution (wi n) vi t).trans ?_
    unfold w
    rw [angFT_const_mul, angFT_comp_mul_left (inv_ne_zero (rp n).ne')]
    rw [abs_of_pos (inv_pos.mpr (rp n)), div_inv_eq_mul, inv_inv]
    simp [(rp n).ne']
  refine ⟨u, fun n ↦ vk.contDiff_convolution_right _ (wi n).locallyIntegrable vd,
    fun n ↦ (wk n).convolution _ vk, ?_, ?_, v,vd,vk,?_⟩
  · intro n x
    exact integral_nonneg fun _ ↦ mul_nonneg (wn n _) (vn _)
  · intro t
    simp_rw [hu]
    by_cases h : t=0
    · simp [h,v,integral_complex_ofReal,bm]
    have ht : Tendsto (fun n ↦ t*r n) atTop (cocompact ℝ) := by
      have hr : Tendsto r atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have ht : Tendsto (t * ·) (cocompact ℝ) (cocompact ℝ) :=
        (Homeomorph.mulLeft₀ t h).map_cocompact.le
      exact ht.comp (hr.mono_right atTop_le_cocompact)
    simpa [h, comp_def] using ((tendsto_angFT v).comp ht).mul_const (angFT v t)
  · intro n t
    rw [hu, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ((norm_angFT_le _ _).trans ?_)
    simp [v, show ∀ x, |b x| = b x from fun x ↦ abs_of_nonneg (bn x), bm]

private def modulated (v : ℝ → ℂ) (t : ℝ) (x : ℝ) :=
  timeChar (-t) (ofAdd x) * v x

private lemma modulated_smooth {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (t) :
    ContDiff ℝ ∞ (modulated v t) := by
  unfold modulated
  simp only [timeChar_apply, toAdd_ofAdd]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.mul hv

private lemma modulated_compact {v : ℝ → ℂ} (hv : HasCompactSupport v) (t) :
    HasCompactSupport (modulated v t) := hv.mul_left

private lemma modulated_ft (v) (t x) :
    angFT (modulated v t) x = angFT v (x - t) :=
  angFT_exp_smul v (-t) x

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable [T2Space G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}

private def Builds (s : SpecSky E S h) (v : ℕ → TimeGroup G → ℂ) (a : Grid G) :=
  (∀ n, Fine (v n)) ∧ s.Melts atTop (fun n ↦ hat (v n)) a

private lemma builds_add {v w : ℕ → TimeGroup G → ℂ} {a b} (hv : Builds s v a) (hw : Builds s w b) :
    Builds s (v+w) (a+b) := by
  refine ⟨fun n ↦ (hv.1 n).add (hw.1 n), ?_⟩
  simp only [Pi.add_apply, hat_add (hv.1 _).signal (hw.1 _).signal]
  exact hv.2.add hw.2

omit [T2Space G] in
private lemma builds_zero : Builds s 0 0 := by
  refine ⟨fun _ ↦ Fine.zero,?_⟩
  simpa using s.fast_zero.melts

private def beam (W : Window) (t) (X : UDual G) (A) (n) :=
  sep (modulated (W.u n) t) (X.poly A)

private lemma builds_beam (W : Window) (t) (X : UDual G) (A) {a : Grid G}
    (ha : ∀ p, s.wt p ≠ 0 →
      (if p.2 = t then p.1.fourier (X.poly A) else 0) = a p) :
    Builds s (beam W t X A) a := by
  refine ⟨fun n ↦ Fine.poly (modulated_smooth (W.smooth n) _)
    (modulated_compact (W.compact n) _) _ _, ?_⟩
  obtain ⟨v,vd,vk,he⟩ := W.envelope
  have i (n) : Integrable (modulated (W.u n) t) :=
    (modulated_smooth (W.smooth n) _).continuous.integrable_of_hasCompactSupport
      (modulated_compact (W.compact n) _)
  have vi : Integrable (modulated v t) :=
    (modulated_smooth vd _).continuous.integrable_of_hasCompactSupport
      (modulated_compact vk _)
  refine ⟨?_,_,((Fine.poly (modulated_smooth vd t)
    (modulated_compact vk _) X A).fast s).fades, ?_⟩
  · rintro ⟨Y,u⟩ hw
    simp only [beam, hat_sep (i _), modulated_ft]
    rw [← ha _ hw]
    simpa [ite_smul, sub_eq_zero] using (W.limit (u-t)).smul
      (tendsto_const_nhds (x := Y.fourier (X.poly A)))
  · filter_upwards with n
    rintro ⟨Y,u⟩
    rw [beam, hat_sep (i _), hat_sep vi, modulated_ft, modulated_ft,
      norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (he n _) (norm_nonneg _)

private def band (W : Window) (a : Grid G) (p : StarIndex G) :=
  beam W p.2 p.1 (a p)

private lemma builds_band (W : Window) (a : Grid G) (T : Finset (StarIndex G)) :
    Builds s (∑ p ∈ T, band W a p) (fun p ↦ if p ∈ T then a p else 0) := by
  induction T using Finset.induction_on with
  | empty => simp; exact builds_zero
  | @insert p T hp ih =>
    rw [Finset.sum_insert hp]
    have he : (fun q ↦ if q ∈ insert p T then a q else 0) =
        (fun q ↦ if q=p then a q else 0) + (fun q ↦ if q ∈ T then a q else 0) := by
      funext q
      by_cases h : q=p
      · subst q; simp [hp]
      · simp [h]
    rw [he]
    refine builds_add (builds_beam _ _ _ _ ?_) ih
    rcases p with ⟨X,t⟩
    rintro ⟨Y,u⟩ _
    by_cases h : Y=X
    · subst Y
      by_cases k : u=t
      · subst u
        simp [UDual.fourier_poly]
      · simp [k]
    · simp [h, UDual.fourier_poly_ne _ h]

private lemma builds_cushion (W : Window) (c : ℂ) :
    Builds s (fun n z ↦ W.u n z.1.toAdd * c) 0 := by
  have he : (fun n (z : TimeGroup G) ↦ W.u n z.1.toAdd * c) =
      beam W 0 1 (c • 1) := by
    funext n z
    rw [beam, sep, modulated, UDual.poly_smul]
    simp [UDual.poly_one_apply]
  rw [he]
  refine builds_beam _ _ _ _ ?_
  rintro ⟨X,t⟩ hw
  by_cases ht : t=0
  · subst t
    by_cases h : X=1
    · subst X
      exfalso
      apply hw
      have hz : spectralMeasure S 1 1 {0} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr s.scalar.gap)
          Measure.measure_compl_support
      simp [wt, M_one, Measure.real, hz]
    · simp [UDual.fourier_poly_ne _ h]
  · simp [ht]

private lemma achieves {v} {a} (hv : Builds s v a)
    (hp : ∀ n z, 0 ≤ v n z) : s.Achievable a := by
  let f (n) : Profile G :=
    ⟨_, (hv.1 n).signal.map Complex.continuous_re (by simp), fun z ↦ (hp n z).1⟩
  have he (n) : color (f n) = v n := by
    funext z
    rw [color_apply]
    exact Complex.ext rfl (hp n z).2
  refine ⟨f, fun n ↦ ?_, ?_⟩
  · rw [Bright, he]; exact hv.1 n
  · change s.Melts _ (fun n ↦ hat (color (f n))) _
    simpa only [he] using hv.2

public lemma selects (s : SpecSky E S h) : s.Selects := by
  intro a T hr ha hT
  obtain ⟨W⟩ := window
  let C := ∑ p ∈ T, ‖p.1.poly (a p)‖
  have h := builds_add (s := s) (builds_band W a T) (builds_cushion W (C:ℂ))
  have he : (fun p ↦ if p ∈ T then a p else 0) = a := by
    funext p; by_cases hp : p ∈ T
    · simp [hp]
    · simp [hp, ha p hp]
  rw [add_zero, he] at h
  refine achieves h fun n z ↦ ?_
  let b (p : StarIndex G) := timeChar (-p.2) z.1 * p.1.poly (a p) z.2
  have hc : conj (∑ p ∈ T, b p) = ∑ p ∈ T, b p := by
    rw [map_sum]
    refine Finset.sum_nbij' mate mate (fun p ↦ (hT p).mpr) (fun p ↦ (hT p).mpr)
      (by simp) (by simp) (fun p _ ↦ ?_)
    simp [b, hr p, show (mate p).2 = -p.2 by rfl]
  have hn : ‖∑ p ∈ T, b p‖ ≤ C := by
    refine norm_sum_le_of_le _ fun p _ ↦ ?_
    simpa [b] using (p.1.poly (a p)).norm_coe_le_norm z.2
  have hp : 0 ≤ (∑ p ∈ T, b p) + (C:ℂ) := by
    have hh := congrArg Complex.im hc
    have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hn)
    rw [Complex.conj_im] at hh
    rw [Complex.nonneg_iff]
    constructor
    · rw [Complex.add_re, Complex.ofReal_re]; linarith
    · rw [Complex.add_im, Complex.ofReal_im]; linarith
  simpa [Finset.sum_apply, band, beam, sep, modulated, b,
    mul_comm _ (W.u _ _), mul_assoc, ← Finset.mul_sum, mul_add] using
      mul_nonneg (W.nonneg n z.1.toAdd) hp

public theorem exact_energy [SecondCountableTopology G] (s : SpecSky E S h) : s.Exact :=
  s.selects.exact

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
