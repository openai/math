module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.MassImpl.Emission
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.NSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Nuclear
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol BSD.P3.Det BSD.P3.Jensen BSD.P3.Potential
open BSD.Bound Set Filter Metric MeasureTheory
open scoped ENNReal Topology

namespace BSD.P6.MassImpl

universe u₀

variable {P : Probe.{u₀}} [P.Saturated] {X Y : RList} {I : Type*}

namespace Ticket

private lemma toReal_aux {a : EReal} {b : ℝ} (hb : 0 ≤ b)
    (h : a.toENNReal ≤ ENNReal.ofReal b) :
    a.toReal ≤ b := by
  induction a <;> simp [hb] at h ⊢
  exact h

section
variable {A : Entire (Ban ℂ P)} {g : A ⟶ A} {K C : ℝ}

private lemma ld_upper (hg : NSeries (g - 𝟙 _)) {z : ℂ} (hk : 0 ≤ K)
    (h : ∀ t : ℝ, 0 ≤ t → ocost ((Entire.eval z).map g - 𝟙 _) (-t) ≤
      ENNReal.ofReal (K * Real.exp (t/4))) :
    (ld g z).toReal ≤ 1000 * K := by
  refine toReal_aux (by positivity) ((D_pos_le (hg.pivot_eval z)).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine mul_le_mul_right (massCost_le_iff.mpr (fun t ht => ?_)) _
  rw [zero_add, mul_comm, ← ENNReal.ofReal_mul hk]
  exact h t ht

private lemma far (hg : NSeries (g - 𝟙 _)) (hc : Bounds.{u₀,0} C) {z : ℂ} (hk : 0 ≤ K)
    (h : Decay (fun _ : Unit => g) z K) :
    ∃ w ∈ closedBall (z + 2) 1, ld g w ≠ ⊥ ∧ -(ld g w).toReal ≤ C*K := by
  obtain ⟨w,hw,ha⟩ := exists_le_setLAverage
    (measure_closedBall_pos volume (z + 2) zero_lt_one).ne'
    measure_closedBall_lt_top.ne (measurable_absSum (fun _ : Unit => hg)).aemeasurable
  have hav : (ld g w).abs ≤ ENNReal.ofReal (C*K) := by
    rw [absSum, tsum_fintype, Fintype.sum_unique, setLAverage_eq] at ha
    refine ha.trans ((ENNReal.div_le_of_le_mul' ?_))
    have h' := hc.sector (fun _ => hg) hk h (show 1 ≤ (2:ℝ) by norm_num)
    norm_num at h'
    refine h'.trans (le_mul_of_one_le_left' ?_)
    rw [Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul]
    exact_mod_cast (show (1:NNReal) ≤ NNReal.pi from NNReal.coe_le_coe.mp
      (show 1 ≤ Real.pi by linarith [Real.two_le_pi]))
  refine ⟨w,hw,(fun he => ?_), ?_⟩
  · simp [he] at hav
  · rw [abs_eq_add] at hav
    simpa using toReal_aux (mul_nonneg hc.pos.le hk) (le_add_self.trans hav)

private def margin (B : ℝ) := Real.log ((B+4)/(B+3))

private lemma margin_pos {B : ℝ} (hB : 0 ≤ B) : 0 < margin B :=
  Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))

private lemma analytic (hg : NSeries (g - 𝟙 _)) (hc : Bounds.{u₀,0} C)
    {c : ℂ} {B H : ℝ} (hk : 0 ≤ K) (hB : 0 ≤ B) (hH : 2 ≤ H)
    (hf : Decay (fun _ : Unit => g) (c + ↑(B*H)) K)
    (hu : ∀ z ∈ closedBall (c + ↑(B*H) + 2) ((B+4)*H+1), ∀ t : ℝ, 0 ≤ t →
      ocost ((Entire.eval z).map g - 𝟙 _) (-t) ≤ ENNReal.ofReal (K * Real.exp (t/4))) :
    (∃ w, ld g w ≠ ⊥) ∧ riesz (ld g) (closedBall c H) ≤
      ENNReal.ofReal (((1000+C)/margin B) * K) := by
  obtain ⟨w,hw,hfin,hlo⟩ := far hg hc hk hf
  refine ⟨⟨w,hfin⟩, ?_⟩
  have hs := hg.subharmonic
  have := hs.isLocallyFiniteMeasure ⟨w,hfin⟩
  have hh : 0 < H := by linarith
  have hi : 0 < (B+3)*H := by positivity
  have ho : 0 < (B+4)*H := by positivity
  have sub : H + dist c w ≤ (B+3)*H := by
    have h := dist_triangle w (c + ↑(B*H)+2) c
    rw [dist_eq_norm_sub (c + _ + _) c, add_assoc, add_sub_cancel_left] at h
    have h' := norm_add_le (↑(B*H) : ℂ) 2
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_ofNat] at h'
    rw [dist_comm]
    rw [mem_closedBall, add_assoc] at hw
    linarith
  refine (measure_mono (closedBall_subset_closedBall' sub)).trans ?_
  rw [← ofReal_measureReal (by exact measure_closedBall_lt_top.ne)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (margin_pos hB)]
  have he := (hs.increment_bounds hfin hi (show _ ≤ (B+4)*H by linarith)).1
  rw [mul_div_mul_right _ _ hh.ne'] at he
  refine he.trans ((sub_le_self _ (hs.increment_nonneg hfin hi)).trans ?_)
  rw [increment, sub_eq_add_neg, add_mul 1000]
  refine add_le_add ?_ hlo
  refine le_trans (integral_mono_ae (hs.leMean_circ hfin ho).integrable
    (integrable_const (1000*K)) ?_) (by simp)
  filter_upwards [ae_circ w ho.le] with z hz
  exact ld_upper hg hk (hu z ((dist_triangle z w _).trans
    (add_le_add (mem_sphere.mp hz).le hw)))

end

private lemma geometry_far {ξ w : ℂ} (hξ : 1 ≤ ξ.re)
    (hn : ‖ξ‖ ≤ 1000*ξ.re^2) {s : ℝ} (hs : 0 ≤ s)
    (hw : |w.im| ≤ w.re) :
    ξ + s + w ∈ span ∧ s ≤ (ξ + s + w).re ∧ ξ.re + ‖w‖ ≤ 2*(ξ + s + w).re := by
  have hr : 0 ≤ w.re := (abs_nonneg _).trans hw
  have h := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hr] at h
  simp only [span, _root_.Set.mem_ofPred, Complex.add_re, Complex.ofReal_re]
  refine ⟨⟨by linarith, (norm_add_le ..).trans ?_⟩, by linarith, by linarith⟩
  have h' := norm_add_le ξ (s:ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg hs] at h'
  nlinarith

private lemma geometry_near {ξ x z : ℂ} {B H : ℝ}
    (hB : 0 ≤ B) (hH : 2 ≤ H) (hb : B ≤ H)
    (hξ : 10*H ≤ ξ.re) (hn : ‖ξ‖ ≤ 1000*ξ.re^2)
    (hz : z ∈ closedBall (x + ξ + ↑(B*H) + 2) ((B+4)*H+1)) :
    z-x ∈ span ∧ ξ.re ≤ 2*(z-x).re := by
  have h : ‖(z-x) - (ξ + ↑(B*H) + 2)‖ ≤ (B+4)*H+1 := by
    rw [sub_sub, ← add_assoc, ← add_assoc, ← dist_eq_norm_sub]
    exact hz
  have he := ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h
  rw [Complex.sub_re, Complex.add_re, Complex.add_re,
    Complex.ofReal_re, Complex.re_ofNat] at he
  have hr : ξ.re ≤ 2*(z-x).re := by linarith
  refine ⟨⟨by linarith, ?_⟩, hr⟩
  have hh : 0 ≤ H := by linarith
  have h1 := norm_add_le ξ (↑(B*H) : ℂ)
  have h2 := norm_add_le (ξ + ↑(B*H)) 2
  have h3 := (norm_sub_norm_le ..).trans h
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  rw [Complex.norm_ofNat] at h2
  linarith only [h1,h2,h3,hn,hH,mul_le_mul_of_nonneg_right hb hh,
    mul_le_mul_of_nonneg_right hH hh, pow_le_pow_left₀ (by positivity) hξ 2,
    pow_le_pow_left₀ (by linarith) hr 2]

variable {W : I → Ban ℂ P} {f : ∀ i, RM (W i) X X}
  {x : I → ℂ} {u d T M : I → ℝ}

/-- General determinant mass bound on a disk about x+ξ. -/
lemma disk (h : Ticket f x u d T M) {R : Growth} (hR : ∀ s, 0 < R s)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ Q : Growth, ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : I) {H : ℝ} {ξ : ℂ},
      2 ≤ H → B ≤ H → T i ≤ B*H →
      10*H ≤ ξ.re → ‖ξ‖ ≤ 1000*ξ.re^2 →
      (∃ w, ld (𝟙 _ - (f i).operator) w ≠ ⊥) ∧
      riesz (ld (𝟙 _ - (f i).operator)) (closedBall (x i + ξ) H) ≤
        ENNReal.ofReal (Q |u i| / R (d i + ξ.re) + C * M i) := by
  obtain ⟨C,hC⟩ := bounds.{u₀,0}
  let L := (1000+C) / margin B
  have hL : 0 ≤ L := div_nonneg (add_nonneg (by norm_num) hC.pos.le) (margin_pos hB).le
  let S := R * (1 + Growth.id)^6
  have hs (s) : 0 < S s := by
    simp only [S, Growth.mul_apply, Growth.pow_apply, Growth.add_apply, Growth.one_apply]
    exact mul_pos (hR _) (by positivity)
  obtain ⟨Q,hQ⟩ := h.conjugate_price hs
  refine ⟨Growth.const L * Q,L,hL,fun i H ξ hH hb hT hξ hn => ?_⟩
  obtain ⟨g,hg,hl,hc⟩ := hQ i
  have hM := h.nonneg i
  have hd := h.d_nonneg i
  have hD := hR (d i + ξ.re)
  have hq : 0 ≤ Q |u i| / R (d i + ξ.re) := by positivity
  rw [← hl, Growth.mul_apply, Growth.const_apply, abs_of_nonneg hL, mul_div_assoc,
    ← mul_add]
  apply analytic hg hC (add_nonneg hq hM) hB hH
  · intro w hw t ht
    obtain ⟨ha,hb,he⟩ := geometry_far (by linarith) hn
      (mul_nonneg hB (show 0 ≤ H by linarith)) hw
    rw [jointCost, tsum_fintype, Fintype.sum_unique,
      add_assoc (x i), add_assoc (x i)]
    refine (hc _ ha t ht).trans ?_
    rw [_root_.ite_eq_left (hT.trans hb), add_zero]
    apply ENNReal.ofReal_le_ofReal
    rw [add_mul, add_div]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [div_mul_eq_mul_div, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    simp only [S, Growth.mul_apply, Growth.pow_apply, Growth.add_apply,
      Growth.one_apply, Growth.id_apply]
    exact mul_le_mul (R.mono (by linarith [norm_nonneg w]))
      (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (le_max_of_le_right (by linarith))) _) (by positivity) (by positivity)
  · intro z hz t ht
    obtain ⟨ha,he⟩ := geometry_near hB hH hb hξ hn hz
    specialize hc _ ha t ht
    rw [add_sub_cancel] at hc
    refine hc.trans ?_
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_left (by positivity) hD ?_
      simp only [S, Growth.mul_apply, Growth.pow_apply, Growth.add_apply, Growth.one_apply]
      exact (R.mono (add_le_add le_rfl he)).trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
    · split
      · exact zero_le
      · exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hM (Real.one_le_exp (by positivity)))

end Ticket
end BSD.P6.MassImpl

end OAI.NumberTheory.BirchSwinnertonDyer
