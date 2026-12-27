module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Wedge.Landing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AreaControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.NSeries
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol
open Potential _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter MeasureTheory Wedge
open scoped ENNReal Topology

open Real Set Metric

universe u v

variable {P : Probe.{u}} [P.Saturated] {ι : Type v}
  {X : ι → Entire (Ban ℂ P)} {f : ∀ i, X i ⟶ X i}

@[expose] def seriesCurve (f : ∀ i, X i ⟶ X i) (i : ι) (z : ℂ) :
    (X i).base ⟶ (X i).base := (Entire.eval z).map (f i)

lemma isCurve (hn : ∀ i, NSeries (f i - 𝟙 _)) :
    Curve (seriesCurve f) := by
  refine ⟨fun i z ↦ (hn i).pivot_eval z, fun i ↦ (hn i).subharmonic, fun i a ↦ ?_⟩
  have ht : Tame ((Entire.eval a).map (f i - 𝟙 _)) := by
    rw [Entire.eval_map, ← Formal.center_apply_zero _ _ 0]
    exact (((f i - 𝟙 _).isEntire).center a 0).tame 0
  have hp : NSeries ((f i - Entire.const ht) - 𝟙 _) := by
    rw [sub_right_comm]
    exact (hn i).sub (.const _ ((hn i).nuclear_eval _))
  convert hp.subharmonic using 1
  funext z
  simp [ld, pert, seriesCurve]

namespace Impl

variable [Countable ι]

private def g (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1+|r|) ^ (- (3:ℝ)))

private lemma gm : Measurable g := by unfold g; fun_prop

private lemma plane : (∫⁻ z : ℂ, g ‖z‖) < ∞ := by
  simpa [g] using
    (integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3) (by norm_num)).lintegral_lt_top

private lemma cap {x : ℝ} (hx : 0 < x) (K : ℝ) :
    Cap (fun t ↦ ENNReal.ofReal (7*K) * g t) x := by
  refine ⟨hx,gm.const_mul _,fun r hr t _ h ↦ ?_,?_⟩
  · have : 0 ≤ r := (by positivity : 0 ≤ x/2).trans hr
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal <|
      rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)) _
    gcongr
  · have h : (∫⁻ t, g t) < ∞ := by
      simpa [g] using
        (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by norm_num)).lintegral_lt_top
    unfold tail
    rw [lintegral_const_mul _ gm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((setLIntegral_le_lintegral _ _).trans_lt h)

private def A := 80 * 7 * (∫⁻ z : ℂ, g ‖z‖).toReal

private lemma An : 0 ≤ A := by unfold A; positivity

private lemma halfplane (hn : ∀ i, NSeries (f i - 𝟙 _))
    {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {z | 0 < z.re}) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ z : ℂ, 0 < z.re → ∀ t : ℝ, 0 ≤ t →
      jointCost f (φ z) t ≤ ENNReal.ofReal (K * exp (t/4) / (1+‖z‖)^3)) :
    (∫⁻ z in {z : ℂ | 0 < z.re}, absSum f (φ z)) ≤ ENNReal.ofReal (A*K) := by
  classical
  let s := Complex.re ⁻¹' Ioi 0
  let ψ := s.piecewise φ (fun _ ↦ 0)
  have hs : IsOpen s := isOpen_Ioi.preimage Complex.continuous_re
  have hm : Measurable ψ := hφ.continuousOn.measurable_piecewise
    continuousOn_const hs.measurableSet
  have e {z} (hz : z ∈ s) : ψ z = φ z := _root_.ite_eq_left hz
  have hf := isCurve hn
  let G z := 80 * (ENNReal.ofReal (7*K) * g ‖(z : ℂ)‖)
  have mg : Measurable G := ((gm.comp (by fun_prop)).const_mul _).const_mul _
  calc
    _ = ∫⁻ z in s, V (seriesCurve f) (ψ z) :=
      setLIntegral_congr_fun hs.measurableSet fun _ h ↦ by rw [e h]; rfl
    _ ≤ ∫⁻ z in s, G z := by
      have mv : Measurable (fun z ↦ V (seriesCurve f) (ψ z)) := hf.meas.comp hm
      rw [Curve.lintegral_vertical mv measurableSet_Ioi,
        Curve.lintegral_vertical mg measurableSet_Ioi]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 0 < x at hx
      unfold G
      rw [lintegral_const_mul' 80 _ (by norm_num)]
      refine hf.line hm (fun z hz ↦ ?_) (cap hx K) (fun z hz ↦ ?_)
      · exact (hφ z (hx.trans_le hz)).congr
          ((hs.eventually_mem (hx.trans_le hz)).mono fun _ ha ↦ (e ha).symm)
      · rw [e (hx.trans_le hz), g, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat, mul_assoc, ← ENNReal.ofReal_mul hK]
        refine weight_le fun t ht ↦ (h z (hx.trans_le hz) t ht).trans (le_of_eq ?_)
        rw [abs_norm, rpow_neg (by positivity), rpow_ofNat]
        congr 1
        ring
    _ ≤ ∫⁻ z, G z := setLIntegral_le_lintegral _ _
    _ = _ := by
      unfold G A
      rw [lintegral_const_mul' 80 _ (by norm_num),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 7)]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal plane.ne]
      norm_num
      ring

private lemma shape : Shape 2 (1/2) := shape_half (by norm_num) (by norm_num)

private def B := shape.areaC 6 * 7

private lemma Bp : 0 < B := mul_pos (shape.areaCp (by norm_num)) (by norm_num)

private lemma sector (hn : ∀ i, NSeries (f i - 𝟙 _))
    {x : ℂ} {K H : ℝ} (hK : 0 ≤ K) (h : Decay f x K) (hH : 1 ≤ H) :
    (∫⁻ z in closedBall (x + H) (H/2), absSum f z) ≤ ENNReal.ofReal (B*K) ∧
    avg (seriesCurve f) x (1/2) H ≤ ENNReal.ofReal (B*K) := by
  rw [show H/2 = 1/2*H by ring, B, mul_assoc]
  refine shape.area (isCurve hn) hH (by norm_num) (by norm_num) (by positivity)
    (fun z hz ha ↦ ?_)
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  refine weight_le fun t ht ↦ (h z (sector_two ha) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [rpow_neg (by positivity), rpow_ofNat, mul_right_comm, ← div_eq_mul_inv]
  have : 0 < ‖z‖ := (mul_pos shape.cp (by linarith)).trans_le hz
  gcongr
  linarith

private def D := Curve.diskC * (B + 7)

private lemma Dp : 0 < D := mul_pos Curve.diskCp (by have := Bp; positivity)

lemma bounds : ∃ C : ℝ, Bounds.{u,v} C := by
  let C := A + B + D
  have := An
  have := Bp
  have := Dp
  have := Curve.diskCp
  have ac : A ≤ C := by unfold C; linarith
  have bc : B ≤ C := by unfold C; linarith
  have dc : D ≤ C := by unfold C; linarith
  have cp := Bp.trans_le bc
  refine ⟨C, cp,
    fun hn _ hφ _ hK h ↦ (halfplane hn hφ hK h).trans
      (ENNReal.ofReal_le_ofReal (by gcongr)),
    fun hn _ _ _ hK h hH ↦ (sector hn hK h hH).1.trans
      (ENNReal.ofReal_le_ofReal (by gcongr)), ?_⟩
  intro P _ ι _ X f hn c K H M hK h hH hM hg
  have hH0 : 0 < H := by linarith
  have hx : dist (c+H) c = H := by simp [dist_eq_norm, abs_of_pos hH0]
  have hp := (isCurve hn).propagate ⟨shape.pos,shape.lt⟩ hH0 hx.le (M := 7 * ENNReal.ofReal M)
    (fun w hw ↦ weight_le (hg w (mem_closedBall.mpr (by linarith [mem_ball.mp hw]))))
  have he := hp.trans (show _ ≤ ENNReal.ofReal (C*(M+K)) from by
    refine (mul_le_mul_right (add_le_add (sector hn hK h hH).2 le_rfl) _).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_right dc (by positivity : 0 ≤ M+K))
    rw [D, mul_assoc]
    gcongr
    nlinarith)
  refine ⟨?_, le_trans le_add_self he⟩
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.div_le_iff (by positivity)
    ENNReal.ofReal_ne_top]
  exact le_trans le_self_add he

lemma conclusion (h : Sector f) : Global f := by
  obtain ⟨x, K, hK, hd⟩ := h.decay
  let u i := ld (f i)
  have hf := isCurve h.nuc
  obtain ⟨z, _, hz⟩ := hf.landing x shape.pos zero_lt_one
  have hx : ∃ z, Scalar.total u z < ∞ :=
    ⟨z,(hz.trans (sector h.nuc hK.le hd le_rfl).2).trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨p, hp⟩ := hf.pos_growth (weight_growth h.growth)
  have hu : Scalar.Good u := Scalar.good_of_growth h.subharmonic hp
  refine ⟨(hu.ae hx).mono (fun _ hh ↦ regular_iff.mpr hh),
    ⟨_, hu.subharmonic, fun _ ↦ Scalar.extended_ne_bot.trans regular_iff.symm,
      fun _ hz ↦ _root_.ite_eq_left (regular_iff.mp hz)⟩, ?_, hu.curvature hx⟩
  obtain ⟨g,hg⟩ := Scalar.integral_growth hu.sub hp hx
  refine Normalized.area_control (hu.locally_total hx).aestronglyMeasurable
    (fun _ => enorm_ennreal_toReal_le _) (q := g) ?_
    (K := B * K) (d := 4) (by norm_num) ?_
  · exact (eventually_ge_atTop 0).mono hg
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4*‖x‖)] with R hR hR'
    have hs : closedBall (R : ℂ) (R/4) ⊆ closedBall (x+R) (R/2) :=
      closedBall_subset_closedBall' (by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_right]
        linarith)
    exact (lintegral_mono_set hs).trans (sector h.nuc hK.le hd hR).1

end Impl
end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
