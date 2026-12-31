module

public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Lift
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Dependence

/-! # Regularization of Sobolev solutions

Building on `SobolevSolution.Lift`:

* Regularization for the unforced equation: `solLift_apply`, and
  `smooth_short` (`SmoothShort`) for short-time estimates uniform
  on L² ∩ L⁸ balls. Also a variant in L⁴, `flux_short`.
* For solutions ending in a positive drift-free interval, the
  corresponding regularization (`coe_solLiftD`), with holomorphic
  dependence on the original inputs (`holo_solLiftD`).
* Compatibility (`compatible`) of unforced evolutions in
  different Sobolev spaces, and a continuation criterion
  (`continue_of_speed`).
-/

open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open NormEstimates VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.AnalyticTranslation
open OAI.MathematicalPhysics.NavierStokes.BoundedMild

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory Filter Topology

namespace SobolevSolution
open scoped FastNormed FastVector FastLp FastSob ENNReal Real

open Smoothing

variable {𝕜 : Type} [RCLike 𝕜] {w v : Weight}
variable {a b B T ν c r s t : ℝ} {R : Reach a b}
variable {f g : HartleySpace w (V 3 𝕜)}

local notation "X" => HartleySpace w (V 3 𝕜)

/-! ## Transfer to RCLike scalars -/

namespace Smoothing

local notation "ι" => mapVec (RCLike.map 𝕜 ℂ)

abbrev cx : X →L[ℝ] HartleySpace w C3 := HartleySpace.map ι

theorem scalar_retract (z : 𝕜) : RCLike.map ℂ 𝕜 (RCLike.map 𝕜 ℂ z) = z := by
  rw [RCLike.map_apply]
  simp

theorem retract (y : V 3 𝕜) :
    mapVec (RCLike.map ℂ 𝕜) (ι y) = y := by
  ext i
  rw [mapVec_apply, mapVec_apply, scalar_retract]

theorem toLp_cx (hw : 2 ≤ w.order) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (f : X) :
    ‖(cx f).toLp p‖ = ‖f.toLp p‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (HartleySpace.toLp_ae hw hp (cx f)),
    eLpNorm_congr_ae (HartleySpace.toLp_ae hw hp f)]
  exact congrArg _ (eLpNorm_congr_norm_ae (cx f).memLp.aestronglyMeasurable
    f.memLp.aestronglyMeasurable (Eventually.of_forall fun x =>
    (congrArg norm (HartleySpace.map_apply hw ι f x)).trans ((complex_ext 𝕜).norm_vec _)))

theorem maxL2L8Norm_cx (hw : 2 ≤ w.order) (f : X) : maxL2L8Norm (cx f) = maxL2L8Norm f := by
  rw [maxL2L8Norm, maxL2L8Norm, ← two hw, ← two hw, toLp_cx hw le_rfl, toLp_cx hw two_eight]

namespace Nice

theorem complex (h : Nice R ν c t f) : Nice R ν c t (cx f) :=
  ⟨h.visc, h.coeff, h.pos, h.good, by rw [maxL2L8Norm_cx h.hw]; exact h.small⟩

theorem lt (h : Nice R ν c t f) : t < lifespan ν c f := by
  rw [((complex_ext 𝕜).unforced h.hw h.hν c f).1]
  exact h.complex.lifespan_complex

theorem solution_map (h : Nice R ν c t f) :
    cx (solution ν c f t) = solution ν c (cx f) t :=
  ((complex_ext 𝕜).unforced h.hw h.hν c f).2 t h.pos.le h.lt

theorem dwell (h : Nice R ν c t f) :
    maxL2L8Norm (solution ν c f t - free ν f t) ≤ R.C * maxL2L8Norm f ^ 2 * t ^ (5 / 16 : ℝ) := by
  have he : cx (free ν f t) = free ν (cx f) t :=
    heat_map _ _ (mul_nonneg h.hν.le h.pos.le)
  rw [← maxL2L8Norm_cx h.hw, ← maxL2L8Norm_cx h.hw f, map_sub, h.solution_map, he]
  exact h.complex.dwell_complex

theorem apply (h : Nice R ν c t f) (hv : Good v) (x : R3) :
    solLift v ν c f t x = solution ν c f t x := by
  let B := mapVec (RCLike.map ℂ 𝕜) (d := 3)
  let g := HartleySpace.map B (solLift v ν c (cx f) t)
  have he (y) : g y = solution ν c f t y := by
    unfold g
    rw [HartleySpace.map_apply hv.1,
      h.complex.apply_complex hv, ← h.solution_map, HartleySpace.map_apply h.hw]
    exact retract _
  rw [solLift_eq he]
  exact he x

theorem lift_map (h : Nice R ν c t f) (hv : Good v) :
    cx (solLift v ν c f t) = solLift v ν c (cx f) t := by
  apply HartleySpace.ext
  intro x
  rw [HartleySpace.map_apply hv.1, h.apply hv,
    h.complex.apply_complex hv, ← h.solution_map, HartleySpace.map_apply h.hw]

theorem bound (h : Nice R ν c t f) (hv : Good v) (A : Lifter C3 r v) (hrt : r ≤ √t) :
    ‖solLift v ν c f t‖ ≤ (‖A.L‖ * (2 * R.C)) * maxL2L8Norm f := by
  rw [← (complex_ext 𝕜).norm_hartleySpace, h.lift_map hv, ← maxL2L8Norm_cx h.hw, mul_assoc]
  exact h.complex.bound_complex A hrt h.complex.lifespan_complex

theorem lip (h : Nice R ν c t f) (k : Nice R ν c t g) (hv : Good v)
    (A : Lifter C3 r v) (hrt : r ≤ √t) :
    ‖solLift v ν c f t - solLift v ν c g t‖ ≤ (‖A.L‖ * (2 * R.C)) * maxL2L8Norm (f - g) := by
  rw [← (complex_ext 𝕜).norm_hartleySpace, map_sub, h.lift_map hv, k.lift_map hv,
    ← maxL2L8Norm_cx h.hw, map_sub, mul_assoc]
  exact h.complex.lip_complex k.complex A hrt

end Nice

end Smoothing

section
variable (𝕜)

/-- Control on the tensor in high Sobolev after a short lag, from
initial data bounded in L⁴ only. -/
theorem flux_short (hw : Good w) (hν : 0 < ν) (c B : ℝ) :
    ∃ d ∈ Ioo 0 (1 : ℝ), ∃ A, ∀ f : HartleySpace w (V 3 𝕜),
      ‖f.toLp 4‖ ≤ B → d < lifespan ν c f →
      ‖HartleySpace.outer (solution ν c f d) (solution ν c f d)‖ ≤ A := by
  obtain ⟨d, hd, A, h⟩ := flux_short_complex hw hν c B
  let L := HartleySpace.map (w := w) (mapMat (RCLike.map ℂ 𝕜) : Mat 3 3 ℂ →L[ℝ] Mat 3 3 𝕜)
  have he (u) : L (HartleySpace.outer (cx u) (cx u)) = HartleySpace.outer u u := by
    refine HartleySpace.ext fun x => ?_
    rw [HartleySpace.map_apply hw.1, HartleySpace.outer_apply hw.1,
      HartleySpace.outer_apply hw.1, HartleySpace.map_apply hw.1,
      ← (complex_ext 𝕜).outer_vec]
    apply mat_ext
    intro i j
    rw [mentry_mapMat, mentry_mapMat, scalar_retract]
  refine ⟨d, hd, ‖L‖ * A, fun f hf ht => ?_⟩
  have hcx := (complex_ext 𝕜).unforced hw.1 hν c f
  rw [← he, hcx.2 d hd.1.le ht]
  exact L.le_of_opNorm_le_of_le le_rfl (h (cx f) (by rwa [toLp_cx hw.1 two_four])
    (ht.trans_eq hcx.1))

end

/-! ## Uniform short times -/

/-- Uniform short-time regime `[0,T]`: see `lifespan_gt`, `dwell`, `lipschitz`,
`stable`. Applies if `a ≤ ν`, `|c| ≤ b` and `maxL2L8Norm` (L² ∩ L⁸ norm)
of the input is ≤ `B`. -/
structure SmoothShort (R : Reach a b) (B T : ℝ) : Prop where
  pos : 0 < T
  small : T ^ (order + 1) * B < R.δ

theorem smooth_short (ha : 0 < a) (b B : ℝ) :
    ∃ (R : Reach a b) (T : ℝ), SmoothShort R B T := by
  obtain ⟨R⟩ := reach ha b
  obtain ⟨t, ht, h⟩ := Shift.Equation.exists_time (p := order)
    (by norm_num [order]) B R.hδ zero_lt_one
  exact ⟨R, t, ht.1, h⟩

namespace SmoothShort

variable (H : SmoothShort R B T)
include H

theorem nice (hw : Good w) (hν : a ≤ ν) (hc : |c| ≤ b) {f : X} (hf : maxL2L8Norm f ≤ B) :
    Nice R ν c T f :=
  ⟨hν, hc, H.pos, hw, (mul_le_mul_of_nonneg_left hf
    (Real.rpow_nonneg H.pos.le _)).trans_lt H.small⟩

theorem lifespan_gt (hw : Good w) (hν : a ≤ ν) (hc : |c| ≤ b) {f : X} (hf : maxL2L8Norm f ≤ B) :
    T < lifespan ν c f :=
  (H.nice hw hν hc hf).lt

variable (𝕜)

theorem dwell (hw : Good w) :
    ∃ C > 0, ∀ {ν c : ℝ}, a ≤ ν → |c| ≤ b →
      ∀ {f : X}, maxL2L8Norm f ≤ B → ∀ t ∈ Ioc 0 T,
      maxL2L8Norm (solution ν c f t - free ν f t) ≤ C * t ^ (5 / 16 : ℝ) := by
  have hC := R.hC
  refine ⟨R.C * B ^ 2 + 1, by positivity, ?_⟩
  intro ν c hν hc f hf t ht
  have := maxL2L8Norm_nn f
  exact ((H.nice hw hν hc hf).mono ht.1 ht.2).dwell.trans
    (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (by gcongr) zero_le_one)
      (Real.rpow_nonneg ht.1.le _))

theorem lipschitz (hw : Good w) (hv : Good v) {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {ν c : ℝ}, a ≤ ν → |c| ≤ b →
      ∀ {f g : X}, maxL2L8Norm f ≤ B → maxL2L8Norm g ≤ B → ∀ t ∈ Icc s T,
      ‖solLift v ν c f t‖ ≤ C ∧
      ‖solLift v ν c f t - solLift v ν c g t‖ ≤ C * maxL2L8Norm (f - g) := by
  have hC := R.hC
  obtain ⟨A⟩ := lifter C3 hv (Real.sqrt_pos_of_pos hs)
  let K := ‖A.L‖ * (2 * R.C)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨max (K + 1) (K * B), by positivity, ?_⟩
  intro ν c hν hc f g hf hg t ht
  have hf' := (H.nice hw hν hc hf).mono (hs.trans_le ht.1) ht.2
  have hg' := (H.nice hw hν hc hg).mono (hs.trans_le ht.1) ht.2
  have hr := Real.sqrt_le_sqrt ht.1
  constructor
  · exact (hf'.bound hv A hr).trans
      (le_max_of_le_right (mul_le_mul_of_nonneg_left hf hK))
  · exact (hf'.lip hg' hv A hr).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_add_of_nonneg_right zero_le_one)) (maxL2L8Norm_nn _))

end SmoothShort

/-! ## Regularization on drift-free tails -/

section

variable {h : ℝ → R3 → V 3 𝕜}

private theorem LWP.maxL2L8Norm_window (l : LWP w ν c h) (ht : t < lifespanWithDrift ν c h f) :
    ∃ B, ∀ s ∈ Icc 0 t, maxL2L8Norm (solutionWithDrift ν c h f s) ≤ B :=
  let ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (continuous_maxL2L8Norm.comp_continuousOn (l.continuous ht))
  ⟨B, fun _ hs => hB (mem_image_of_mem _ hs)⟩

private theorem near_end {d : ℝ} (hrt : r < t) (hd : 0 < d) :
    ∃ q ∈ Ico r t, t - q ≤ d :=
  let ⟨q, h, ht⟩ := exists_between (show max r (t - d) < t by simpa [hrt])
  ⟨q, ⟨(le_max_left ..).trans h.le, ht⟩, sub_le_comm.mp ((le_max_right ..).trans h.le)⟩

private theorem split_tail (l : LWP w ν c h) (hw : Good w) (hl : t < lifespanWithDrift ν c h f)
    (hr : 0 ≤ r) (hs : 0 < s) (he : r + s = t)
    (hz : EqOn (fun τ => h (r + τ)) 0 (Icc 0 s)) :
    ∃ q ∈ Icc 0 t, EqOn (fun τ => h (q + τ)) 0 (Icc 0 (t - q)) ∧
      ∃ R : Reach ν |c|, Nice R ν c (t - q) (solutionWithDrift ν c h f q) := by
  obtain ⟨B, hB⟩ := l.maxL2L8Norm_window hl
  obtain ⟨R, T, H⟩ := smooth_short l.pos |c| B
  obtain ⟨q, hq, hd⟩ := near_end (show r < t by linarith) H.pos
  have hq' : q ∈ Icc 0 t := ⟨hr.trans hq.1, hq.2.le⟩
  refine ⟨q, hq', ?_, R, (H.nice hw le_rfl le_rfl (hB q hq')).mono (sub_pos.mpr hq.2) hd⟩
  rintro τ ⟨ha, hb⟩
  change h (q + τ) = 0
  rw [← add_sub_cancel r (q + τ)]
  exact hz ⟨by linarith [hq.1], by linarith⟩

theorem LWP.solLiftD_restart (l : LWP w ν c h) (hl : t < lifespanWithDrift ν c h f)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r + s = t)
    (hz : EqOn (fun τ => h (r + τ)) 0 (Icc 0 s)) (v : Weight) :
    solutionWithDrift ν c h f t = solution ν c (solutionWithDrift ν c h f r) s ∧
    solLiftD v ν c h f t = solLift v ν c (solutionWithDrift ν c h f r) s := by
  subst t
  have hr' := (EReal.coe_le_coe (le_add_of_nonneg_right hs)).trans_lt hl
  have he' := (l.restartD hr hr' hs (isDrift_zero ..) hz).2 hl
  exact ⟨he', congrArg (fun u : HartleySpace w (V 3 𝕜) => HartleySpace.ofFn v u) he'⟩

theorem LWP.coe_solLiftD (l : LWP w ν c h) (hw : Good w)
    (hv : Good v) (hl : t < lifespanWithDrift ν c h f)
    (hr : 0 ≤ r) (hs : 0 < s) (he : r + s = t)
    (hz : EqOn (fun τ => h (r + τ)) 0 (Icc 0 s)) :
    (solLiftD v ν c h f t : R3 → V 3 𝕜) = solutionWithDrift ν c h f t := by
  obtain ⟨q, hq, hqz, R, hn⟩ := split_tail l hw hl hr hs he hz
  have hb := l.solLiftD_restart hl hq.1 hn.pos.le (add_sub_cancel ..) hqz v
  rw [hb.1, hb.2]
  exact funext (hn.apply hv)

theorem solLift_apply (hw : Good w) (hv : Good v) (hν : 0 < ν)
    (ht : 0 < t) (ht' : t < lifespan ν c f) (x : R3) :
    solLift v ν c f t x = solution ν c f t x :=
  congrFun ((lwp 𝕜 hw.1 hν c).coe_solLiftD hw hv ht' le_rfl ht (zero_add t) fun _ _ => rfl) x

theorem LWP.holo_solLiftD {h : ℝ → R3 → C3} (l : LWP w ν c h) (hw : Good w) (hv : Good v)
    {f : HartleySpace w C3} (hl : t < lifespanWithDrift ν c h f)
    (hr : 0 ≤ r) (hs : 0 < s) (he : r + s = t)
    (hz : EqOn (fun τ => h (r + τ)) 0 (Icc 0 s)) :
    DifferentiableAt ℂ (fun g => solLiftD v ν c h g t) f := by
  obtain ⟨q, hq, hqz, R, hn⟩ := split_tail l hw hl hr hs he hz
  have hd := holo hw.1 l.pos l.drift hq.1 ((EReal.coe_le_coe hq.2).trans_lt hl)
  refine (Shift.diff_comp hd (hn.holo hv)).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun g => (ν, c, g)) f := by fun_prop
  exact (hc.eventually (l.eventually_lifespan hl)).mono
    fun _ hg => (l.solLiftD_restart hg hq.1 hn.pos.le (add_sub_cancel ..) hqz v).2

/-! ## Continuation and compatibility -/

theorem continue_maxL2L8Norm (hw : Good w) (hν : 0 < ν)
    {T : ℝ} (B : ℝ) (hB : ∀ s ∈ Icc 0 T, s < lifespan ν c f → maxL2L8Norm (solution ν c f s) ≤ B) :
    T < lifespan ν c f := by
  by_contra! hn
  have hp : 0 < lifespan ν c f := (lwp 𝕜 hw.1 hν c).lifespan_pos f
  let L := (lifespan ν c f).toReal
  have hL : (L : EReal) = lifespan ν c f :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hn)
      (ne_bot_of_gt hp)
  have hLp : 0 < L := EReal.coe_lt_coe_iff.mp (hp.trans_eq hL.symm)
  obtain ⟨R, d, H⟩ := smooth_short hν |c| B
  obtain ⟨s, ⟨hs0, hs⟩, hLd⟩ := near_end hLp H.pos
  have hs' : s < lifespan ν c f := (EReal.coe_lt_coe_iff.mpr hs).trans_eq hL
  have hsT : s ∈ Icc 0 T :=
    ⟨hs0, EReal.coe_le_coe_iff.mp (hs'.le.trans hn)⟩
  have h := H.lifespan_gt hw le_rfl le_rfl (hB s hsT hs')
  have h' := (restart_lifespan hw.1 hν hsT.1 hs' H.pos.le).mpr h
  have : L ≤ s + d := sub_le_iff_le_add.mp (sub_le_comm.mp hLd)
  exact h'.not_ge (hL.symm.trans_le (EReal.coe_le_coe this))

private theorem down (hw : Good w) (hv : Good v) (hle : v ≤ w)
    (hν : 0 < ν) (c) (f : HartleySpace w (V 3 𝕜)) :
    lifespan ν c f = lifespan ν c (HartleySpace.toWeight v f) ∧
      ∀ t : ℝ, 0 ≤ t → t < lifespan ν c f →
        (solution ν c f t : R3 → V 3 𝕜) = solution ν c (HartleySpace.toWeight v f) t := by
  let g := HartleySpace.toWeight v f
  have l := lwp 𝕜 hw.1 hν c
  have he (t : ℝ) (ht : 0 ≤ t) (ht' : t < lifespan ν c f) :
      (solution ν c f t : R3 → V 3 𝕜) = solution ν c g t :=
    (HartleySpace.coe_toWeight hle _).symm.trans
      (congrArg _ (l.solution_toWeight hv.1 hle ht ht'))
  refine ⟨le_antisymm (l.lifespan_toWeight hv.1 hle f) ?_, he⟩
  by_contra! h
  obtain ⟨T, hT, hT'⟩ := EReal.exists_between_coe_real h
  obtain ⟨B, hB⟩ := (lwp 𝕜 hv.1 hν c).maxL2L8Norm_window hT'
  refine hT.not_ge (continue_maxL2L8Norm hw hν B ?_).le
  intro s hs hs'
  rw [maxL2L8Norm_eq hw.1, he s hs.1 hs', ← maxL2L8Norm_eq hv.1]
  exact hB s hs

theorem compatible (hw : Good w) (hv : Good v) (hν : 0 < ν) (c)
    {g : HartleySpace v (V 3 𝕜)} (he : ∀ x, f x = g x) :
    lifespan ν c f = lifespan ν c g ∧
      ∀ t : ℝ, 0 ≤ t → t < lifespan ν c f →
        solLift v ν c f t = solution ν c g t ∧
        ∀ x, solution ν c f t x = solution ν c g t x := by
  have hw' := Weight.polynomial_le hw.1
  have hv' := Weight.polynomial_le hv.1
  have hfg : HartleySpace.toWeight (.polynomial 2) f = HartleySpace.toWeight (.polynomial 2) g := by
    apply HartleySpace.ext
    rw [HartleySpace.coe_toWeight hw', HartleySpace.coe_toWeight hv']
    exact he
  have hf := down hw (good_polynomial le_rfl) hw' hν c f
  have hg := down hv (good_polynomial le_rfl) hv' hν c g
  rw [hfg] at hf
  have hl := hf.1.trans hg.1.symm
  refine ⟨hl, ?_⟩
  intro t ht ht'
  have hs := (hf.2 t ht ht').trans (hg.2 t ht (ht'.trans_eq hl)).symm
  exact ⟨solLift_eq (congrFun hs.symm), congrFun hs⟩

end

namespace Smoothing

open Shift

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (𝕜 p) in
theorem term_le (hν : 0 < ν) (c : ℝ) {B} (hB : 0 ≤ B) :
    ∃ A ≥ 0, ∀ {t}, 0 < t → ∀ (u : Leb p (V 3 𝕜)) (v : Leb ⊤ (V 3 𝕜)), ‖v‖ ≤ B →
      ‖Shift.term p ν c t u v‖ ≤ A * t ^ (-1 / 2 : ℝ) * ‖u‖ := by
  obtain ⟨M, hM, h⟩ := stokes_le 𝕜 p hν
  let Q := outerLp p ⊤ p 𝕜
  refine ⟨|-c| * M * ‖Q‖ * B, by positivity, ?_⟩
  intro t ht u v hv
  rw [Shift.term, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le_of_le _ (h ht)
    (Q.le_of_opNorm₂_le_of_le le_rfl le_rfl hv)) (abs_nonneg _)).trans_eq ?_
  ac_rfl

/-- Control the Lᵖ norm if the speed is bounded. We use the Lᵖ
formula, estimating one factor in Lᵖ and one in L∞. -/
theorem leb_bound (hw : 2 ≤ w.order) (hν : 0 < ν) (hp : 2 ≤ p) (B : ℝ)
    (hB : ∀ t ∈ Icc 0 T, t < lifespan ν c f → ‖(solution ν c f t).toLp ⊤‖ ≤ B) :
    ∃ C, ∀ t ∈ Icc 0 T, t < lifespan ν c f → ‖(solution ν c f t).toLp p‖ ≤ C := by
  obtain ⟨A, hA, ha⟩ := term_le 𝕜 p hν c (abs_nonneg B)
  let u (t : ℝ) := (solution ν c f t).toLp p
  let v (t : ℝ) := (solution ν c f t).toLp ⊤
  let G (r s : ℝ) := Shift.term p ν c (r - s) (u s) (v s)
  have hi : -1 < (-1 / 2 : ℝ) := by norm_num
  refine ⟨Volterra.gain A (-1 / 2) (T - 0) * (1 + ‖f.toLp p‖), ?_⟩
  intro t ht ht'
  have h : Volterra.Formula t u (fun r => linear (ν * r) (f.toLp p)) G :=
    formula hw hp (le_top : 2 ≤ (⊤ : ℝ≥0∞)) (by simp) le_rfl hν ht'
  refine Volterra.gronwall_growth (v := fun r => linear (ν * r) (f.toLp p)) hA hi h.bdd
    (fun _ hr => linear_le (mul_nonneg hν.le hr.1) _) (fun _ hr => h.eqn hr) ?_ ht
  intro r hr s hs
  have hst := hs.2.le.trans hr.2
  exact (ha (sub_pos.mpr hs.2) _ _
    ((hB s ⟨hs.1.le, hst.trans ht.2⟩
      ((EReal.coe_le_coe hst).trans_lt ht')).trans (le_abs_self B))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
          (Volterra.majorant_nonneg hA hs.2.le))

theorem continue_top (hw : Good w) (hν : 0 < ν) (B : ℝ)
    (hB : ∀ t ∈ Icc 0 T, t < lifespan ν c f → ‖(solution ν c f t).toLp ⊤‖ ≤ B) :
    T < lifespan ν c f := by
  obtain ⟨C, hC⟩ := leb_bound hw.1 hν le_rfl B hB
  obtain ⟨D, hD⟩ := leb_bound hw.1 hν two_eight B hB
  exact continue_maxL2L8Norm hw hν (max C D) fun t ht ht' => (maxL2L8Norm_le_iff hw.1 _).mpr
    ⟨le_max_of_le_left (hC t ht ht'), le_max_of_le_right (hD t ht ht')⟩

theorem _root_.OAI.MathematicalPhysics.NavierStokes.SobolevSolution.continue_of_speed
    (hw : Good w) (hν : 0 < ν) (B : ℝ)
    (hB : ∀ t ∈ Icc 0 T, t < lifespan ν c f → ∀ x, ‖solution ν c f t x‖ ≤ B) :
    T < lifespan ν c f := by
  refine continue_top hw hν B ?_
  intro t ht ht'
  have h := hB t ht ht'
  apply norm_lpTop_le ((norm_nonneg _).trans (h 0))
  exact (HartleySpace.toLp_ae hw.1 le_top _).mono fun x hx => hx.symm ▸ h x

end Smoothing

/-! ## Weak stability -/

namespace SmoothShort

private theorem small_map {E : Type} [SeminormedAddCommGroup E]
    (f : E → ℝ) (hf : Continuous f) {y} (hy : f 0 < y) :
    ∃ δ > 0, ∀ x : E, ‖x‖ ≤ δ → f x < y :=
  let ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.continuousAt.eventually (gt_mem_nhds hy))
  ⟨δ, hδ, fun _ hx => h (mem_closedBall_zero_iff.mpr hx)⟩

private theorem small_real (f : ℝ → ℝ) (hf : Continuous f) {y} (hy : f 0 < y)
    {s : ℝ} (hs : 0 < s) :
    ∃ d ∈ Ioc 0 s, f d < y := by
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioc 0 s := Ioc_mem_nhdsGT hs
  exact (h.and (hf.continuousWithinAt.eventually (gt_mem_nhds hy))).exists

variable {ε η : ℝ}

private theorem triangle (hw : Good w) {x y z z' : X}
    (h : maxL2L8Norm (x - z) ≤ η) (k : maxL2L8Norm (y - z') ≤ η) (l : maxL2L8Norm (z - z') ≤ η) :
    maxL2L8Norm (x - y) ≤ 3 * η := by
  simp only [← norm_pack hw.1, map_sub] at h k l ⊢
  rw [norm_sub_rev] at k
  simp only [← dist_eq_norm] at h k l ⊢
  calc
    _ ≤ _ := dist_triangle4 (pack x) (pack z) (pack z') (pack y)
    _ ≤ η + η + η := add_le_add (add_le_add h l) k
    _ = _ := by ring

/-- Restart size is at most B + η if the Duhamel correction
has size at most η. -/
private theorem size_at
    (hw : Good w) (hν : 0 < ν) (ht : 0 < t) (hf : maxL2L8Norm f ≤ B)
    (hd : maxL2L8Norm (solution ν c f t - free ν f t) ≤ η) :
    maxL2L8Norm (solution ν c f t) ≤ B + η := by
  rw [← add_sub_cancel (free ν f t) (solution ν c f t)]
  exact (maxL2L8Norm_add_le ..).trans (add_le_add ((maxL2L8Norm_free hw.1 hν f ht.le).trans hf) hd)

variable (𝕜)

private theorem weak_heat (hw : Good w) (ha : 0 < a) (ht : 0 < t) (hη : 0 < η) :
    ∃ τ > 0, ∃ δ > 0, ∀ {ν}, a ≤ ν → ∀ f g : X,
      ‖HartleySpace.heat τ (HartleySpace.toWeight (.polynomial 0) (f - g))‖ ≤ δ →
      maxL2L8Norm (free ν f t - free ν g t) ≤ η := by
  let τ := a * t / 2
  have hτ : 0 < τ := half_pos (mul_pos ha ht)
  have hc : Continuous (fun u : Sobolev 0 (V 3 𝕜) => maxL2L8Norm (HartleySpace.heatTo w τ u)) :=
    continuous_maxL2L8Norm.comp (HartleySpace.heatTo w τ).continuous
  obtain ⟨δ, hδ, h⟩ := small_map _ hc (y := η) (by simpa [maxL2L8Norm])
  refine ⟨τ, hτ, δ, hδ, ?_⟩
  intro ν hν f g hfg
  have hd : 0 ≤ (ν - a) * t := mul_nonneg (sub_nonneg.mpr hν) ht.le
  rw [free, free, ← map_sub, show ν * t = 1 * ((ν - a) * t) + (τ + τ) by unfold τ; ring,
    HartleySpace.heat_add (mul_nonneg zero_le_one hd)
      (by positivity), HartleySpace.heat_add hτ.le hτ.le]
  apply (maxL2L8Norm_free hw.1 zero_lt_one _ hd).trans
  have he : HartleySpace.heat τ (HartleySpace.heat τ (f - g)) =
      HartleySpace.heatTo w τ (HartleySpace.heat τ (HartleySpace.toWeight (.polynomial 0) (f - g))) :=
    (((f - g).hasHart.heat hτ.le).heat hτ.le).eq
      ((((f - g).hasHart.toWeight (Weight.polynomial_le (Nat.zero_le _))).heat hτ.le).heatTo
        hτ.le fun e => (hτ.ne' e).elim) fun _ => rfl
  rw [he]
  exact (h _ hfg).le

/-- Stability at positive times from a weak (heat-regularized)
comparison of inputs. Restart after a short lag: the nonlinear
correction is small, so we can use only the weak comparison to
control the restarted data in x8. -/
theorem stable (H : SmoothShort R B T)
    (hw : Good w) (hv : Good v) (hs : 0 < s) (hε : 0 < ε) :
    ∃ τ > 0, ∃ δ > 0, ∀ {ν c : ℝ}, a ≤ ν → |c| ≤ b →
      ∀ {f g : X}, maxL2L8Norm f ≤ B → maxL2L8Norm g ≤ B →
      ‖HartleySpace.heat τ (HartleySpace.toWeight (.polynomial 0) (f - g))‖ ≤ δ →
      ∀ t ∈ Icc s T, ‖solLift v ν c f t - solLift v ν c g t‖ ≤ ε := by
  -- Lipschitz constant for slightly larger data.
  obtain ⟨d, hd, hTB⟩ := small_real (fun d => T ^ (order + 1) * (B + d))
    (continuous_const.mul (continuous_const.add continuous_id))
    (y := R.δ) (by simpa using H.small) zero_lt_one
  have H' : SmoothShort R (B + d) T := ⟨H.pos, hTB⟩
  obtain ⟨L, hL, hl⟩ := H'.lipschitz 𝕜 hw hv (half_pos hs)
  obtain ⟨η, hη, hηε⟩ := small_real (fun η => L * (3 * η)) (by fun_prop) (y := ε) (by simpa) hd.1
  obtain ⟨C, _, hc⟩ := H.dwell 𝕜 hw
  obtain ⟨r, ⟨hr, hrs⟩, hlag⟩ := small_real (fun r => C * r ^ (5 / 16 : ℝ))
    (by fun_prop (disch := positivity)) (y := η) (by simpa using hη.1) (half_pos hs)
  obtain ⟨τ, hτ, δ, hδ, he⟩ := weak_heat 𝕜 hw R.ha hr hη.1
  refine ⟨τ, hτ, δ, hδ, ?_⟩
  intro ν c hν hb f g hf hg hfg t ht
  have hrt : r ≤ t := by linarith only [hrs, ht.1, hs]
  have hrT : r ∈ Ioc 0 T := ⟨hr, hrt.trans ht.2⟩
  have hs' : t - r ∈ Icc (s / 2) T :=
    ⟨by linarith only [ht.1, hrs], (sub_le_self _ hr.le).trans ht.2⟩
  have hu := (hc hν hb hf _ hrT).trans hlag.le
  have hv' := (hc hν hb hg _ hrT).trans hlag.le
  have hn := R.ha.trans_le hν
  have hf' := size_at hw hn hr hf (hu.trans hη.2)
  have hg' := size_at hw hn hr hg (hv'.trans hη.2)
  have htri := triangle hw hu hv' (he hν f g hfg)
  have eq {f : X} (hf : maxL2L8Norm f ≤ B) :
    solLift v ν c f t = solLift v ν c (solution ν c f r) (t - r) :=
    ((lwp 𝕜 hw.1 hn c).solLiftD_restart
      ((EReal.coe_le_coe ht.2).trans_lt (H.lifespan_gt hw hν hb hf))
      hr.le (sub_nonneg.mpr hrt) (add_sub_cancel ..) (fun _ _ => rfl) v).2
  rw [eq hf, eq hg]
  exact (hl hν hb hf' hg' _ hs').2.trans
    ((mul_le_mul_of_nonneg_left htri hL.le).trans hηε.le)

end SmoothShort

end SobolevSolution

end

end OAI.MathematicalPhysics.NavierStokes
