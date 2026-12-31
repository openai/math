module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalEdgeDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local cone bounds

Verification of `EdgeAPI` by the double-null decomposition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set _root_.Filter Topology
open scoped ContDiff _root_.Matrix Matrix.Norms.Elementwise

sb_fix_matrix

variable {N : Mfd 4} {h : Lor N} (E : Edge h)

public lemma L_u : L 0 = 0 := Pi.single_eq_of_ne (by decide) _
public lemma L_y : L 1 = -1 := Pi.single_eq_same _ _
public lemma norm_L : ‖L‖ = 1 := by simp [L, Pi.norm_single]

/-! ## Shift bound -/

lemma shift_bound (x : V 4) (hx : x ∈ E.chart.target) :
    ∃ C, ∀ᶠ z in 𝓝 x, ‖E.X z - U‖ ≤ C * |z 1| := by
  by_cases hy : x 1 ≠ 0
  · have h1 := (continuous_apply (1 : Fin 4)).continuousAt (x := x)
    have hc := E.cont_X.continuousAt (E.chart.open_target.mem_nhds hx)
    obtain ⟨C, hC⟩ :=
      ((hc.sub_const U).norm.div h1.abs (abs_ne_zero.mpr hy)).isBoundedUnder_le.eventually_le
    refine ⟨C, ?_⟩
    filter_upwards [hC, h1.eventually_ne hy] with z h hz
    exact (div_le_iff₀ (abs_pos.mpr hz)).mp h
  rw [not_ne_iff] at hy
  obtain ⟨C, _, hC⟩ := E.bounds
  -- From z near x, move vertically to the boundary.
  have hseg : ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, z + t • z 1 • L ∈ E.chart.target := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hc : Continuous (fun p : V 4 × ℝ => p.1 + p.2 • p.1 1 • L) := by fun_prop
    apply hc.continuousAt.eventually_mem
    exact E.chart.open_target.mem_nhds (by simpa [hy])
  refine ⟨C, ?_⟩
  filter_upwards [E.chart.open_target.mem_nhds hx, hseg] with z hz hs
  by_cases he : z 1 = 0
  · simp [(E.rules z hz).X_zero he, he]
  let p (t : ℝ) := z + t • z 1 • L
  have hp (t) : HasDerivAt p (z 1 • L) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (z 1 • L)).const_add z
  have hpy (t) : p t 1 = (1 - t) * z 1 := by simp [p, L_y, add_mul, sub_eq_add_neg]
  have hb (t) (ht : t ∈ Ico 0 1) := hC (p t) (hs t ⟨ht.1, ht.2.le⟩)
    (by rw [hpy]; exact mul_ne_zero (sub_ne_zero.mpr ht.2.ne') he)
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hU := (E.rules (p 1) (hs 1 h1)).X_zero (by rw [hpy, sub_self, zero_mul])
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment (C := C * |z 1|)
    (E.cont_X.comp (fun t _ => (hp t).continuousAt.continuousWithinAt) (fun t ht => hs t ht))
    (fun t ht => ((hb t ht).diff_X.hasFDerivAt.comp_hasDerivAt t (hp t)).hasDerivWithinAt)
    (fun t ht => ((fderiv ℝ E.X (p t)).le_opNorm _).trans (by
      rw [norm_smul, norm_L, mul_one, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb t ht).dX (abs_nonneg _))) 1 h1
  rw [norm_sub_rev, ← hU]
  simpa [show p 0 = z by simp [p]] using hmv

/-! ## Uniform ellipticity -/

variable {E} {x : V 4}

public lemma good (hx : x ∈ E.chart.target) : (E.k.cone x).Good :=
  Cone.pull_good_iff.mpr
    ⟨E.goodOn.good _ (E.chart.map_target hx),
      (E.isChart.of_le (by decide)).det_jac_symm_ne hx⟩

lemma continuous_H (hx : x ∈ E.chart.target) : ContinuousAt E.H x :=
  E.cont.continuousAt (E.chart.open_target.mem_nhds hx)

lemma continuous_f (hx : x ∈ E.chart.target) : ContinuousAt E.f x := by
  have hc : Continuous (fun A : Mat 4 4 => A 1 0) := continuous_id.matrix_elem 1 0
  exact hc.continuousAt.comp (continuous_H hx)

lemma screen_pos (hx : x ∈ E.chart.target) (v : V 4)
    (hu : v 0 = 0) (hy : v 1 = 0) (hv : v ≠ 0) :
    0 < bil (E.H x) v v := by
  have r := E.rules x hx
  apply (good hx).perp_pos (v := E.X x + L) _ _ hv
  · rw [bil_add_left, r.pair_L, r.pair_X]
    simp only [Pi.add_apply, r.X_u, r.X_y, L_u, L_y]
    rarith [r.pos]
  · rw [bil_add_left, r.pair_L, r.pair_X, hu, hy, mul_zero, mul_zero, add_zero]

-- Uniformity by compactness on the screen unit sphere; we use a weight
-- on the LHS to absorb factors of 2f when passing to cone estimates.

lemma elliptic {H : V 4 → Mat 4 4} {f : V 4 → ℝ} (hH : ContinuousAt H x)
    (hf : ContinuousAt f x) (hp : 0 < f x)
    (pos : ∀ v : V 4, v 0 = 0 → v 1 = 0 → v ≠ 0 → 0 < bil (H x) v v) :
    ∀ᶠ C in atTop, ∀ᶠ z in 𝓝 x, ∀ v : V 4, v 0 = 0 → v 1 = 0 →
      (1 + 2 * f z) * ‖v‖^2 ≤ C * bil (H z) v v ∧
      bil (H z) v v ≤ C * (2 * f z) * ‖v‖^2 := by
  let S := Metric.sphere 0 1 ∩ {v : V 4 | v 0 = 0 ∧ v 1 = 0}
  have hS : IsCompact S := (isCompact_sphere ..).inter_right <|
    (isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_eq (continuous_apply _) continuous_const)
  -- Both inequalities tested on unit screen vectors, with p.1 representing 1/C.
  have h : ∀ᶠ p in 𝓝 ((0 : ℝ), x), ∀ w ∈ S,
      p.1 * (1 + 2 * f p.2) < bil (H p.2) w w ∧
      p.1 * bil (H p.2) w w < 2 * f p.2 := by
    apply hS.eventually_forall_of_forall_eventually
    intro w hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      simpa using mem_sphere_zero_iff_norm.mp hw.1
    let p : (ℝ × V 4) × V 4 := ((0, x), w)
    have hr := continuous_fst.fst.continuousAt (x := p)
    have hf := continuousAt_const (y := (2 : ℝ)) |>.mul
      (hf.comp (continuous_fst.snd.continuousAt (x := p)))
    have hg := hH.comp (continuous_fst.snd.continuousAt (x := p))
    have hb := hg.bil continuous_snd.continuousAt continuous_snd.continuousAt
    apply Filter.Eventually.and
    · exact (hr.mul (continuousAt_const.add hf)).eventually_lt hb (by
        simpa [p] using pos w hw.2.1 hw.2.2 hw0)
    · exact (hr.mul hb).eventually_lt hf (by
        simpa [p] using mul_pos two_pos hp)
  rw [nhds_prod_eq] at h
  filter_upwards [tendsto_inv_atTop_zero.eventually h.curry, eventually_gt_atTop 0] with C h hC
  filter_upwards [h] with z hz
  intro v hu hy
  by_cases hv : v = 0
  · simp [hv, bil]
  let w := ‖v‖⁻¹ • v
  have hn := norm_pos_iff.mpr hv
  obtain ⟨l, r⟩ := hz w
    ⟨by simp [w, norm_smul, hn.ne'], by simp [w, hu, hy]⟩
  have l := (inv_mul_lt_iff₀ hC).mp l
  have r := (inv_mul_lt_iff₀ hC).mp r
  have he : bil (H z) v v = ‖v‖^2 * bil (H z) w w := by
    rw [← bil_smul_smul, show ‖v‖ • w = v from smul_inv_smul₀ hn.ne' v]
  rw [he]
  constructor
  · rarith [sq_nonneg ‖v‖ * l]
  · rarith [sq_nonneg ‖v‖ * r]

/-! ## Double-null decomposition -/

public lemma screen_u (hx : x ∈ E.chart.target) (v : V 4) :
    E.screen x v 0 = 0 := by
  simp [screen, L_u, (E.rules x hx).X_u]

public lemma screen_y (hx : x ∈ E.chart.target) (v : V 4) :
    E.screen x v 1 = 0 := by
  simp [screen, L_y, (E.rules x hx).X_y]

lemma bil_screen_left (hx : x ∈ E.chart.target) (v w : V 4) :
    bil (E.H x) (E.screen x v) w =
      bil (E.H x) v w - E.f x * (v 0 * w 1 + v 1 * w 0) := by
  have r := E.rules x hx
  rw [screen, bil_add_left, bil_sub_left, bil_smul_left, bil_smul_left,
    r.pair_L, r.pair_X]
  rarith

public lemma bil_screen (hx : x ∈ E.chart.target) (v : V 4) :
    bil (E.H x) v v =
      2 * E.f x * v 0 * v 1 + bil (E.H x) (E.screen x v) (E.screen x v) := by
  rw [bil_screen_left hx, screen_y hx, screen_u hx,
    bil_comm (good hx).isSymm v (E.screen x v), bil_screen_left hx]
  rarith

variable {C : ℝ}

lemma causal_bound (hx : x ∈ E.chart.target) (hC : 0 ≤ C)
    (hell : ∀ w : V 4, w 0 = 0 → w 1 = 0 →
      (1 + 2 * E.f x) * ‖w‖^2 ≤ C * bil (E.H x) w w)
    {v : V 4} (hv : E.k.causal x v) :
    0 ≤ v 0 ∧ v 1 ≤ 0 ∧ ‖E.screen x v‖^2 ≤ C * v 0 * (-v 1) := by
  have r := E.rules x hx
  have hp : 0 < E.f x := r.pos
  refine ⟨?_, ?_, ?_⟩
  · have hl := (good hx).bil_causal r.causal_L hv
    rw [r.pair_L] at hl
    apply le_of_mul_le_mul_left _ hp
    rarith [hl]
  · have hl := (good hx).bil_causal r.causal_X hv
    rw [r.pair_X] at hl
    apply le_of_mul_le_mul_left _ hp
    rarith [hl]
  · have he := hell _ (screen_u hx v) (screen_y hx v)
    have hn := hv.1
    rw [bil_screen hx] at hn
    apply le_of_mul_le_mul_left _ hp
    rarith [he, sq_nonneg ‖E.screen x v‖, hC * hn]

lemma time_of_bound (hx : x ∈ E.chart.target)
    (hell : ∀ w : V 4, w 0 = 0 → w 1 = 0 →
      bil (E.H x) w w ≤ C * (2 * E.f x) * ‖w‖^2)
    {v : V 4} (hu : 0 < v 0)
    (hb : C * ‖E.screen x v‖^2 < v 0 * (-v 1)) :
    E.k.time x v := by
  have hL : L ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_L]; exact one_ne_zero)
  have r := E.rules x hx
  refine ((good hx).time_iff_of_causal r.causal_L hL).mpr ⟨?_, ?_⟩
  · rw [bil_screen hx]
    have he := hell _ (screen_u hx v) (screen_y hx v)
    rarith [he, r.pos * hb]
  · rw [r.pair_L]
    rarith [r.pos * hu]

/-! ## Conclusion -/

lemma bounds_mono {D : ℝ} (hCD : C ≤ D) (b : BoundsAt E.X E.H x C) :
    BoundsAt E.X E.H x D where
  diff_X := b.diff_X
  diff := b.diff
  dX := b.dX.trans hCD
  d v := (b.d v).trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg _))
  tang v hv := (b.tang v hv).trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg _))

lemma locally_le {f : V 4 → ℝ} (hf : ContinuousAt f x) :
    ∀ᶠ C in atTop, ∀ᶠ z in 𝓝 x, f z ≤ C := by
  filter_upwards [eventually_gt_atTop (f x)] with C hC
  exact hf.eventually_mem (ge_mem_nhds hC)

lemma control (hx : x ∈ E.chart.target) :
    ∀ᶠ C in atTop, ∀ᶠ z in 𝓝 x, E.Control z C := by
  have hp : 0 < E.f x := (E.rules x hx).pos
  obtain ⟨D, hD⟩ := shift_bound E x hx
  obtain ⟨B, _, hB⟩ := E.bounds
  have ht := E.chart.open_target.mem_nhds hx
  filter_upwards [eventually_ge_atTop 1,
    elliptic (continuous_H hx) (continuous_f hx) hp (screen_pos hx),
    locally_le ((continuous_f hx).inv₀ hp.ne'),
    locally_le (continuous_H hx).norm,
    locally_le (E.cont_X.continuousAt ht).norm,
    eventually_ge_atTop D, eventually_ge_atTop B]
    with C hC hell hi hH hX hd hb
  filter_upwards [ht, hell, hi, hH, hX, hD]
    with z hz hell hi hH hX hD
  have hp : 0 < E.f z := (E.rules z hz).pos
  exact {
    target := hz
    one := hC
    f_pos := hp
    inv_f := hi
    H := hH
    X := hX
    shift := hD.trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    elliptic := fun v hu hy => by
      rarith [(hell v hu hy).1, hp * sq_nonneg ‖v‖]
    bil_screen := bil_screen hz
    causal := causal_bound hz (zero_le_one.trans hC) fun v hu hy => (hell v hu hy).1
    time := time_of_bound hz fun v hu hy => (hell v hu hy).2
    bounds := fun hy => bounds_mono hb (hB z hz hy)
  }

public theorem makeEdgeAPI : EdgeAPI where
  control _ _ hx := (control hx).exists

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.Edge.Internal.makeEdgeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal
