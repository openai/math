module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Local.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cylinder charts: metric, volume and masks

Volume densities are the square of the extraction half-density by
the conformal calculation. We also verify integrability equivalence
for data not known measurable, using time cells centered on the chart.

We verify zero-extension and periodization across the two kinds of
coordinates. Book comparison transfers jet control across the mask,
using the closedness of its supporting patch cube.
This finishes the local geometry API.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Local

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed
open Filter MeasureTheory

open Set Matrix
open scoped Topology

section

lemma norm_space (x : V 4) : ‖space x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x i.succ

lemma norm_split (x : V 4) : ‖x‖ = max |x 0| ‖space x‖ := by
  refine le_antisymm ?_ (max_le (norm_le_pi_norm x _) (norm_space x))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  cases i using Fin.cases with
  | zero => exact le_max_left ..
  | succ j => exact (norm_le_pi_norm (space x) j).trans (le_max_right ..)

lemma norm_vecT (t) (v : V 3) : ‖vecT t v‖ = max |t| ‖v‖ := by rw [norm_split, space_vecT, vecT_zero]

lemma space_cd : ContDiff ℝ ∞ (space : V 4 → V 3) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ

lemma Tube.contDiff_half (s : Patch) : ContDiff ℝ ∞ s.half :=
  contDiff_const.mul ((Stereo.contDiff_half _).comp space_cd)

namespace Strip

open Period

section
variable [Period]

lemma len_bound : 6.28 < len :=
  lt_of_lt_of_le (show 6.28 < 2 * Real.pi by linarith [Real.pi_gt_d2])
    (le_mul_of_one_le_right (by positivity) valid)

lemma lift_or (t : ℝ) : fold t = t ∨ len ≤ |t| + |fold t| := by
  obtain ⟨n,h⟩ := exists_fold t
  by_cases hn : n = 0
  · left; rwa [hn, zero_smul, add_zero] at h
  right
  have hs := abs_sub (fold t) t
  rw [show fold t - t = n • len by rw [h, add_sub_cancel_left],
    zsmul_eq_mul, abs_mul, abs_of_pos len_pos, add_comm] at hs
  exact (le_mul_of_one_le_left len_pos.le (by
    exact_mod_cast (Int.one_le_abs hn))).trans hs

lemma arc_eq (t u) (h : |t-u| ≤ len/2) : arc t u = |t-u| := by
  refine le_antisymm (arc_le ..) ?_
  rcases lift_or (t-u) with he|he
  · rw [arc, he]
  · unfold arc; linarith

lemma abs_le_arc (t u) (h : |t-u| ≤ 6.25) : |t-u| ≤ 256 * arc t u := by
  unfold arc
  rcases lift_or (t-u) with he|he
  · rw [he]; exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
  · linarith [len_bound]

lemma fold_meas : Measurable fold := by
  have h : fold = fun t => t - (⌊(t - -(len/2)) / len⌋ : ℤ) * len := by
    funext t
    rw [← toIcoDiv_eq_floor len_pos, ← zsmul_eq_mul, self_sub_toIcoDiv_zsmul]; rfl
  have hf : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    Monotone.measurable (fun _ _ h => Int.cast_le.mpr (Int.floor_mono h))
  rw [h]
  exact measurable_id.sub ((hf.comp ((measurable_id.sub measurable_const).div measurable_const)).mul
    measurable_const)

lemma lower (p q) : 0 ≤ cdist p q :=
  dist_nonneg.trans (le_max_right ..)

lemma comm (p q) : cdist p q = cdist q p :=
  by rw [cdist, arc_comm, dist_comm, cdist]

lemma upper (p q) : cdist p q ≤ dist p q := by
  rw [Prod.dist_eq, Real.dist_eq]
  exact max_le_max (arc_le ..) le_rfl

lemma triangle (p q r) : cdist p r ≤ cdist p q + cdist q r :=
  max_le ((arc_triangle _ q.1 _).trans (add_le_add (le_max_left ..) (le_max_left ..)))
    ((dist_triangle _ q.2 _).trans (add_le_add (le_max_right ..) (le_max_right ..)))

lemma per (p) : Per (cdist p) :=
  fun q => congrArg (fun t => max t (dist p.2 q.2)) (arc_periodic_right p.1 q.1)

lemma self (p) : cdist p p = 0 := by simp [cdist]

lemma continuous : Continuous (fun x : ESU × ESU => cdist x.1 x.2) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) ?_).continuous
  have h (x y : ESU × ESU) : cdist x.1 x.2 - cdist y.1 y.2 ≤ 2 * dist x y := by
    have h₁ : cdist x.1 y.1 ≤ dist x y := (upper ..).trans (le_max_left ..)
    have h₂ : cdist y.2 x.2 ≤ dist x y := by rw [comm]; exact (upper ..).trans (le_max_right ..)
    linarith [triangle x.1 y.1 x.2, triangle y.1 y.2 x.2]
  intro x y
  rw [Real.dist_eq, NNReal.coe_ofNat]
  exact abs_sub_le_iff.mpr ⟨h x y, by rw [dist_comm]; exact h y x⟩

lemma eq_in_cell {p q} {a : ℝ} (hd : cdist p q = 0)
    (hp : p.1 ∈ Ioc a (a+len)) (hq : q.1 ∈ Ioc a (a+len)) : p = q := by
  have ht := max_le_iff.mp hd.le
  refine Prod.ext ?_ (dist_eq_zero.mp (le_antisymm ht.2 dist_nonneg))
  have hz : |fold (p.1-q.1)| ≤ 0 := ht.1
  rcases lift_or (p.1-q.1) with he|he
  · simpa [he, sub_eq_zero] using hz
  have h : |p.1-q.1| < len := abs_sub_lt_iff.mpr
    ⟨by linarith [hp.2,hq.1], by linarith [hp.1,hq.2]⟩
  linarith

lemma zero_iff [BaseAPI] {p q} : cdist p q = 0 ↔ cylWrap p = cylWrap q := by
  rw [← (per p).wrap q, comm, ← (per _).wrap p, comm]
  constructor
  · intro h; exact eq_in_cell h (toIocMod_mem_Ioc ..) (toIocMod_mem_Ioc ..)
  · intro h; rw [h, self]

open Tube Patch

variable (s : Patch)

lemma measurable_focus : Measurable s.focus := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => exact (fold_meas.comp (measurable_fst.sub measurable_const)).div measurable_const
  | succ j =>
    simp only [focus, vecT_succ]
    exact (measurable_pi_apply _).comp ((Stereo.measurable_loc _).comp measurable_snd)

lemma per_valid : Per s.valid := fun _ => rfl

lemma per_focus : Per s.focus := by
  intro p
  change vecT (fold (p.1 + len - s.t) / 8) (s.sp.loc p.2) = _
  rw [add_sub_right_comm, fold_periodic (p.1 - s.t)]
  rfl

def start := s.t - len/2

lemma pt_cell {x} (hx : ‖x‖ ≤ 25/64) :
    (s.pt x).1 ∈ Ioc (start s) (start s + len) := by
  have h : |x 0| ≤ 25/64 := (norm_le_pi_norm x _).trans hx
  rw [abs_le] at h
  simp only [pt, start, mem_Ioc]
  constructor <;> linarith [len_bound]

lemma tight {x} (hx : ‖x‖ ≤ 25/64) :
    |(s.pt x).1 - s.t| < len/2 := by
  have h : |x 0| ≤ 25/64 := (norm_le_pi_norm x _).trans hx
  rw [abs_le] at h
  simp only [pt, abs_lt]
  constructor <;> linarith [len_bound]

lemma focus_pt {x} (hx : ‖x‖ ≤ 25/64) : s.focus (s.pt x) = x := by
  rw [focus, fold_self (tight s hx)]
  exact (sheet s).loc_pt x

lemma pt_focus {p} (hp : s.valid p) : cdist (s.pt (s.focus p)) p = 0 := by
  simp only [cdist, arc, pt, focus, vecT_zero, space_vecT, (Stereo.sheet _).pt_loc hp]
  obtain ⟨n,h⟩ := exists_fold (p.1-s.t)
  rw [h, show s.t + 8 * ((p.1 - s.t + n • len) / 8) - p.1 = 0 + n • len by ring,
    fold_add_zsmul]
  simp

lemma arc_of_focus {p} (hx : ‖s.focus p‖ ≤ 25/64) : arc p.1 s.t ≤ 8 * (25/64) := by
  have h : |fold (p.1-s.t) / 8| ≤ 25/64 := (norm_le_pi_norm (s.focus p) 0).trans hx
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<8)] at h
  unfold arc
  linarith

lemma adjust {p} (hx : ‖s.focus p‖ ≤ 25/64) :
    ∃ v : ℝ, s.focus =ᶠ[𝓝 p] (Patch.mk s.sp v).loc := by
  obtain ⟨n,h⟩ := exists_fold (p.1-s.t)
  let v := s.t - n • len
  have e (t : ℝ) : t - v = t - s.t + n • len := by unfold v; ring
  have ht : |p.1-v| < len/2 := by
    rw [e, ← h]
    exact (arc_of_focus s hx).trans_lt (by linarith [len_bound])
  refine ⟨v, ?_⟩
  have hc : ContinuousAt (fun q : ESU => |q.1-v|) p :=
    (continuous_fst.sub continuous_const).abs.continuousAt
  filter_upwards [hc (gt_mem_nhds ht)] with q hq
  have ef : fold (q.1-v) = q.1-v := fold_self hq
  rw [e, fold_add_zsmul, ← e] at ef
  rw [focus, ef]
  rfl

lemma cdAt_focus {p} (hp : s.valid p) (hx : ‖s.focus p‖ ≤ 25/64) :
    CdAt ESU (flat 4) ∞ s.focus p := by
  obtain ⟨v,he⟩ := adjust s hx
  exact ((sheet ⟨s.sp,v⟩).cdAt_loc hp).congr_of_eventuallyEq he

end

open Tube Patch

lemma near_pt {a b : ℝ} (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ [Period] (s : Patch) x, ‖x‖ ≤ a →
      ∀ q, cdist (s.pt x) q ≤ ε → s.valid q ∧ ‖s.focus q‖ < b := by
  obtain ⟨δ,hδ,h⟩ := Stereo.near_pt hab
  refine ⟨min δ (b-a), lt_min hδ (by linarith), ?_⟩
  intro _ s x hx q hq
  obtain ⟨hv,hx'⟩ := h s.sp _ ((norm_space _).trans hx) q.2
    ((le_max_right ..).trans (hq.trans (min_le_left ..)))
  have hu : arc q.1 (s.pt x).1 ≤ b-a := by
    rw [arc_comm]
    exact (le_max_left ..).trans (hq.trans (min_le_right ..))
  have ht : arc (s.pt x).1 s.t ≤ 8 * a := by
    refine (arc_le ..).trans ?_
    simp only [pt, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<8)]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans hx) (by norm_num)
  refine ⟨hv, ?_⟩
  rw [focus, norm_vecT]
  refine max_lt ?_ hx'
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<8), ← arc]
  linarith [arc_triangle q.1 (s.pt x).1 s.t]

lemma dist_pt : ∃ C : ℝ, 0 < C ∧ ∀ [Period] (s : Patch) (x y : V 4),
    ‖x‖ ≤ 25/64 → ‖y‖ ≤ 25/64 →
      cdist (s.pt x) (s.pt y) ≤ C * ‖x - y‖ ∧ ‖x - y‖ ≤ C * cdist (s.pt x) (s.pt y) := by
  obtain ⟨C,hC,h⟩ := Stereo.dist_pt (25/64)
  refine ⟨C+32, by linarith, ?_⟩
  intro _ s x y hx hy
  obtain ⟨hl,hr⟩ := h s.sp _ _ ((norm_space _).trans hx) ((norm_space _).trans hy)
  have e : |(s.pt x).1 - (s.pt y).1| = 8 * |(x-y) 0| := by
    simp only [pt, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, Pi.sub_apply]
    norm_num
  constructor
  · apply max_le
    · refine (arc_le ..).trans ?_
      rw [e]
      exact mul_le_mul (by linarith) (norm_le_pi_norm (x-y) 0) (abs_nonneg _) (by linarith)
    · exact hl.trans (mul_le_mul (by linarith) (norm_space (x-y)) (norm_nonneg _) (by linarith))
  · rw [norm_split]
    apply max_le
    · have ht := abs_le_arc (s.pt x).1 (s.pt y).1 (by
        rw [e]
        have he : |(x-y) 0| ≤ ‖x‖ + ‖y‖ :=
          (norm_le_pi_norm (x-y) 0).trans (norm_sub_le ..)
        linarith)
      rw [e] at ht
      apply le_trans _ (mul_le_mul (show 32 ≤ C+32 by linarith)
        (le_max_left ..) (arc_nonneg ..) (by linarith))
      linarith
    · exact hr.trans (mul_le_mul (by linarith) (le_max_right ..) dist_nonneg (by linarith))

lemma cover (p : ESU) : ∃ (s : Patch) (x : V 4), ‖x‖ ≤ 1/16 ∧ s.pt x = p := by
  obtain ⟨s,x,hx,he⟩ := Stereo.cover p.2
  refine ⟨⟨s,p.1⟩, vecT 0 x, ?_, ?_⟩
  · rw [norm_vecT]
    exact max_le (by norm_num) hx
  · simp [pt,he]

lemma cover_mesh [PaneAPI] [Period] (p : ESU) :
    ∃ i, (meshChart i).valid p ∧ ‖(meshChart i).focus p‖ ≤ 1/16 := by
  obtain ⟨b,hv,h⟩ := Stereo.cover_mesh p.2
  obtain ⟨i,hi⟩ := mark_near p.1
  refine ⟨(i,b), hv, ?_⟩
  rw [focus, norm_vecT]
  apply max_le _ h
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<8), ← arc]
  change arc p.1 (mark i) / 8 ≤ _
  linarith [paneStep_le]

lemma z_pt (s : Patch) (x) :
    ESU.z (s.pt x) = sph.factor ((16 : ℝ) • space x) * (16 * x 3) :=
  Stereo.z_pt _ _

lemma dense : Dense {q | ESU.z q ≠ 0} := by
  intro p
  obtain ⟨s,x,-,rfl⟩ := cover p
  have h (y : V 4) (hy : y 3 ≠ 0) : ESU.z (s.pt y) ≠ 0 := by
    rw [z_pt]
    exact mul_ne_zero (sph.factor_pos _).ne' (mul_ne_zero (by norm_num) hy)
  by_cases hx : x 3 = 0
  · let f (t : ℝ) := s.pt (x + fun _ => t)
    have hc : Continuous f := (sheet s).cd_pt.continuous.comp (by fun_prop)
    have h0 : (0:ℝ) ∈ closure (Ioi 0) := by simp
    have hm : MapsTo f (Ioi 0) {q | ESU.z q ≠ 0} :=
      fun t ht => h _ (by simpa [hx] using (show 0<t from ht).ne')
    have hz : f 0 = s.pt x := congrArg s.pt (add_zero x)
    rw [← hz]
    exact hm.closure hc h0
  · exact subset_closure (h _ hx)

lemma metric [BaseAPI] : GeoMetric :=
  ⟨self, comm, lower, triangle, upper, continuous, per, zero_iff, dense⟩

end Strip

/-! ## Volume transport -/

lemma Sheet.injective {n : ℕ} {M : Mfd n} {fr co valid pt loc freq cot}
    (h : Sheet M fr co valid pt loc freq cot) : Function.Injective pt :=
  Function.LeftInverse.injective h.loc_pt

namespace Stereo

lemma volume_change (s : SPatch) {K} (hk : MeasurableSet K) :
    Change volume K s.pt (fun x => s.half x ^ 2)
      (area3.restrict {q | s.valid q ∧ s.loc q ∈ K}) := by
  rw [show {q | s.valid q ∧ s.loc q ∈ K} = s.pt '' K from by
    ext p
    constructor
    · exact fun h => ⟨_, h.2, (sheet s).pt_loc h.1⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(sheet s).valid_pt x, by rwa [(sheet s).loc_pt]⟩]
  refine isVol_flat.change sph.isVol hk
    (fun x _ => (((sheet s).cd_pt x).hasJacAt (by simp)).hasJacWithinAt)
    (sheet s).injective.injOn ((contDiff_half s).continuous.pow 2).continuousOn ?_
  intro x _
  rw [S3.dens_eq_abs, ← abs_mul, ← det_mul, (sheet s).jac_pt, det_transpose, det_cot, one_mul]
lemma vol_le : ∃ C : ℝ, ∀ (p : S3) (r : ℝ), 0 ≤ r →
    area3.real {q | dist p q ≤ r} ≤ C * r ^ 3 := by
  refine ⟨max 512 (area3.real univ), fun p r hr => ?_⟩
  by_cases h : r ≤ 1
  · rw [show {q | dist p q ≤ r} = Metric.closedBall p r from by
      ext q; rw [Metric.mem_closedBall, mem_ofPred_eq, dist_comm]]
    exact (S3.area_closedBall p hr h).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · exact (measureReal_mono (subset_univ _)).trans ((le_max_right ..).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_of_not_ge h))))

lemma geo : GeoSPatch where
  valid_pt s := (sheet s).valid_pt
  loc_pt s := (sheet s).loc_pt
  pt_loc s := (sheet s).pt_loc
  cd_pt s := (sheet s).cd_pt
  cdAt_loc s := (sheet s).cdAt_loc
  isOpen_valid s := (sheet s).isOpen_valid
  z_pt := z_pt
  measurable_loc := measurable_loc
  valid_of_facing := valid_of_facing
  near_facing := near_facing
  dist_pt := dist_pt _
  near_pt _ := near_pt
  cover := cover
  cover_mesh := cover_mesh
  vol_le := vol_le
  integral_pt s _ hm _ := (volume_change s hm).integral
  integrableOn_pt s _ hm _ := (volume_change s hm).integrable

end Stereo

namespace Cell

open Period Tube Strip

lemma volume_change (s : Patch) {K} (hk : MeasurableSet K) :
    Change volume K s.pt (fun x => s.half x ^ 2) (volESU.restrict (s.pt '' K)) := by
  refine isVol_flat.change ESU.isVol hk
    (fun x _ => (((sheet s).cd_pt x).hasJacAt (by simp)).hasJacWithinAt)
    (sheet s).injective.injOn ((contDiff_half s).continuous.pow 2).continuousOn ?_
  intro x _
  have hd (p : ESU) : 1 * sph.dens p.2 = |(ESU.coframe p).det| := by
    rw [one_mul, ESU.coframe, ESU.spatialBlock_det, S3.dens_eq_abs]
  rw [hd, ← abs_mul, ← det_mul, (sheet s).jac_pt, det_transpose, det_cot, one_mul]

variable [BaseAPI]

lemma same [Period] {V : Set ESU} (hv : MeasurableSet V)
    (hw : ∀ p, cylWrap p ∈ V ↔ p ∈ V) (a : ℝ) {W : Set ESU}
    (he : V ∩ (Ioc a (a+len) ×ˢ univ) = W) :
    MeasurePreserving cylWrap (volESU.restrict W) (cylVol.restrict V) := by
  have h := (mp_cylWrap a).restrict_preimage hv
  rwa [cellVol, show cylWrap ⁻¹' V = V from Set.ext hw, Measure.restrict_restrict hv, he] at h
lemma transfer [Period] (s : Patch) {K} (hk : MeasurableSet K) (hK : ∀ x ∈ K, ‖x‖ ≤ 25/64)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ESU → E) :
    let V := {p | s.valid p ∧ s.focus p ∈ K}
    let g := fun x => (s.half x ^ 2) • f (cylWrap (s.pt x))
    (IntegrableOn f V cylVol ↔ IntegrableOn g K) ∧
      (∫ p in V, f p ∂cylVol) = ∫ x in K, g x := by
  intro V g
  let W := s.pt '' K
  have hv : MeasurableSet V :=
    (sheet s).isOpen_valid.measurableSet.inter (hk.preimage (measurable_focus s))
  have wrap (p) : cylWrap p ∈ V ↔ p ∈ V :=
    and_congr (iff_of_eq ((per_valid s).wrap p)) (by rw [(per_focus s).wrap p])
  have he : V ∩ (Ioc (start s) (start s + len) ×ˢ univ) = W := by
    ext p
    constructor
    · rintro ⟨⟨hp,hx⟩, h⟩
      exact ⟨_, hx, eq_in_cell (pt_focus s hp) (pt_cell s (hK _ hx)) h.1⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨(sheet s).valid_pt x, by rwa [focus_pt s (hK _ hx)]⟩,
        pt_cell s (hK _ hx), trivial⟩
  have hw : MeasurableSet W := he ▸ hv.inter (measurableSet_Ioc.prod MeasurableSet.univ)
  have hc (p : W) := (Set.ext_iff.mp he p).mpr p.2
  have hm := (same hv wrap _ he).comp (measurePreserving_subtype_coe hw)
  have : StandardBorelSpace W := hw.standardBorel
  have hi := hm.measurable.measurableEmbedding (by
    intro p q hp
    exact Subtype.ext (eq_in_cell (zero_iff.mpr hp) (hc p).2.1 (hc q).2.1))
  constructor
  · exact (hm.integrable_comp_emb hi).symm.trans
      ((integrableOn_iff_comap_subtypeVal hw).symm.trans
        ((volume_change s hk).integrable (f ∘ cylWrap)))
  · exact (hm.integral_comp hi f).symm.trans
      ((integral_subtype_comap hw (f ∘ cylWrap)).trans ((volume_change s hk).integral (f ∘ cylWrap)))

lemma vol_le : ∃ C : ℝ, ∀ [Period] (p : ESU) (r : ℝ), 0 ≤ r →
    cylVol.real {q | cdist p q ≤ r} ≤ C * r ^ 4 := by
  obtain ⟨C,hC⟩ := Stereo.vol_le
  refine ⟨2*C, ?_⟩
  intro _ p r hr
  let V := {q | cdist p q ≤ r}
  let a := p.1 - len/2
  let W := V ∩ (Ioc a (a+len) ×ˢ univ)
  have hv : MeasurableSet V :=
    measurableSet_le (Strip.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      measurable_const
  have wrap (q) : cylWrap q ∈ V ↔ q ∈ V := by
    simp only [V, mem_ofPred_eq, (per p).wrap q]
  have hm : volESU.real W = cylVol.real V := by
    simpa [W, Measure.real] using
      (same hv wrap a rfl).measureReal_preimage MeasurableSet.univ.nullMeasurableSet
  let Z := Icc (p.1-r) (p.1+r) ×ˢ {q | dist p.2 q ≤ r}
  have hz : W ⊆ Z := by
    rintro q ⟨hq, ⟨h₁,h₂⟩, -⟩
    have ht : arc p.1 q.1 ≤ r ∧ dist p.2 q.2 ≤ r := max_le_iff.mp hq
    unfold a at h₁ h₂
    rw [arc_eq p.1 q.1 (abs_le.mpr ⟨by linarith, by linarith⟩), abs_le] at ht
    exact ⟨⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩, ht.2⟩
  rw [← hm]
  have hf : volESU Z ≠ ⊤ := by
    rw [volESU, Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_Icc_lt_top).ne (measure_ne_top _ _)
  refine (measureReal_mono hz hf).trans ?_
  rw [Measure.real, volESU, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
    show p.1 + r - (p.1-r) = 2 * r by ring, ENNReal.toReal_ofReal (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hC p.2 r hr) (by positivity)).trans_eq (by ring)

lemma geo [PaneAPI] : GeoPatch where
  valid_pt s := (sheet s).valid_pt
  loc_pt s := (sheet s).loc_pt
  pt_loc s := (sheet s).pt_loc
  cd_pt s := (sheet s).cd_pt
  cdAt_loc s := (sheet s).cdAt_loc
  isOpen_valid s := (sheet s).isOpen_valid
  z_pt := z_pt
  measurable_focus := measurable_focus
  per_valid := per_valid
  per_focus := per_focus
  focus_pt := focus_pt
  pt_focus := pt_focus
  cdAt_focus := cdAt_focus
  dist_pt := dist_pt
  near_pt _ := near_pt
  cover := cover
  cover_mesh := cover_mesh
  vol_le := vol_le
  integral_pt s _ hm hK _ _ _ f := (transfer s hm hK f).2
  integrableOn_pt s _ hm hK _ _ _ f := (transfer s hm hK f).1

end Cell

/-! ## Uniform passage for jets -/

def Compares {n : ℕ} (M : Mfd n) (fr : M → Mat n n) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (pt : V n → M) (C : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ 25/64 → ∀ f : M → E, CmAt M k f (pt x) →
    frNorm M fr k f (pt x) ≤ C * jnorm k (f ∘ pt) x ∧
    jnorm k (f ∘ pt) x ≤ C * frNorm M fr k f (pt x)

structure Book {n : ℕ} (M : Mfd n) (fr co : M → Mat n n)
    (S : Type) (valid : S → M → Prop) (pt : S → V n → M)
    (loc : S → M → V n) (freq cot : S → V n → Mat n n) : Prop where
  page (s : S) : Sheet M fr co (valid s) (pt s) (loc s) (freq s) (cot s)
  compare (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ∃ C, 0 < C ∧ ∀ s, Compares M fr E k (pt s) C

def Jets {n : ℕ} (M : Mfd n) (fr : M → Mat n n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Budget) (A : Hy ℝ)
    (f : Hy (M → E)) (p : Hy M) : Prop :=
  ∀ k : ℕ, Ev (CmAt M k f p) ∧ frNorm M fr k f p ≲[b] A

lemma nat_le_inf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)

private lemma extend {b : Budget} {x y z : Hy ℝ} (hy : y ≲[b] z) (C : ℝ)
    (h : Ev (0 ≤ x ∧ x ≤ C * y)) : x ≲[b] z := by
  have hh : C*y ≲[b] z := by
    simpa only [one_mul] using (Budget.Bound.const C).mul hy
  exact (Budget.Bound.of_le (ev_and.mp h).1 (ev_and.mp h).2).trans hh

lemma jet_compact_cube {n} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {x : Hy (V n)} (hx : Ev (‖x‖ ≤ 25/64))
    {f : V n → E} (hf : ContDiff ℝ ∞ f) : AllJetAt b 1 f x :=
  AllJetAt.of_compact (isCompact_closedBall 0 (25/64)) (fun _ _ => hf.contDiffAt)
    (by simpa only [mem_closedBall_zero_iff])

lemma Jets.congr_point {n} {M : Mfd n} {fr : M → Mat n n}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
    {f : Hy (M → E)} {p q : Hy M} (hp : Jets M fr b A f p) (h : Ev (p = q)) :
    Jets M fr b A f q := by
  intro k
  refine ⟨?_, extend (hp k).2 1 ?_⟩
  · filter_upwards [(hp k).1,h] with _ hp he
    rwa [← he]
  · filter_upwards [h] with _ he
    exact ⟨frNorm_nonneg, by rw [he, one_mul]⟩

namespace Book

variable {n : ℕ} {M : Mfd n} {fr co : M → Mat n n}
  {S : Type} {valid : S → M → Prop} {pt : S → V n → M}
  {loc : S → M → V n} {freq cot : S → V n → Mat n n}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mono (k : ℕ) (s) : Monotone (Compares M fr E k (pt s)) := by
  intro C D h he x hx f hf
  exact ⟨(he _ hx _ hf).1.trans (mul_le_mul_of_nonneg_right h (jnorm_nonneg ..)),
    (he _ hx _ hf).2.trans (mul_le_mul_of_nonneg_right h frNorm_nonneg)⟩

variable (B : Book M fr co S valid pt loc freq cot)
include B

lemma jet_iff {b : Budget} {A : Hy ℝ} {f : Hy (M → E)}
    {s : Hy S} {x : Hy (V n)} (hx : Ev (‖x‖ ≤ 25/64)) :
    AllJetAt b A (f ∘ pt s) x ↔ Jets M fr b A f (pt s x) := by
  constructor
  · intro hf k
    have hd : Ev (CmAt M k f (pt s x)) := by
      filter_upwards [(hf k).cd] with _ h
      exact ((B.page s).cmAt_pt (nat_le_inf k)).mpr h
    obtain ⟨C, -, hc⟩ := B.compare E k
    refine ⟨hd, extend (hf k).bound C ?_⟩
    filter_upwards [hx, hd] with _ hx hd
    exact ⟨frNorm_nonneg, (hc s _ hx _ hd).1⟩
  · intro hf k
    obtain ⟨C, -, hc⟩ := B.compare E k
    refine ⟨?_, extend (hf k).2 C ?_⟩
    · filter_upwards [(hf k).1] with _ h
      exact ((B.page s).cmAt_pt (nat_le_inf k)).mp h
    · filter_upwards [hx, (hf k).1] with _ hx hd
      exact ⟨jnorm_nonneg .., (hc s _ hx _ hd).2⟩

lemma jet_transition (s t : Hy S) (b : Budget) {x : Hy (V n)}
    (hx : Ev (‖x‖ ≤ 25/64)) (hv : Ev (valid t (pt s x)))
    (ht : Ev (‖loc t (pt s x)‖ ≤ 25/64)) :
    AllJetAt b 1 (loc t ∘ pt s) x := by
  have hh : AllJetAt b 1 (loc t ∘ pt t) (loc t (pt s x)) :=
    (jet_compact_cube ht contDiff_id).congr (.of_forall fun [_] =>
      Eventually.of_forall (B.page t).loc_pt)
  exact (B.jet_iff hx).mpr (((B.jet_iff ht).mp hh).congr_point (by
    filter_upwards [hv] with _ hv
    exact (B.page t).pt_loc hv))

lemma jac_transition (s t) {x} (hv : valid t (pt s x)) :
    (cot t (loc t (pt s x)))ᵀ * jac (flat n) (flat n) (loc t ∘ pt s) x =
      (cot s x)ᵀ := by
  have hd := ((B.page t).cdAt_loc hv).comp (M := flat n) (N := M)
    (P := flat n) (f := pt s) (g := loc t) x ((B.page s).cd_pt x)
  have he : pt t ∘ (loc t ∘ pt s) =ᶠ[𝓝 x] pt s := by
    filter_upwards [((B.page s).cd_pt x).continuousAt
      ((B.page t).isOpen_valid.mem_nhds hv)] with y hy
    exact (B.page t).pt_loc hy
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  have h := jac_comp (M := flat n) (N := flat n) (P := M)
    (f := loc t ∘ pt s) (g := pt t) x (((B.page t).cd_pt _).of_le h1) (hd.of_le h1)
  simp only [Function.comp_apply] at h
  rw [← (B.page t).jac_pt, Matrix.mul_assoc, ← h, jac_congr he, (B.page t).pt_loc hv,
    (B.page s).jac_pt]

lemma jnorm_pt (k : ℕ) :
    ∃ C : ℝ, ∀ s x, ‖x‖ ≤ 25/64 →
      ∀ f : M → E, CmAt M k f (pt s x) →
      (∀ A, (∀ l : List (Fin n), l.length ≤ k → ‖frDs M fr l f (pt s x)‖ ≤ A) →
        jnorm k (f ∘ pt s) x ≤ C * A) ∧
      (∀ l : List (Fin n), l.length ≤ k →
        ‖frDs M fr l f (pt s x)‖ ≤ C * jnorm k (f ∘ pt s) x) := by
  obtain ⟨C,hC,h⟩ := B.compare E k
  refine ⟨C, fun s x hx f hf => ?_⟩
  obtain ⟨h₁,h₂⟩ := h s x hx f hf
  exact ⟨fun _ ha => h₂.trans (mul_le_mul_of_nonneg_left (frNorm_le_iff.mpr ha) hC.le),
    frNorm_le_iff.mp h₁⟩

end Book

lemma finite_jet {n} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Hy SPatch)
    {b : Budget} {x : Hy (V n)} (hx : Ev (‖x‖ ≤ 25/64))
    (f : SPatch → V n → E) (hf : ∀ s, ContDiff ℝ ∞ (f s)) :
    AllJetAt b 1 (f s) x := by
  obtain ⟨t,h⟩ : ∃ t : SPatch, Ev (s = t) := by
    have he : Ev (s = ⟨true⟩ ∨ s = ⟨false⟩) := .of_forall fun [_] => by
      rcases s with ⟨_|_⟩ <;> simp
    rcases ev_or.mp he with h|h <;> exact ⟨_, h⟩
  refine (jet_compact_cube hx (hf t)).congr ?_
  filter_upwards [h] with _ h
  rw [h]

namespace SpatialJets

open Stereo

lemma book : Book S3 S3.frame S3.coframe SPatch SPatch.valid SPatch.pt SPatch.loc
    SPatch.freq SPatch.cot where
  page := sheet
  compare E _ _ k :=
    both (fun s => (sheet s).compare E k _) (Book.mono k)

lemma diff : GeoDiffSPatch where
  half_pos := half_pos
  jac_pt s := (sheet s).jac_pt
  freq_cot s := (sheet s).freq_cot
  cot_freq s := (sheet s).cot_freq
  det_cot := det_cot
  cmAt_pt s _ _ _ _ _ hn _ := (sheet s).cmAt_pt hn
  deriv_loc s := (sheet s).deriv_loc
  deriv_pt s := (sheet s).deriv_pt
  fderiv_pt s := (sheet s).fderiv_pt
  jnorm_pt := book.jnorm_pt
  contDiff_half := contDiff_half
  contDiff_cot s := (sheet s).contDiff_cot
  contDiff_freq s := (sheet s).contDiff_freq
  jet_half s _ _ hx := finite_jet s hx _ contDiff_half
  jet_cot s _ _ hx := finite_jet s hx _ (fun t => (sheet t).contDiff_cot)
  jet_freq s _ _ hx := finite_jet s hx _ (fun t => (sheet t).contDiff_freq)
  jet_half_inv s _ _ hx := finite_jet s hx _ (fun t =>
    (contDiff_half t).inv (fun _ => (half_pos _ _).ne'))
  jac_transition s t _ hv _ := book.jac_transition s t hv
  jet_transition := book.jet_transition
  coord_diff := coord_diff
  freq_diff := freq_diff
  loc_mul := loc_mul

end SpatialJets

namespace TubeJets

open Tube

lemma book : Book ESU ESU.frame ESU.coframe Patch Patch.valid Patch.pt Patch.loc
    Patch.freq Patch.cot where
  page := sheet
  compare E _ _ k := by
    obtain ⟨C,hC,h⟩ : ∃ C, 0 < C ∧ ∀ s, Compares ESU ESU.frame E k (Patch.pt ⟨s,0⟩) C :=
      Stereo.both (fun s => (sheet ⟨s,0⟩).compare E k _) (fun s => Book.mono k _)
    refine ⟨C, hC, fun s x hx f hf => ?_⟩
    have he : ESU.shift s.t ∘ Patch.pt ⟨s.sp,0⟩ = s.pt := by
      funext y
      simp [ESU.shift, Patch.pt, add_comm]
    have he' : ESU.shift s.t (Patch.pt ⟨s.sp,0⟩ x) = s.pt x := congrFun he x
    rw [← he'] at hf
    have ht := h s.sp x hx (f ∘ ESU.shift s.t) (hf.comp _ (ESU.cd_shift _ _))
    rw [Function.comp_assoc, he] at ht
    have hd : frNorm ESU ESU.frame k (f ∘ ESU.shift s.t) (Patch.pt ⟨s.sp,0⟩ x) =
        frNorm ESU ESU.frame k f (s.pt x) := by
      rw [← he']
      exact eNorm_shift _ _ _ _
    rwa [hd] at ht

lemma diff : GeoDiffPatch where
  half_pos := half_pos
  jac_pt s := (sheet s).jac_pt
  freq_cot s := (sheet s).freq_cot
  cot_freq s := (sheet s).cot_freq
  det_cot := det_cot
  cmAt_pt s _ _ _ _ _ hn _ := (sheet s).cmAt_pt hn
  deriv_loc s := (sheet s).deriv_loc
  deriv_pt s := (sheet s).deriv_pt
  fderiv_pt s := (sheet s).fderiv_pt
  jnorm_pt := book.jnorm_pt
  contDiff_half := contDiff_half
  contDiff_cot s := (sheet s).contDiff_cot
  contDiff_freq s := (sheet s).contDiff_freq
  jet_half s _ _ hx := finite_jet s.sp hx _ (fun t => contDiff_half ⟨t,0⟩)
  jet_cot s _ _ hx := finite_jet s.sp hx _ (fun t => (sheet ⟨t,0⟩).contDiff_cot)
  jet_freq s _ _ hx := finite_jet s.sp hx _ (fun t => (sheet ⟨t,0⟩).contDiff_freq)
  jet_half_inv s _ _ hx := finite_jet s.sp hx _ (fun t =>
    (contDiff_half ⟨t,0⟩).inv (fun _ => (half_pos _ _).ne'))
  jac_transition s t x hv ht := by
    obtain ⟨v,he⟩ := Strip.adjust t ht
    rw [he.eq_of_nhds, jac_congr (he.comp_tendsto ((sheet s).cd_pt x).continuousAt)]
    exact book.jac_transition s ⟨t.sp,v⟩ hv
  jet_transition s t b x hx hv ht := by
    have hh : Ev (∃ v, t.focus =ᶠ[𝓝 (s.pt x)] (Patch.mk t.sp v).loc) := by
      filter_upwards [ht] with _ h
      exact Strip.adjust t h
    obtain ⟨v,he⟩ := ev_exists.mp hh
    have hs : Ev (‖(Patch.mk t.sp v).loc (s.pt x)‖ ≤ 25/64) := by
      filter_upwards [ht,he] with _ h e
      rwa [e.eq_of_nhds] at h
    apply (book.jet_transition s ⟨t.sp,v⟩ b hx hv hs).congr
    filter_upwards [he] with _ h
    exact h.comp_tendsto ((sheet s).cd_pt x).continuousAt

end TubeJets

end

/-! ### Masks and cube supports -/

open Micro

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Cube

lemma add (x : V n) (k : Λ n) : intoCube (x + grid k) = intoCube x := by
  funext i
  simpa [intoCube, grid] using toIcoMod_add_zsmul zero_lt_one (-(1/2)) (x i) (k i)

lemma shift (x : V n) : ∃ k : Λ n, intoCube x = x + grid k := by
  refine ⟨fun i => -toIcoDiv zero_lt_one (-(1/2)) (x i), ?_⟩
  funext i
  simpa only [intoCube, grid, sub_eq_add_neg, Pi.add_apply, Int.cast_neg, zsmul_eq_mul, mul_one] using
    (self_sub_toIcoDiv_zsmul zero_lt_one (-(1/2)) (x i)).symm

lemma norm (x : V n) : ‖intoCube x‖ ≤ 1/2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
  obtain ⟨a,b⟩ := toIcoMod_mem_Ico zero_lt_one (-(1/2)) (x i)
  exact abs_le.mpr ⟨a, b.le.trans (by norm_num)⟩

lemma eq {x : V n} (hx : ‖x‖ < 1/2) : intoCube x = x := by
  funext i
  apply (toIcoMod_eq_self _).mpr
  have h : |x i| < 1/2 := (norm_le_pi_norm x i).trans_lt hx
  rw [abs_lt] at h
  exact ⟨h.1.le, h.2.trans_le (by norm_num)⟩
lemma recenter (x y : V n) : intoCube (y-x+intoCube x) = intoCube y := by
  obtain ⟨k,h⟩ := shift x
  rw [h, ← add_assoc, sub_add_cancel, add]

lemma eventually_cube {x : V n} (hx : ‖intoCube x‖ < 1/2) :
    ∀ᶠ y in 𝓝 x, intoCube y = y-x+intoCube x := by
  have h : ContinuousAt (fun y => ‖y-x+intoCube x‖) x := by fun_prop
  filter_upwards [h (gt_mem_nhds (show ‖x-x+intoCube x‖ < 1/2 by simpa using hx))] with y hy
  exact (recenter x y).symm.trans (eq hy)

lemma continuous : Continuous (fun x : V n => ‖intoCube x‖) := by
  have h (x y : V n) : ‖intoCube y‖ - ‖intoCube x‖ ≤ dist y x := by
    rw [sub_le_iff_le_add, dist_eq_norm, ← recenter x y]
    apply le_trans _ (norm_add_le ..)
    rcases lt_or_ge ‖y-x+intoCube x‖ (1/2) with h | h
    · rw [eq h]
    · exact (norm _).trans h
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_sub_le_iff.mpr ⟨h y x, by rw [dist_comm]; exact h x y⟩

lemma tper {E : Type} (f : V n → E) : TPer (f ∘ intoCube) :=
  fun x k => congrArg f (add x k)

lemma pull {M : Mfd n} {pt : V n → M} (hp : Cd (flat n) M ∞ pt)
    {half : V n → ℝ} (hh : ContDiff ℝ ∞ half) {k : ℕ∞ω}
    {d : V n → ℝ} (hs : InCube d) (hk : k ≤ ∞) (hd : ContDiff ℝ k d)
    {f : M → E} (hf : ∀ x, ‖x‖ ≤ 25/64 → CmAt M k f (pt x)) :
    ContDiff ℝ k ((fun y => (d y * half y) • f (pt y)) ∘ intoCube) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases le_or_gt ‖intoCube x‖ (25/64) with hx|hx
  · have he : ContDiffAt ℝ k intoCube x :=
      ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const).congr_of_eventuallyEq
        (eventually_cube (hx.trans_lt (by norm_num)))
    have hj := cmAt_flat_iff.mp ((hf _ hx).comp _ ((hp _).of_le hk))
    exact ((hd.mul (hh.of_le hk)).contDiffAt.smul hj).comp x he
  · refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
    filter_upwards [continuous.continuousAt (lt_mem_nhds hx)] with y hy
    simp [hs _ hy]

end Cube

open Classical in
def paste {X E : Type} [Zero E] (valid : X → Prop) (focus : X → V n)
    (g : V n → E) (p : X) := if valid p then g (focus p) else 0

structure Window (M : Mfd n) (valid : M → Prop) (focus : M → V n) : Prop where
  closed : IsClosed {p | valid p ∧ ‖focus p‖ ≤ 25/64}
  near : IsOpen {p | valid p}
  cd {p} : valid p → ‖focus p‖ ≤ 25/64 → CdAt M (flat n) ∞ focus p

namespace Window

variable {M : Mfd n} {valid : M → Prop} {focus : M → V n}
  (h : Window M valid focus)
include h

lemma outside {p : M} (hp : ¬(valid p ∧ ‖focus p‖ ≤ 25/64)) :
    ∀ᶠ q in 𝓝 p, ¬(valid q ∧ ‖focus q‖ ≤ 25/64) :=
  h.closed.isOpen_compl.mem_nhds hp

lemma paste_zero {E : Type} [Zero E] {g : V n → E}
    (hs : ∀ x, 25/64 < ‖x‖ → g x = 0)
    {p} (hp : ¬(valid p ∧ ‖focus p‖ ≤ 25/64)) :
    paste valid focus g =ᶠ[𝓝 p] 0 := by
  filter_upwards [h.outside hp] with q hq
  rw [paste]
  split
  · exact hs _ (lt_of_not_ge (fun a => hq ⟨‹_›,a⟩))
  · rfl

lemma cm {g : V n → E} {k : ℕ∞ω} (hk : k ≤ ∞)
    (hs : ∀ x, 25/64 < ‖x‖ → g x = 0)
    (hg : ∀ x, ‖x‖ ≤ 25/64 → ContDiffAt ℝ k g x) :
    Cm M k (paste valid focus g) := by
  intro p
  by_cases hp : valid p ∧ ‖focus p‖ ≤ 25/64
  · refine ((cmAt_flat_iff.mpr (hg _ hp.2)).comp p
      ((h.cd hp.1 hp.2).of_le hk)).congr_of_eventuallyEq ?_
    filter_upwards [h.near.mem_nhds hp.1] with q hq
    exact ite_eq_left hq
  · exact cmAt_const.congr_of_eventuallyEq (h.paste_zero hs hp)

lemma push {half : V n → ℝ} (hh : ContDiff ℝ ∞ half) (hp : ∀ x, 0 < half x)
    {k : ℕ∞ω} {d : V n → ℝ} (hs : InCube d) (hk : k ≤ ∞) (hd : ContDiff ℝ k d)
    {g : V n → E} (hg : ∀ x, ‖x‖ ≤ 25/64 → ContDiffAt ℝ k g x) :
    Cm M k (paste valid focus (fun y => (d y / half y) • g y)) :=
  h.cm hk (fun x hx => by simp [hs x hx]) (fun x hx =>
    (hd.div (hh.of_le hk) (fun x => (hp x).ne')).contDiffAt.smul (hg x hx))

end Window

lemma sw (s : SPatch) : Window S3 s.valid s.loc where
  near := (Stereo.sheet s).isOpen_valid
  cd hp _ := (Stereo.sheet s).cdAt_loc hp
  closed := by
    have he : {p | s.valid p ∧ ‖s.loc p‖ ≤ 25/64} =
        s.pt '' Metric.closedBall 0 (25/64) := by
      ext p
      constructor
      · exact fun hp => ⟨_, mem_closedBall_zero_iff.mpr hp.2, (Stereo.sheet s).pt_loc hp.1⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨(Stereo.sheet s).valid_pt _, by
          rw [(Stereo.sheet s).loc_pt]
          exact mem_closedBall_zero_iff.mp hx⟩
    rw [he]
    exact ((isCompact_closedBall ..).image (Stereo.sheet s).cd_pt.continuous).isClosed

lemma sphys : GeoPhysSPatch where
  not_mem_cube s := (sw s).outside
  cm_weight s _ hs _ hk hd := (sw s).cm hk hs (fun _ _ => hd.contDiffAt)
  cm_pushFn s _ hs _ hk hd _ _ _ _ hg :=
    (sw s).push (Stereo.contDiff_half _) (Stereo.half_pos _) hs hk hd hg
  tper_pullFn s d _ _ f := Cube.tper (fun y => (d y * s.half y) • f (s.pt y))
  contDiff_pullFn s _ hs _ hk hd _ _ _ _ hf :=
    Cube.pull (Stereo.sheet s).cd_pt (Stereo.contDiff_half _) hs hk hd hf

lemma tw [Period] (s : Patch) : Window ESU s.valid s.focus where
  near := (Tube.sheet s).isOpen_valid
  cd := Strip.cdAt_focus s
  closed := by
    have hc : Continuous (fun p : ESU => arc p.1 s.t) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
      intro p q
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      exact (arc_sub_arc_le ..).trans ((arc_le ..).trans (le_max_left ..))
    have he : {p | s.valid p ∧ ‖s.focus p‖ ≤ 25/64} =
        (fun p : ESU => p.2) ⁻¹' {q | s.sp.valid q ∧ ‖s.sp.loc q‖ ≤ 25/64} ∩
          {p | arc p.1 s.t / 8 ≤ 25/64} := by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Patch.valid, Patch.focus,
        norm_vecT, max_le_iff, abs_div, abs_of_pos (by norm_num : (0:ℝ)<8), arc]
      tauto
    rw [he]
    exact ((sw s.sp).closed.preimage continuous_snd).inter
      (isClosed_le (hc.div_const _) continuous_const)

lemma per_paste [Period] (s : Patch) {E : Type} [Zero E] (g : V 4 → E) :
    Per (paste s.valid s.focus g) := by
  intro p
  simp only [paste, Strip.per_focus s p]
  rfl

lemma coeff_iff [HPeriod] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E)} :
    Coeff b A f ↔ Ev (Per f) ∧ ∀ p, Jets ESU ESU.frame b A f p := by
  constructor
  · intro hf
    refine ⟨hf.per, fun p k => ⟨?_, ?_⟩⟩
    · filter_upwards [hf.cm k] with _ h
      exact h p
    · have h (s : Finset (List (Fin 4))) : (∑ l ∈ s, ‖Ederivs l f p‖) ≲[b] A := by
        induction s using Finset.induction with
        | empty => simp only [Finset.sum_empty]; exact .zero
        | @insert l s h ih =>
          simp only [Finset.sum_insert h]
          exact (hf.bound l p).add ih
      refine Budget.Bound.trans ?_ (h (frWords 4 k))
      apply Budget.Bound.of_le (.of_forall frNorm_nonneg)
      exact .of_forall (frNorm_le_iff.mpr fun l hl =>
        Finset.single_le_sum (f := fun i => ‖Ederivs i f p‖)
          (fun _ _ => norm_nonneg _) (mem_frWords.mpr hl))
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun k => ev_forall.mpr fun p => (h p k).1, fun l p =>
      Budget.Bound.trans
        (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_frDs_le_frNorm le_rfl)))
        (h p l.length).2⟩

lemma tphys : GeoPhysPatch where
  not_mem_cube s := (tw s).outside
  cm_weight s _ hs _ hk hd := (tw s).cm hk hs (fun _ _ => hd.contDiffAt)
  cm_pushFn s _ hs _ hk hd _ _ _ _ hg :=
    (tw s).push (Tube.contDiff_half _) (Tube.half_pos _) hs hk hd hg
  tper_pullFn s d _ _ f := Cube.tper (fun y => (d y * s.half y) • f (s.pt y))
  contDiff_pullFn s _ hs _ hk hd _ _ _ _ hf :=
    Cube.pull (Tube.sheet s).cd_pt (Tube.contDiff_half _) hs hk hd hf
  per_weight s d := per_paste s d
  per_pushFn s d _ _ _ g := per_paste s (fun y => (d y / s.half y) • g y)
  jet_of_coeff _ _ _ _ hf _ hx := (TubeJets.book.jet_iff hx).mpr ((coeff_iff.mp hf).2 _)

lemma chart_test [HPeriod] {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E)} :
    Coeff b A f ↔ Ev (Per f) ∧ ∀ (s : Hy Patch) (x : Hy (V 4)),
      Ev (‖x‖ ≤ 1/4) → AllJetAt b A (fun z => f (s.pt z)) x := by
  constructor
  · intro hf
    refine ⟨hf.per, fun s _ hx => tphys.jet_of_coeff s hf ?_⟩
    filter_upwards [hx] with _ h
    exact h.trans (by norm_num)
  · rintro ⟨hp,h⟩
    refine coeff_iff.mpr ⟨hp, fun p => ?_⟩
    obtain ⟨s,hs⟩ := ev_exists.mp (.of_forall (Strip.cover p))
    obtain ⟨x,hx⟩ := ev_exists.mp hs
    obtain ⟨hx,he⟩ := ev_and.mp hx
    refine ((TubeJets.book.jet_iff ?_).mp (h s x ?_)).congr_point he
    all_goals
      filter_upwards [hx] with _ h
      exact h.trans (by norm_num)

lemma coeff_paste [HPeriod] {b : Budget} {A : Hy ℝ} (t : Hy Patch)
    {g : Hy (V 4 → E)} (hs : Ev (∀ y, 25/64 < ‖y‖ → g y = 0))
    (hj : ∀ x : Hy (V 4), Ev (‖x‖ ≤ 25/64) → AllJetAt b A g x) :
    Coeff b A (paste t.valid t.focus g) := by
  refine chart_test.mpr ⟨.of_forall (per_paste t g), fun s x hx => ?_⟩
  have hc : Ev (‖x‖ ≤ 25/64) := by
    filter_upwards [hx] with _ h
    exact h.trans (by norm_num)
  by_cases h : Ev (t.valid (s.pt x) ∧ ‖t.focus (s.pt x)‖ ≤ 25/64)
  · obtain ⟨hv,ht⟩ := ev_and.mp h
    have he := TubeJets.diff.jet_transition s t b hc hv ht
    apply (he.comp_left (hj _ ht)).congr
    filter_upwards [hv] with _ hv
    filter_upwards [((Tube.sheet s).cd_pt x).continuousAt ((tw t).near.mem_nhds hv)] with y hy
    exact ite_eq_left hy
  · refine AllJetAt.zero.congr ?_
    filter_upwards [hs, ev_not.mpr h] with _ hs ht
    exact ((tw t).paste_zero hs ht).comp_tendsto ((Tube.sheet s).cd_pt x).continuousAt

lemma bump_mk {b : Budget} {A : Hy ℝ} {d : Hy (V n → ℝ)}
    (hs : ∃ r < (25/64 : ℝ), Ev (∀ y, r < ‖y‖ → d y = 0))
    (hj : ∀ x : Hy (V n), Ev (‖x‖ ≤ 25/64) → AllJetAt b A d x) : Bump b A d := by
  refine ⟨hs, fun x => ?_⟩
  by_cases hx : Ev (‖x‖ ≤ 25/64)
  · exact hj x hx
  · obtain ⟨r,hr,h⟩ := hs
    refine AllJetAt.zero.congr ?_
    filter_upwards [h, ev_not.mpr hx] with _ h hx
    exact (continuous_norm.continuousAt.eventually
      (lt_mem_nhds (hr.trans (lt_of_not_ge hx)))).mono fun y hy => h y hy

lemma bumps : GeoBump where
  product hd hf := by
    refine bump_mk ?_ (fun x hx => (hd.jet x).mul (hf x hx))
    obtain ⟨r,hr,h⟩ := hd.supp
    refine ⟨r,hr, ?_⟩
    filter_upwards [h] with _ h y hy
    rw [h y hy, zero_mul]
  of_standard b _ hd _ hr hs :=
    bump_mk ⟨_,hr,.of_forall hs⟩ (fun _ hx => jet_compact_cube hx hd)
  coeff_weight hd s := by
    refine coeff_paste s ?_ (fun x _ => hd.jet x)
    exact hd.inCube
  coeff_pushFn := by
    intro _ b A B d hd s E _ _ f hf
    refine coeff_paste (g := fun y => (d y / s.half y) • f y) s ?_ (fun x hx => ?_)
    · filter_upwards [hd.inCube] with _ h y hy
      rw [h y hy, zero_div, zero_smul]
    · simpa only [div_eq_mul_inv, mul_one] using
        ((hd.jet x).mul (TubeJets.diff.jet_half_inv s _ hx)).smul (hf x hx)
  uniform_supp := by
    intro n b A ι _ d hd
    obtain ⟨u, hm, hu, ht⟩ := exists_seq_strictMono_tendsto (25/64 : ℝ)
    have h : ∃ k : ℕ, Ev (∀ x : V n, u k < ‖x‖ → ∀ i, d i x = 0) := by
      apply uniformize (fun k x => u k < ‖x‖ → ∀ i, d i x = 0)
      · exact .of_forall (fun x _ _ he h₁ hx => h₁ ((hm.monotone he).trans_lt hx))
      · intro x
        let i : [UIdx] → ι := Classical.epsilon (fun i => d i x ≠ 0)
        obtain ⟨r,hr,hs⟩ := (hd i).supp
        obtain ⟨k,hk⟩ : ∃ k, r < u k := (ht.eventually (lt_mem_nhds hr)).exists
        refine ⟨k, ?_⟩
        filter_upwards [hs] with _ hs hx j
        by_contra hj
        exact Classical.epsilon_spec (p := fun i => d i x ≠ 0)
          ⟨j,hj⟩ (hs x (hk.trans hx))
    obtain ⟨k,hk⟩ := h
    refine ⟨u k, hu k, ?_⟩
    filter_upwards [hk] with _ h i x hx
    exact h _ hx i

namespace Mesh

open Real Stereo

lemma exists_cube_cap {r R : ℝ} (h : r < R) :
    ∃ d : V n → ℝ, ContDiff ℝ ∞ d ∧ (∀ x, ‖x‖ ≤ r → d x = 1) ∧
      ∀ x, R ≤ ‖x‖ → d x = 0 := by
  rcases lt_or_ge r 0 with hr|hr
  · exact ⟨_, contDiff_const, fun x hx => ((norm_nonneg x).not_gt (hx.trans_lt hr)).elim,
      fun _ _ => rfl⟩
  have hR := hr.trans_lt h
  have hsq : 0 < R^2 - r^2 := sub_pos.mpr (pow_lt_pow_left₀ h hr (by norm_num))
  refine ⟨fun x => ∏ i, smoothTransition ((R^2 - (x i)^2)/(R^2-r^2)), ?_, ?_, ?_⟩
  · exact contDiff_prod fun i _ => smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_apply ℝ ℝ i).pow 2)).div_const _)
  · intro x hx
    refine Finset.prod_eq_one fun i _ => smoothTransition.one_of_one_le ?_
    apply (le_div_iff₀ hsq).mpr
    rw [one_mul, ← sq_abs (x i)]
    exact sub_le_sub_left (pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hx) _) _
  · intro x hx
    obtain ⟨i,hi⟩ := not_forall.mp (mt (pi_norm_lt_iff hR).mpr hx.not_gt)
    refine Finset.prod_eq_zero (Finset.mem_univ i) (smoothTransition.zero_of_nonpos ?_)
    rw [← sq_abs (x i)]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ hR.le (not_lt.mp hi) _)) hsq.le
lemma cd_cap : ContDiff ℝ ∞ (meshCap (n := n)) :=
  contDiff_prod fun i _ => smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_apply ℝ ℝ i).pow 2)))

lemma cap_one {x : V n} (hx : ‖x‖ ≤ 1/6) : meshCap x = 1 := by
  refine Finset.prod_eq_one fun i _ => smoothTransition.one_of_one_le ?_
  have hi : |x i| ≤ 1/6 := (norm_le_pi_norm x i).trans hx
  rw [← sq_abs]
  linarith [pow_le_pow_left₀ (abs_nonneg _) hi 2]

lemma cap_zero {x : V n} (hx : 1/4 ≤ ‖x‖) : meshCap x = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt (pi_norm_lt_iff (by norm_num : (0:ℝ)<1/4)).mpr hx.not_gt)
  have h : 1/4 ≤ |x i| := not_lt.mp hi
  refine Finset.prod_eq_zero (Finset.mem_univ i) (smoothTransition.zero_of_nonpos ?_)
  rw [← sq_abs]
  linarith [pow_le_pow_left₀ (by norm_num) h 2]

lemma cd_sp : ContDiff ℝ ∞ spMesh :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul (((sph.contDiff_factor _).comp
      (contDiff_id.const_smul (16 : ℝ))).sub contDiff_const)).add contDiff_const))).sin

lemma sp_zero {x : V 3} (hx : 1/8 ≤ ‖x‖) : spMesh x = 0 := by
  let y := (16 : ℝ) • x
  have hy : 2 ≤ rad y := by
    apply le_trans _ (norm_le_rad y)
    rw [show y = _ from rfl, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hf : sph.factor y ≤ 1/2 := by
    apply (div_le_iff₀ (sph.one_add_dot_pos y)).mpr
    rw [← rad_sq]; nlinarith
  rw [spMesh, smoothTransition.zero_of_nonpos (by linarith), mul_zero, Real.sin_zero]

def phase (r : ℝ) := π / 2 * smoothTransition (2 * r + 1/2)

lemma sp_val (s : SPatch) (p : S3) :
    s.weight spMesh p = sin (phase (sph.sign s.plus * p.1 2)) := by
  rw [SPatch.weight, phase]
  split
  · rename_i hv
    rw [spMesh, ← factor_pt s, (sheet s).pt_loc hv, add_sub_cancel_left]
  · rename_i hv
    rw [valid_iff, den, not_ne_iff] at hv
    rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, Real.sin_zero]

private lemma phase_neg (r : ℝ) : phase (-r) = π/2 - phase r := by
  have h (x : ℝ) : smoothTransition (1-x) + smoothTransition x = 1 := by
    unfold smoothTransition
    rw [sub_sub_cancel, add_comm (expNegInvGlue (1-x)), ← add_div,
      add_comm (expNegInvGlue (1-x)), div_self (smoothTransition.pos_denom x).ne']
  rw [phase, phase, show 2*(-r)+1/2 = 1-(2*r+1/2) by ring, eq_sub_iff_add_eq,
    ← mul_add, h, mul_one]

lemma sum_sp (p : S3) : ∑ i, (spChart i).weight spMesh p ^ 2 = 1 := by
  rw [Fintype.sum_bool, sp_val, sp_val]
  simp only [spChart, sph.sign, Bool.false_eq_true, ↓reduceIte, one_mul,
    neg_mul, phase_neg, sin_pi_div_two_sub]
  exact Real.sin_sq_add_cos_sq _

lemma grid_cd : ContDiff ℝ ∞ gridBump := by
  have h : ContDiff ℝ ∞ gridRamp :=
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
      ).mul contDiff_const
  exact (h.comp (contDiff_id.add contDiff_const)).sin.mul h.cos

def model (p : V 4 × ℝ) := spMesh (space p.1) * gridBump (8 * p.1 0 / p.2)

lemma cd_model {p : V 4 × ℝ} (hp : 0 < p.2) : ContDiffAt ℝ ∞ model p :=
  (((cd_sp.comp space_cd).comp contDiff_fst).contDiffAt).mul
    (grid_cd.contDiffAt.comp _ ((contDiffAt_const.mul
      (((contDiff_apply ℝ ℝ (0 : Fin 4)).comp contDiff_fst).contDiffAt)).div
        contDiff_snd.contDiffAt hp.ne'))

lemma cd_mesh [Period] : ContDiff ℝ ∞ mesh :=
  (cd_sp.comp space_cd).mul (grid_cd.comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 4))).div_const _))

lemma mesh_zero [Period] {x : V 4} (hx : 1/8 ≤ ‖x‖) : mesh x = 0 := by
  rw [mesh]
  rw [norm_split, le_max_iff] at hx
  rcases hx with h|h
  · rw [gridBump_zero, mul_zero]
    rw [abs_div, abs_mul, abs_of_pos paneStep_pos, le_div_iff₀ paneStep_pos]
    norm_num; linarith [paneStep_le]
  · rw [sp_zero h, zero_mul]

lemma bump_mesh [HPeriod] (b : Budget) : Bump b 1 mesh := by
  refine bump_mk ⟨1/8, by norm_num, .of_forall (fun x hx => mesh_zero hx.le)⟩ ?_
  intro x hx
  have hb : ‖paneStep‖ ≲[b] 1 := Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (by intro; rw [Real.norm_of_nonneg paneStep_pos.le]; exact paneStep_le))
  have hp : AllJetAt b 1 (fun y => (y, paneStep)) x :=
    (jet_compact_cube hx contDiff_id).prodMk (AllJetAt.const hb)
  have hm : AllJetAt b 1 model (x, paneStep) := by
    apply AllJetAt.of_compact ((isCompact_closedBall 0 (25/64)).prod
      (isCompact_Icc (a := (1:ℝ)/2) (b := 1)))
    · exact fun _ h => cd_model (lt_of_lt_of_le (by norm_num) h.2.1)
    · filter_upwards [hx] with _ hx
      exact ⟨mem_closedBall_zero_iff.mpr hx, paneStep_ge, paneStep_le⟩
  exact hp.comp_left hm

set_option backward.isDefEq.respectTransparency.types false in
lemma weight_mesh [Period] (s : Patch) (p : ESU) :
    s.weight mesh p =
      s.sp.weight spMesh p.2 * gridBump (fold (p.1 - s.t) / paneStep) := by
  simp only [Patch.weight, Patch.valid, Patch.focus, SPatch.weight]
  split
  · rw [mesh, space_vecT, vecT_zero, mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  · rw [zero_mul]

lemma sum_mesh [PaneAPI] [Period] (p : ESU) :
    ∑ i, (meshChart i).weight mesh p ^ 2 = 1 := by
  rw [Fintype.sum_prod_type, ← sum_tileFn p.1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [weight_mesh, meshChart, mul_pow, ← Finset.sum_mul, sum_sp, one_mul]
  rfl

lemma cubes [PaneAPI] : GeoCube where
  intoCube_add := Cube.add
  intoCube_shift := Cube.shift
  norm_intoCube := Cube.norm
  intoCube_eq := Cube.eq
  eventually_intoCube := Cube.eventually_cube
  continuous_norm_intoCube := Cube.continuous
  exists_cube_cap := exists_cube_cap
  contDiff_meshCap := cd_cap
  meshCap_eq_one := cap_one
  meshCap_eq_zero := cap_zero
  bump_meshCap b := @GeoBump.of_standard bumps _ b _ cd_cap (1/4) (by norm_num)
    (fun _ hx => cap_zero hx.le)
  coeff_iff_patch := chart_test
  contDiff_spMesh := cd_sp
  spMesh_eq_zero := sp_zero
  bump_spMesh b := @GeoBump.of_standard bumps _ b _ cd_sp (1/8) (by norm_num)
    (fun _ hx => sp_zero hx.le)
  sum_spMesh := sum_sp
  contDiff_mesh := cd_mesh
  mesh_eq_zero := mesh_zero
  bump_mesh := bump_mesh
  sum_mesh := sum_mesh
  weight_mesh := weight_mesh
  arc_of_focus s _ hp := (Strip.arc_of_focus s hp).trans (by norm_num)

end Mesh

theorem provideGeo [PaneAPI] [BaseAPI] : LocalGeoAPI where
  toGeoMetric := Strip.metric
  toGeoSPatch := Stereo.geo
  toGeoPatch := Cell.geo
  toGeoDiffSPatch := SpatialJets.diff
  toGeoDiffPatch := TubeJets.diff
  toGeoPhysSPatch := sphys
  toGeoPhysPatch := tphys
  toGeoBump := bumps
  toGeoCube := Mesh.cubes
  toGeoFlipSPatch := ReflectionS.flips
  toGeoFlipPatch := ReflectionT.flips

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Local.provideGeo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Local
