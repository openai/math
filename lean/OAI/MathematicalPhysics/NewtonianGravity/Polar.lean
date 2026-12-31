module

public import OAI.MathematicalPhysics.NewtonianGravity.Turn
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.RotationCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# The angular density formula for a Jacobi mode (Paper I §2.2)

All coordinates mass-orthonormal; in plane and space.
Main result `OAI.MathematicalPhysics.NewtonianGravity.Angular.lintegral_polar`. We first prove the swap symmetry
of the invariant measure on ordered orthonormal pairs. Then we integrate
in transverse velocity at fixed position (the position radial Jacobian
cancels), and finally exchange the order of the two directions.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

public section
noncomputable section
namespace Angular

open scoped ENNReal RealInnerProductSpace
open MeasureTheory

variable {d : ℕ}

/-! ## Coordinates and angular measure -/

/-- Parameterize the plane of a given angular momentum by a copy of ℝ².
In three dimensions, for nonzero angular momentum, this is the
plane perpendicular to it. -/
@[expose] def dirPlane : Biv d → V 2 →L[ℝ] V d := match d with
  | 2 => fun _ => 1
  | 3 => fun l =>
    if unitDir l = -north 3 then planeIncl
    else (shortestRot (north 3) (unitDir l)).comp planeIncl
  | _ => fun _ => 0

/-- Polar coordinates of a position-velocity pair: angular momentum
`l`, direction `e` in the plane (unit vector), radial position `r`,
radial velocity `s`. -/
@[expose] def polar (l : Biv d) (e : V 2) (r s : ℝ) : V d × V d :=
  let v := dirPlane l e
  (r • v, s • v + r⁻¹ • spin l v)

/-- Arc length, as an ambient measure. -/
@[expose] def circle : Measure (V 2) :=
  (volume : Measure (V 2)).toSphere.map Subtype.val

/-- Density in angular momentum. -/
@[expose] def angMeasure (d : ℕ) : Measure (Biv d) :=
  if d = 3 then volume.withDensity (fun l => (ENNReal.ofReal ‖l‖)⁻¹) else volume

/-! ## Surface measure -/

variable (hd : d = 2 ∨ d = 3)

open Set
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM

/-- Area measure of the sphere, as an ambient measure. -/
@[expose] def surface (d : ℕ) : Measure (V d) :=
  (volume : Measure (V d)).toSphere.map Subtype.val

lemma surface_two : surface 2 = circle := rfl

instance (d : ℕ) : IsFiniteMeasure (surface d) := by
  unfold surface; infer_instance

instance : IsFiniteMeasure circle := inferInstanceAs (IsFiniteMeasure (surface 2))

lemma surface_unit (d : ℕ) : ∀ᵐ e ∂surface d, ‖e‖ = 1 :=
  (ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)).mpr <|
  .of_forall (fun e => mem_sphere_zero_iff_norm.mp e.2)

lemma circle_unit : ∀ᵐ e ∂circle, ‖e‖ = 1 := surface_unit 2

lemma surface_univ (d : ℕ) :
    surface d univ = d * volume (Metric.ball (0 : V d) 1) := by
  rw [surface, Measure.map_apply measurable_subtype_coe .univ, preimage_univ,
    Measure.toSphere_apply_univ]
  simp

lemma surface_univ_pos [NeZero d] : 0 < surface d univ := by
  rw [surface_univ]
  exact ENNReal.mul_pos (Nat.cast_pos.mpr (NeZero.pos d)).ne'
    (Metric.measure_ball_pos _ _ one_pos).ne'

lemma circle_univ : circle univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [← surface_two, surface_univ, EuclideanSpace.volume_ball_fin_two,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_one, one_pow, one_mul]
  norm_num

private lemma rankV (d : ℕ) : Module.finrank ℝ (V d) = d := by simp

private lemma radial_integral (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r.val ∂Measure.volumeIoiPow n =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ n) * f r := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
    (measurable_subtype_coe.pow_const _).ennreal_ofReal (hf.fun_comp measurable_subtype_coe)]
  exact lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal (r ^ n) * f r)

lemma lintegral_radial [NeZero d] {f : V d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ e, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * f (r • e)
      ∂volume ∂surface d := by
  let H := homeomorphUnitSphereProd (V d)
  let g := fun p => f (H.symm p).1
  have hg : Measurable g := hf.comp (measurable_subtype_coe.comp H.symm.measurable)
  have h := (volume : Measure (V d)).measurePreserving_homeomorphUnitSphereProd.lintegral_comp hg
  change (∫⁻ a, f (H.symm (H a)).1 ∂_) = _ at h
  simp only [H.symm_apply_apply] at h
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton,
    rankV, lintegral_prod g hg.aemeasurable] at h
  rw [h, surface, lintegral_map _ measurable_subtype_coe]
  · refine lintegral_congr fun e => radial_integral _ (f := fun r => f (r • e.val)) ?_
    exact hf.comp (measurable_id'.smul measurable_const)
  · exact Measurable.lintegral_prod_right <|
      (measurable_snd.pow_const _).ennreal_ofReal.mul
        (hf.comp (measurable_snd.smul measurable_fst))

open scoped Pointwise in
lemma surface_apply {s : Set (V d)} (hs : MeasurableSet s) :
    surface d s = d * volume (Ioo (0 : ℝ) 1 • (Metric.sphere 0 1 ∩ s)) := by
  rw [surface, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' _ (hs.preimage measurable_subtype_coe),
    image_preimage_eq_inter_range, Subtype.range_coe, rankV, inter_comm]

open scoped Pointwise in
lemma surface_preserving {R : V d →L[ℝ] V d} (h : IsOrth R) :
    MeasurePreserving R (surface d) (surface d) := by
  have hR := R.continuous.measurable
  refine ⟨hR, ?_⟩
  ext s hs
  rw [Measure.map_apply hR hs, surface_apply (hs.preimage hR), surface_apply hs]
  have hm : volume.map R = volume := h.equiv.measurePreserving.map_eq
  have he : MeasurableEmbedding R := h.equiv.toHomeomorph.measurableEmbedding
  have key : Ioo (0 : ℝ) 1 • (Metric.sphere 0 1 ∩ (R ⁻¹' s)) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • (Metric.sphere 0 1 ∩ s)) := by
    ext x
    simp only [mem_smul, mem_inter_iff, mem_sphere_zero_iff_norm, mem_preimage]
    constructor
    · rintro ⟨r, hr, y, ⟨hy, ys⟩, rfl⟩
      exact ⟨r, hr, R y, ⟨(h y).trans hy, ys⟩, (R.map_smul _ _).symm⟩
    · rintro ⟨r, hr, y, ⟨hy, ys⟩, eq⟩
      obtain ⟨z, rfl⟩ := h.surjective y
      exact ⟨r, hr, z, ⟨(h z).symm.trans hy, ys⟩, h.injective ((R.map_smul _ _).trans eq)⟩
  rw [key, ← he.map_apply, hm]

open ContinuousLinearMap (comp_apply)
open ContinuousLinearMap renaming map_zero → clm_zero, map_smul → clm_smul

lemma dirPlane_two (l : Biv 2) : dirPlane l = 1 := rfl

lemma dirPlane_rep (l : Biv 3) :
    ∃ R : V 3 →L[ℝ] V 3, IsOrth R ∧ dirPlane l = R.comp planeIncl ∧
      (l ≠ 0 → R (north 3) = unitDir l) := by
  simp only [dirPlane]
  split
  next h =>
    refine ⟨flipAxis 3 2, isOrth_flipAxis _ _, ?_, fun _ => ?_⟩
    · exact ContinuousLinearMap.ext (fun x => (flipAxis_two_planeIncl x).symm)
    · rw [h, north_three, flipAxis_axis, ite_eq_left rfl]
  next h =>
    refine ⟨_, ?_, rfl, fun hl => ?_⟩
    · by_cases hl : l = 0
      · rw [hl, unitDir_zero, shortestRot]
        simp only [clm_zero, zero_mul, smul_zero, add_zero]
        exact IsOrth.one
      · exact (isRot_shortestRot (d := bivDim 3) (.inr rfl)
          (norm_north (d := 3) (.inr rfl)) (norm_unitDir hl)).isOrth
    · have hn : ‖north 3‖ = 1 := norm_north (d := 3) (.inr rfl)
      exact shortestRot_apply_self hn (norm_unitDir hl)
        ((one_add_inner_pos_iff hn (norm_unitDir hl)).mpr h).ne'

include hd in
lemma norm_dirPlane (l : Biv d) (x : V 2) : ‖dirPlane l x‖ = ‖x‖ := by
  rcases hd with rfl | rfl
  · rfl
  · obtain ⟨R, hR, eq, _⟩ := dirPlane_rep l
    rw [eq, comp_apply, hR, norm_planeIncl]

include hd in
lemma dirPlane_smul {r : ℝ} (hr : 0 < r) (l : Biv d) :
    dirPlane (r • l) = dirPlane l := by
  rcases hd with rfl | rfl
  · rfl
  · simp only [dirPlane]; rw [unitDir_smul hr]

lemma inner_dirPlane (l : Biv 3) (x : V 2) : ⟪l, dirPlane l x⟫ = 0 := by
  by_cases hl : l = 0
  · rw [hl, inner_zero_left]
  obtain ⟨R, hR, eq, he⟩ := dirPlane_rep l
  rw [eq, ← norm_smul_unitDir l, real_inner_smul_left, ← he hl,
    comp_apply, hR.inner_map_map, north_three, inner_axis_two_planeIncl, mul_zero]

lemma dirPlane_vadj {l : Biv 3} (hl : l ≠ 0) {y : V 3} (hy : ⟪l, y⟫ = 0) :
    dirPlane l (vadj (dirPlane l) y) = y := by
  obtain ⟨R, hR, eq, he⟩ := dirPlane_rep l
  rw [eq, vadj_comp, comp_apply, comp_apply]
  have h : vadj R y 2 = 0 := by
    rw [← inner_axis_left_fin]
    change ⟪axis 3 2, _⟫ = _
    rw [vadj_inner_right, ← north_three, he hl, unitDir, real_inner_smul_left, hy, mul_zero]
  have hx := planeIncl_vadj (vadj R y)
  rw [h, zero_smul, add_zero] at hx
  rw [hx, hR.map_vadj_apply]

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Measurable.ngPolarApply {α : Type*}
    [MeasurableSpace α] {m n : ℕ}
    {A : α → V m →L[ℝ] V n} {x : α → V m} (hA : Measurable A) (hx : Measurable x) :
    Measurable (fun t => A t (x t)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hx)

private lemma shortest_meas (x : V d) : Measurable (shortestRot x) := by
  have h : Measurable (fun y => spin (wedge x y)) :=
    spin.continuous.measurable.fun_comp (wedge x).continuous.measurable
  have hi : Measurable (fun y => ⟪x, y⟫) := (continuous_const.inner continuous_id').measurable
  exact (measurable_const.add h).add
    ((measurable_const.add hi).inv.smul (h.mul h))

include hd in
lemma measurable_dirPlane : Measurable (@dirPlane d) := by
  rcases hd with rfl | rfl
  · simp only [dirPlane]; exact measurable_const
  simp only [dirPlane]
  have hu : Measurable (unitDir (d := bivDim 3)) :=
    measurable_norm.inv.smul measurable_id'
  refine Measurable.ite (measurableSet_eq_fun hu measurable_const) measurable_const ?_
  exact (continuous_id'.clm_comp continuous_const).measurable.comp
    ((shortest_meas _).fun_comp hu)

lemma dirPlane_intertwine {R : V 3 →L[ℝ] V 3} (hR : IsOrth R)
    {l : V 3} (hl : l ≠ 0) :
    ∃ S : V 2 →L[ℝ] V 2, IsOrth S ∧
      ∀ x, R (@dirPlane 3 l x) = @dirPlane 3 (R l) (S x) := by
  let S := (vadj (@dirPlane 3 (R l))).comp (R.comp (@dirPlane 3 l))
  have hn : R l ≠ 0 := fun h => hl (hR.injective (h.trans (clm_zero _).symm))
  have he (x) : R (@dirPlane 3 l x) = @dirPlane 3 (R l) (S x) :=
    (dirPlane_vadj hn ((hR.inner_map_map _ _).trans (inner_dirPlane _ _))).symm
  refine ⟨S, fun x => ?_, he⟩
  rw [← norm_dirPlane (d := 3) (.inr rfl) (R l), ← he, hR, norm_dirPlane (.inr rfl)]

/-! ## The invariant measure on ordered orthonormal pairs -/

private abbrev Pair := V 3 × V 3
private abbrev Dir := @dirPlane 3
private abbrev End3 := V 3 →L[ℝ] V 3

private lemma meas_dir : Measurable Dir := measurable_dirPlane (.inr rfl)

private def pairs : Measure Pair :=
  ((surface 3).prod circle).map fun p => (p.1, Dir p.1 p.2)

private instance : IsFiniteMeasure pairs := by unfold pairs; infer_instance

private lemma meas_pair : Measurable (fun p : V 3 × V 2 => (p.1, Dir p.1 p.2)) :=
  measurable_fst.prodMk (Measurable.ngPolarApply (meas_dir.fun_comp measurable_fst) measurable_snd)

private lemma pairs_pos : 0 < pairs univ := by
  rw [pairs, Measure.map_apply meas_pair .univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, ← surface_two]
  exact ENNReal.mul_pos surface_univ_pos.ne' surface_univ_pos.ne'

private lemma lintegral_pairs {f : Pair → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂pairs = ∫⁻ a, ∫⁻ e, f (a, Dir a e) ∂circle ∂surface 3 := by
  rw [pairs, lintegral_map hf meas_pair]
  exact lintegral_prod _ (hf.fun_comp meas_pair).aemeasurable

private def Good (p : Pair) : Prop :=
  ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ⟪p.1, p.2⟫ = 0

private lemma ae_good : ∀ᵐ p ∂pairs, Good p := by
  have hm : MeasurableSet {p | Good p} :=
    (measurableSet_eq_fun measurable_fst.norm measurable_const).inter
      ((measurableSet_eq_fun measurable_snd.norm measurable_const).inter
        (measurableSet_eq_fun (continuous_fst.inner continuous_snd).measurable measurable_const))
  apply (ae_map_iff meas_pair.aemeasurable hm).mpr
  apply (Measure.ae_prod_iff_ae_ae (hm.preimage meas_pair)).mpr
  filter_upwards [surface_unit 3] with a ha
  filter_upwards [circle_unit] with e he
  exact ⟨ha, (norm_dirPlane (.inr rfl) _ _).trans he, inner_dirPlane _ _⟩

private def act (R : End3) (p : Pair) : Pair := (R p.1, R p.2)

private lemma meas_act {α : Type*} [MeasurableSpace α] {R : α → End3} {p : α → Pair}
    (hR : Measurable R) (hp : Measurable p) : Measurable (fun x => act (R x) (p x)) :=
  (Measurable.ngPolarApply hR hp.fst).prodMk (Measurable.ngPolarApply hR hp.snd)

private lemma pairs_invariant {R : End3} (hR : IsOrth R)
    {f : Pair → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (act R p) ∂pairs = ∫⁻ p, f p ∂pairs := by
  rw [lintegral_pairs (hf.fun_comp (meas_act measurable_const measurable_id')), lintegral_pairs hf]
  refine Eq.trans ?_ ((surface_preserving hR).lintegral_comp
    ((hf.fun_comp meas_pair).lintegral_prod_right'))
  apply lintegral_congr_ae
  filter_upwards [surface_unit 3] with a ha
  obtain ⟨S, hS, eq⟩ := dirPlane_intertwine hR (norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero))
  refine Eq.trans ?_ ((surface_preserving hS).lintegral_comp ?_)
  · apply lintegral_congr
    intro e
    change f (R a, R (@dirPlane 3 a e)) = _
    rw [eq]
  · exact hf.comp (measurable_const.prodMk (Dir _).continuous.measurable)

private def frame (p : Pair) : End3 := mkFrame p.1 p.2

private lemma meas_read : Measurable (fun p => vadj (frame p)) := by
  have hf : Continuous frame := continuous_iff_continuousAt.mpr fun _ =>
    (AnalyticAt.ngMkFrame (AnalyticAt.ngFst analyticAt_id) (AnalyticAt.ngSnd analyticAt_id)
      (.inr rfl)).continuousAt
  exact (vadj.continuous.comp hf).measurable

private lemma act_mul (R S : End3) (p : Pair) : act (R * S) p = act R (act S p) := rfl

private lemma rot {p : Pair} (hp : Good p) : IsRot (frame p) :=
  isRot_mkFrame (.inr rfl) hp.1 (fun _ => hp.2)

private lemma rotate_swap {p : Pair} (hp : Good p) :
    ∃ S : End3, IsRot S ∧ act S p = p.swap := by
  have hq : Good p.swap :=
    ⟨hp.2.1, hp.1, (real_inner_comm _ _).trans hp.2.2⟩
  let e : Pair := (axis 3 0, axis 3 1)
  have he (q : Pair) : act (frame q) e = q :=
    Prod.ext (mkFrame_axis_zero (.inr rfl) _ _) (mkFrame_axis_one_three _ _)
  have h : act (vadj (frame p)) p = e := by
    calc
      _ = act (vadj (frame p)) (act (frame p) e) := by rw [he]
      _ = act 1 e := by rw [← act_mul, (rot hp).isOrth.vadj_mul]
      _ = _ := rfl
  refine ⟨_, (rot hq).mul (rot hp).vadj, ?_⟩
  rw [act_mul, h, he]

/-- Average again after reading in the frame of an independent pair. -/
private lemma average_again {f : Pair → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂pairs) * pairs univ =
      ∫⁻ q, ∫⁻ p, f (act (vadj (frame p)) q) ∂pairs ∂pairs := by
  rw [lintegral_lintegral_swap, ← lintegral_const]
  · apply lintegral_congr_ae
    filter_upwards [ae_good] with p hp
    exact (pairs_invariant (rot hp).vadj.isOrth hf).symm
  · exact (hf.comp (meas_act (meas_read.fun_comp measurable_snd) measurable_fst)).aemeasurable

private lemma read_swap {q : Pair} (hq : Good q)
    {f : Pair → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (act (vadj (frame p)) q.swap) ∂pairs =
      ∫⁻ p, f (act (vadj (frame p)) q) ∂pairs := by
  obtain ⟨S, hS, eq⟩ := rotate_swap hq
  have hm : Measurable (fun p => f (act (vadj (frame p)) q)) :=
    hf.comp (meas_act meas_read measurable_const)
  refine Eq.trans ?_ (pairs_invariant hS.vadj.isOrth hm)
  refine lintegral_congr (fun p => ?_)
  have h : frame (act (vadj S) p) = vadj S * frame p :=
    hS.vadj.mkFrame_map (.inr rfl) _ _
  rw [h, vadj_mul_V, vadj_vadj, act_mul, eq]

/-- Surface measure followed by circle length in the perpendicular plane
is symmetric under exchanging the two vectors. Indeed the law of pairs is
rotation invariant. Express an input pair in the frame of an independent
pair: its law is unchanged, but this second averaging also means that a
swap of the input pair has no effect (counteract the swap by changing
frame). -/
lemma pair_exchange {f : V 3 × V 3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, ∫⁻ e, f (a, @dirPlane 3 a e) ∂circle ∂surface 3 =
      ∫⁻ a, ∫⁻ e, f (@dirPlane 3 a e, a) ∂circle ∂surface 3 := by
  have hs := hf.fun_comp measurable_swap
  refine (lintegral_pairs hf).symm.trans (Eq.trans ?_ (lintegral_pairs hs))
  apply (ENNReal.mul_left_inj pairs_pos.ne' (measure_ne_top _ _)).mp
  rw [average_again hf, average_again hs]
  apply lintegral_congr_ae
  filter_upwards [ae_good] with q hq
  exact (read_swap hq hf).symm

/-! ## Preparatory integration lemmas -/

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G]

lemma volume_preserving_orthogonal_prod (A : E × F →ₗ[ℝ] G)
    (hr : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ G)
    (hn : ∀ p, ‖A p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :
    MeasurePreserving A := by
  let w := WithLp.linearEquiv 2 ℝ (E × F)
  let B := A.comp w.toLinearMap
  have hB (p) : ‖B p‖ = ‖p‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hn (w p)).trans (WithLp.prod_norm_sq_eq_of_L2 p).symm)
  let C : WithLp 2 (E × F) →ₗᵢ[ℝ] G := ⟨B, hB⟩
  have hs : Function.Surjective B := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp C.injective
    rw [w.finrank_eq, Module.finrank_prod, hr]
  exact (LinearIsometryEquiv.ofSurjective C hs).measurePreserving.comp
    (WithLp.volume_preserving_toLp E F)

lemma lintegral_smul_inv {r : ℝ} (hr : 0 < r) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (r ^ Module.finrank ℝ E) * (∫⁻ x, f x) = ∫⁻ x, f (r⁻¹ • x) := by
  have hm : Measurable (fun x : E => r⁻¹ • x) := measurable_const.smul measurable_id'
  rw [← lintegral_map hf hm,
    Measure.map_addHaar_smul _ (inv_ne_zero hr.ne'), lintegral_smul_measure, smul_eq_mul,
    inv_pow, inv_inv, abs_of_pos (pow_pos hr _)]

private lemma lintegral_scaled_prod (A : E × F → G) (hA : MeasurePreserving A)
    {r : ℝ} (hr : 0 < r) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (r ^ Module.finrank ℝ E) * (∫⁻ x, f x) =
      ∫⁻ x, ∫⁻ y, f (A (r⁻¹ • x, y)) := by
  have hm := hf.fun_comp hA.measurable
  rw [← hA.lintegral_comp hf]
  change _ * (∫⁻ p, f (A p) ∂volume.prod volume) = _
  rw [lintegral_prod _ hm.aemeasurable]
  exact lintegral_smul_inv hr hm.lintegral_prod_right'

end

/-! ## The coordinates and their invariants -/

lemma wedge_spin_two (l : Biv 2) {a : V 2} (ha : ‖a‖ = 1) :
    wedge a (spin l a) = l := by
  rw [spin_two, smul_apply, clm_smul, wedge_perp, real_inner_self_eq_norm_sq, ha, one_pow,
    one_smul, ← biv_two_eq]

lemma wedge_spin_three {l : Biv 3} {a : V 3} (ha : ‖a‖ = 1) (ho : ⟪a, l⟫ = 0) :
    wedge a (spin l a) = l := by
  rw [spin_three, wedge_wedge', real_inner_self_eq_norm_sq, ha, one_pow, ho, zero_smul, one_smul,
    sub_zero]

lemma norm_add_spin_sq {l : Biv d} {a : V d} (ha : ‖a‖ = 1) (hw : wedge a (spin l a) = l)
    (s t : ℝ) :
    ‖s • a + t • spin l a‖ ^ 2 = s ^ 2 + t ^ 2 * ‖l‖ ^ 2 := by
  have hn : ‖spin l a‖ ^ 2 = ‖l‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_spin_left, hw, real_inner_self_eq_norm_sq]
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_self_spin,
    norm_smul, norm_smul, ha, mul_one, mul_pow, hn, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, mul_zero, mul_zero, mul_zero, add_zero]

section
include hd
variable (l : Biv d) {e : V 2} (he : ‖e‖ = 1)

include he

lemma wedge_dirPlane_spin : wedge (dirPlane l e) (spin l (dirPlane l e)) = l := by
  have h := (norm_dirPlane hd l e).trans he
  rcases hd with rfl | rfl
  · exact wedge_spin_two l h
  · exact wedge_spin_three h ((real_inner_comm ..).trans (inner_dirPlane l e))

lemma norm_polar_fst {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ‖(polar l e r s).1‖ = r := by
  simp only [polar]
  rw [norm_smul, norm_dirPlane hd, he, mul_one, Real.norm_eq_abs, abs_of_pos hr]

lemma wedge_polar {r : ℝ} (hr : 0 < r) (s : ℝ) :
    wedge (polar l e r s).1 (polar l e r s).2 = l := by
  simp only [polar]
  vector [hr, @wedge_swap d, wedge_dirPlane_spin hd l he]

lemma unitDir_polar {r : ℝ} (hr : 0 < r) (s : ℝ) :
    unitDir (polar l e r s).1 = dirPlane l e := by
  simp only [polar]
  rw [unitDir_smul hr, unitDir_eq_self ((norm_dirPlane hd l e).trans he)]

lemma inner_polar {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ⟪unitDir (polar l e r s).1, (polar l e r s).2⟫ = s := by
  rw [unitDir_polar hd l he hr]
  simp only [polar]
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_dirPlane hd, he, one_pow, mul_one, real_inner_smul_right, inner_self_spin, mul_zero,
    add_zero]

lemma norm_polar_snd_sq (r s : ℝ) :
    ‖(polar l e r s).2‖ ^ 2 = s ^ 2 + r⁻¹ ^ 2 * ‖l‖ ^ 2 :=
  norm_add_spin_sq ((norm_dirPlane hd l e).trans he) (wedge_dirPlane_spin hd l he) _ _

lemma abs_le_norm_polar_snd (r s : ℝ) : |s| ≤ ‖(polar l e r s).2‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [norm_polar_snd_sq hd l he, sq_abs]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end

private def build (a : V d) (l : Biv d) (r s : ℝ) : V d × V d :=
  (r • a, s • a + r⁻¹ • spin l a)

private lemma meas_build {α : Type*} [MeasurableSpace α]
    {a : α → V d} {l : α → Biv d} {r s : α → ℝ} (ha : Measurable a) (hl : Measurable l)
    (hr : Measurable r) (hs : Measurable s) :
    Measurable (fun x => build (a x) (l x) (r x) (s x)) :=
  (hr.smul ha).prodMk ((hs.smul ha).add (hr.inv.smul
    (Measurable.ngPolarApply (spin.continuous.measurable.fun_comp hl) ha)))

include hd in
lemma measurable_polar {α : Type*} [MeasurableSpace α]
    {l : α → Biv d} {e : α → V 2} {r s : α → ℝ} (hl : Measurable l) (he : Measurable e)
    (hr : Measurable r) (hs : Measurable s) :
    Measurable (fun x => polar (l x) (e x) (r x) (s x)) :=
  meas_build (Measurable.ngPolarApply ((measurable_dirPlane hd).fun_comp hl) he) hl hr hs

/-! ## Transverse velocities -/

private def trans {d : ℕ} : V d → V (d - 1) →L[ℝ] Biv d := match d with
  | 2 => fun _ => 1
  | 3 => @dirPlane 3
  | _ => fun _ => 0

private def vel (a : V d) : V (d - 1) × ℝ →ₗ[ℝ] V d where
  toFun p := p.2 • a + spin (trans a p.1) a
  map_add' _ _ := by vector
  map_smul' _ _ := by rw [RingHom.id_apply]; vector

private lemma vel_scaled (a : V d) (v : V (d - 1)) (r s : ℝ) :
    (r • a, vel a (r⁻¹ • v, s)) = build a (trans a v) r s := by
  change (_, s • a + spin (trans a (r⁻¹ • v)) a) = _
  rw [clm_smul, clm_smul, smul_apply]
  rfl

section
include hd

private lemma norm_trans (a : V d) (v : V (d - 1)) : ‖trans a v‖ = ‖v‖ := by
  rcases hd with rfl | rfl
  · rfl
  · exact norm_dirPlane (d := 3) (.inr rfl) a v

private lemma wedge_trans {a : V d} (ha : ‖a‖ = 1) (v : V (d - 1)) :
    wedge a (spin (trans a v) a) = trans a v := by
  rcases hd with rfl | rfl
  · exact wedge_spin_two _ ha
  · exact wedge_spin_three ha (inner_dirPlane a v)

private lemma vel_preserving {a : V d} (ha : ‖a‖ = 1) :
    MeasurePreserving (vel a) := by
  apply volume_preserving_orthogonal_prod
  · simp only [finrank_euclideanSpace, Fintype.card_fin, Module.finrank_self]; omega
  · rintro ⟨v, s⟩
    have h := norm_add_spin_sq ha (wedge_trans hd ha v) s 1
    rw [one_smul, one_pow, one_mul, norm_trans hd] at h
    change ‖s • a + spin (trans a v) a‖ ^ 2 = ‖v‖ ^ 2 + ‖s‖ ^ 2
    rw [h, Real.norm_eq_abs, sq_abs, add_comm]

variable {f : V d × V d → ℝ≥0∞} (hf : Measurable f)
include hf

private lemma integrate_velocity {a : V d} (ha : ‖a‖ = 1) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (d - 1)) * (∫⁻ y, f (r • a, y)) =
      ∫⁻ v, ∫⁻ s, f (build a (trans a v) r s) := by
  have hm : Measurable (fun y => f (r • a, y)) := hf.comp (measurable_const.prodMk measurable_id')
  have h := lintegral_scaled_prod _ (vel_preserving hd ha) hr hm
  have hdim : Module.finrank ℝ (V (d - 1)) = d - 1 := by simp
  rw [hdim] at h
  refine h.trans (lintegral_congr (fun v => lintegral_congr (fun s => ?_)))
  rw [vel_scaled]

private lemma transverse_integral :
    ∫⁻ z, f z =
      ∫⁻ a, ∫⁻ v, ∫⁻ r in Ioi 0, ∫⁻ s, f (build a (trans a v) r s)
        ∂volume ∂volume ∂volume ∂surface d := by
  let : NeZero d := ⟨by omega⟩
  change (∫⁻ z, f z ∂volume.prod volume) = _
  rw [lintegral_prod _ hf.aemeasurable, lintegral_radial hf.lintegral_prod_right']
  apply lintegral_congr_ae
  filter_upwards [surface_unit d] with a ha
  rw [lintegral_lintegral_swap (ν := volume.restrict (Ioi (0 : ℝ)))]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact integrate_velocity hd hf ha hr
  · exact (hf.fun_comp (meas_build measurable_const
      ((trans a).continuous.measurable.fun_comp measurable_fst.fst)
      measurable_fst.snd measurable_snd)).lintegral_prod_right'.aemeasurable

end

/-! ## Radial integrations with powers of inverse norm -/

lemma angMeasure_two : angMeasure 2 = volume := rfl

lemma angMeasure_three :
    angMeasure 3 = volume.withDensity (fun l => (ENNReal.ofReal ‖l‖)⁻¹) := rfl

lemma lintegral_invNormPow [NeZero d] {m n : ℕ} (h : m + n = d - 1)
    {f : V d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, (ENNReal.ofReal ‖x‖)⁻¹ ^ m * f x =
      ∫⁻ a, ∫⁻ r in Ioi 0, ENNReal.ofReal r ^ n * f (r • a)
        ∂volume ∂surface d := by
  have hm : Measurable (fun x => (ENNReal.ofReal ‖x‖)⁻¹ ^ m * f x) :=
    (measurable_norm.ennreal_ofReal.inv.pow_const _).mul hf
  rw [lintegral_radial hm]
  apply lintegral_congr_ae
  filter_upwards [surface_unit d] with a ha
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hc : ENNReal.ofReal r * (ENNReal.ofReal r)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [norm_smul, ha, mul_one, Real.norm_eq_abs, abs_of_pos hr, ENNReal.ofReal_pow hr.le,
    ← h, add_comm m n, pow_add, mul_assoc, ← mul_assoc (_ ^ m), ← mul_pow, hc, one_pow, one_mul]

lemma lintegral_angMeasure_three {f : V 3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ l, f l ∂angMeasure 3 =
      ∫⁻ b, ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * f (ρ • b)
        ∂volume ∂surface 3 := by
  have h := lintegral_invNormPow (m := 1) (n := 1) (d := 3) rfl hf
  simp only [pow_one] at h
  have hm : Measurable (fun l : V 3 => (ENNReal.ofReal ‖l‖)⁻¹) :=
    measurable_norm.ennreal_ofReal.inv
  exact (lintegral_withDensity_eq_lintegral_mul _ hm hf).trans h

lemma lintegral_plane {f : V 2 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ e, ∫⁻ r in Ioi 0, ENNReal.ofReal r * f (r • e)
      ∂volume ∂circle := by
  simpa only [show 2 - 1 = (1 : ℕ) from rfl, pow_one, surface_two] using lintegral_radial hf

/-! ## Exchanging base and transverse directions -/

private abbrev D := @dirPlane 3

section
variable {f : V 3 × V 3 → ℝ≥0∞} (hf : Measurable f)
include hf

private lemma angular_side :
    ∫⁻ l, ∫⁻ e, f (D l e, l) ∂circle ∂angMeasure 3 =
      ∫⁻ b, ∫⁻ e, ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * f (D b e, ρ • b)
        ∂volume ∂circle ∂surface 3 := by
  have hD : Measurable D := measurable_dirPlane (.inr rfl)
  have hm : Measurable (fun l : V 3 => ∫⁻ e, f (D l e, l) ∂circle) :=
    (hf.fun_comp ((Measurable.ngPolarApply (hD.fun_comp measurable_fst) measurable_snd).prodMk
      measurable_fst)).lintegral_prod_right'
  refine (lintegral_angMeasure_three hm).trans (lintegral_congr (fun b => ?_))
  symm
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have eq : D (ρ • b) = D b := dirPlane_smul (d := 3) (.inr rfl) hρ b
    rw [eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · exact (measurable_snd.ennreal_ofReal.mul (hf.fun_comp
      (((D b).continuous.measurable.fun_comp measurable_fst).prodMk
      (measurable_snd.smul measurable_const)))).aemeasurable

private lemma transverse_side (a : V 3) :
    ∫⁻ v, f (a, D a v) =
      ∫⁻ e, ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * f (a, ρ • D a e)
        ∂volume ∂circle := by
  have hm : Measurable (fun v => f (a, D a v)) :=
    hf.comp (measurable_const.prodMk (D a).continuous.measurable)
  rw [lintegral_plane hm]
  refine lintegral_congr (fun e => lintegral_congr (fun ρ => ?_))
  rw [clm_smul]

private lemma interchange_three :
    ∫⁻ a, ∫⁻ v, f (a, D a v) ∂volume ∂surface 3 =
      ∫⁻ l, ∫⁻ e, f (D l e, l) ∂circle ∂angMeasure 3 := by
  have hm : Measurable (fun p : V 3 × V 3 =>
      ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * f (p.1, ρ • p.2)) :=
    Measurable.lintegral_prod_right <| measurable_snd.ennreal_ofReal.mul
      (hf.fun_comp (measurable_fst.fst.prodMk (measurable_snd.smul measurable_fst.snd)))
  rw [angular_side hf]
  exact (lintegral_congr (transverse_side hf)).trans (pair_exchange hm)

end

include hd

private lemma interchange {f : V d × Biv d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, ∫⁻ v, f (a, trans a v) ∂volume ∂surface d =
      ∫⁻ l, ∫⁻ e, f (dirPlane l e, l) ∂circle ∂angMeasure d := by
  rcases hd with rfl | rfl
  · rw [angMeasure_two, surface_two]
    change ∫⁻ a, ∫⁻ l, f (a, l) ∂volume ∂circle = _
    exact lintegral_lintegral_swap hf.aemeasurable
  · exact interchange_three hf

/-- Angular density formula (Paper I §2.2), in mass-orthonormal coordinates.
In the plane, `angMeasure` is volume. In space, it is volume with density
`1 / ‖l‖`. `circle` is arc length; `dirPlane l` gives an isometric copy
in the plane perpendicular to the nonzero angular momentum. -/
theorem lintegral_polar {f : V d × V d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ l, ∫⁻ e, ∫⁻ r in Ioi 0, ∫⁻ s, f (polar l e r s)
      ∂volume ∂volume ∂circle ∂angMeasure d := by
  have hm : Measurable (fun p : V d × Biv d =>
      ∫⁻ r in Ioi 0, ∫⁻ s, f (build p.1 p.2 r s)) := by
    apply Measurable.lintegral_prod_right
    exact (hf.fun_comp (meas_build measurable_fst.fst.fst measurable_fst.fst.snd
      measurable_fst.snd measurable_snd)).lintegral_prod_right'
  exact (transverse_integral hd hf).trans (interchange hd hm)

end Angular

end

end

end OAI.MathematicalPhysics.NewtonianGravity
