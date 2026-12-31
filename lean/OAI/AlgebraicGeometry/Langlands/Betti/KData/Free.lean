module

public import OAI.AlgebraicGeometry.Langlands.Betti.Weak
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

/-!
Euclidean flat model. Coordinate partials and translations.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData.Free

open Form _root_.MeasureTheory Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {a : Form (V n)}

lemma smooth (a : Form (V n)) : ContDiff ℝ ∞ (a.ev id) :=
  contDiff_iff_contDiffAt.mpr fun x => a.cd (plot_id x)

lemma compact_iff : a.Compactly ↔ HasCompactSupport (a.ev id) := by
  rw [Compactly, supp_coord]
  rfl

def fixed : Blade n →ₗ[ℂ] Form (V n) where
  toFun c := chart (contDiff_const (c := c))
  map_add' _ _ := coord_ext fun x => by rw [ev_add, ev_chart, ev_chart, ev_chart]
  map_smul' _ _ := coord_ext fun x => by rw [ev_smul, ev_chart, ev_chart]; rfl

lemma ev_fixed (c : Blade n) (x) : (fixed c).ev id x = c := ev_chart contDiff_const _

lemma plot_fixed (c : Blade n) {m} {p : V m → V n} {z} (hp : Plot p z) :
    (fixed c).ev p z = Blade.cPull (fderiv ℂ p z) c := by
  rw [coord_rule _ hp, ev_fixed, hp.analyticAt.differentiableAt.fderiv_restrictScalars ℝ]

lemma d_fixed (c : Blade n) : d (fixed c) = 0 := by
  refine coord_ext fun x => ?_
  rw [ev_d _ (plot_id x), show (fixed c).ev id = _ from funext (ev_fixed c)]
  simp [Blade.δ, pd_const]

def std : KData (V n) n where
  Ω := fixed (Blade.euclid n)
  K := {
    closed := d_fixed _
    real := coord_ext fun x => by rw [ev_cc, ev_fixed]; exact (Blade.euclid_positive n).real
    mixed := fun _ _ _ hp => by
      rw [plot_fixed _ hp]
      exact Blade.pull_mem_band (Blade.euclid_positive n).mixed _
    pos := fun e _ hz v hv => by
      rw [plot_fixed _ (e.plot hz)]
      exact ((Blade.euclid_positive n).pull _ (e.isoAt hz).bijective.injective).pos v hv }

lemma normal (x : V n) : Normal std.Ω (Window.refl _) x :=
  ⟨trivial, ev_fixed _ _⟩

lemma size (a : Form (V n)) (x) : std.size a x = ‖a.ev id x‖ :=
  std.size_normal (normal x) a

lemma fixed_bounded (c : Blade n) : Bounded n std.Ω (fixed c) := by
  refine ⟨_, norm_nonneg c, std.bound_iff.mpr fun x => ?_⟩
  rw [size, ev_fixed]

lemma read (a b : Form (V n)) (x) :
    (std.pairForm a b).read (Window.refl _) x = inner ℂ (a.ev id x) (b.ev id x) :=
  std.read_pairForm (normal x) a b

lemma sq_iff : std.Sq a ↔ Integrable (fun x => inner ℂ (a.ev id x) (a.ev id x)) := by
  have h := (patch_integral (std.pairForm a a) (Window.refl _) MeasurableSet.univ
    (subset_univ _) ((subset_univ _).trans (image_id _).symm.subset)).1
  rwa [integrableOn_univ, funext (read a a)] at h

lemma inner_eq {b} (ha : std.Sq a) (hb : std.Sq b) :
    inner ℂ (std.inc a) (std.inc b) = ∫ x, inner ℂ (a.ev id x) (b.ev id x) := by
  rw [std.inner_inc ha hb, total_flat]
  exact integral_congr_ae (Eventually.of_forall (read a b))

lemma smooth_pd (a : Form (V n)) (v) : ContDiff ℝ ∞ (pd v (a.ev id)) :=
  contDiff_iff_contDiffAt.mpr fun _ => pd_cd _ (smooth _).contDiffAt

/-- Directional partial derivative. -/
def deriv (v : V n) : Module.End ℂ (Form (V n)) where
  toFun a := chart (smooth_pd a v)
  map_add' a b := coord_ext fun x => by
    rw [ev_add, ev_chart, ev_chart, ev_chart, show (a+b).ev id = _ from funext (fun x => ev_add id x a b)]
    exact pd_add v (smooth a).contDiffAt (smooth b).contDiffAt
  map_smul' r a := coord_ext fun x => by
    rw [ev_smul, ev_chart, ev_chart, show (r • a).ev id = _ from funext (fun x => ev_smul id x r a),
      pd_smul _ contDiffAt_const (smooth a).contDiffAt, pd_const, zero_smul, zero_add]
    rfl

lemma ev_deriv (a : Form (V n)) (v x) : (deriv v a).ev id x = pd v (a.ev id) x :=
  ev_chart (smooth_pd a v) _

lemma deriv_compact (ha : a.Compactly) (v : V n) : (deriv v a).Compactly := by
  rw [compact_iff, funext (ev_deriv a v)]
  exact (compact_iff.mp ha).fderiv_apply ℝ v

lemma d_eq (a : Form (V n)) :
    d a = ∑ i, fixed (Blade.cov (dual i)) * deriv (vec i) a := by
  refine coord_ext fun x => ?_
  rw [ev_d _ (plot_id x), Blade.δ, ev_sum]
  simp [ev_fixed, ev_deriv]

lemma smooth_shift (t : V n) (a : Form (V n)) :
    ContDiff ℝ ∞ (fun x => a.ev id (x+t)) :=
  (smooth a).comp (contDiff_id.add contDiff_const)

def shift (t : V n) : Module.End ℂ (Form (V n)) where
  toFun a := chart (smooth_shift t a)
  map_add' _ _ := coord_ext fun x => by simp [ev_chart]
  map_smul' _ _ := coord_ext fun x => by simp [ev_chart]

lemma ev_shift (t : V n) (a) (x) : (shift t a).ev id x = a.ev id (x+t) :=
  ev_chart (smooth_shift t a) x

lemma shift_compact (ha : a.Compactly) (t) : (shift t a).Compactly := by
  rw [compact_iff, funext (ev_shift t a)]
  exact (compact_iff.mp ha).comp_homeomorph (Homeomorph.addRight t)

lemma deriv_shift (v t : V n) (a) : deriv v (shift t a) = shift t (deriv v a) := by
  refine coord_ext fun x => ?_
  rw [ev_deriv, ev_shift, ev_deriv, funext (ev_shift t a), pd, fderiv_comp_add_right]
  rfl

lemma d_shift (t : V n) (a) : d (shift t a) = shift t (d a) := by
  rw [d_eq, d_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => coord_ext fun x => by simp [deriv_shift, ev_shift, ev_fixed]

lemma ev_J (a : Form (V n)) (x) : (std.J a).ev id x = Blade.J (a.ev id x) :=
  std.ev_J (normal x) a

lemma J_shift (t : V n) (a) : std.J (shift t a) = shift t (std.J a) :=
  coord_ext fun x => by rw [ev_J, ev_shift, ev_shift, ev_J]

lemma shift_sq (ha : std.Sq a) (t) : std.Sq (shift t a) := by
  rw [sq_iff, funext (ev_shift t a)]
  exact (measurePreserving_add_right volume t).integrable_comp_of_integrable (sq_iff.mp ha)

lemma shift_inner {b} (ha : std.Sq a) (hb : std.Sq b) (t) :
    inner ℂ (std.inc (shift t a)) (std.inc (shift t b)) = inner ℂ (std.inc a) (std.inc b) := by
  rw [inner_eq (shift_sq ha _) (shift_sq hb _), inner_eq ha hb]
  simp_rw [ev_shift]
  exact (measurePreserving_add_right volume t).integral_comp
    (Homeomorph.addRight t).measurableEmbedding (fun x => inner ℂ (a.ev id x) (b.ev id x))

lemma shift_norm (ha : std.Sq a) (t) : ‖std.inc (shift t a)‖ = ‖std.inc a‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, shift_inner ha ha, ← norm_eq_sqrt_re_inner]

abbrev Space (n : ℕ) := (std (n := n)).H

/-- Unitary translation. -/
def T (t : V n) : Space n →L[ℂ] Space n :=
  std.lift std (shift t)

lemma T_inc (ha : std.Sq a) (t) : T t (std.inc a) = std.inc (shift t a) :=
  std.lift_inc std ⟨1,fun _ hb => by rw [shift_norm hb, one_mul]⟩ ha

lemma T_norm (t : V n) (u) : ‖T t u‖ = ‖u‖ :=
  std.induction u (isClosed_eq (by fun_prop) (by fun_prop))
    (fun _ ha => by rw [T_inc ha, shift_norm ha])

lemma T_zero (u : Space n) : T 0 u = u := by
  refine std.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ha => ?_
  rw [T_inc ha, show shift 0 a = a from coord_ext (fun x => by rw [ev_shift, add_zero])]

lemma T_mukai (ha : std.Sq a) (t) (u : Space n) :
    inner ℂ (std.j (T t u)) (std.inc a) =
      inner ℂ (std.j u) (std.inc (shift (-t) a)) := by
  refine std.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun b hb => ?_
  rw [T_inc hb, std.j_inc (shift_sq hb _), std.j_inc hb, J_shift,
    ← shift_inner (std.fiber_J.sq hb) (shift_sq ha _) t]
  rw [show shift t (shift (-t) a) = a from coord_ext (fun x => by simp [ev_shift])]

lemma T_weak {u v : Space n} (h : std.Weak u v) (t : V n) : std.Weak (T t u) (T t v) := by
  intro a ha
  rw [T_mukai (std.test ha), T_mukai (std.test ha.d), ← d_shift]
  exact h _ (shift_compact ha _)

end KData.Free
end OAI.AlgebraicGeometry.Langlands.Betti

/-!
Differentiability of translation orbits on test forms, strong continuity on all L².
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData.Free

open Form _root_.MeasureTheory Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {a : Form (V n)}

private def tangent (a : Form (V n)) (t : V n) : V n →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap {
    toFun v := std.inc (shift t (deriv v a))
    map_add' v w := by
      rw [← map_add, ← map_add]
      congr 2
      exact coord_ext (fun x => by rw [ev_add, ev_deriv, ev_deriv, ev_deriv]; simp [pd])
    map_smul' r v := by
      rw [RingHom.id_apply, ← Complex.coe_smul r (std.inc _), ← map_smul, ← map_smul]
      congr 2
      exact coord_ext (fun x => by rw [ev_smul, ev_deriv, ev_deriv]; simp [pd]) }

private lemma T_has (ha : a.Compactly) (t) :
    HasFDerivAt (fun y => T y (std.inc a)) (tangent a t) t := by
  let f := a.ev id
  have hf : ContDiff ℝ ∞ f := smooth a
  have hd := hf.differentiable (by simp)
  have hc : HasCompactSupport f := compact_iff.mp ha
  let b y := ((‖y - t‖⁻¹ : ℝ) : ℂ) •
    (shift y a - shift t a - shift t (deriv (y-t) a))
  have he y x : std.size (b y) x = ‖y - t‖⁻¹ *
      ‖f (x+y) - f (x+t) - fderiv ℝ f (x+t) (y-t)‖ := by
    rw [size, ev_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ev_sub, ev_sub, ev_shift, ev_shift, ev_shift, ev_deriv]
    rfl
  have ht x : Tendsto (fun y => std.size (b y) x) (𝓝 t) (𝓝 0) := by
    simp_rw [he]
    have h := (hd (x+t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_add x)
    exact hasFDerivAt_iff_tendsto.mp h
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have hm := (norm_nonneg _).trans (hM t)
  have hu y x : std.size (b y) x ≤ M + M := by
    rw [he]
    have h := convex_univ (𝕜 := ℝ) (E := V n)
    have h' := h.norm_image_sub_le_of_norm_fderiv_le' (fun z _ => hd z)
      (φ := fderiv ℝ f (x+t))
      (fun z _ => (norm_sub_le ..).trans (add_le_add (hM z) (hM (x+t))))
      (mem_univ (x+t)) (mem_univ (x+y))
    rw [add_sub_add_left_eq_sub] at h'
    by_cases hyt : y = t
    · rw [hyt, sub_self, norm_zero, inv_zero, zero_mul]
      exact add_nonneg hm hm
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hyt)), mul_comm]
    exact h'
  let B := Metric.closedBall t 1
  let K := (fun p : V n × V n => p.1 - p.2) '' (tsupport f ×ˢ B)
  have hK : IsCompact K := (IsCompact.prod hc (isCompact_closedBall ..)).image
    (continuous_fst.sub continuous_snd)
  obtain ⟨g,hg,hgc,-,-,hk⟩ := compact_cut hK isOpen_univ (subset_univ _)
  have hb : Tendsto (fun y => std.inc (b y)) (𝓝 t) (𝓝 0) := by
    refine std.tendsto_zero (std.test (compactly_cR hg hgc)) (M+M) ?_ ht
    filter_upwards [Metric.closedBall_mem_nhds t zero_lt_one] with y hy x
    by_cases hx : x ∈ K
    · rw [size (cR _), ev_cR, id_eq, hk x hx, Complex.ofReal_one, one_smul,
        Blade.norm_one, mul_one]
      exact hu y x
    have hz z (hz : z ∈ B) : x + z ∉ tsupport f :=
      fun hs => hx ⟨(x+z,z), ⟨hs,hz⟩, add_sub_cancel_right ..⟩
    have hxt := hz t (Metric.mem_closedBall_self zero_le_one)
    have hder : x + t ∉ tsupport (fderiv ℝ f) := fun hs => hxt (tsupport_fderiv_subset ℝ hs)
    rw [he, image_eq_zero_of_notMem_tsupport (hz y hy), image_eq_zero_of_notMem_tsupport hxt,
      image_eq_zero_of_notMem_tsupport hder, zero_apply, sub_self, sub_self,
      norm_zero, mul_zero]
    exact mul_nonneg (add_nonneg hm hm) (std.size_nonneg ..)
  rw [hasFDerivAt_iff_tendsto]
  rw [tendsto_zero_iff_norm_tendsto_zero] at hb
  refine hb.congr (fun y => ?_)
  rw [T_inc (std.test ha), T_inc (std.test ha)]
  dsimp only [b]
  rw [map_smul, map_sub, map_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  rfl

lemma T_diff (ha : a.Compactly) : Differentiable ℝ (fun t => T t (std.inc a)) :=
  fun t => (T_has ha t).differentiableAt

lemma T_fderiv (ha : a.Compactly) (t v : V n) :
    fderiv ℝ (fun y => T y (std.inc a)) t v = T t (std.inc (deriv v a)) := by
  rw [(T_has ha t).fderiv, T_inc (std.test (deriv_compact ha v))]
  rfl

lemma T_cont (u : Space n) : Continuous (fun t => T t u) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  change Tendsto _ (𝓝 t) (𝓝 (T t u))
  induction u using std.tests with
  | test a ha => exact (T_diff ha t).continuousAt
  | closed =>
    exact std.closed_strong T 1 (fun y u => by rw [T_norm, one_mul]) (T t).continuous

end KData.Free
end OAI.AlgebraicGeometry.Langlands.Betti
