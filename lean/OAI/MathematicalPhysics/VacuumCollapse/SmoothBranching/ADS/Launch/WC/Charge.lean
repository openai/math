module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Commit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.ParametricIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs

/-!
# Reading the wall column amplitude by charges

Part of ADS `aexit`, exterior constraint correction; also SB ADg2.

Given a perturbation led at cubic order by a wall column, we want to
detect the column by testing the linearized constraints against Killing
fields. Here:

* a compact formula for divergence of current density;
* creation of such a current by increasing the perturbation from
  zero to full strength with a cutoff in time;
* linear charge readings;
* sign via time derivative of slice integral and strict outward flux;
* hence the obstruction.

Unlike starting with the mass variation we use flux at the wall
during that increase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Charge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section

open _root_.Filter _root_.Set Canvas MeasureTheory
open scoped _root_.ContDiff Real Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Ext

abbrev Vector := V 4 → V 4
abbrev μ := EE.Spot.vol emptyMetric

/-! ## Coordinate divergence -/

def divergence {n : ℕ} (X : V n → V n) (p : V n) : ℝ :=
  ∑ i, pd i X p i

lemma divergence_eq {n} {X Y : V n → V n} {p : V n}
    (e : X =ᶠ[𝓝 p] Y) : divergence X p = divergence Y p := by
  simp only [divergence, pd, e.fderiv_eq]

section

open Cal Ext.EE.Spot

variable {p : V 4} {X : Vector} {g B : Tensor}

lemma spot_div {J : Vector} (h : Smooth J p) :
    div J p = divergence J p := by
  simp only [div, divergence, dv_real (niceV_real.mpr h)]

lemma spot_lie (hx : niceV X p) (hg : niceM g p) :
    lieCov X g p = fderiv ℝ g p (X p) + (jacmat X p)ᵀ * g p + g p * jacmat X p := by
  rw [fderiv_apply_eq_sum_pd]
  ext
  simp only [lieCov, EE.lieCov, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    jacmat_apply, dm_real hg, dv_real hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => congrArg (Add.add _) (mul_comm ..))

lemma pair_rotate {m : Mat 4 4} (hm : m.IsSymm) (x y : V 4) :
    x ⬝ᵥ m *ᵥ y = (m *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hm.eq]

lemma here_spot (hg : MetricHere g p) : IsMetricAt g p :=
  isMetricAt_real.mpr (hg.eventually.mono fun _ h => h.metric)

lemma reg_vol (hg : MetricHere g p) : Smooth (vol g) p :=
  nice_real.mp (here_spot hg).nice_vol

def flow (g B : Tensor) (X : Vector) : Vector := fun x =>
  vol g x • ((g x)⁻¹ *ᵥ (B x *ᵥ X x))

def high (g B : Tensor) : Tensor := fun x =>
  vol g x • EE.raise (g x)⁻¹ (B x)

lemma reg_flow (hg : MetricHere g p) (hb : IsTensor B p) (hx : Smooth X p) :
    Smooth (flow g B X) p := by
  refine (reg_vol hg).smul ?_
  filter_upwards [hg.eventually, hb.smooth, hx] with x hg hb hx
  exact (hg.cd.matrix_inv hg.det).matrix_mulVec (hb.matrix_mulVec hx)

lemma reg_high (hg : MetricHere g p) (hb : IsTensor B p) :
    IsTensor (high g B) p := by
  refine ⟨(reg_vol hg).smul ?_, ?_⟩
  · filter_upwards [hg.eventually, hb.smooth] with x hg hb
    have hu := hg.cd.matrix_inv hg.det
    exact (hu.matrix_mul hb).matrix_mul hu
  · filter_upwards [hg.symm, hb.symm] with x hg hb
    exact (EE.raise_isSymm hg.inv hb).smul _

lemma high_eq (hg : MetricHere g p) (x : V 4) :
    high g B p *ᵥ g p *ᵥ x = vol g p • ((g p)⁻¹ *ᵥ (B p *ᵥ x)) := by
  rw [high, Matrix.smul_mulVec, EE.raise, Matrix.mulVec_mulVec, mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det), mul_one, Matrix.mulVec_mulVec]

lemma divergence_flow [EE.Theory] (hg : MetricHere g p) (hb : IsTensor B p)
    (hx : Smooth X p) {a : ℝ}
    (he : fderiv ℝ g p (X p) + (jacmat X p)ᵀ * g p + g p * jacmat X p = (2 * a) • g p) :
    divergence (flow g B X) p =
      vol g p * (Coord.div g B p ⬝ᵥ X p + a * EE.pair (g p)⁻¹ (B p)) := by
  have h := here_spot hg
  have ht := reg_high hg hb
  have ht' : IsSymmAt (high g B) p := ⟨niceM_real.mpr ht.smooth, ht.symm⟩
  have hn := niceV_real.mpr hx
  have nb := niceM_real.mpr hb.smooth
  have e := h.pair_lieCov ht' hn
  have heq : (fun y => high g B y *ᵥ g y *ᵥ X y) =ᶠ[𝓝 p] flow g B X :=
    hg.eventually.mono fun _ hg => high_eq hg _
  have ed : divDen g (high g B) p = vol g p • ((g p)⁻¹ *ᵥ Coord.div g B p) := by
    rw [← divCov_real h.nice nb]
    exact h.divDen_raise h.isVolumeAt nb
  rw [spot_lie hn h.nice, he, spot_div ((reg_flow hg hb hx).congr heq),
    divergence_eq heq, ed, smul_dotProduct, ← pair_rotate hg.isSymm.inv, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det), Matrix.one_mulVec, smul_eq_mul,
    high, EE.smul_pair, EE.pair_comm, EE.smul_pair, h.isMetric.pair_raise_self] at e
  linear_combination - e / 2

end

/-! ## Compact Bianchi gives ordinary conservation -/

def stream (B : Tensor) (X : Vector) : Vector := flow emptyMetric B X

variable {p : V 4} {B R : Tensor} {X : Vector}

section

variable [EE.Theory] [CoreAPI] [EmptyAPI]

/-- Test with X. The drift term from X cancels with the trace term
in the compact Bianchi identity. -/
lemma pre_conservation (hp : χ p ≤ π / 2) (hb : IsTensor B p)
    (hx : Smooth X p) (hd : Drift X p) (hz : balance emptyMetric B p = 0) :
    z p * divergence (stream B X) p = 4 * (dz p ⬝ᵥ stream B X p) := by
  have hg := empty_metric hp
  obtain ⟨a, e, he⟩ := hd
  have b := congrArg (fun v => v ⬝ᵥ X p) hz
  simp only [balance, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at b
  rw [e, ← pair_rotate hb.isSymm, ← pair_rotate hg.isSymm.inv] at b
  rw [stream, divergence_flow hg hb hx he, flow, dotProduct_smul, smul_eq_mul]
  linear_combination μ p * b

omit [EE.Theory] [EmptyAPI] in
lemma divergence_weight {J : Vector} (h : Smooth J p) :
    divergence ((fun x => z x ^ 4) • J) p =
      (4 * z p ^ 3) * (dz p ⬝ᵥ J p) + z p ^ 4 * divergence J p := by
  have hz := CoreAPI.smooth_z.differentiable (by decide) p
  rw [divergence, divergence, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pd_smul (hz.fun_pow _) h.diff]
  simp only [Pi.add_apply, Pi.smul_apply, dz, pd, fderiv_fun_pow _ hz,
    smul_apply, smul_eq_mul, nsmul_eq_mul]
  norm_num
  rw [mul_assoc]

/-- Remove the weight to get flat coordinate conservation. -/
lemma conservation (hp : χ p < π / 2) (hb : IsTensor B p)
    (hx : Smooth X p) (hd : Drift X p) (hz : balance emptyMetric B p = 0)
    (hr : IsTensor R p) (he : ∀ᶠ q in 𝓝 p, B q = z q ^ 4 • R q) :
    divergence (stream R X) p = 0 := by
  have pc := pre_conservation hp.le hb hx hd hz
  have eq : stream B X =ᶠ[𝓝 p] ((fun x => z x ^ 4) • stream R X) := by
    filter_upwards [he] with q he
    rw [Pi.smul_apply', stream, stream, flow, he, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_comm]
    rfl
  have hs : Smooth (stream R X) p := reg_flow (empty_metric hp.le) hr hx
  rw [divergence_eq eq, eq.self_of_nhds, divergence_weight hs, Pi.smul_apply', dotProduct_smul,
    smul_eq_mul] at pc
  apply (mul_eq_zero.mp (show z p ^ 5 * divergence (stream R X) p = 0 by
    linear_combination pc)).resolve_left
  exact pow_ne_zero _ (z_pos hp).ne'

end

/-! ## Slice integral -/

def disk : Set (V 3) := {x | rad x ≤ π / 2}

lemma compact : IsCompact disk := isCompact_rad_le _

lemma convex : Convex ℝ disk := by
  intro x hx y hy a b ha hb e
  refine (rad_add_le ..).trans ?_
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (show rad x ≤ _ from hx) ha)
    (mul_le_mul_of_nonneg_left (show rad y ≤ _ from hy) hb)).trans_eq
      (by rw [← add_mul, e, one_mul])

lemma inner_strict {x} (hx : x ∈ interior disk) : rad x < π/2 := by
  have h : Tendsto (fun a : ℝ => a • x) (𝓝[>] 1) (𝓝 x) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 1)
      ((tendsto_id (x := 𝓝 (1:ℝ))).smul (tendsto_const_nhds (x := x))))
  obtain ⟨a, ha, hx⟩ := (eventually_mem_nhdsWithin.and (h.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
  change 1 < a at ha
  change rad (a • x) ≤ _ at hx
  rw [rad_smul, abs_of_pos (by linarith)] at hx
  by_contra! ho
  nlinarith [Real.pi_pos]

lemma ae_strict : ∀ᵐ x ∂volume.restrict disk, rad x < π/2 := by
  rw [ae_restrict_iff' compact.measurableSet, ae_iff]
  refine measure_mono_null (fun x hx => ?_) (convex.addHaar_frontier _)
  obtain ⟨h, hn⟩ := Classical.not_imp.mp hx
  exact ⟨subset_closure h, fun hx => hn (inner_strict hx)⟩

/-- Auxiliary linear functional, extending integration (we define
charges on the full vector space of possible input fields for ease
of composition). -/
structure Sampler where
  read : (V 3 → ℝ) →ₗ[ℝ] ℝ
  evaluates {f} (hf : IntegrableOn f disk) : read f = ∫ x in disk, f x

lemma sampler : Nonempty Sampler := by
  let s : Submodule ℝ (V 3 → ℝ) := {
    carrier := {f | IntegrableOn f disk volume}
    add_mem' := fun h h' => Integrable.add h h'
    smul_mem' := fun a _ h => Integrable.smul a h
    zero_mem' := integrable_zero .. }
  let f : s →ₗ[ℝ] ℝ := {
    toFun := fun g => ∫ x in disk, g.val x
    map_add' := fun g h => integral_add g.property h.property
    map_smul' := fun a _ => integral_smul a _ }
  obtain ⟨F, hF⟩ := f.exists_extend
  exact ⟨F, fun {g} hg => DFunLike.congr_fun hF ⟨g, hg⟩⟩

def tally (J : Vector) (t : ℝ) : ℝ := ∫ x in disk, J (tx t x) 0

lemma tally_eq {J : Vector} {t : ℝ} (hj : ∀ x ∈ disk, Smooth J (tx t x)) (s : Sampler)
    {f : V 3 → ℝ} (he : ∀ x, rad x < π/2 → J (tx t x) 0 = f x) :
    tally J t = s.read f := by
  have hc : ContinuousOn (fun x => J (tx t x) 0) disk :=
    fun x hx => ((continuous_apply _).continuousAt.comp
      ((hj x hx).cd.continuousAt.comp (continuous_const.tx continuous_id).continuousAt)).continuousWithinAt
  have e : (fun x => J (tx t x) 0) =ᵐ[volume.restrict disk] f := ae_strict.mono he
  rw [tally, s.evaluates (Integrable.congr (hc.integrableOn_compact compact) e)]
  exact integral_congr_ae e

lemma read_le (s : Sampler) {f : V 3 → ℝ} {a : ℝ}
    (hf : ∀ x, rad x < π/2 → ContinuousAt f x ∧ ‖f x‖ ≤ a) :
    ‖s.read f‖ ≤ a * volume.real disk := by
  have hc : ContinuousOn f {x | rad x < π/2} := fun x hx => (hf x hx).1.continuousWithinAt
  have hm : AEStronglyMeasurable f (volume.restrict disk) := by
    rw [← Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ x ∂volume.restrict disk, x ∈ {x | rad x < π/2} from ae_strict)]
    exact hc.aestronglyMeasurable (isOpen_lt continuous_rad continuous_const).measurableSet
  have ha := ae_strict.mono fun x hx => (hf x hx).2
  rw [s.evaluates (IntegrableOn.of_bound compact.measure_lt_top hm _ ha)]
  exact norm_setIntegral_le_of_norm_le_const_ae compact.measure_lt_top ha

/-! ## Linear readings -/

abbrev Slice := V 3 → V 4

def test (X : Vector) (x : V 3) : V 4 := (-μ (tx 0 x)) • X (tx 0 x)

def kernel (X : Vector) (w : Slice) : V 3 → ℝ := fun x =>
  (test X x ⬝ᵥ w x) / z (tx 0 x) ^ 4

def flux (s : Sampler) (X : Vector) : Slice →ₗ[ℝ] ℝ where
  toFun w := s.read (kernel X w)
  map_add' u v := by
    rw [← map_add]
    congr 1
    funext x
    simp only [kernel, Pi.add_apply, dotProduct_add, add_div]
  map_smul' c w := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext x
    simp only [kernel, Pi.smul_apply, dotProduct_smul, smul_eq_mul, mul_div_assoc]

def fluxLeft (s : Sampler) (w : Slice) : Vector →ₗ[ℝ] ℝ where
  toFun X := s.read (kernel X w)
  map_add' X Y := by
    rw [← map_add]
    congr 1
    funext x
    simp only [kernel, test, Pi.add_apply, smul_add, add_dotProduct, add_div]
  map_smul' c X := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext x
    rw [kernel, test, Pi.smul_apply, smul_comm, smul_dotProduct, smul_eq_mul, mul_div_assoc]
    rfl

def Small (w : Slice) (a : ℝ) : Prop := ∀ x, rad x < π/2 →
  ContinuousAt w x ∧ ‖w x‖ ≤ a * z (tx 0 x) ^ 4

lemma across (t : ℝ) (x : V 3) : χ (tx t x) = rad x := by rw [χ, sp_tx]

lemma Small.nonneg {w : Slice} {a : ℝ} (h : Small w a) : 0 ≤ a := by
  have hx : rad (0 : V 3) < π/2 := by rw [rad_zero]; positivity
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h _ hx).2)
    (pow_pos (z_pos ((across ..).trans_lt hx)) _)

lemma cont_test [CoreAPI] [EmptyAPI] (h : ∀ p, χ p ≤ π/2 → Smooth X p) (x : V 3) (hx : x ∈ disk) :
    ContinuousAt (test X) x :=
  have hp := (across 0 x).trans_le hx
  (((reg_vol (empty_metric hp)).cd.continuousAt.neg.smul (h _ hp).cd.continuousAt).comp
    (continuous_const.tx continuous_id).continuousAt)

lemma flux_bound [CoreAPI] [EmptyAPI] (s : Sampler) (h : ∀ p, χ p ≤ π/2 → Smooth X p) :
    ∃ C, ∀ w a, Small w a → ‖flux s X w‖ ≤ C * a := by
  have hc : ContinuousOn (fun x => rad (test X x)) disk :=
    continuous_rad.comp_continuousOn fun x hx => (cont_test h x hx).continuousWithinAt
  obtain ⟨C, hC⟩ := compact.bddAbove_image hc
  refine ⟨volume.real disk * (C * √(4:ℕ)), fun w a hw => ?_⟩
  rw [mul_assoc, mul_comm]
  refine read_le s (f := kernel X w) ?_
  intro x hx
  have hr : x ∈ disk := hx.le
  have hz := pow_pos (z_pos ((across 0 x).trans_lt hx)) 4
  obtain ⟨hc, hd⟩ := hw x hx
  have ht := cont_test h x hr
  constructor
  · have dot : Continuous (fun y : V 4 × V 4 => y.1 ⬝ᵥ y.2) := by
      unfold dotProduct; fun_prop
    exact ContinuousAt.div (dot.continuousAt.comp (ht.prodMk_nhds hc))
      ((CoreAPI.smooth_z.continuous.comp (continuous_const.tx continuous_id)).continuousAt.pow 4)
      hz.ne'
  · rw [kernel, norm_div, Real.norm_of_nonneg hz.le, div_le_iff₀ hz,
      Real.norm_eq_abs, mul_assoc, mul_assoc]
    exact (abs_dotProduct_le _ _).trans <| mul_le_mul_of_nonneg
      (hC ⟨x, hr, rfl⟩) ((rad_le _).trans (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)))
      (rad_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans hd))

abbrev Fields := Coeff →ₗ[ℝ] Vector

/-- One slice flux reading per basis Killing test; input convention is
the time column of linearized Q. -/
def score (s : Sampler) (Y : Fields) : Slice →ₗ[ℝ] Coeff :=
  LinearMap.pi (fun i => flux s (Y (Pi.basisFun ℝ _ i)))

lemma flux_zero {s : Sampler} {Y : Fields} {w : Slice} (h : score s Y w = 0) (b : Coeff) :
    flux s (Y b) w = 0 := by
  have e : (fluxLeft s w).comp Y = 0 :=
    (Pi.basisFun ℝ (Fin 10)).ext (fun i => congrFun h i)
  exact DFunLike.congr_fun e b

variable [Columns]

lemma score_bound [CoreAPI] [EmptyAPI] (s : Sampler) {Y : Fields} (h : Exhibits Y) :
    ∃ C, ∀ w a, Small w a → ‖score s Y w‖ ≤ C * a := by
  have hn (i : Fin 10) : ∃ C, ∀ w a, Small w a → ‖score s Y w i‖ ≤ C * a :=
    flux_bound s (fun p hp => (h.killing (Pi.basisFun ℝ _ i) p hp).1)
  choose C hc using hn
  obtain ⟨K, hK⟩ := (finite_range C).bddAbove
  refine ⟨max K 0, fun w a hw => (pi_norm_le_iff_of_nonneg
    (mul_nonneg (le_max_right ..) hw.nonneg)).mpr ?_⟩
  exact fun i => (hc i w a hw).trans (mul_le_mul_of_nonneg_right
    ((hK ⟨i, rfl⟩).trans (le_max_left ..)) hw.nonneg)

/-! ## Linear relation between scores and column coefficients -/

variable {T : ℝ} {h : Tensor} {b : Coeff} {w : Slice}

structure Produces (T : ℝ) (h : Tensor) (b : Coeff) (w : Slice) : Prop where
  pos : 0 < T
  germ : ∀ p ∈ zone T, IsTensor h p ∧ Lead h b p
  constraint : ∀ x, rad x < π/2 → w x = (lin emptyMetric h (tx 0 x)).col 0

omit [Columns] in
lemma launch_in (ht : 0 < T) {x} (hx : x ∈ disk) : tx 0 x ∈ zone T :=
  ⟨by simpa, (across ..).trans_le hx⟩

lemma Produces.zero : Produces 1 0 0 0 where
  pos := one_pos
  germ p _ := by
    refine ⟨⟨.of_forall fun _ => contDiffAt_const, .of_forall fun _ => Matrix.isSymm_zero⟩, fun _ => ?_⟩
    simp only [map_zero, Pi.zero_apply, smul_zero]
    change JOrder 4 ((0 : Tensor) - 0) p
    rw [sub_self]; exact JOrder.zero
  constraint _ _ := by rw [lin_zero]; rfl

lemma lead_sum {k : Tensor} {c : Coeff} (hh : Lead h b p) (hk : Lead k c p) :
    Lead (h+k) (b+c) p := by
  intro hw
  convert (hh hw).add (hk hw) using 1
  funext x
  simp only [Pi.sub_apply, Pi.add_apply, map_add, smul_add]
  abel

lemma lead_scale (hh : Lead h b p) (c : ℝ) :
    Lead (c • h) (c • b) p := by
  intro hw
  convert (JOrder.of_cd (contDiffAt_const (c := c))).smul (hh hw) using 1
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply, map_smul, smul_sub]
  rw [smul_comm _ c]

lemma Produces.add {T' h' b' w'} (hh : Produces T h b w) (hh' : Produces T' h' b' w') :
    Produces (min T T') (h+h') (b+b') (w+w') where
  pos := lt_min hh.pos hh'.pos
  germ p hp :=
    let u := hh.germ p (zone_mono (min_le_left ..) hp)
    let v := hh'.germ p (zone_mono (min_le_right ..) hp)
    ⟨u.1.add v.1, lead_sum u.2 v.2⟩
  constraint x hx := by
    rw [Pi.add_apply, hh.constraint x hx, hh'.constraint x hx,
      lin_add (hh.germ _ (launch_in hh.pos hx.le)).1.smooth
        (hh'.germ _ (launch_in hh'.pos hx.le)).1.smooth]; rfl

lemma Produces.smul (hh : Produces T h b w) (c : ℝ) :
    Produces T (c • h) (c • b) (c • w) where
  pos := hh.pos
  germ p hp :=
    let u := hh.germ p hp
    ⟨u.1.smul (a := fun _ => c) (.of_forall fun _ => contDiffAt_const), lead_scale u.2 c⟩
  constraint x hx := by rw [Pi.smul_apply, hh.constraint x hx, lin_smul]; rfl

def ledger (s : Sampler) (Y : Fields) : Submodule ℝ (Coeff × Coeff) where
  carrier := {r | ∃ T h w, Produces T h r.2 w ∧ score s Y w = r.1}
  zero_mem' := ⟨_, _, _, Produces.zero, map_zero _⟩
  add_mem' := by
    rintro r r' ⟨_, _, _, u, e⟩ ⟨_, _, _, v, f⟩
    exact ⟨_, _, _, u.add v, by rw [map_add, e, f]; rfl⟩
  smul_mem' := by
    rintro c r ⟨_, _, _, u, e⟩
    exact ⟨_, _, _, u.smul c, by rw [map_smul, e]; rfl⟩

/-- All we need about the tested flux is: for perturbation led by b,
reading against Y b can't be zero unless b was zero. Then the linear
relation in `ledger` is functional. -/
theorem conclude [CoreAPI] [EmptyAPI] {Y : Fields} (hy : Exhibits Y)
    (hd : ∀ s T h b w, Produces T h b w → flux s (Y b) w = 0 → b = 0) :
    Obstruction := by
  obtain ⟨s⟩ := sampler
  let S := ledger s Y
  let g := (LinearMap.fst ℝ Coeff Coeff).comp S.subtype
  have hk : g.ker = ⊥ := by
    refine bot_unique ?_
    rintro ⟨⟨a, b⟩, hp⟩ ha
    change a = 0 at ha
    obtain ⟨_, _, _, hp, e⟩ := hp
    have hb := hd s _ _ b _ hp (flux_zero (e.trans ha) b)
    exact Subtype.ext (Prod.ext ha hb)
  obtain ⟨j, hj⟩ := g.exists_leftInverse_of_injective hk
  let l := ((LinearMap.snd ℝ Coeff Coeff).comp S.subtype).comp j
  refine ⟨l.comp (score s Y), ?_, ?_⟩
  · obtain ⟨C, hc⟩ := score_bound s hy
    let L := l.toContinuousLinearMap
    refine ⟨‖L‖ * C, fun w a h => ?_⟩
    rw [mul_assoc]
    exact (L.le_opNorm (score s Y w)).trans
      (mul_le_mul_of_nonneg_left (hc w a h) (norm_nonneg _))
  · intro T ht h b hn
    let w := fun x => (lin emptyMetric h (tx 0 x)).col 0
    have hp : Produces T h b w := ⟨ht, hn, fun _ _ => rfl⟩
    let r : S := ⟨(score s Y w, b), _, _, _, hp, rfl⟩
    exact congrArg (fun x : S => x.val.2) (DFunLike.congr_fun hj r)

/-! ## Producing the current -/

structure Signal (T a : ℝ) (J : Vector) (k : ℝ) : Prop where
  lower : -T < a
  upper : a < 0
  start : tally J a = 0
  finish : tally J 0 = k
  smooth : ∀ p ∈ zone T, Smooth J p
  conserved : ∀ p, |p 0| < T → χ p < π/2 → divergence J p = 0
  outward : ∀ p, |p 0| < T → χ p = π/2 → 0 ≤ sp p ⬝ᵥ sp (J p)
  emits : ∃ p, p 0 ∈ Ioo a 0 ∧ χ p = π/2 ∧ 0 < sp p ⬝ᵥ sp (J p)

omit [Columns] in
lemma switch {a b : ℝ} (h : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 ≤ deriv f t) ∧
      (∀ t, t ≤ a → f =ᶠ[𝓝 t] 0) ∧ (∀ᶠ t in 𝓝 b, f t = 1) ∧
      ∃ t ∈ Ioo a b, 0 < deriv f t := by
  obtain ⟨u, hu, hb⟩ := exists_between h
  obtain ⟨v, hv, hb⟩ := exists_between hb
  let f := fun t => Real.smoothTransition ((t-u)/(v-u))
  have hc : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)
  have hp := sub_pos.mpr hv
  have hm : Monotone f := fun _ _ h =>
    Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hp.le)
  have ha t (ht : t ≤ a) : f =ᶠ[𝓝 t] 0 :=
    (gt_mem_nhds (ht.trans_lt hu)).mono fun _ hs =>
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) hp.le)
  have hz : ∀ᶠ t in 𝓝 b, f t = 1 :=
    (lt_mem_nhds hb).mono fun t (ht : v < t) =>
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr (by linarith))
  refine ⟨f, hc, fun _ => hm.deriv_nonneg, ha, hz, ?_⟩
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope f h hc.continuous.continuousOn
    (hc.differentiable (by decide)).differentiableOn
  exact ⟨t, ht, by rw [e, hz.self_of_nhds, (ha _ le_rfl).self_of_nhds,
    Pi.zero_apply, sub_zero]; exact div_pos one_pos (sub_pos.mpr h)⟩

omit [Columns] in
lemma outward_formula (hp : χ p = π/2) (v : V 4) :
    sp p ⬝ᵥ sp v = -(π/2) * (dz p ⬝ᵥ v) := by
  have hr := rad_pos_iff.mp (Real.pi_div_two_pos.trans_eq hp.symm : 0 < rad (sp p))
  have hr' : spCLM 3 p ≠ 0 := hr
  have e : dz p ⬝ᵥ v = fderiv ℝ z p v := by
    rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
    rfl
  rw [e, show z = _ from funext z_eq]
  change _ = _ * fderiv ℝ (fun x => Real.cos ((rad ∘ spCLM 3) x)) p v
  rw [fderiv_cos ((differentiableAt_rad hr').comp _ (spCLM _).differentiableAt),
    fderiv_comp _ (differentiableAt_rad hr') (spCLM _).differentiableAt,
    (spCLM _).fderiv, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    fderiv_rad hr', dir, smul_dotProduct, smul_eq_mul]
  change _ = _ * (-Real.sin (χ p) * ((χ p)⁻¹ * (sp p ⬝ᵥ sp v)))
  rw [hp, Real.sin_pi_div_two, neg_one_mul, neg_mul_neg, mul_inv_cancel_left₀ Real.pi_div_two_pos.ne']

omit [Columns] in
lemma temporal_formula [CoreAPI] [EmptyAPI] (hp : χ p ≤ π/2) (hr : (R p).IsSymm) :
    stream R X p 0 = -(μ p) * (X p ⬝ᵥ (R p).col 0) := by
  have hg := empty_metric hp
  have ht : tx 1 (0 : V 3) = Pi.single 0 1 := by
    ext i; fin_cases i <;> rfl
  have hm : (emptyMetric p)⁻¹ *ᵥ Pi.single 0 1 = -Pi.single 0 1 := by
    have e := congrArg (fun v => (emptyMetric p)⁻¹ *ᵥ v) (EmptyAPI.time p)
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det),
      Matrix.one_mulVec, Matrix.mulVec_neg, ht] at e
    rw [← neg_inj, neg_neg]; exact e.symm
  rw [stream, flow, Pi.smul_apply, smul_eq_mul]
  have e := pair_rotate hg.isSymm.inv (Pi.single 0 1) (R p *ᵥ X p)
  rw [single_dotProduct, one_mul, hm, neg_dotProduct,
    pair_rotate hr, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    dotProduct_comm ((R p).col 0)] at e
  rw [e, mul_neg, neg_mul]

def trim (f : ℝ → ℝ) (h : Tensor) : Tensor := fun p => f (p 0) • h p

structure Cut (Y : Fields) (T : ℝ) (h : Tensor) (b : Coeff) (f : ℝ → ℝ) (R : Tensor) : Prop where
  cd : ContDiff ℝ ∞ f
  reg : ∀ p ∈ zone T, IsTensor R p
  factor : ∀ p ∈ zone T, lin emptyMetric (trim f h) p = z p ^ 4 • R p
  flux : ∀ p ∈ zone T, χ p = π/2 →
    dz p ⬝ᵥ ((emptyMetric p)⁻¹ *ᵥ (R p *ᵥ Y b p)) =
    -(3/2) * deriv f (p 0) * reading b (Y b) p

variable {Y : Fields} (hy : Exhibits Y) (hp : Produces T h b w) {f : ℝ → ℝ}
include hy hp

lemma exists_cut (hc : ContDiff ℝ ∞ f) : ∃ R, Cut Y T h b f R := by
  obtain ⟨R, hr⟩ := hy.flux hp.germ hc
  exact ⟨R, hc, fun p hz => (hr p hz).1, fun p hz => (hr p hz).2.1, fun p hz => (hr p hz).2.2⟩

variable (k : Cut Y T h b f R)
include k

variable [CoreAPI] [EmptyAPI]

omit hp in
lemma smooth (p) (hz : p ∈ zone T) : Smooth (stream R (Y b)) p :=
  reg_flow (empty_metric hz.2) (k.reg _ hz) (hy.killing b p hz.2).1

lemma conserved [EE.Theory] (p) (ht : |p 0| < T) (hx : χ p < π/2) :
    divergence (stream R (Y b)) p = 0 := by
  have hg := empty_metric hx.le
  have hz : p ∈ zone T := ⟨ht, hx.le⟩
  have he : ∀ᶠ x in 𝓝 p, x ∈ zone T := by
    filter_upwards [eventually_zone hz,
      continuous_radius.continuousAt.eventually (gt_mem_nhds hx)] with x hx (hh : χ x < π/2)
    exact hx hh.le
  obtain ⟨hs, hd⟩ := hy.killing b p hx.le
  have hc : ContDiff ℝ ∞ (fun x : V 4 => f (x 0)) := k.cd.comp (by fun_prop)
  have hr : IsTensor (trim f h) p := (hp.germ p hz).1.smul (.of_forall fun _ => hc.contDiffAt)
  exact conservation hx (CoreAPI.tensor_lin hg hr) hs hd
    (CoreAPI.balance_lin hg hr (z_pos hx).ne' (he.mono fun _ hx => CoreAPI.Q_empty hx.2))
    (k.reg p hz) (he.mono k.factor)

omit hp hy in
lemma out (p) (ht : |p 0| < T) (hx : χ p = π/2) :
    ∃ u, 0 < u ∧ sp p ⬝ᵥ sp (stream R (Y b) p) =
      u * deriv f (p 0) * reading b (Y b) p := by
  have hm := (here_spot (empty_metric hx.le)).vol_pos
  refine ⟨(π/2) * (EE.Spot.vol emptyMetric p * (3/2)), by positivity, ?_⟩
  rw [outward_formula hx, stream, flow, dotProduct_smul, smul_eq_mul, k.flux p ⟨ht, hx.le⟩ hx]
  ring

omit k hp hy [Columns] [CoreAPI] [EmptyAPI] in
lemma zone_tx {t : ℝ} (ht : |t| < T) {x : V 3} (hx : x ∈ disk) : tx t x ∈ zone T :=
  ⟨by simpa, (across ..).trans_le hx⟩

omit hp in
lemma start (s : Sampler) {t : ℝ} (ht : |t| < T) (hz : f =ᶠ[𝓝 t] 0) :
    tally (stream R (Y b)) t = 0 := by
  rw [← map_zero s.read]
  refine tally_eq (fun x hx => smooth hy k _ (zone_tx ht hx)) s (fun x hx => ?_)
  have e : trim f h =ᶠ[𝓝 (tx t x)] 0 := by
    have hc : Tendsto (fun p => p 0) (𝓝 (tx t x)) (𝓝 t) := by
      simpa [ContinuousAt] using (continuous_apply 0).continuousAt (x := tx t x)
    filter_upwards [hc.eventually hz] with p (hp : f (p 0) = 0)
    rw [trim, hp, zero_smul]; rfl
  have hz := (k.factor _ (zone_tx ht hx.le)).symm
  rw [lin_congr .rfl e, lin_zero] at hz
  have he := (smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (z_pos ((across ..).trans_lt hx)).ne')
  simp only [stream, flow, he, Matrix.zero_mulVec, Matrix.mulVec_zero, smul_zero, Pi.zero_apply]

lemma finish (s : Sampler) (hf : ∀ᶠ t in 𝓝 0, f t = 1) :
    tally (stream R (Y b)) 0 = flux s (Y b) w := by
  refine tally_eq (fun x hx => smooth hy k _ (launch_in hp.pos hx)) s
    (f := kernel (Y b) w) (fun x hx => ?_)
  have e : trim f h =ᶠ[𝓝 (tx 0 x)] h := by
    have hc : Tendsto (fun p => p 0) (𝓝 (tx 0 x)) (𝓝 0) := by
      simpa [ContinuousAt] using (continuous_apply 0).continuousAt (x := tx 0 x)
    filter_upwards [hc.eventually hf] with p hp
    rw [trim, hp, one_smul]
  have col (c : ℝ) (m : Mat 4 4) : (c • m).col 0 = c • m.col 0 := rfl
  have hz := launch_in hp.pos hx.le
  rw [temporal_formula hz.2 (k.reg _ hz).isSymm, kernel, hp.constraint x hx,
    lin_congr .rfl e.symm, k.factor _ hz, col, dotProduct_smul,
    test, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_div_cancel_left₀]
  exact pow_ne_zero _ (z_pos ((across ..).trans_lt hx)).ne'

omit k

theorem signal [EE.Theory] (hb : b ≠ 0) (s : Sampler) :
    ∃ a J, Signal T a J (flux s (Y b) w) := by
  obtain ⟨x, hx, hr⟩ := hy.strict b hb
  have hw t : χ (tx t x) = π/2 := (across ..).trans hx
  have hc : ContinuousAt (fun t => reading b (Y b) (tx t x)) 0 :=
    (continuous_apply 0).continuousAt.comp (f := fun t => profile b (tx t x) *ᵥ Y b (tx t x))
      (((hy.test b _ (hw 0)).1.cd.matrix_mulVec
        (hy.killing b _ (hw 0).le).1.cd).continuousAt.comp (f := fun t => tx t x)
          (continuous_id.tx continuous_const).continuousAt)
  obtain ⟨a, c, ha, hc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((lt_mem_nhds (neg_lt_zero.mpr hp.pos)).and (hc.eventually (lt_mem_nhds hr)))
  obtain ⟨d, hd, hd'⟩ := exists_between ha.1
  obtain ⟨hd'', -⟩ := hc ⟨hd, hd'.trans ha.2⟩
  change -T < d at hd''
  obtain ⟨f, hf, hm, hz, he, t, ht, hp'⟩ := switch hd'
  obtain ⟨R, k⟩ := exists_cut hy hp hf
  refine ⟨d, _, hd'', hd', start hy k s (abs_lt.mpr ⟨hd'', hd'.trans hp.pos⟩) (hz _ le_rfl),
    finish hy hp k s he, smooth hy k, conserved hy hp k, ?_, tx t x, by simpa, hw t, ?_⟩
  · intro p h1 h2
    obtain ⟨u, hu, e⟩ := out k p h1 h2
    rw [e]
    exact mul_nonneg (mul_nonneg hu.le (hm _)) (hy.test _ _ h2).2
  · have hd := hc ⟨hd.trans ht.1, ht.2.trans ha.2⟩
    have hi : |t| < T := abs_lt.mpr ⟨hd.1, ht.2.trans hp.pos⟩
    obtain ⟨u, hu, e⟩ := out k (tx t x) (by simpa) (hw t)
    rw [e, show tx t x 0 = t by simp]
    exact mul_pos (mul_pos hu hp') hd.2

end

open _root_.Filter _root_.Set MeasureTheory
open scoped _root_.ContDiff Real Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Tally derivative -/

abbrev Field3 := V 3 → V 3

def spatial (J : Vector) (t : ℝ) : Field3 := fun x => -sp (J (tx t x))

def drift (F : Field3) := ∫ x in disk, divergence F x

lemma spatial_div {J : Vector} {t : ℝ} {x : V 3}
    (hj : Smooth J (tx t x)) (hd : divergence J (tx t x) = 0) :
    pd 0 J (tx t x) 0 = divergence (spatial J t) x := by
  have hj' : DifferentiableAt ℝ (fun y => J (tx t y)) x :=
    hj.diff.comp x (differentiableAt_const _ |>.tx differentiableAt_id)
  have h i : pd i (spatial J t) x = -sp (pd i.succ J (tx t x)) :=
    (pd_clm_comp (-(spCLM 3)) hj').trans (by rw [pd_tx_right hj.diff]; rfl)
  rw [divergence, Fin.sum_univ_succ] at hd
  rw [eq_neg_of_add_eq_zero_left hd, divergence, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by rw [h]; rfl)

namespace Signal

variable {T a k : ℝ} {J : Vector}

theorem tally_deriv (h : Signal T a J k) (t : ℝ) (ht : |t| < T) :
    HasDerivAt (tally J) (drift (spatial J t)) t := by
  obtain ⟨I, hc, hi, hs⟩ := exists_compact_subset (x := t) (U := {u | |u| < T})
    (isOpen_lt continuous_id.abs continuous_const) ht
  have hm := mem_interior_iff_mem_nhds.mp hi
  let f (u : ℝ) x := J (tx u x) 0
  let g (u : ℝ) x := pd 0 J (tx u x) 0
  have reg u (hu : u ∈ I) x (hx : x ∈ disk) := h.smooth _ (zone_tx (hs hu) hx)
  have hi' := interior_subset hi
  have cf u (hu : u ∈ I) : ContinuousOn (f u) disk := fun x hx =>
    ((continuous_apply 0).continuousAt.comp
      ((reg u hu x hx).cd.continuousAt.comp (continuous_const.tx continuous_id).continuousAt)
    ).continuousWithinAt
  have cg : ContinuousOn (Function.uncurry g) (I ×ˢ disk) := fun x hx =>
    ((continuous_apply 0).continuousAt.comp
      (((reg _ hx.1 _ hx.2).pd 0).cd.continuousAt.comp (f := fun p : ℝ × V 3 => tx p.1 p.2)
        (continuous_fst.tx continuous_snd).continuousAt)).continuousWithinAt
  have cg' : ContinuousOn (g t) disk :=
    cg.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hi', hx⟩)
  obtain ⟨C, hC⟩ := (hc.prod compact).exists_bound_of_continuousOn cg
  have e : (∫ x in disk, g t x) = drift (spatial J t) :=
    integral_congr_ae (ae_strict.mono fun x hx =>
      spatial_div (reg t hi' x hx.le)
        (h.conserved _ (by simpa) ((across ..).trans_lt hx)))
  rw [← e]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => C) hm
    (Filter.eventually_of_mem hm (fun u hu => (cf u hu).aestronglyMeasurable compact.measurableSet))
    ((cf t hi').integrableOn_compact compact)
    (cg'.aestronglyMeasurable compact.measurableSet)
    (ae_strict.mono fun x hx u hu => hC (u, x) ⟨hu, hx.le⟩)
    (continuousOn_const.integrableOn_compact compact)
    (ae_strict.mono fun x hx u hu => ?_)).2
  exact hasDerivAt_pi.mp (hasDerivAt_tx_left (reg u hu x hx.le).diff) 0

end Signal

/-! ## Strict divergence by a cap field -/

variable {F G : Field3} {x : V 3}

def regular (F : Field3) := ∀ x ∈ disk, Smooth F x

def safe (F : Field3) := ∀ x : V 3, rad x = π/2 → x ⬝ᵥ F x ≤ 0

lemma div_cont (h : Smooth F x) : ContinuousAt (divergence F) x :=
  tendsto_finsetSum _ fun i _ =>
    (continuous_apply _).continuousAt.comp (h.pd i).cd.continuousAt

lemma face_cont (h : Smooth F x) : ContinuousAt (fun y => y ⬝ᵥ F y) x :=
  tendsto_finsetSum _ fun i _ =>
    (continuous_apply i).continuousAt.mul ((continuous_apply _).continuousAt.comp h.cd.continuousAt)

lemma regular.integrable (h : regular F) : IntegrableOn (divergence F) disk :=
  (show ContinuousOn _ disk from fun x hx => (div_cont (h x hx)).continuousWithinAt
    ).integrableOn_compact compact

lemma regular.positive (h : regular F) (hn : ∀ y, 0 ≤ divergence F y)
    (hx : rad x < π/2) (hp : 0 < divergence F x) : 0 < drift F := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hn) h.integrable).mpr ?_
  have hm : Function.support (divergence F) ∩ disk ∈ 𝓝 x :=
    inter_mem ((div_cont (h x hx.le)).eventually_ne hp.ne')
      ((continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy => hy.le)
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.mp hm
  exact (ho.measure_pos volume ⟨x, hx⟩).trans_le (measure_mono hs)

lemma drift_add (hf : regular F) (hg : regular G) (c : ℝ) :
    drift (F + c • G) = drift F + c * drift G := by
  unfold drift
  rw [← integral_const_mul, ← integral_add hf.integrable (Integrable.const_mul hg.integrable _)]
  refine integral_congr_ae (ae_strict.mono fun y hy => ?_)
  simp only [divergence, pd_add (hf y hy.le).diff ((hg y hy.le).diff.const_smul c),
    pd_const_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

def axis (x : V 3) : V 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => x ⬝ᵥ y
      map_add' := dotProduct_add x
      map_smul' := fun c y => dotProduct_smul c x y }

def cap (f : ℝ → ℝ) (x : V 3) : Field3 := fun y => f (axis x y) • x

lemma div_cap {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x y : V 3) :
    divergence (cap f x) y = (x ⬝ᵥ x) * deriv f (axis x y) := by
  have hd := (hf _).comp y (axis x).differentiableAt
  calc
    _ = fderiv ℝ (f ∘ axis x) y x := by
      rw [fderiv_apply_eq_sum_pd, divergence, show cap f x = (f ∘ axis x) • fun _ => x from rfl]
      simp only [pd_smul hd (differentiableAt_const x), pd_const, smul_zero, add_zero,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    _ = _ := by
      rw [fderiv_comp y (hf _) (axis x).differentiableAt, (axis x).fderiv]
      change fderiv ℝ f (axis x y) (x ⬝ᵥ x) = (x ⬝ᵥ x) • (fderiv ℝ f (axis x y) 1)
      rw [← map_smul, smul_eq_mul, mul_one]

/-- Build a field on a small cap whose divergence has positive integral.
This gives a cheap way to get strict inequalities while applying
non-strict divergence sign tests. -/
lemma localized {U : Set (V 3)} (hx : rad x = π/2) (hu : U ∈ 𝓝 x) :
    ∃ G : Field3, regular G ∧ 0 < drift G ∧
      ∀ y, rad y = π/2 → y ∉ U → G y = 0 := by
  obtain ⟨δ, hd, hsub⟩ := Metric.mem_nhds_iff.mp hu
  let b := (π/2)^2
  let a := max 0 (b - δ^2/2)
  have hb : 0 < b := by unfold b; positivity
  have hab : a < b := max_lt hb (sub_lt_self _ (by positivity))
  have e : x ⬝ᵥ x = b := by rw [← rad_sq, hx]
  obtain ⟨f, hf, hm, hz, -, t, ht, hp⟩ := switch hab
  have reg : regular (cap f x) := fun _ _ => .of_forall fun _ =>
    ((hf.comp (axis x).contDiff).smul contDiff_const).contDiffAt
  refine ⟨cap f x, reg, ?_, ?_⟩
  · have ht' : 0 < t := (le_max_left ..).trans_lt ht.1
    have dg y := div_cap (hf.differentiable (by decide)) x y
    simp only [e] at dg
    refine reg.positive (fun y => by rw [dg]; exact mul_nonneg hb.le (hm _)) (x := (t/b) • x) ?_ ?_
    · rw [rad_smul, hx, abs_of_pos (by positivity)]
      exact mul_lt_of_lt_one_left Real.pi_div_two_pos ((div_lt_one hb).mpr ht.2)
    · rw [dg, map_smul, show axis x x = b from e, smul_eq_mul, div_mul_cancel₀ _ hb.ne']
      exact mul_pos hb hp
  · intro y hy hn
    have hlo : δ ≤ rad (y-x) :=
      (show δ ≤ ‖y-x‖ from le_of_not_gt (fun h => hn (hsub
        (by rwa [Metric.mem_ball, dist_eq_norm])))).trans (norm_le_rad _)
    have hq := pow_le_pow_left₀ hd.le hlo 2
    rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, e,
      ← rad_sq, hy, dotProduct_comm y x] at hq
    have ha : axis x y ≤ a :=
      le_max_of_le_right (show x ⬝ᵥ y ≤ b - δ^2/2 by unfold b at *; linarith)
    rw [cap, (hz _ ha).self_of_nhds, Pi.zero_apply, zero_smul]

lemma advance (hf : regular F) (hs : safe F) (hx : rad x = π/2) (hn : x ⬝ᵥ F x < 0) :
    ∃ F' : Field3, regular F' ∧ safe F' ∧ drift F < drift F' := by
  obtain ⟨a, ha, ha'⟩ := exists_between hn
  obtain ⟨G, hg, hd, hz⟩ := localized hx ((face_cont (hf x hx.le)).eventually (gt_mem_nhds ha))
  have hc : ContinuousOn (fun y => y ⬝ᵥ G y) disk :=
    fun y hy => (face_cont (hg y hy)).continuousWithinAt
  obtain ⟨C, hC⟩ := compact.bddAbove_image hc
  have hh : ∀ᶠ c in 𝓝[>] (0:ℝ), c * C < -a := by
    have ht : Tendsto (fun c => c * C) (𝓝[>] 0) (𝓝 (0 * C)) :=
      (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
    exact ht.eventually (gt_mem_nhds (by simpa using ha'))
  obtain ⟨c, hpos, hlo⟩ := (eventually_mem_nhdsWithin.and hh).exists
  refine ⟨F + c • G, fun y hy => (hf y hy).add
    (Smooth.smul (.of_forall fun _ => contDiffAt_const (c := c)) (hg y hy)),
    fun y hy => ?_, ?_⟩
  · rw [Pi.add_apply, dotProduct_add, Pi.smul_apply, dotProduct_smul, smul_eq_mul]
    by_cases h : y ⬝ᵥ F y < a
    · have hm : c * (y ⬝ᵥ G y) ≤ c * C :=
        mul_le_mul_of_nonneg_left (hC ⟨y, hy.le, rfl⟩) hpos.le
      linarith
    rw [hz y hy h, dotProduct_zero, mul_zero, add_zero]; exact hs y hy
  · rw [drift_add hf hg]
    exact lt_add_of_pos_right _ (mul_pos hpos hd)

/-! ## Divergence sign and finish -/

open PDE.Propagation

lemma push_inward (hx : rad x ≤ π/2) {v : V 3} (hv : x ⬝ᵥ v < 0) :
    Inward disk x v := by
  have hc : Tendsto (fun h => 2*(x ⬝ᵥ v) + h*(v ⬝ᵥ v)) (𝓝[>] (0:ℝ)) (𝓝 (2*(x ⬝ᵥ v))) := by
    simpa [ContinuousWithinAt] using! ((continuous_const (y := 2*(x ⬝ᵥ v))).add (continuous_id.mul
      (continuous_const (y := v ⬝ᵥ v)))).continuousAt.continuousWithinAt
      (s := Ioi 0) (x := 0)
  apply subset_closure
  rw [mem_ofPred]
  filter_upwards [eventually_mem_nhdsWithin, hc.eventually
    (gt_mem_nhds (show 2*(x ⬝ᵥ v) < 0 by linarith))] with h hp hc
  refine le_trans (le_of_sq_le_sq ?_ (rad_nonneg x)) hx
  rw [rad_sq, rad_sq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_comm v x]
  simp only [smul_eq_mul]
  linear_combination mul_nonpos_of_nonneg_of_nonpos hp.le hc.le

lemma safe.inward (hs : safe F) (x) (hx : x ∈ disk) :
    Inward disk x (F x) := by
  rcases (show rad x ≤ π/2 from hx).eq_or_lt with h|h
  · have ht : Tendsto (fun c => F x - c • x) (𝓝[>] (0:ℝ)) (𝓝 (F x)) := by
      simpa [ContinuousWithinAt] using! ((continuous_const (y := F x)).sub
        (continuous_id.smul (continuous_const (y := x)))).continuousAt.continuousWithinAt
          (s := Ioi (0:ℝ)) (x := 0)
    refine isClosed_closure.mem_of_tendsto ht
      (eventually_mem_nhdsWithin.mono fun c hc => push_inward hx ?_)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← rad_sq, h]
    exact sub_neg.mpr ((hs x h).trans_lt (mul_pos hc (by positivity)))
  · apply subset_closure
    rw [mem_ofPred]
    have ht : Tendsto (fun c => x + c • F x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      simpa [ContinuousWithinAt] using! ((continuous_const (y := x)).add
        (continuous_id.smul (continuous_const (y := F x)))).continuousAt.continuousWithinAt
          (s := Ioi (0:ℝ)) (x := 0)
    exact ht.eventually ((continuous_rad.continuousAt.eventually
      (gt_mem_nhds h)).mono fun _ hy => hy.le)

lemma drift_nonpos (hf : regular F) (hs : safe F) : drift F ≤ 0 := by
  -- As in trace_div, but here dimension three.
  have e (x : V 3) : LinearMap.trace ℝ (V 3) (fderiv ℝ F x) = divergence F x := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    rfl
  simpa only [e, drift] using trace_integral volume compact hs.inward
    (fun x hx => (hf x hx).cd.of_le (by decide))

lemma drift_strict (hf : regular F) (hs : safe F)
    (hx : rad x = π/2) (hn : x ⬝ᵥ F x < 0) : drift F < 0 := by
  obtain ⟨_, r, s, h⟩ := advance hf hs hx hn
  exact h.trans_le (drift_nonpos r s)

namespace Signal

variable {T a k : ℝ} {J : Vector}

lemma regular_spatial (h : Signal T a J k) {t : ℝ} (ht : |t| < T) :
    regular (spatial J t) := fun _ hx =>
  (smooth_of (spCLM _).contDiff.neg).comp
    ((h.smooth _ (zone_tx ht hx)).comp (smooth_of (contDiff_const.tx contDiff_id)))

lemma safe_spatial (h : Signal T a J k) {t : ℝ} (ht : |t| < T) :
    safe (spatial J t) := by
  intro x hx
  rw [spatial, dotProduct_neg]
  simpa [sp_tx] using h.outward (tx t x) (by simpa) ((across ..).trans hx)

lemma negative (h : Signal T a J k) : k < 0 := by
  have ht : 0 < T := by linarith only [h.lower, h.upper]
  have sub {t} (h₁ : t ∈ Icc a 0) : |t| < T :=
    abs_lt.mpr ⟨h.lower.trans_le h₁.1, h₁.2.trans_lt ht⟩
  have hall : AntitoneOn (tally J) (Icc a 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun t ht => (h.tally_deriv t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (h.tally_deriv t (sub (interior_subset ht))).differentiableAt.differentiableWithinAt)
      ?_
    intro t ht
    have hs := sub (interior_subset ht)
    rw [(h.tally_deriv t hs).deriv]
    exact drift_nonpos (h.regular_spatial hs) (h.safe_spatial hs)
  obtain ⟨p, hp, he, hg⟩ := h.emits
  by_contra! hz
  have zero : tally J =ᶠ[𝓝 (p 0)] 0 := by
    filter_upwards [Icc_mem_nhds hp.1 hp.2] with t ht
    exact le_antisymm
      ((hall (left_mem_Icc.mpr h.upper.le) ht ht.1).trans_eq h.start)
      ((hz.trans_eq h.finish.symm).trans (hall ht (right_mem_Icc.mpr h.upper.le) ht.2))
  have hs := sub (Ioo_subset_Icc_self hp)
  have eq := (h.tally_deriv _ hs).deriv
  rw [zero.deriv_eq, deriv_zero] at eq
  refine (drift_strict (h.regular_spatial hs) (h.safe_spatial hs) he ?_).ne' eq
  rw [spatial, tx_sp, dotProduct_neg]
  exact neg_lt_zero.mpr hg

end Signal

public theorem obstruction [Ext.EE.Theory] [CoreAPI] [Canvas.EmptyAPI] [Columns] [ColumnLaw] :
    Obstruction := by
  obtain ⟨Y, hy⟩ := ColumnLaw.fields
  refine conclude hy ?_
  intro s T h b w hp e
  by_contra hn
  obtain ⟨a, J, hs⟩ := signal hy hp hn s
  exact hs.negative.ne e

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.WC.Charge.obstruction

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Charge
