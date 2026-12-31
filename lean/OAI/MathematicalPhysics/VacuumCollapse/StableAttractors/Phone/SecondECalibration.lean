module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Phone.SecondELocation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPrelude
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAuxBlockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Witness
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalSmoothFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.CapOnly
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Stabilization via ER settings (V E4)

We use sensors and actuators indexed by test functions for ER channels.
Their effective profiles for the three linear equations are rich in the
sense of Transfer. In the interior, the curvature witness and First's
compactly supported divergence solver are used.

We then install the resulting feedback by changing settings, preserving
the base equations at the given metric via resets.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Phone

set_option autoImplicit false

open Set Filter MeasureTheory Wave Cyl ER
open Weak (Test)
open scoped Topology Accelerate FastAdditive

/-! ## Smoothing effective profiles -/

section
open scoped ER.PolyRel.Tactic
variable {D U : Set (X 4)}

section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Profile transform, jointly C⁰ for jointly C¹ inputs.
(The transforms here act continuously on the first jet.) -/
structure Control (D : Set (X 4)) (P : (X 4 → F) → X 4 → G) : Prop where
  joint : ∀ f : ℝ → X 4 → F, ContDiff ℝ 1 (Function.uncurry f) →
    ∀ t, ∀ x ∈ D, CAt 0 (fun p => P (f p.1) p.2) (t, x)
  ts : ∀ f, tsupport (P f) ⊆ tsupport f

omit [NormedSpace ℝ G] in
lemma lift_continuous (hc : IsCompact D) {f : ℝ → X 4 → G}
    (hf : ∀ t, ∀ x ∈ D, ContinuousAt (Function.uncurry f) (t, x)) :
    Continuous fun t => lift D (f t) := by
  have : IsFiniteMeasure (μ D) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  have c t : ContinuousOn (f t) D := fun x hx =>
    ((hf t x hx).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  rw [continuous_iff_continuousAt]
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let m := (measureUnivNNReal (μ D) : ℝ) ^ (2 : ENNReal).toReal⁻¹
  obtain ⟨δ, hδ, h⟩ : ∃ δ > 0, m * δ < ε :=
    (frequently_gt_nhds 0 |>.and_eventually
      (continuousAt_const.mul continuousAt_id |>.eventually
        (gt_mem_nhds (show m * 0 < ε by simpa)))).exists
  have ev : ∀ᶠ s in 𝓝 t, ∀ x ∈ D, ‖f s x - f t x‖ < δ :=
    hc.eventually_forall_of_forall_eventually fun x hx =>
      ((hf t x hx).sub ((hf t x hx).comp (x := (t, x)) (f := fun a => (t, a.2))
        (continuousAt_const.prodMk (g := Prod.snd) continuousAt_snd))).norm.eventually
          (gt_mem_nhds (by simpa))
  filter_upwards [ev] with s hs
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_of_ae_bound hδ.le ?_) h
  filter_upwards [Lp.coeFn_sub (lift D (f s)) (lift D (f t)), lift_ae hc (c s), lift_ae hc (c t),
    ae_restrict_mem hc.measurableSet] with x h1 h2 h3 hx
  rw [h1, Pi.sub_apply, h2, h3]
  exact (hs x hx).le

-- Trial inputs needed by the solver can be given on the open set,
-- provided supported there.

lemma trial {f : X 4 → F} (hf : COn 1 f U) (hs : tsupport f ⊆ U) : ContDiff ℝ 1 f := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport f
  · exact hf x (hs hx)
  exact CAt.congr (k := 1) contDiffAt_const (notMem_tsupport_iff_eventuallyEq.mp hx)

variable {P : (X 4 → F) → X 4 → G}
namespace Control

lemma cont (h : Control D P) {f} (hf : ContDiff ℝ 1 f) : ContinuousOn (P f) D :=
  fun x hx => ((h.joint (fun _ => f) (hf.comp contDiff_snd) 0 x hx).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

/-- Every transformed trial (C¹) is approximated on D in L² by
transformed test functions in the same open window. -/
lemma closure [CompleteSpace F] (h : Control D P) (hc : IsCompact D) (ho : IsOpen U)
    (sub : U ⊆ D) {f} (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ U) :
    lift D (P f) ∈ closure (range fun m : Samples U F => lift D (P m.val)) := by
  obtain ⟨g, rg, e, sm, _⟩ := Loc.smooth_family (k := 1) hf
  obtain ⟨b, cb, sb, one, _⟩ := cutoff_closed (isClosed_tsupport _) ho hs
  let q t x := b x • g t x
  have rq : ContDiff ℝ 1 (Function.uncurry q) :=
    ((cb.of_le (by simp)).comp contDiff_snd).smul rg
  have cv : Continuous (fun t => lift D (P (q t))) :=
    lift_continuous hc fun t x hx => (h.joint q rq t x hx).continuousAt
  have eq : q 0 = f := by
    funext x
    unfold q
    rw [e]
    by_cases hx : f x = 0
    · rw [hx, smul_zero]
    rw [(one _ (subset_tsupport _ hx)).self_of_nhds, one_smul]
  rw [← eq]
  refine mem_closure_of_tendsto (cv.continuousAt.continuousWithinAt (s := Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have sq : tsupport (q t) ⊆ U := (tsupport_smul_subset_left b (g t)).trans sb
  exact ⟨⟨_, cb.smul (sm t (ne_of_gt ht)),
    hc.of_isClosed_subset (isClosed_tsupport _) (sq.trans sub), sq⟩, rfl⟩

end Control
end

lemma vanishes {F : Type} [Zero F] {f : X 4 → F} {x}
    (hs : tsupport f ⊆ U) (hx : x ∉ U) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))

lemma ts_mono {F G : Type} [Zero F] [Zero G] {f : X 4 → F} {g : X 4 → G}
    (h : ∀ x, f x = 0 → g x = 0) : tsupport g ⊆ tsupport f :=
  closure_mono fun _ hx => mt (h _) hx

variable {ι : Type} [Fintype ι]

section
variable {w : Stage ι} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma test_reg {f : X 4 → F} (h : Test U f) {k} {x} : CAt k f x :=
  CAt.lower h.smooth.contDiffAt le_top

variable [CompleteSpace F]

lemma Control.acts {P : (X 4 → F) → X 4 → V ι} (h : Control w.D P) (ho : IsOpen U)
    (sub : U ⊆ w.D)
    (solve : ∀ φ, Test U φ → ∃ f, COn 1 f U ∧ tsupport f ⊆ U ∧ EqOn (P f) φ U) :
    w.Acts U (fun m : Samples U F => P m.val) := by
  refine ⟨fun m => h.cont (m.property.smooth.of_le (by simp)),
    fun m => (h.ts _).trans m.property.supp, fun φ hφ => ?_⟩
  obtain ⟨f, hf, hs, e⟩ := solve φ hφ
  have : P f = φ := by
    funext x
    by_cases hx : x ∈ U
    · exact e hx
    rw [vanishes ((h.ts f).trans hs) hx, vanishes hφ.supp hx]
  rw [← this]
  exact h.closure w.comp ho sub (trial hf hs) hs

lemma Control.sensors {P : (X 4 → F) → X 4 → J ι} (h : Control w.D P) (ho : IsOpen U)
    (sub : U ⊆ w.D)
    (solve : ∀ φ, Test U φ → ∃ f, COn 1 f U ∧ tsupport f ⊆ U ∧
      ∀ u, COn 1 u U → read (P f) u = ∫ x, dotCLM ι (φ x) (u x)) :
    w.Sensors U (fun m : Samples U F => P m.val) := by
  refine ⟨fun m => h.cont (m.property.smooth.of_le (by simp)),
    fun m => (h.ts _).trans m.property.supp, fun φ hφ => ?_⟩
  obtain ⟨f, hf, hs, e⟩ := solve φ hφ
  have reg := trial hf hs
  exact ⟨_, h.cont reg, (h.ts f).trans hs, h.closure w.comp ho sub reg hs, e⟩

end

/-! ## Effective profiles

What the wave sees per channel (for interior X and C, only the
respective channels factor in; for E on cap, no X or C channels set):

* E (cap): displacement and eAct
* X (gauge): xSensor and xAct
* C (constraint): displacement and cAct

First check control properties. Then realize forcings
and displacement probes up to closure (via Control.acts/sensors).
-/

abbrev σ := ell .inner
abbrev Z := Frozen.ofScale σ
abbrev physicalG (g : TenF) := tensor (physical σ g)

def eAct (g b : TenF) : TenF := fun x => accel (g x) (b x)
abbrev xAct := Frozen.xAct
abbrev xSensor := Z.xSensor
abbrev cAct := Z.cAct

structure Lab (D : Set (X 4)) (g : TenF) : Prop where
  reg : COn 50 g D
  temp : ∀ x ∈ D, Temporal (unpack (g x))

variable {g : TenF}

namespace Lab
variable (h : Lab D g)
include h

section
variable {x} (hx : x ∈ D)
include hx

lemma det : Mat.det (unpack (g x)) ≠ 0 := (h.temp x hx).lorentz.det

lemma neg : unpack (invTen (g x)) 0 0 ≠ 0 :=
  by rw [invTen_unpack]; exact (h.temp x hx).inv_zero_neg.ne

lemma norm_reg : CAt 50 (fun y => normalizer (g y)) x :=
  ((normalizer_cAt (h.det hx) (h.neg hx)).lower le_top).comp x (h.reg x hx)

lemma inv_reg : CAt 50 (fun y => invTen (g y)) x :=
  ((invTen_cAt (h.det hx)).lower le_top).comp x (h.reg x hx)
end

omit h in
lemma second {x} {t : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k} {f : X 4 → F} (hf : CAt k f x) :
    CAt 0 (fun p => f p.2) (t, x) :=
  (hf.lower (l := 0) bot_le).comp (t, x) contDiffAt_snd

lemma e_control : Control D (eAct g) := by
  refine ⟨fun _ hf t x hx => ?_,
    fun f => ts_mono fun x hx => by rw [eAct, hx]; exact (accel_linear _).map_zero⟩
  exact ((accel_cAt (h.det hx) (h.neg hx) _).lower le_top).comp (t, x)
    ((second (h.reg x hx)).prodMk (hf.of_le (by simp)).contDiffAt)

lemma x_control : Control D (xAct g) := by
  refine ⟨fun _ hf t x hx => ?_, Frozen.xAct_ts g⟩
  unfold xAct Frozen.xAct
  polysmooth
  · exact second (h.norm_reg hx)
  · exact second (h.inv_reg hx)
  · exact (hf.of_le (by simp)).contDiffAt

lemma c_control : Control D (cAct g) := by
  refine ⟨fun f hf t x hx => ?_, Z.cAct_ts g⟩
  have hf' := ContDiff.fderiv (f := fun p : ℝ × X 4 => f p.1)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) (contDiff_snd (n := 0)) (by simp)
  -- Explicit pointwise equality for fast defeq.
  have eq : (fun p : ℝ × X 4 => cAct g (f p.1) p.2) = fun p =>
    (2 * normalizer (g p.2)) • Raw.div (invTen (g p.2))
      (Raw.gamma (invTen (g p.2)) (Raw.physD (g p.2) (grad4 g p.2) (grad4 σ p.2)))
      (f p.1 p.2) (grad4 (f p.1) p.2) := rfl
  rw [eq]
  polysmooth
  · exact second (h.norm_reg hx)
  · exact second (h.inv_reg hx)
  · exact second (h.inv_reg hx)
  · exact second (h.reg x hx)
  · exact second (grad4_cAt (k := 49) (h.reg x hx))
  · exact second (grad4_cAt (k := 0) (ell_cAt _ _))
  · exact (hf.of_le (by simp)).contDiffAt
  · exact contDiffAt_pi.mpr fun _ => hf'.contDiffAt.clm_apply contDiffAt_const

lemma x_sensor_control : Control D (xSensor g) := by
  refine ⟨fun f hf t x hx => ?_, Z.xSensor_ts g⟩
  refine contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun i => ?_
  have jj (j) : CAt 49 (fun y => Z.JJet g y j) x := by
    change CAt 49 (fun y => Raw.J (g y) (grad4 g y) (grad4 σ y) _ _) x
    polysmooth
    · exact (h.reg x hx).lower (by decide)
    · exact grad4_cAt (h.reg x hx)
    · exact grad4_cAt (ell_cAt _ _)
  unfold xSensor Frozen.xSensor dotProduct
  refine ContDiffAt.sum fun i' _ =>
    (contDiffAt_pi.mp (hf.of_le (by simp)).contDiffAt i').mul ?_
  exact contDiffAt_pi.mp (second (jj _)) i'

end Lab

-- The E and X actuator transforms are pointwise and invertible.

lemma Lab.e_acts {w : Stage IdS} (h : Lab w.D g) (ho : IsOpen U) (sub : U ⊆ w.D) :
    w.Acts U (fun m : Samples U (Ten ℝ) => eAct g m.val) := by
  refine h.e_control.acts ho sub fun φ hφ => ⟨fun x => unaccel (g x) (φ x),
    ?_, (ts_mono ?_).trans hφ.supp,
    fun x hx => accel_unaccel (h.temp x (sub hx)) _⟩
  · intro x hx
    exact ((unaccel_cAt (h.det (sub hx)) _).lower (l := 1) le_top).comp x
      (((h.reg x (sub hx)).lower (l := 1) (by decide)).prodMk (test_reg hφ))
  · intro x hx; rw [hx]; exact (unaccel_linear _).map_zero

lemma mv_linear (a : Ten ℝ) : IsLinearMap ℝ (Raw.mv a) := by
  unfold Raw.mv
  polylinear

variable {w : Stage (Fin 4)}

lemma Lab.x_acts (h : Lab w.D g) (ho : IsOpen U) (sub : U ⊆ w.D) :
    w.Acts U (fun m : Samples U (X 4) => xAct g m.val) := by
  refine h.x_control.acts ho sub fun φ hφ =>
    ⟨fun x => Raw.mv (g x) ((-normalizer (g x))⁻¹ • φ x),
      ?_, (ts_mono ?_).trans hφ.supp, ?_⟩
  · intro x hx
    have t := sub hx
    polysmooth
    · exact (h.reg x t).lower (by decide)
    · exact ((h.norm_reg t).lower (l := 1) (by decide)).neg.inv
        (neg_ne_zero.mpr (normalizer_ne (h.temp x t)))
    · exact test_reg hφ
  · intro x hx; rw [hx, smul_zero]; exact (mv_linear _).map_zero
  · intro x hx
    have ht := h.temp x (sub hx)
    rw [xAct, Frozen.xAct, (invTen_isInv_temporal ht).symm.mv_mv,
      smul_inv_smul₀ (neg_ne_zero.mpr (normalizer_ne ht))]

/-- Witness needed somewhere in this window. -/
structure WitnessRoom (w : Stage (Fin 4)) (U : Set (X 4)) (g : TenF) : Prop
    extends Lab w.D g where
  op : IsOpen U
  sub : U ⊆ w.D
  conn : IsPreconnected U
  wit : ∃ a ∈ U, HasWit true (physicalG g) a

namespace WitnessRoom
variable (h : WitnessRoom w U g)
include h

lemma small {k} {x} (hk : k ≤ 50) (hx : x ∈ U) : CAt k g x :=
  (h.reg x (h.sub hx)).lower hk

lemma metric (x) (hx : x ∈ U) : MetricAt 41 (physicalG g) x :=
  physical_metricAt (h.small (by decide) hx) (h.det (h.sub hx)) (ell_cAt _ _)

abbrev factor (x : X 4) := Real.exp (2 * σ x)

omit h in
lemma factor_reg {k x} : CAt k factor x :=
  (contDiffAt_const.mul (ell_cAt (k := k) _ _)).exp

/-- C actuator inversion means solving a divergence equation
for the physical metric. -/
lemma c_acts : w.Acts U (fun m : Samples U (Ten ℝ) => cAct g m.val) := by
  refine h.c_control.acts h.op h.sub fun φ hφ => ?_
  obtain ⟨a, ha, hw⟩ := h.wit
  let c := fun x => 2 * normalizer (g x) * factor x
  have cn x (hx : x ∈ U) : c x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (normalizer_ne (h.temp x (h.sub hx))))
      (Real.exp_ne_zero _)
  let f := fun x => (c x)⁻¹ • φ x
  have rf : COn 3 f U := by
    intro x hx
    have cr : CAt 3 c x :=
      (contDiffAt_const.mul ((h.norm_reg (h.sub hx)).lower (l := 3) (by decide))).mul factor_reg
    exact (cr.inv (cn x hx)).smul (test_reg hφ)
  have sf : tsupport f ⊆ tsupport φ := ts_mono fun x hx => by simp [f, hx]
  -- C¹ compactly supported stress realizing the rescaled target f.
  obtain ⟨T, rT, _, sT, sym, e⟩ := First.Red.solve_div₂ h.op h.conn le_rfl h.metric ha hw rf
    (hφ.compact.of_isClosed_subset (isClosed_tsupport _) sf) (sf.trans hφ.supp)
  let b := fun x => pack (T x)
  refine ⟨b, ?_, (ts_mono ?_).trans sT, ?_⟩
  · intro x _
    unfold b
    polysmooth
    exact rT.contDiffAt
  · intro x hx; unfold b
    rw [hx]; exact pack_zero
  · intro x hx
    have tt : tensor b = T := funext fun y => unpack_pack_eq (sym y)
    change _ • divPhys σ g b x = _
    rw [divPhys_eq_div2 (h.small (by decide) hx) (h.det (h.sub hx)) (ell_cAt _ _), tt, e,
      ← mul_smul]
    exact smul_inv_smul₀ (cn x hx) _

/-- X sensor probes J (Lie derivative); choose it to
read any specified displacement probe. -/
lemma x_sensors : w.Sensors U (fun m : Samples U (Ten ℝ) => xSensor g m.val) := by
  refine h.x_sensor_control.sensors h.op h.sub fun φ hφ => ?_
  obtain ⟨a, ha, hw⟩ := h.wit
  obtain ⟨T, rT, _, sT, _, e⟩ := First.Red.solve_probe h.op h.conn le_rfl h.metric ha hw
    (fun _ _ => test_reg hφ) hφ.compact hφ.supp
  -- Rescale T and push onto Sym² indices (both orders).
  let b : TenF := fun x => ∑ i, ∑ j, (factor x * T x i j) • Pi.single s(i, j) 1
  refine ⟨b, ?_, (ts_mono ?_).trans sT, fun u hu => ?_⟩
  · intro x _
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((factor_reg (k := 1)).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp rT.contDiffAt i) j)).smul contDiffAt_const
  · intro x hx
    have t i j : T x i j = 0 := by rw [hx]; rfl
    simp [b, t]
  refine (show read (xSensor g b) u = ∫ x, b x ⬝ᵥ JPhys σ g u x
    from Z.xLF_read g ⟨b, 0⟩ u).trans ?_
  rw [show (fun x => dotCLM (Fin 4) (φ x) (u x)) = (fun x => u x ⬝ᵥ φ x)
    from funext fun x => dotProduct_comm (φ x) (u x), ← e u hu]
  congr 1
  funext x
  simp only [b, sum_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_right_comm]
  by_cases hx : x ∈ U
  · exact congrArg (· * T x i j) (congrFun (congrFun
      (JPhys_eq_lie (h.small (by decide) hx) (ell_cAt _ _) u) i) j)
  · rw [show T x i j = 0 from by rw [vanishes sT hx]; rfl, mul_zero, mul_zero]

end WitnessRoom

-- Connectedness used for these supported inversions.

lemma zone_conn {k s g h} (Hh : IsHorizon k s g univ h) (r t) :
    IsPreconnected (zone h r t) := by
  let S := Ioo r t ×ˢ shell 3 ×ˢ Ioo (0 : ℝ) 1
  have conn : IsPreconnected S := isPreconnected_Ioo.prod
    ((isPathConnected_shell (d := 3) (by decide)).isConnected.isPreconnected.prod
      isPreconnected_Ioo)
  let F : ℝ × X 3 × ℝ → X 4 := fun p =>
    X.cons p.1 ((p.2.2 * h (X.cons p.1 p.2.1)) • p.2.1)
  have c : ContinuousOn F S := by
    intro p hp
    have ch := (Hh.reg (X.cons p.1 p.2.1) trivial
      (by rw [rad_cons, len_of_mem_shell hp.2.1]; norm_num)).continuousAt
    have cc : ContinuousAt (fun q : ℝ × X 3 × ℝ => h (X.cons q.1 q.2.1)) p :=
      ContinuousAt.comp (x := p) (f := fun q : ℝ × X 3 × ℝ => X.cons q.1 q.2.1) ch
        (X.continuous_cons.comp (continuous_fst.prodMk continuous_snd.fst)).continuousAt
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.comp X.continuous_cons.continuousAt (continuousAt_fst.prodMk
      ((continuousAt_snd.snd.mul cc).smul continuousAt_snd.fst))
  have pos := Hh.height_pos_univ
  suffices F '' S = zone h r t from this ▸ conn.image F c
  ext x
  constructor
  · rintro ⟨⟨t, y, u⟩, ⟨ht, hy, hu⟩, rfl⟩
    have ht' := mul_pos hu.1 (pos (X.cons t y))
    simp only [F, zone, gap, mem_ofPred_eq, X.cons_zero, rad_cons, len_smul]
    rw [abs_of_pos ht', len_of_mem_shell hy, mul_one]
    refine ⟨ht, sub_neg.mpr ?_, ht'⟩
    rw [Hh.radial (X.cons t (_ • y)), X.cons_zero, X.tail_cons, ang_smul ht', ang_of_mem hy]
    exact mul_lt_of_lt_one_left (pos _) hu.2
  · rintro ⟨ht, hx, hp⟩
    refine ⟨⟨x 0, ang x.tail, rad x / h x⟩, ⟨ht, ang_mem (len_pos.mp hp), div_pos hp (pos x),
      (div_lt_one (pos x)).mpr (sub_neg.mp hx)⟩, ?_⟩
    simp only [F, ← Hh.radial x, div_mul_cancel₀ _ (pos x).ne', rad, len_smul_ang, X.cons_tail]

end
variable {ι : Type} [Fintype ι]

/-! ## The settings reset -/

/-- A geometry and a base (original settings; only the local settings
matter). We construct stabilizing channels if we have appropriate transport
decay with these base settings. -/
public structure Site (s : Side) where
  a : ℝ
  P : ℝ
  pos : 0 < P
  g : TenF
  h : Horizon
  k₀ : ℕ∞
  f : X 4 → ℝ
  c : ℝ
  good : GoodSide 500 s (tensor g)
  hor : IsHorizon k₀ s (tensor g) univ h
  cert : Cert k₀ s (tensor g) univ h f c
  lev : 1 ≤ k₀
  gp : Periodic g P
  hp : Periodic h P
  fp : Periodic f P
  p : Settings
  k : ℕ∞
  high : 500 ≤ k
  pp : p.Periodic P
  scale : p.scale = []
  base : p.RegBase k (Cyl.tube 1)

namespace Site
variable {s : Side} (S : Site s)
abbrev b := S.a + S.P
abbrev room := Cyl.room S.a S.P S.h
abbrev law (q : Settings) := q.repeated S.a S.P

lemma field : COn 500 S.g (Cyl.tube 1) :=
  fun x hx => cAt_tensor_iff.mp (S.good.good x hx).smooth

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
abbrev offset (cs : List (Channel IdS A)) := responseRep S.a S.P cs S.g

lemma offset_nil : S.offset ([] : List (Channel IdS A)) = 0 := rfl

lemma offset_period (cs : List (Channel IdS A)) :
    shift S.P (S.offset cs) = S.offset cs := by
  have e := responseRep_shift (t := S.a) cs S.pos 1 S.g
  simpa only [Int.cast_one, one_mul, show shift S.P S.g = S.g from funext S.gp] using e.symm

lemma offset_ts {cs : List (Channel IdS A)} {d}
    (hr : RepeatOn ⊤ S.room d S.a S.P cs)
    (hg : ∀ c ∈ cs, c.Good ⊤ S.room d) :
    tsupport (S.offset cs) ⊆ {x | gap S.h x < 0} := by
  intro x hx
  obtain ⟨m, y, hy, rfl⟩ := exists_base S.a S.pos x
  simp only [mem_ofPred_eq, (gap_periodic S.hp).int_mul m y]
  by_contra h
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  rw [← shift_eventuallyEq_iff, shift_periods (S.offset_period cs)]
  exact (hr.base _ (Ico_subset_Icc_self hy)).trans (response_zero_near _ fun c hc hy' =>
    h ((hg c hc).actSupp hy').2.1)
end

/-- Admissible ER channels, supported in the stabilization room.
Starting with just the base, they can be installed without
altering the frozen settings, provided
constraints are used only with calibrated base gauge. -/
structure Board where
  x : List (Channel IdS (X 4))
  c : List (Channel (Fin 4) (Ten ℝ))
  e : List (Channel IdS (Ten ℝ))
  d : ℝ
  pos : 0 < d
  hx : ∀ m ∈ x, m.Good ⊤ S.room d
  hc : ∀ m ∈ c, m.Good ⊤ S.room d
  he : ∀ m ∈ e, m.Good ⊤ S.room d
  calibrated : c = [] ∨ S.p.base.C S.g = 0

def blank : S.Board := ⟨[], [], [], 1, one_pos, by simp, by simp, by simp, Or.inl rfl⟩

variable {S}
namespace Board
variable (B : S.Board)

/-- Reset: update channels and cancel their response at g. -/
def set : Settings :=
  { S.p with gauge := B.x, constraint := B.c, cap := B.e
             b := S.p.b - S.offset B.x, f := S.p.f - S.offset B.e }

lemma scale : B.set.scale = [] := S.scale

lemma channels : B.set.Channels ⊤ S.room B.d :=
  ⟨B.hx, B.hc, B.he, by simp [B.scale]⟩

lemma seamed : B.set.Seamed ⊤ S.room B.d S.a S.P :=
  ⟨S.pos, fun _ h => h.1, B.channels, by simp [Settings.ScaleEnds, B.scale]⟩

lemma periodic : B.set.Periodic S.P :=
  ⟨S.pp.Lambda, S.pp.ell, S.pp.conn, S.pp.T,
    congrArg₂ (· - ·) S.pp.b (S.offset_period B.x),
    congrArg₂ (· - ·) S.pp.f (S.offset_period B.e)⟩

lemma reg : B.set.RegBase S.k (Cyl.tube 1) :=
  ⟨S.base.ell, S.base.conn, S.base.T,
    fun x hx => (S.base.b x hx).sub (CAt.lower (B.seamed.gauge.cd _).contDiffAt le_top),
    fun x hx => (S.base.f x hx).sub (CAt.lower (B.seamed.cap.cd _).contDiffAt le_top)⟩

lemma piece : Piece 500 s.boundary 1 S.a S.b S.P B.set S.g :=
  .of_param rfl S.pos B.periodic B.scale
    ⟨_, B.pos, B.channels.enlarge (room_subset_tailRoom.trans (tailRoom_subset S.hor rfl))⟩
    S.good S.gp S.field (B.reg.lower S.high)

lemma pre : (S.law B.set).pre S.g = S.p.base := by
  refine (Frozen.mk.injEq ..).mpr ⟨?_, ?_, ?_⟩
  · funext x
    have h := B.channels.rep_a (a := S.a) (P := S.P) B.scale S.g x
    have e : B.set.b x + responseRep S.a S.P B.set.gauge S.g x = S.p.b x :=
      sub_add_cancel _ _
    rw [e] at h
    exact h
  · exact (B.periodic.rep_lam _).trans (Settings.lam_zero S.pp.Lambda).symm
  · exact sub_add_cancel _ _

/-- After the reset the frozen settings are just the original base. -/
lemma freeze : (S.law B.set).freeze S.g = S.p.base := by
  unfold Law.freeze Law.C
  rw [B.pre]
  have z : (S.law B.set).ic (S.p.base.C S.g) = 0 := by
    rcases B.calibrated with h | h
    · change responseRep _ _ B.c _ = _
      rw [h]
      rfl
    · rw [h]
      exact responseRep_zero ..
  simp only [z, sub_zero]

lemma cap (hx : B.x = []) (hc : B.c = []) (h : S.p.Cap S.a S.P S.h) :
    B.set = { S.p with f := B.set.f, cap := B.set.cap } ∧ B.set.Cap S.a S.P S.h := by
  constructor
  · dsimp [set]
    rw [hx, hc, h.gauge, h.constraint, S.offset_nil, sub_zero]
  · exact ⟨B.periodic, B.scale, hx, hc,
      (tsupport_sub S.p.f (S.offset B.e)).trans
        (union_subset h.supported (S.offset_ts B.seamed.cap B.he)),
      ⟨_, B.pos, B.channels.enlarge room_subset_tailRoom⟩⟩

lemma inner (he : B.e = []) (h : S.p.Inner S.a S.P S.h) : B.set.Inner S.a S.P S.h :=
  ⟨B.periodic, B.scale, he, by simp [set, h.f, he, S.offset_nil], ⟨_, B.pos, B.channels⟩⟩

lemma agree : EqOn B.set.b S.p.b over := by
  intro y hy
  have ng : ¬ gap S.h y < 0 := not_lt_of_ge (sub_nonneg.mpr
    ((S.hor.lt_half_univ y).le.trans hy.1))
  have hz : S.offset B.x y = 0 := vanishes (S.offset_ts B.seamed.gauge B.hx) ng
  exact sub_eq_self.mpr hz

end Board

/-! ## Gains and their installation -/

variable (S)

/-- One of the three wave systems. Block on any board, compiled using
the *same* free wave coefficient for all boards. -/
structure System (ι : Type) [Fintype ι] where
  L : LinearEq ι
  block : S.Board → LinearBlock ι
  eqn : S.Board → (X 4 → V ι) → X 4 → V ι
  compiled : ∀ B, Compiled ↑(200 : ℕ) s.boundary 1 S.a S.b (block B) L (eqn B)
  prin : ∀ x, L.prin x = wpOf (tensor S.g x)

def Xsys : S.System (Fin 4) :=
  ⟨S.p.base.xWave S.g, fun B => B.set.xBlock S.g, fun B => (S.law B.set).xF S.g,
    fun B => by rw [← B.freeze]; exact B.piece.x (by decide), fun _ => rfl⟩

def Csys : S.System (Fin 4) :=
  ⟨S.p.base.cWave S.g, fun B => B.set.cBlock S.g, fun B => (S.law B.set).cF S.g,
    fun B => by rw [← B.freeze]; exact B.piece.c (by decide), fun _ => rfl⟩

def Esys : S.System IdS :=
  ⟨S.p.base.eWave S.g, fun B => B.set.eBlock S.g, fun B => (S.law B.set).linF S.g,
    fun B => by rw [← B.freeze]; exact B.piece.e (by decide), fun _ => rfl⟩

public abbrev Rates [DecidableEq ι] (L : LinearEq ι) :=
  UpperRate L 1 0 ∧ UpperRate L 10 0

/-- Two windows: early (before r) and late (after t). -/
structure Window where
  r : ℝ
  t : ℝ
  lo : S.a < r
  hi : t < S.b
  lt : r < t

variable {S}
abbrev Window.U (w : S.Window) := zone S.h S.a w.r
abbrev Window.W (w : S.Window) := zone S.h w.t S.b
lemma Window.lo' (w : S.Window) : S.a ≤ w.t := (w.lo.trans w.lt).le
lemma Window.hi' (w : S.Window) : w.r ≤ S.b := (w.lt.trans w.hi).le

namespace System
variable (R : S.System ι)

def echo : Echo ι s :=
  ⟨R.L, tensor S.g, S.h, S.f, S.a, S.P, S.c, S.k₀, 500, (R.compiled S.blank).reg,
    fun x _ => R.prin x, S.good, S.hor, S.cert, S.lev, S.pos,
    by simpa only [b, add_sub_cancel_left] using (R.compiled S.blank).periodic, S.fp⟩

abbrev w := R.echo.w

lemma lab : Lab R.w.D S.g :=
  ⟨fun x hx => (S.field x hx.2).lower (by decide),
    fun x hx => S.blank.piece.temporal x hx.2⟩

abbrev Success (B) := Dies (R.eqn B) 30 s.boundary (ball 1) S.a S.b

variable (v : S.Window) {α β : Type} {sensor : α → X 4 → J ι} {act : β → X 4 → V ι}
open Stage

lemma u_sub : v.U ⊆ R.w.D :=
  (R.echo.zone_interior le_rfl v.hi').trans interior_subset
lemma w_sub : v.W ⊆ R.w.D :=
  (R.echo.zone_interior v.lo' le_rfl).trans interior_subset

def Wired (sensor : α → X 4 → J ι) (act : β → X 4 → V ι) (cs : Mix α β)
    (B : S.Board) := R.w.Installs sensor act cs (R.block B)

/-- A finite list of feedbacks such that every board wired to
realize them will stabilize the system. -/
lemma gains [DecidableEq ι] (hf : Rates R.L)
    (hs : R.w.Sensors v.U sensor) (ha : R.w.Acts v.W act) :
    ∃ cs, ∀ B, R.Wired sensor act cs B → R.Success B := by
  obtain ⟨cs, h⟩ := R.echo.gains hf.1 v.lo v.hi v.lt hs ha
  refine ⟨cs, fun B hB => ?_⟩
  have pc := R.compiled B
  exact (pc.stable_iff le_rfl (pc.decay (by decide) hf.1)
    (pc.decay (by decide) hf.2)).mp (h _ hB)

end System

open Stage

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Proposed channel list, with gains. -/
abbrev Kit (v : S.Window) (ι : Type) [Fintype ι]
    (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] :=
  Mix (Samples v.U (V ι)) (Samples v.W A)

variable {v : S.Window}

def wire (p : Samples v.U (V ι) × Samples v.W A × ℝ) : Channel ι A :=
  ⟨p.2.2 • p.1.val, p.2.1.val⟩

def wires (cs : Kit v ι A) := cs.map wire

lemma wires_good (cs : Kit v ι A) :
    ∀ m ∈ wires cs, m.Good ⊤ S.room (v.t - v.r) := by
  intro m hm
  obtain ⟨⟨f, g, c⟩, _, rfl⟩ := List.mem_map.mp hm
  have h := f.property.const_smul c
  have t := g.property
  refine ⟨h.smooth, t.smooth, h.compact, t.compact, h.supp.trans (zone_room le_rfl v.hi'),
    t.supp.trans (zone_room v.lo' le_rfl), fun x hx y hy => ?_⟩
  linarith only [(h.supp hx).1.2, (t.supp hy).1.1]

lemma wire_read (p : Samples v.U (V ι) × Samples v.W A × ℝ) (u) :
    (wire p).read u = p.2.2 * read (disp p.1.val) u := by
  rw [← disp_gain, disp_read]
  rfl

lemma response_wires (cs : Kit v ι A) (u) (x) :
    response (wires cs) u x =
      blend cs (fun m => read (disp m.val) u) (fun m => m.val x) := by
  induction cs with
  | nil => simp [wires, response_nil, blend]
  | cons p cs ih =>
    rw [show wires (p :: cs) = wire p :: wires cs from rfl, response_cons, wire_read,
      Pi.add_apply, ih, blend_cons]
    rfl

end

namespace Board
variable {v : S.Window} (B : S.Board)
abbrev localLaw := B.set.law.freeze S.g

lemma local_z (hz : S.p.ell = σ) (x) :
    Raw.z (B.localLaw.a x) = grad4 σ x := by
  have z : B.set.ell = σ := hz
  rw [localLaw, B.channels.a_formula _ (z.symm ▸ ell_cAt _ _),
    Settings.actual, B.scale, response_nil, add_zero, z]
  rfl

-- Wiring the interior systems directly: the associated wave
-- channels already have exactly the right readings and actuators.

lemma wire_c (cs : Kit v (Fin 4) (Ten ℝ)) (hz : S.p.ell = σ) (hc : B.c = wires cs) :
    S.Csys.Wired (fun m => disp m.val) (fun m => cAct S.g m.val) cs B := by
  have pc := S.Csys.compiled B
  refine installs pc.valid pc.eqn (fun p => B.localLaw.cLF S.g (wire p)) ?_ ?_ ?_
  · change B.c.map _ = _
    rw [hc, wires, List.map_map]
    rfl
  · intro p u
    rw [Frozen.cLF_read, wire_read]
  · intro p
    funext x
    change _ • B.localLaw.div S.g p.2.1.val x = _
    rw [Frozen.div_eq (B.local_z hz x)]
    rfl

lemma wire_x (cs : Kit v IdS (X 4)) (hz : S.p.ell = σ) (hx : B.x = wires cs) :
    S.Xsys.Wired (fun m => xSensor S.g m.val) (fun m => xAct S.g m.val) cs B := by
  have pc := S.Xsys.compiled B
  refine installs pc.valid pc.eqn (fun p => B.localLaw.xLF S.g (wire p)) ?_ ?_ (fun _ => rfl)
  · change B.x.map _ = _
    rw [hx, wires, List.map_map]
    rfl
  · intro p u
    rw [Frozen.xLF_read, wire_read, disp_read,
      show B.localLaw.J S.g u = _ from funext fun x => Frozen.J_eq (B.local_z hz x)]
    congr 1
    exact (Z.xLF_read S.g ⟨p.1.val, 0⟩ u).symm

-- Exterior: check wiring at level of operator via cap-only identity;
-- no need to dive into the block's recipe.

lemma wire_e (cs : Kit v IdS (Ten ℝ)) (hx : B.x = []) (hc : B.c = []) (he : B.e = wires cs) :
    S.Esys.Wired (fun m => disp m.val) (fun m => eAct S.g m.val) cs B := by
  have pc := S.Esys.compiled B
  refine ⟨pc.valid, fun u hu x xD => ?_⟩
  rw [pc.resid hu xD, res, free_resid]
  have ht := B.piece.temporal x xD.2
  change (S.law B.set).linF S.g u x = _
  have e : (S.law B.set).cap u x = response B.e u x :=
    (B.seamed.cap.base u xD.1).self_of_nhds
  have cap : E5.CapOnly B.set := ⟨hx, hc, B.scale⟩
  rw [cap.linF S.a S.P, B.freeze, Frozen.linF_eq_acc _ ht (hu x xD), e, he, response_wires]
  congr 1
  exact map_blend (IsLinearMap.mk' _ (accel_linear (S.g x))) cs _ _

end Board

/-! ## Calibration -/

-- One witness lets us arrange two witnessing windows by openness.

lemma window (hw : ∃ x ∈ S.room, HasWitness (physicalG S.g) x) :
    ∃ v : S.Window, WitnessRoom S.Xsys.w v.U S.g ∧ WitnessRoom S.Csys.w v.W S.g := by
  obtain ⟨x, hx, w⟩ := hw
  have op : IsOpen S.room := S.Xsys.echo.zone_open S.a S.b
  have xd := interior_subset (S.Xsys.echo.zone_interior le_rfl le_rfl hx)
  have m : MetricAt 11 (physicalG S.g) x :=
    physical_metricAt ((S.Xsys.lab.reg x xd).lower (by decide)) (S.Xsys.lab.det xd) (ell_cAt _ _)
  have h : Tendsto (fun t => X.cons t x.tail) (𝓝 (x 0)) (𝓝 x) := by
    simpa [Function.comp_def] using (X.continuous_cons.comp (continuous_id.prodMk
      (continuous_const (y := x.tail)))).tendsto (x 0)
  obtain ⟨a, ha, wy, hy⟩ := ((frequently_gt_nhds (x 0)).and_eventually (h.eventually
    ((w.eventually m.reg m.det).and (op.mem_nhds hx)))).exists
  obtain ⟨t, ht, ht'⟩ := exists_between ha
  obtain ⟨r, hr, hr'⟩ := exists_between ht
  let v : S.Window := ⟨r, t, hx.1.1.trans hr, ht'.trans hy.1.2, hr'⟩
  exact ⟨v,
    ⟨S.Xsys.lab, S.Xsys.echo.zone_open _ _, S.Xsys.u_sub v, zone_conn S.hor _ _,
      x, ⟨⟨hx.1.1, hr⟩, hx.2⟩, w.hasWit⟩,
    S.Csys.lab, S.Csys.echo.zone_open _ _, S.Csys.w_sub v, zone_conn S.hor _ _,
    _, ⟨⟨ht', hy.1.2⟩, hy.2⟩, wy.hasWit⟩

/-- Simultaneous stabilization of the interior X and C systems. -/
public theorem inner (s : Site .inner) (hs : s.p.Inner s.a s.P s.h)
    (hz : s.p.ell = ell .inner)
    (hw : ∃ x ∈ Cyl.room s.a s.P s.h, HasWitness (tensor (physical (ell .inner) s.g)) x)
    (cal : s.p.base.C s.g = 0)
    (hx : Rates (s.p.base.xWave s.g)) (hc : Rates (s.p.base.cWave s.g)) :
    ∃ q : Settings,
      q.ell = s.p.ell ∧ q.conn = s.p.conn ∧ q.T = s.p.T ∧ EqOn q.b s.p.b over ∧
      q.Inner s.a s.P s.h ∧ q.RegBase s.k (Cyl.tube 1) ∧
      (q.repeated s.a s.P).freeze s.g = s.p.base ∧
      Dies ((q.repeated s.a s.P).xF s.g) 30 .out (ball 1) s.a (s.a + s.P) ∧
      Dies ((q.repeated s.a s.P).cF s.g) 30 .out (ball 1) s.a (s.a + s.P) := by
  obtain ⟨v, u, w⟩ := s.window hw
  obtain ⟨xs, x⟩ := s.Xsys.gains v hx u.x_sensors (u.x_acts w.op (s.Xsys.w_sub v))
  obtain ⟨cs, c⟩ := s.Csys.gains v hc (displacement _ _) w.c_acts
  let B : s.Board := ⟨wires xs, wires cs, [], _, sub_pos.mpr v.lt,
    wires_good xs, wires_good cs, by simp, Or.inr cal⟩
  exact ⟨B.set, rfl, rfl, rfl, B.agree, B.inner rfl hs, B.reg, B.freeze,
    x B (B.wire_x xs hz rfl), c B (B.wire_c cs hz rfl)⟩

/-- Stabilization of the exterior E system. -/
public theorem cap (s : Site .outer) (hs : s.p.Cap s.a s.P s.h)
    (hd : Rates (s.p.base.eWave s.g)) :
    ∃ q : Settings,
      q = { s.p with f := q.f, cap := q.cap } ∧
      q.Cap s.a s.P s.h ∧ q.RegBase s.k (Cyl.tube 1) ∧
      (q.repeated s.a s.P).freeze s.g = s.p.base ∧
      Dies ((q.repeated s.a s.P).linF s.g) 30 .supp (ball 1) s.a (s.a + s.P) := by
  obtain ⟨t, ht, ht'⟩ := exists_between (show s.a < s.b from lt_add_of_pos_right _ s.pos)
  obtain ⟨r, hr, hr'⟩ := exists_between ht
  let v : s.Window := ⟨r, t, hr, ht', hr'⟩
  obtain ⟨es, e⟩ := s.Esys.gains v hd (displacement _ _)
    (s.Esys.lab.e_acts (s.Esys.echo.zone_open _ _) (s.Esys.w_sub v))
  let B : s.Board :=
    ⟨[], [], wires es, _, sub_pos.mpr v.lt, by simp, by simp, wires_good es, Or.inl rfl⟩
  obtain ⟨eqn, h⟩ := B.cap rfl rfl hs
  exact ⟨B.set, eqn, h, B.reg, B.freeze, e B (B.wire_e es rfl rfl rfl)⟩

end Site

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Phone
