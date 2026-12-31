module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.VacDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondEPrimitive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Pair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Cap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionNormalization
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorVariationPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFixedPoint
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff

-- end internal

/-!
# Landing the periodic models (V C4; see also V B4)

We get a disk of solutions (`Landing.Disk`). Its geometry includes exact
realization of a target reciprocal frequency rate (`Disk.rate_image`).
For integral rate-target parameter J, we can also extract **one** primitive
model with low-order linear solvability (including four rate controls),
not prescribing exact rates.

* At each point, pass to cylinder coordinates; solve for a prescribed stress
  by extension and the cap correction.
* Then get the rate controls at one point via secants and Sard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Cyl

noncomputable section

namespace Landing

open scoped FastGear
open Red ER Filter Topology

/-! ## Passing to core models -/

/-- Packed transform of a metric perturbation on punctured space. -/
def tracePair (g : Met) (s : Side) : TenF :=
  ER.pack ∘ toPair g s

theorem tensor_tracePair {g : Met} (h : g.Symm) (s : Side) :
    tensor (tracePair g s) = toPair g s :=
  funext fun _ => unpack_pack_eq (((h _).pull _).smul _)

theorem physical_tracePair {g : Met} (h : g.Symm) (s : Side) :
    tensor (physical (ell s) (tracePair g s)) = pullMetric (pun s) g := by
  change (fun x => Real.exp (2 * ell s x) • tensor (tracePair g s) x) = _
  rw [tensor_tracePair h]
  exact phys_toPair g s

theorem exp_period [Trial] : Real.exp period = 2^per := by
  rw [period, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem periodic_of_has [Trial] {g : Met} {k : ℝ} (h : Gear.Has per k g)
    (s : Side) : Periodic (tracePair g s) period :=
  (toPair_periodic s (by rw [exp_period]; exact h.2.per)).comp ER.pack

theorem c_of_has {g : Met} {k m n : ℕ} (h : Gear.Has k m g)
    (l : 4 + n < m) {x} (hx : x ≠ 0) : CAt n g x :=
  (h.c (by exact_mod_cast l)).2 x hx

theorem trace_c {g : Met} {k m n : ℕ} (h : Gear.Has k m g)
    (l : 4 + n < m) (s : Side) (x : X 4) : CAt n (tracePair g s) x :=
  (toPair_cAt s x (c_of_has h l (pun_ne_zero s x))).pack

/-- Input data of `landing`, after choosing geometry on the cube. -/
public structure Disk [Cut] [Trial] where
  e : ℝ
  d : ℝ
  n : ℕ
  H : ℕ
  y : X 4 → Frame
  h : X 4 → Side → Horizon
  m : X 4 → Mark
  w : X 4 → Cell
  he : 0.96 < e
  hn : 10000 ≤ n
  hr : 100*n ≤ root
  hH : 75*root/100 + 100 ≤ H
  smooth : Solve.SmoothDisk n H per e d y
  visit : ∀ {u}, u ∈ cube → Visit (toPair (y u).g) (h u) (m u) u (w u) e
  geo : ∀ {u}, u ∈ cube → StationGeo Cut.M alpha period (toPair (y u).g) (h u) (m u)

namespace Disk

variable [Cut] [Trial] (a : Disk) {u : X 4}

@[expose] public def g (u : X 4) := (a.y u).g

def model (u : X 4) : CoreModel :=
  ⟨period, tracePair (a.g u), a.m u, a.h u⟩

/-- The inner cylinder metric. -/
abbrev field (u : X 4) := (a.model u).g .inner

/-- A variation solving the linearized inner equation, with RHS `p`. -/
structure Solves (u : X 4) (p h : TenF) : Prop where
  reg : COn 1000 h (tube 1)
  per : Periodic h period
  eq : ∀ x ∈ tube 1, linEinPhys (ell .inner) (a.field u) h x = p x

theorem n_le : a.n + 10 ≤ a.H := by
  have := a.hr
  have := a.hH
  omega

theorem allowed (hu : u ∈ cube) : (a.y u).Allowed true a.e :=
  (a.smooth.each _ hu).2.2.1

public theorem symm (hu : u ∈ cube) : (a.g u).Symm :=
  (a.allowed hu).1.1

theorem has (hu : u ∈ cube) : Gear.Has per a.H (a.g u) :=
  (a.smooth.each _ hu).1.1.1

theorem G_eq (hu : u ∈ cube) : (a.model u).G = toPair (a.g u) :=
  funext (tensor_tracePair (a.symm hu))

public theorem echo (hu : u ∈ cube) (x : X 4) :
    a.g u (Real.exp period • x) = a.g u x := by
  rw [exp_period]
  exact (a.has hu).2.per x

public theorem smooth_g (hu : u ∈ cube) {n : ℕ} (hn : 4 + n < a.H)
    {x : X 4} (hx : x ≠ 0) : CAt n (a.g u) x :=
  c_of_has (a.has hu) hn hx

theorem geometry (hJ : (root : ℝ) = J) (hu : u ∈ cube) :
    (a.model u).GeometryCore Cut.M count root alpha := by
  constructor
  · rw [a.G_eq hu]
    exact a.geo hu
  · rw [a.G_eq hu]
    exact (a.visit hu).escape
  · rw [show (1 : ℝ)/10 = 0.1 by norm_num, hJ]
    exact (a.visit hu).band

theorem physical_eq (hu : u ∈ cube) (s : Side) :
    tensor (physical (ell s) ((a.model u).g s)) = pullMetric (pun s) (a.g u) :=
  physical_tracePair (a.symm hu) _

theorem central (hu : u ∈ cube) : (a.model u).Central := by
  rw [CoreModel.Central, a.G_eq hu]
  exact (a.visit hu).cones

theorem reg (hu : u ∈ cube) : (a.model u).Reg (↑(75*root/100 : ℕ)) :=
  fun s x _ => trace_c (a.has hu) (by have := a.hH; omega) s x

theorem c2 (hu : u ∈ cube) (s : Side) (x : X 4) : CAt 2 ((a.model u).g s) x :=
  trace_c (n := 2) (a.has hu) (by have := a.n_le; omega) s x

theorem opt (hu : u ∈ cube) :
    StationOpt Cut.M alpha period (a.model u).G (a.h u) (a.m u) := by
  rw [a.G_eq hu]
  exact (a.geo hu).toStationOpt

theorem det (hu : u ∈ cube) (s : Side) {x} (hx : x ∈ tube 1) :
    (tensor ((a.model u).g s) x).det ≠ 0 :=
  ((a.opt hu).good.good s x hx).eventually_temporal.self_of_nhds.lorentz.det

public theorem temp (hu : u ∈ cube) : Temp (a.g u) :=
  (a.smooth.each _ hu).2.1

theorem metric (hu : u ∈ cube) {x} (hx : x ≠ 0) : MetricAt 2 (a.g u) x :=
  ⟨c_of_has (n := 2) (a.has hu) (by have := a.n_le; omega) hx,
    .of_forall (a.symm hu), (a.temp hu x hx).lorentz.det⟩

end Disk

/-! ## Vacuum -/

theorem dens_inj {g f f' : Met} {x} (hd : (g x).det ≠ 0)
    (hx : x ≠ 0) (h : dens g f x = dens g f' x) : f x = f' x := by
  have := len_pos.mpr hx
  have hp : 0 < (len x)^2 * Real.sqrt |(g x).det| := by positivity
  have hi : (g x).inv.det ≠ 0 := (g x).det_inv.symm ▸ inv_ne_zero hd
  exact Mat.pull_injective hi ((smul_right_inj hp.ne').mp h)

theorem mom_zero (g : Met) : mom g 0 = 0 := by funext x; simp [mom]

theorem dmom_zero (g h : Met) : dmom g h 0 = 0 := by funext x; simp [dmom, mom_zero]

theorem S_zero {z : Frame} {e} (hz : z.Allowed true e)
    {x} (hx : x ∉ cone e) : z.S x = 0 :=
  by_contra fun h => hx (hz.1.2.supp h)

theorem one_ok : (1 : ℝ) ∈ Set.Ico 1 1.5 := ⟨le_rfl, by norm_num⟩

theorem tube_bound {x} (hx : x ∈ tube 1) :
    pun .inner x 0 ≤ sill 1 * len (pun .inner x) := by
  have h := Set.mem_image_of_mem (pun .inner) hx
  rw [pun_tube' one_ok] at h
  exact h.2

namespace Disk

variable [Cut] [Trial] (a : Disk) {u : X 4}

public theorem inner {x} (hx : x ∈ tube 1) : pun .inner x ∉ cone a.e :=
  not_le_of_gt ((tube_bound hx).trans_lt (mul_lt_mul_of_pos_right
    (sill_one.2.trans a.he) (len_pos.mpr (pun_ne_zero _ _))))

public theorem ein_zero (hu : u ∈ cube) {y} (hy : y ≠ 0) (h : y ∉ cone a.e) :
    ein (a.g u) y = 0 := by
  apply dens_inj (f' := 0) (a.metric hu hy).det hy
  have herr : E (a.g u) y - mom (a.g u) (a.y u).b y - (a.y u).S y = 0 :=
    congrArg (fun z : Frame.Error => z.1 y) (a.smooth.each _ hu).2.2.2.1
  rw [S_zero (a.allowed hu) h, (a.allowed hu).2 rfl,
    mom_zero, Pi.zero_apply, sub_zero, sub_zero] at herr
  change E (a.g u) y = _
  rw [herr, dens, Pi.zero_apply, Mat.zero_pull, smul_zero]

theorem vacuum_aux (hu : u ∈ cube) (s : Side) {x} (hx : x ∈ tube 1)
    (h : pun s x ∉ cone a.e) :
    einPhys (ell s) ((a.model u).g s) x = 0 := by
  have hne := pun_ne_zero s x
  apply unpack_injective
  rw [unpack_zero, unpack_einPhys (a.c2 hu s x) (a.det hu s hx) (ell_cAt _ _),
    a.physical_eq hu,
    ein_pull (a.metric hu hne) (pun_cAt _ _ _) (pun_det _ (tube_subset_chart hx)),
    a.ein_zero hu hne h, Mat.zero_pull]

theorem vacuum (hu : u ∈ cube) (x) (hx : x ∈ tube 1) :
    einPhys (ell .inner) ((a.model u).g .inner) x = 0 :=
  a.vacuum_aux hu _ hx (a.inner hx)

theorem outer (hu : u ∈ cube) :
    ∃ δ > (0 : ℝ), ∀ x ∈ tube 1, -δ < gap ((a.model u).H .outer) x →
      einPhys (ell .outer) ((a.model u).g .outer) x = 0 := by
  obtain ⟨δ, hp, hδ⟩ := (a.visit hu).cap
  exact ⟨δ, hp, fun x hx h => a.vacuum_aux hu _ hx (hδ x hx h)⟩

end Disk

/-- Varying densitized Einstein around vacuum. Just take slopes;
since the tensor being densitized starts at 0, the density factors
can be frozen at order 0. -/
theorem dE_vac {g h : Met} {x} (hg : MetricAt 2 g x)
    (hv : ein g x = 0) (hh : CAt 2 h x) :
    dE g h x = dens g (dEin g h) x := by
  change deriv (fun t : ℝ => E (g + t • h) x) 0 = _
  apply HasDerivAt.deriv
  have h1 := hasDerivAt_iff_tendsto_slope_zero.mp (ein_variation hg hh)
  simp only [zero_add, zero_smul, add_zero, hv, sub_zero] at h1
  have he : E g x = 0 := by rw [E, dens, hv, Mat.zero_pull, smul_zero]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, add_zero, he, sub_zero]
  have ha := (metric_line_tendsto g h x).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hc := (tendsto_const_nhds (x := len x ^ 2)).mul
    ((Mat.smooth_det.continuous.continuousAt.tendsto.comp ha).abs.sqrt)
  have hi := (Mat.smoothAt_inv hg.det).continuousAt.tendsto.comp ha
  apply (hc.smul (Mat.smooth_pull.continuous.continuousAt.tendsto.comp
    (h1.prodMk_nhds hi))).congr
  intro t
  dsimp only [Function.comp_apply]
  rw [Mat.smul_pull, smul_comm]
  rfl

/-! ## Extending cylinder stress as a DSS field -/

/-- Extension of a cylinder stress as a DSS punctured-space stress. -/
structure Extends (n : ℕ) (p : TenF) (q : Met) (L : ℝ) : Prop where
  reg (y) : y ≠ 0 → CAt n q y
  symm : q.Symm
  pull : ∀ x ∈ tube 1, tensor p =ᶠ[𝓝 x] pullMetric (pun .inner) q
  scale (y) : y ≠ 0 → Real.exp L ^ 2 • q (Real.exp L • y) = q y

/-- If a covariant stress has echo-periodic `pun` pullback,
it scales correctly on that cone. -/
theorem scales {q : Met} {s : Side} {x : X 4} (hx : x ∈ chart) {L : ℝ}
    (h : pullMetric (pun s) q (echo s (-L) x) = pullMetric (pun s) q x) :
    Real.exp L ^ 2 • q (Real.exp L • pun s x) = q (pun s x) := by
  rw [pullMetric, pun_echo, jac_pun_echo, neg_neg] at h
  apply Mat.pull_injective (pun_det s hx)
  change Mat.pull _ _ = pullMetric _ q x
  rw [Mat.smul_pull, ← h]
  simp only [Mat.pull, Mat.tp_smul, Mat.smul_mm, Mat.mm_smul, smul_smul, pow_two]

/-- Pull back by the inverse chart and cut off a little past the tube.
Use periodicity twice: for uniform room, and for scaling. -/
theorem extend {p : TenF} {L : ℝ} (hL : 0 < L) {n : ℕ}
    (hp : COn n p (tube 1)) (hper : Periodic p L) : ∃ q, Extends n p q L := by
  obtain ⟨r, hr, hw⟩ := hper.widen_tube hL (by simp) (s := 1.5) (by norm_num) hp
  have hr' : r ∈ Set.Ico 1 1.5 := ⟨hr.1.le, hr.2⟩
  have hc {x} (hx : x ∈ tube r) : x ∈ chart := (tube_mem.mp hx).trans_lt hr.2
  let b := sill r
  -- angular cutoff, 1 at or below sill 1 and supported below b
  obtain ⟨χ, hχ, supp, one, -⟩ := cutoff_closed isClosed_Iic isOpen_Iio
    (Set.Iic_subset_Iio.mpr (sill_strict' one_ok hr' hr.1))
  let ang (y : X 4) := y 0 / len y
  have ha {y} (hy : y ≠ 0) : CAt n ang y :=
    (contDiff_apply _ _ _).contDiffAt.div (contDiffAt_len hy) (len_pos.mpr hy).ne'
  let q : Met := fun y => χ (ang y) • pullMetric (unpun .inner) (tensor p) y

  -- `q` lives in the image (plus perhaps the origin).
  have zero {y} (h : b < ang y) : q y = 0 := by
    have hz : χ (ang y) = 0 := image_eq_zero_of_notMem_tsupport (fun z => h.asymm (supp z))
    simp only [q, hz, zero_smul]
  have image {y} (hy : y ≠ 0) (h : ang y ≤ b) : y ∈ pun .inner '' tube r := by
    rw [pun_tube' hr']
    exact ⟨hy, (div_le_iff₀ (len_pos.mpr hy)).mp h⟩

  -- Pullback to the inner cylinder.
  have pull {x} (hx : x ∈ chart) :
      pullMetric (pun .inner) q x = χ (ang (pun .inner x)) • tensor p x := by
    have hid : unpun .inner ∘ pun .inner =ᶠ[𝓝 x] id :=
      (isOpen_chart.eventually_mem hx).mono fun _ => unpun_pun _
    have he := pullMetric_comp (tensor p)
      ((unpun_cAt .inner 1 hx).differentiableAt (by simp))
      ((pun_cAt _ 1 x).differentiableAt (by simp))
    rw [pullMetric_congr hid rfl, pullMetric_id] at he
    rw [pullMetric]
    dsimp only [q]
    rw [Mat.smul_pull, he]
    rfl

  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases lt_or_ge b (ang y) with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq
        (((ha hy).continuousAt.eventually (lt_mem_nhds h)).mono fun _ => zero)
    obtain ⟨x, hx, rfl⟩ := image hy h
    refine ((CAt.lower hχ.contDiffAt le_top).comp _ (ha hy)).smul
      (pullMetric_reg (unpun_cAt _ _ (hc hx)) ?_)
    rw [unpun_pun _ (hc hx)]
    exact (hw x hx).tensor
  · exact fun _ => ((tensor_symm p _).pull _).smul _
  · intro x hx
    have hz : ang (pun .inner x) ≤ sill 1 :=
      (div_le_iff₀ (len_pos.mpr (pun_ne_zero _ _))).mpr (tube_bound hx)
    have cont := (ha (pun_ne_zero .inner x)).continuousAt
    filter_upwards [isOpen_chart.eventually_mem (tube_subset_chart hx),
      (pun_cAt .inner 0 x).continuousAt.eventually (cont.eventually (one _ hz))] with z hz ho
    rw [pull hz, ho, one_smul]
  · intro y hy
    have ang_scale : ang (Real.exp L • y) = ang y := by
      simp only [ang, len_smul, abs_of_pos (Real.exp_pos L), Pi.smul_apply, smul_eq_mul,
        mul_div_mul_left _ _ (Real.exp_pos L).ne']
    rcases lt_or_ge b (ang y) with h | h
    · rw [zero h, zero (ang_scale.trans_gt h), smul_zero]
    obtain ⟨x, hx, rfl⟩ := image hy h
    apply scales (hc hx)
    have he : tensor p (echo .inner (-L) x) = tensor p x :=
      congrArg unpack (hper.neg.echo _ x)
    rw [pull (hc (echo_tube.mpr hx)), pull (hc hx), pun_echo, neg_neg, ang_scale, he]

namespace Disk

variable [Cut] [Trial] (a : Disk) {u : X 4} {p : TenF} {q : Met}

theorem dens_has (hu : u ∈ cube) (hq : Extends a.n p q period) :
    Gear.Has per a.n (dens (a.g u) q) := by
  apply Gear.C.has
  · refine ⟨?_, fun y hy => ?_⟩
    · simp [dens]
    · have hg := c_of_has (n := a.n) (a.has hu) (by have := a.n_le; omega) hy
      have hd := (a.metric hu hy).det
      exact (((contDiffAt_len hy).pow 2).mul (hg.dens hd)).smul
        ((hq.reg _ hy).pull (hg.matInv hd))
  · change (fun y => dens (a.g u) q ((2 : ℝ)^per • y)) = _
    funext y
    by_cases hy : y = 0
    · rw [hy, smul_zero]
    have h := hq.scale y hy
    rw [exp_period] at h
    rw [dens, (a.has hu).2.per, len_smul, abs_of_pos (by positivity), mul_pow,
      mul_assoc, mul_smul, smul_comm, ← Mat.smul_pull, h, dens]

/-- By divergence covariance, no defect on the inner cylinder;
in particular the defect is supported in the closed `sill 1` cone. -/
theorem supported (hu : u ∈ cube) (hq : Extends a.n p q period)
    (hd : ∀ x ∈ tube 1, divPhys (ell .inner) ((a.model u).g .inner) p x = 0) :
    Function.support (D (a.g u) (dens (a.g u) q)) ⊆ cone (sill 1) := by
  intro y hy
  change sill 1 * len y ≤ y 0
  refine le_of_not_gt fun h => hy ?_
  have hy0 : y ≠ 0 := by rintro rfl; simp at h
  have : y ∈ pun .inner '' tube 1 := by
    rw [pun_tube' one_ok]
    exact ⟨hy0, h.le⟩
  obtain ⟨x, hx, rfl⟩ := this

  have hm : MetricAt 1 (a.g u) (pun .inner x) := (a.metric hu hy0).lower (by norm_num)
  have hr : CAt 1 q (pun .inner x) :=
    (hq.reg _ hy0).lower (by exact_mod_cast show 1 ≤ a.n by have := a.hn; omega)
  have hj := pun_det .inner (tube_subset_chart hx)
  specialize hd x hx
  rw [divPhys_eq_div2 ((a.c2 hu _ _).lower (by norm_num)) (a.det hu _ hx) (ell_cAt _ _),
    a.physical_eq hu, div2_congr .rfl (hq.pull _ hx),
    div2_pull hm hr (pun_cAt _ _ _) hj] at hd
  have hz : div2 (a.g u) q (pun .inner x) = 0 := by
    apply Mat.mv_injective (A := (jac (pun .inner) x).tp) (by rw [Mat.det_tp]; exact hj)
    rw [Mat.mv_zero]
    exact (smul_eq_zero.mp hd).resolve_left (Real.exp_pos _).ne'
  rw [D_dens (fun _ => hm) (fun _ => hr), hz, Mat.mv_zero, smul_zero]

/-! ## Conservation and solution via cap replacement -/

omit [Cut] [Trial] in
/-- Outside-cone equality holds even on the rim, by continuity. -/
theorem extend_eq {f f' : Met} {y}
    (h : Function.support (f - f') ⊆ cone (sill 1)) (hy : y 0 ≤ sill 1 * len y)
    (hf : ContinuousAt f y) (hf' : ContinuousAt f' y) : f y = f' y := by
  by_contra he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hf.sub hf').eventually (eventually_ne_nhds (sub_ne_zero.mpr he)))
  obtain ⟨t, ht, htr⟩ := exists_between hr
  let v : X 4 := Pi.single 0 t
  have hv : v 0 = t := Pi.single_eq_same ..
  have hm : y - v ∈ Metric.ball y r := by
    rwa [Metric.mem_ball, dist_eq_norm_sub', sub_sub_cancel, Pi.norm_single,
      Real.norm_eq_abs, abs_of_pos ht]
  have hl : sill 1 * len (y - v) ≤ (y - v) 0 := h (hball hm)
  rw [Pi.sub_apply, hv] at hl
  have hu := len_add_le (y - v) v
  rw [sub_add_cancel, len_single, abs_of_pos ht] at hu
  have hs : sill 1 < 1 := sill_one.2.trans (by norm_num)
  linarith only [hy, hl, mul_lt_mul_of_pos_right hs ht,
    mul_le_mul_of_nonneg_left hu sill_one.1.le]

theorem site (hu : u ∈ cube) : ∃ b : Anchor, b.e = a.e ∧ Site a.n per b (a.g u) := by
  obtain ⟨bg, ⟨K, hK⟩, hs⟩ := (a.smooth.each _ hu).2.2.2.2.1
  have hn := a.n_le
  refine ⟨⟨a.e, a.d, bg⟩, rfl, by have := a.hn; omega, ?_, ⟨K, hK.lower (by omega)⟩, hs⟩
  apply Base.exists (NeZero.pos _) ((a.has hu).lower ?_) (a.temp hu)
  exact_mod_cast show a.n + 1 ≤ a.H by omega

/-- Solve with a conserved replacement of `f`; get `dE = f` after all on the inner cone. -/
theorem solve (hu : u ∈ cube) (f : Met) (hs : f.Symm) (hf : Gear.Has per a.n f)
    (hd : Function.support (D (a.g u) f) ⊆ cone (sill 1)) :
    ∃ h : Met, h.Symm ∧ Gear.Has per a.n h ∧
      ∀ x ∈ tube 1, dE (a.g u) h (pun .inner x) = f (pun .inner x) := by
  obtain ⟨b, he, hb⟩ := a.site hu
  let c : Cell := (a.g u, 0, 0, f)
  have hn : (10 : ℝ) ≤ a.n := by
    exact_mod_cast show 10 ≤ a.n by have := a.hn; omega
  obtain ⟨hf', hd', hs', -⟩ := hb.cap_spec (c := c) hn (le_add_of_nonneg_right zero_le_one) hf
  have hbe : sill 1 ≤ b.e := he.symm ▸ (sill_one.2.trans a.he).le
  have hsub := hb.cap_sub_supported (c := c) (hf.lower hn) sill_one.1 hbe hd

  -- The low-order solving property, then restricting the `derr` equation
  -- (no gas, no variation of gas; cap variation vanishes here).
  obtain ⟨h, ha, hh, herr⟩ := (a.smooth.each _ hu).2.2.2.2.2 _ (hs' hs) hf' hd'
  refine ⟨h.g, ha.1.1, hh.1.1, fun x hx => ?_⟩
  have hm :
      dE (a.g u) h.g - (dmom (a.g u) h.g (a.y u).b + mom (a.g u) h.b) - h.S =
      cap b.ref c := congrArg Prod.fst herr
  rw [(a.allowed hu).2 rfl, ha.2 rfl, dmom_zero, mom_zero, add_zero, sub_zero] at hm
  rw [sub_eq_iff_eq_add.mp hm, Pi.add_apply, S_zero ha (a.inner hx), add_zero]

  have hy := pun_ne_zero .inner x
  exact extend_eq hsub (tube_bound hx) (hf'.2.cont _ hy) (hf.2.cont _ hy)

/-- Forced part of the linear solvability statement. -/
theorem particular (hu : u ∈ cube) (hp : COn (↑(root/10 : ℕ)) p (tube 1))
    (hper : Periodic p period)
    (hd : ∀ x ∈ tube 1, divPhys (ell .inner) ((a.model u).g .inner) p x = 0) :
    ∃ h, a.Solves u p h := by
  have hp' : COn a.n p (tube 1) := fun x hx => (hp x hx).lower
    (by exact_mod_cast show a.n ≤ root/10 by have := a.hr; omega)
  obtain ⟨q, hq⟩ := extend (a.geo hu).pos hp' hper
  have hs : (dens (a.g u) q).Symm := fun y => ((hq.symm y).pull _).smul _
  obtain ⟨h, hsym, hh, he⟩ :=
    a.solve hu _ hs (a.dens_has hu hq) (a.supported hu hq hd)
  have hn := a.hn
  refine ⟨tracePair h .inner, fun x _ => trace_c (n := 1000) hh (by omega) _ x,
    periodic_of_has hh _, fun x hx => ?_⟩

  -- Convert to the desired cylinder equation: cancel densitization
  -- (we're on vacuum) and use linearized covariance.
  have hy := pun_ne_zero .inner x
  have hm := a.metric hu hy
  have hr : CAt 2 h (pun .inner x) := c_of_has (n := 2) hh (by omega) hy
  have he' : dEin (a.g u) h (pun .inner x) = q (pun .inner x) :=
    dens_inj hm.det hy
      ((dE_vac hm (a.ein_zero hu hy (a.inner hx)) hr).symm.trans (he _ hx))
  apply unpack_injective
  unfold field
  rw [unpack_linEinPhys (a.c2 hu _ x) (a.det hu _ hx) (ell_cAt _ _)
      (trace_c (n := 2) hh (by omega) _ _),
    a.physical_eq hu, physical_tracePair hsym,
    dEin_pullMetric hm hr (.of_forall hsym) (pun_cAt _ _ _)
      (pun_det _ (tube_subset_chart hx)),
    he']
  exact (hq.pull _ hx).self_of_nhds.symm

end Disk

/-! ## Secants of the disk

V C4 ends with a Sard argument. Here we have only Lipschitz
dependence; we use Rademacher, taking limits of secants in the metric
to realize controls from the derivative of the marking map.

First a pointwise secant observation: a jet limit of renormalized
secants between vacuum metrics solves the homogeneous equation.
-/

section

variable (s : Frozen) {x : X 4}

theorem lin_eq {g : TenF} (hd : (tensor g x).det ≠ 0) (h : TenF) :
    s.linEin g h x = fderiv ℝ Inp.localEin (s.input g x) ((0 : Frozen).input h x) :=
  (Inp.fderiv_localEin (j := s.input g x) hd _).symm

theorem lin_add {g h h' : TenF} (hd : (tensor g x).det ≠ 0)
    (hh : CAt 2 h x) (hh' : CAt 2 h' x) :
    s.linEin g (h+h') x = s.linEin g h x + s.linEin g h' x := by
  rw [lin_eq s hd, lin_eq s hd, lin_eq s hd, Frozen.input_add _ hh hh', map_add]

variable {g f h : ℋ TenF} {g₀ h₀ : TenF}

theorem input_cv (hg : CvJet 2 g x g₀ x) :
    Cv (s.input g x) (s.input g₀ x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  cases i with
  | g i => exact tendsto_pi_nhds.mp hg.val i
  | p k i => exact tendsto_pi_nhds.mp (hg.cv [k] (by simp)) i
  | q k l i => exact tendsto_pi_nhds.mp (hg.cv [k, l] (by simp)) i
  | data _ => exact tendsto_const_nhds

theorem lin_secant (hd : (tensor g₀ x).det ≠ 0)
    (hg : CvJet 2 g x g₀ x) (hf : CvJet 2 f x g₀ x) (hh : CvJet 2 h x h₀ x)
    {r : ℋ ℝ} (hr : Ev (r ≠ 0)) (he : Ev (g - f = r • h))
    (hv : Ev (s.ein g x = s.ein f x)) : s.linEin g₀ h₀ x = 0 := by
  have hu : Cv (r⁻¹ • (s.input g x - s.input f x)) ((0 : Frozen).input h₀ x) := by
    -- Though `input` has frozen lower-order data, this cancels in the difference.
    apply (input_cv 0 hh).congr_ev
    evt [hr, he, hf.uc 2 le_rfl, hh.uc 2 le_rfl] with hr he hf hh
    have hc : CAt 2 (r • h) x := contDiffAt_const.smul hh
    rw [sub_eq_iff_eq_add'.mp he, Frozen.input_add s hf hc,
      add_sub_cancel_left, Frozen.input_smul, Pi.smul_apply, inv_smul_smul₀ hr]
  have hc : CAt 1 Inp.localEin (s.input g₀ x) :=
    (Inp.localEin_cAt (j := s.input g₀ x) hd).lower le_top

  have hw : Cv (r⁻¹ • (s.ein g x - s.ein f x)) (s.linEin g₀ h₀ x) := by
    rw [lin_eq s hd]
    exact CvJet.secant (fun _ => CvJet.fixed hc) (input_cv s hf) (input_cv s hg) hu
  apply tendsto_nhds_unique_of_eventuallyEq hw tendsto_const_nhds
  exact hv.mono fun he => by dsimp only; rw [he, sub_self, smul_zero]

end

/-! ## Taking metric limits -/

theorem trace_sub {g f h : Met} {r : ℝ} (he : g - f = r • h) (s : Side) :
    tracePair g s - tracePair f s = r • tracePair h s := by
  funext x
  change packCLM (toPair g s x) - packCLM (toPair f s x) = r • packCLM (toPair h s x)
  rw [← map_sub, ← map_smul, toPair, toPair, toPair, ← smul_sub,
    pullMetric, pullMetric, pullMetric, ← Mat.sub_pull, ← Pi.sub_apply, he,
    Pi.smul_apply, Mat.smul_pull, smul_comm _ r]

structure Approaches (u : ℋ (X 4)) (t : X 4) : Prop where
  cv : Cv u t
  mem : Ev (u ∈ cube)

theorem cube_ball : cube = Metric.closedBall 0 1 :=
  Set.ext fun _ => mem_closedBall_zero_iff.symm

theorem zero_cube : 0 ∈ cube := cube_ball ▸ Metric.mem_closedBall_self zero_le_one

theorem cube_compact : IsCompact cube := cube_ball ▸ isCompact_closedBall _ _

theorem Approaches.base {u : ℋ (X 4)} {t} (hu : Approaches u t) : t ∈ cube :=
  hu.cv.mem_closed cube_compact.isClosed hu.mem

namespace Disk

variable [Cut] [Trial] (a : Disk)

theorem low {u} (hu : u ∈ cube) : Gear.Has per a.n (a.g u) :=
  (a.has hu).lower (by exact_mod_cast show a.n ≤ a.H by have := a.n_le; omega)

theorem lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ cube, ∀ v ∈ cube,
    Gear.Bd per a.n (a.g u - a.g v) (C * ‖u - v‖) := by
  obtain ⟨C, h⟩ := a.smooth.lip_est
  refine ⟨|C|, abs_nonneg _, fun u hu v hv => ⟨(a.low hu).sub (a.low hv), ?_⟩⟩
  specialize h u hu v hv
  rw [Gear.norm_prod, Gear.norm_prod] at h
  exact ((max_le_iff.mp (max_le_iff.mp h).1).1).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))

variable {u v : ℋ (X 4)} {t : X 4}

/-- Lipschitz → strip convergence → local jet convergence. -/
theorem frost (hu : Approaches u t) : Frost 1000 (a.g u) (a.g t) := by
  obtain ⟨C, -, h⟩ := a.lip
  have hc : Cv (C * ‖u - t‖) 0 := by
    simpa only [sub_self, norm_zero, mul_zero] using
      ((hu.cv.sub (cv_const (a := t))).norm.const_mul C)
  have hl : Gear.StripLim a.n (a.g u) (a.g t) := fun i =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hc (.of_forall (fun _ => Gear.strip_nonneg ..))
      (hu.mem.mono fun hu' => (h _ hu' _ hu.base).strip_le (NeZero.pos _) i)
  have hn : (10000 : ℝ) ≤ a.n := by exact_mod_cast a.hn
  exact hl.frost (k := per) (n := 1000) (hu.mem.mono fun hu' => a.low hu')
    (a.low hu.base) (lt_of_lt_of_le (by norm_num) hn)

/-- The bounded secants enjoy the same jet compactness. -/
theorem secant_frost (hu : Approaches u t) (hv : Approaches v t)
    {r : ℋ ℝ} (hr : Ev (r ≠ 0)) {K : ℝ} (hk : Ev (‖u-v‖ ≤ K * |r|)) :
    ∃ h : ℋ Met, ∃ h₀ : Met, Ev (a.g u - a.g v = r • h) ∧
      Ev (Gear.Has per a.n h) ∧ Frost 1000 h h₀ := by
  let h : ℋ Met := r⁻¹ • (a.g u - a.g v)
  obtain ⟨C, hc, hl⟩ := a.lip
  have hb : Ev (Gear.Bd per a.n h (C*K)) := by
    evt [hu.mem, hv.mem, hr, hk] with hu hv hr hk
    apply ((hl _ hu _ hv).smul r⁻¹).mono
    rw [abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hr), mul_comm |r|, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk hc

  -- Strip compactness gives convergence below n, say at 5000.
  have hn : (10000 : ℝ) ≤ a.n := by exact_mod_cast a.hn
  have hu' : Ev (Gear.Ub a.n h (C*K)) := hb.mono fun b => b.ub (NeZero.pos _)
  obtain ⟨h₀, -, has, lim⟩ := Gear.stripCompact hu' (lt_of_lt_of_le (by norm_num) hn)
  have h5 : (5000 : ℝ) < a.n := lt_of_lt_of_le (by norm_num) hn
  refine ⟨h, h₀, hr.mono fun hr => (smul_inv_smul₀ hr _).symm, hb.mono fun b => b.has, ?_⟩
  exact (lim _ h5).frost (k := per) (n := 1000) (hb.mono fun b => b.has.lower h5.le)
    (has.lower h5.le) (by norm_num)

/-! ## The rate map -/

public abbrev rate (u : X 4) := (a.m u).v
abbrev rateLin (u : X 4) (h : TenF) :=
  linRates (tensor (a.field u)) period (a.m u) (tensor h)

theorem cv (hu : Approaches u t) {x : ℋ (X 4)} {y} (hx : Cv x y) :
    CvJet 3 (a.field u) x (a.field t) y :=
  ((Cycle.pairFrost (a.frost hu) hx .inner).clm packCLM).lower (by decide)

theorem mark (ht : t ∈ cube) : IsMark (tensor (a.field t)) period (a.m t) :=
  (a.opt ht).mark

omit [Trial] in
theorem hM : 100 ≤ Cut.M := le_trans (by decide) Cut.hM

theorem domain (ht : t ∈ cube) : MarkDomain (tensor (a.field t)) period :=
  (a.opt ht).markDomain hM

/-- The given markings at nearby points must indeed be the nearby markings,
by uniqueness for our station optics. -/
theorem markNear (hu : Approaches u t) :
    MarkNear period (tensor (a.field u)) (a.m u) (tensor (a.field t)) (a.m t) := by
  obtain ⟨z, hz⟩ := exists_mark_near (g := tensor (a.field u))
    (a.domain hu.base) (a.mark hu.base) (hu.mem.mono fun h => a.domain h)
    (fun _ _ h _ => (a.cv hu h).clm unpackCLM)

  refine { hz with mark := hu.mem.mono fun h => a.mark h, init := ?_ }
  apply hz.init.congr_ev
  evt [hu.mem, hz.mark] with h hz
  rw [(a.opt h).mark_unique hM hz]

/-- Each controlled secant has a limit realizing its mark secant. -/
theorem secant (hu : Approaches u t) (hv : Approaches v t)
    {r : ℋ ℝ} (hr : Ev (r ≠ 0)) (hc : Cv r 0)
    {K : ℝ} (hk : Ev (‖u-v‖ ≤ K * |r|)) :
    ∃ h, a.Solves t 0 h ∧ Cv (r⁻¹ • (a.rate u - a.rate v)) (a.rateLin t h) := by
  obtain ⟨h, h₀, he, has, hf⟩ := a.secant_frost hu hv hr hk
  let z : ℋ TenF := tracePair h .inner
  let z₀ := tracePair h₀ .inner
  have he' : Ev (a.field u - a.field v = r • z) :=
    he.mono fun h => trace_sub h _
  have cvz {x : ℋ (X 4)} {y} (hx : Cv x y) : CvJet 1000 z x z₀ y :=
    (Cycle.pairFrost hf hx .inner).clm packCLM
  refine ⟨z₀, ⟨fun x _ => (cvz cv_const).reg, ?_, ?_⟩, ?_⟩
  · intro x
    have cvval (y : X 4) : Cv (z y) (z₀ y) := (cvz cv_const).val
    apply tendsto_nhds_unique_of_eventuallyEq (cvval _) (cvval x)
    exact has.mono fun b => periodic_of_has b _ _
  · intro x hx
    exact lin_secant _ (g₀ := a.field t) (a.det hu.base _ hx)
      ((a.cv hu cv_const).lower (by decide)) ((a.cv hv cv_const).lower (by decide))
      ((cvz cv_const).lower (by decide)) hr he' (by
        evt [hu.mem, hv.mem] with hu hv
        exact (a.vacuum hu _ hx).trans (a.vacuum hv _ hx).symm)
  · exact (a.markNear hu).secant (a.markNear hv) hc hr (h := tensor z)
      (he'.mono fun h x _ => congrArg unpack (congrFun h x))
      (fun _ _ hx _ => ((cvz hx).lower (by decide)).clm unpackCLM)

theorem ratio (hu : Approaches u t) (hv : Approaches v t) :
    ∃ C : NNReal, Ev (dist (a.rate u) (a.rate v) ≤ C * dist u v) := by
  by_cases e : Ev (u = v)
  · exact ⟨0, e.mono fun h => by rw [h, dist_self, dist_self, mul_zero]⟩

  have hne : Ev (0 < dist u v) := (Ev.not_iff.mpr e).mono fun h => dist_pos.mpr h
  have hr : Cv (dist u v) 0 := dist_self t ▸ hu.cv.dist hv.cv
  obtain ⟨h, -, hc⟩ := a.secant hu hv (hne.mono fun h => h.ne') hr
    (K := 1) (by evt []; rw [one_mul, abs_dist, dist_eq_norm])
  let w := a.rateLin t h
  have hb : Ev (‖(dist u v)⁻¹ • (a.rate u - a.rate v)‖ < ‖w‖ + 1) :=
    hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨⟨‖w‖+1, by positivity⟩, ?_⟩
  evt [hb, hne] with hb hn
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)] at hb
  rw [mul_comm, dist_eq_norm (a.rate u)]
  exact (inv_mul_le_iff₀ hn).mp hb.le

theorem lipschitz : ∃ C, LipschitzOnWith C a.rate cube := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cube_compact
  intro t _
  have app {u : ℋ (X 4)} (h : Follows u (𝓝[cube] t)) : Approaches u t :=
    ⟨h.mono_right nhdsWithin_le_nhds, h.ev self_mem_nhdsWithin⟩
  have : ∃ C : NNReal, ∀ᶠ z in 𝓝[cube] t ×ˢ 𝓝[cube] t,
      dist (a.rate z.1) (a.rate z.2) ≤ C * dist z.1 z.2 := by
    apply uniform_of_follows
    · exact fun _ _ h z e =>
        e.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) dist_nonneg)
    · exact fun _ hz => a.ratio (app hz.fst) (app hz.snd)
  obtain ⟨C, h⟩ := this
  obtain ⟨U, hU, hC⟩ := mem_prod_self_iff.mp h
  exact ⟨C, U, hU, .of_dist_le_mul fun x hx y hy => @hC (x, y) ⟨hx, hy⟩⟩

end Disk

/-! ## Choosing the station -/

open MeasureTheory in
/-- Equal-dimensional case: if the image has interior, there is a regular point. -/
theorem sard {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsOpen s)
    {C : NNReal} {f : E → E} (hf : LipschitzOnWith C f s)
    (hi : (interior (f '' s)).Nonempty) :
    ∃ t ∈ s, ∃ D : E →L[ℝ] E, HasFDerivAt f D t ∧ Function.Surjective D := by
  borelize E
  let μ : Measure E := Measure.hausdorffMeasure (Module.finrank ℝ E)
  let good := {t | t ∈ s ∧ DifferentiableWithinAt ℝ f s t}
  have bad : μ (s \ good) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hf.ae_differentiableWithinAt_of_mem)
    exact fun _ hx h => hx.2 ⟨hx.1, h hx.1⟩
  have bad' : μ (f '' (s \ good)) = 0 :=
    le_bot_iff.mp (calc
      μ (f '' (s \ good)) ≤ _ * μ (s \ good) :=
        (hf.mono Set.sdiff_subset).hausdorffMeasure_image_le (Nat.cast_nonneg _)
      _ = 0 := by rw [bad, mul_zero])
  have hd : ∀ t ∈ good, HasFDerivAt f (fderiv ℝ f t) t :=
    fun t h => (h.2.differentiableAt (hs.mem_nhds h.1)).hasFDerivAt

  -- If no regular point, the image of the good set vanishes too, impossible.
  have : ∃ t ∈ good, (fderiv ℝ f t).det ≠ 0 := by
    by_contra! h
    have hg := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun t ht => (hd t ht).hasFDerivWithinAt) h
    have hz := measure_union_null bad' hg
    rw [← Set.image_union, Set.sdiff_union_of_subset (show good ⊆ s from fun _ h => h.1)] at hz
    exact (isOpen_interior.measure_pos μ hi).ne' (measure_mono_null interior_subset hz)
  obtain ⟨t, ht, he⟩ := this
  have hu : IsUnit (fderiv ℝ f t).toLinearMap.det := isUnit_iff_ne_zero.mpr he
  rw [← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at hu
  exact ⟨t, ht.1, _, hd t ht, hu.surjective⟩

namespace Disk

variable [Cut] [Trial] (a : Disk)

open First.Cycle in
/-- Surjectivity by fixed point: the rates are close to an affine target. -/
public theorem rate_image : Metric.ball center (delta/2) ⊆ a.rate '' interior cube := by
  obtain ⟨C, hC⟩ := a.lipschitz
  have hd := delta_pos
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let F (u : X 4) := u + delta⁻¹ • (y - a.rate u)
  have map (u) (hu : u ∈ cube) : F u ∈ interior cube := by
    rw [cube_ball, interior_closedBall _ zero_lt_one.ne', mem_ball_zero_iff,
      ← mul_lt_mul_iff_right₀ hd, mul_one, ← norm_smul_of_nonneg hd.le]
    have h : delta • F u = (y-center) - (a.rate u - target u) := by
      unfold F target
      rw [smul_add, smul_inv_smul₀ hd.ne']
      abel
    have close : ‖a.rate u - target u‖ < delta/100 := (a.visit hu).close
    rw [h]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add hy close).trans (by linarith only [hd]))
  have hc : ContinuousOn F cube :=
    continuousOn_id.add ((continuousOn_const (c := delta⁻¹)).smul
      ((continuousOn_const (c := y)).sub hC.continuousOn))
  obtain ⟨u, hu, he⟩ := fixedPoint ⟨_, zero_cube⟩ cube_compact (cube_ball ▸ convex_closedBall _ _)
    (fun u h => interior_subset (map u h)) hc
  refine ⟨u, he ▸ map u hu, ?_⟩
  have hz : delta⁻¹ • (y - a.rate u) = 0 := add_eq_left.mp he
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (inv_ne_zero hd.ne'))).symm

open First.Cycle in
theorem regular :
    ∃ t ∈ interior cube, ∃ D : X 4 →L[ℝ] X 4, HasFDerivAt a.rate D t ∧ Function.Surjective D := by
  obtain ⟨C, hC⟩ := a.lipschitz
  apply sard isOpen_interior (hC.mono interior_subset)
  exact ⟨center, (interior_maximal a.rate_image Metric.isOpen_ball)
    (Metric.mem_ball_self (half_pos delta_pos))⟩

variable {t : X 4} {D : X 4 →L[ℝ] X 4}

/-- Along straight lines realize derivative values with homogeneous solutions. -/
theorem knob (ht : t ∈ interior cube) (hd : HasFDerivAt a.rate D t) (v : X 4) :
    ∃ h, a.Solves t 0 h ∧ a.rateLin t h = D v := by
  obtain ⟨r, hr, hne⟩ := exists_follows
    (show ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 from self_mem_nhdsWithin).frequently
  have hc : Cv r 0 := hr.mono_right nhdsWithin_le_nhds
  have hc' : Cv (t + r • v) t := by
    simpa only [zero_smul, add_zero] using ((hc.smul_const v).const_add t)
  have ha : Approaches (t + r • v) t := ⟨hc', hc'.ev (mem_interior_iff_mem_nhds.mp ht)⟩
  have hb : Approaches t t := ⟨cv_const, by evt []; exact interior_subset ht⟩
  obtain ⟨h, hh, slope⟩ := a.secant ha hb hne hc (K := ‖v‖)
    (by evt []; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm])
  have slope' := hasLineDerivAt_iff_tendsto_slope_zero.mp (hd.hasLineDerivAt v)
  exact ⟨h, hh, tendsto_nhds_unique slope (slope'.comp hr)⟩

variable {a} {p f : TenF}

theorem Solves.two (hf : a.Solves t p f) {x} (hx : x ∈ tube 1) : CAt 2 f x :=
  (hf.reg x hx).lower (by norm_num)

theorem Solves.tensor_two (hf : a.Solves t p f) : COn 2 (tensor f) (tube 0.3) :=
  fun _ hx => (hf.two ((tube_mem.mp hx).trans (by norm_num))).tensor

variable (a)

include a in
/-- Specialization for integral J: extract a primitive model. -/
public theorem finish (hJ : (root : ℝ) = J) :
    ∃ m : CoreModel, m.PrimitiveCore Cut.M count root alpha := by
  obtain ⟨t, ht, D, hd, onto⟩ := a.regular
  have hm := interior_subset ht
  refine ⟨a.model t, a.geometry hJ hm, a.central hm, a.reg hm, a.vacuum hm, a.outer hm, ?_⟩
  intro p hp hper hdiv w
  obtain ⟨f, hf⟩ := a.particular hm hp hper hdiv
  obtain ⟨v, hv⟩ := onto (w - a.rateLin t f)
  obtain ⟨h, hh, rh⟩ := a.knob ht hd v
  refine ⟨f+h, fun x hx => (hf.reg x hx).add (hh.reg x hx),
    Function.Periodic.add hf.per hh.per, ?_, ?_⟩
  · intro x hx
    exact (lin_add _ (a.det hm _ hx) (hf.two hx) (hh.two hx)).trans
      ((congrArg₂ (· + ·) (hf.eq x hx) (hh.eq x hx)).trans (add_zero _))
  · have : a.rateLin t (f+h) = a.rateLin t f + a.rateLin t h :=
      linRates_add (a.mark hm) (a.domain hm) hf.tensor_two hh.tensor_two
    exact this.trans (by rw [rh, hv, add_sub_cancel])

end Disk

end Landing

end

/-- From a Lipschitz disk of reduced solutions with high regularity,
station geometry and the low regularity linearized solution property
at every point, package the family on the parameter cube. -/
public theorem landing [Cut] [Trial]
    {e d : ℝ} {y : X 4 → Frame} {n H : ℕ}
    (he : 0.96 < e) (hn : 10000 ≤ n) (hr : 100 * n ≤ root)
    (hH : 75*root/100 + 100 ≤ H)
    (disk : Solve.SmoothDisk n H per e d y)
    (geo : ∀ u ∈ cube, ∃ h m w,
      Visit (toPair (y u).g) h m u w e ∧
      StationGeo Cut.M alpha period (toPair (y u).g) h m) :
    Nonempty Landing.Disk := by
  obtain ⟨h₀, m₀, -⟩ := geo _ Landing.zero_cube
  have : Nonempty (Side → Horizon) := ⟨h₀⟩
  have : Nonempty Mark := ⟨m₀⟩
  choose! h m w hgood using geo
  exact ⟨⟨e, d, n, H, y, h, m, w, he, hn, hr, hH, disk,
    fun hu => (hgood _ hu).1, fun hu => (hgood _ hu).2⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
