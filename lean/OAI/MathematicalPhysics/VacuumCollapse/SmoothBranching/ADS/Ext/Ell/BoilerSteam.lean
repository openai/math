module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerHelpers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllTransportCov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllCRTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The compact response in K

For the reflecting problem. Transfer the stationary solve from the real
setting through zooms. See `Ell.CRRaw`, `Ell.CR`, `Ell.CRSeal`,
`Ell.Boiler.Hot` for the public contracts.
Manuscript pointers: ADS “A stationary inverse with a
regular horizon”; “Stationary corrections with a supported
stress”. Here we build robustness and regularity in the zoom language for
use with stationary corrections; not the stationary inverse itself.
In particular K's fixed Price losses are convenient stand-ins for all
the separate finite accuracies.

Provides `KRespond`, `LightTheory`, `HotTheory`, `SealTheory`,
`Nozzle` and `FeedEdit`. See `Boiler.Helpers` for `BoxTheory` and
the basic norm conversions.

## Recovering the shadow

- `Tank` fixes a positive price-independent capacity for each Hölder
  exponent, uniform for small h, from `RawTheory`, `MoreTheory`, and
  `ForgeTheory`. We take the capacity small enough that the mixed
  estimate also gives the needed uniform closeness to Schwarzschild.
- `receiver`: define kcr by arbitrary real representatives (`MatchesM`
  etc.) for sources and parameters, pointwise shadow. h sets the scale;
  cr itself is independent of h.
- `Fueled.models`: when there is one good set of representatives (within
  capacity), kcr recovers the actual response as a function in the zoom.
  The estimate against an *arbitrary* lift works because the mixed
  estimate requires a norm bound on just one side; `BoxTheory` implies
  the difference of two lifts is negligible even in the Hölder norm.
  The spatial argument can vary too: control a real first derivative on
  the belt (real mean value to compare).
- `Lit` inputs additionally have a common width w for the K sources and
  singular scale. `steam`: transfer the equation, solution bounds,
  estimates including gauge recovery. We get the rates of the
  response via the high-derivative bootstrap in `ForgeTheory`.
  The price loss in recovery and Lipschitz is exponent times w,
  coming just from the box conversion. At exponent .01 this is
  the held-scale version used even after restart.

## Price-perturbative inputs

- `Elixir`: representatives with `Light` data in K. They are lit for
  **every sufficiently small** exponent, separately at each exponent by
  a conversion; indeed the positive prices on the data imply decay even
  of the real weighted Hölder norms. Thus Lipschitz and gauge estimates
  have no price loss.
- `Small.lifts`: for parameterized inputs use the renderer of
  `Boiler.Helpers` and recover at each parameter.
- `Series.taylor_of_light`: lift coefficients and apply the real
  Taylor bound on response along polynomial inputs. The exponent can
  be small enough for all coefficients at once. At polynomial evaluations
  we use K recovery separately at each parameter.
- `Series.Expands.arc`: general arc inputs. On a strictly smaller disc
  approximate inputs to any requested price, by polynomials using
  coefficient interpolation on the wider disc and rescaling. Polynomial
  coefficients are linear combinations with Price 0 of values, so still
  light; residuals are small enough to use Lipschitz, even allowing for
  differentiation by the width. This reduces to the polynomial case.
- `Elixir.edit`: a compact correction in the shadow gives an exact
  correction of real sources. Compute the new reduced equation and match
  the desired K source; this requires symmetry (use covariance on the
  support) and metric stability (use norm conversion). Thus we can apply
  real uniqueness, without a separate uniqueness proof in K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix KArith
section

open Ultra ZoomCalc

open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Boiler

/-! ## Uniform plant -/

abbrev Knob := ↥(Set.Ioc (0 : ℝ) 0.01)

def base : Knob := ⟨0.01, by constructor <;> norm_num⟩

section
variable [Respond]

open EE.Spot

structure Control (D : ℝ) (g : FieldM) : Prop where
  bound : ∀ x ∈ belt, ‖g x‖ ≤ D
  det : ∀ x ∈ belt, (g x).det ≤ -1/2
  der : ∀ i, ∀ x ∈ belt, ‖Cal.D i g x‖ ≤ D

structure Tank (κ : Knob) where
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ 1/2
  C : ℝ
  M : ℝ
  D : ℝ
  pass : ℝ → Prop
  enough : ∀ᶠ h in 𝓝[>] 0, pass h
  scale {h} : pass h → h ∈ Set.Ioc (0 : ℝ) 1
  raw {h} : pass h → RawWorks κ.val ε C h
  mixed {h} : pass h → Mixed κ.val ε M h
  control {h a Λ S H} : pass h → Allowed κ.val ε h a Λ S H →
    Control D (cr h a Λ S H)
  rate [Zoom] {hK : K} {h a Λ : Hy ℝ} {S : Hy FieldM} {H : Hy FieldV} :
    Ev (pass h) → Ev (Allowed κ.val ε h a Λ S H) → Reads hK h → 0 < hK →
    ∀ {x} {p}, x ∈ kBelt → 0 ≤ p → Patch hK p x →
      RateZ S (disc p x) (-2*p) p → RateZ H (disc p x) (-p) p →
      RateZ (cr h a Λ S H) (disc p x) 0 p

class Plant where
  tank : ∀ κ : Knob, Tank κ

export Plant (tank)

end

open Ax

section
variable [Kerr.BLTheory]

theorem niceBL : BeltNice (Kerr.bl 0) := by
  intro x hx
  have h : Kerr.rplus 0 < srad x := by rw [Kerr.rplus_zero]; exact lt_of_lt_of_le (by norm_num) hx.1
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact (Kerr.BLTheory.metric_bl (by norm_num) hy).contDiffAt.of_le le_top

theorem detBL {x} (hx : x ∈ belt) : (Kerr.bl 0 x).det = -1 := by
  have h : 2 < srad x := lt_of_lt_of_le (by norm_num) hx.1
  rw [Kerr.BLTheory.det_bl (by norm_num) (by rwa [Kerr.rplus_zero]), Kerr.sigma]
  have hp : srad x ≠ 0 := (lt_trans (by norm_num) h).ne'
  simp [hp]

private theorem controlBL : ∃ D, Control D (Kerr.bl 0) := by
  let f := fun x => (Kerr.bl 0 x, fun i => Cal.D i (Kerr.bl 0) x)
  let B := Metric.closedBall (0 : V 4) 5.05 ∩ belt
  have hc : IsCompact B :=
    (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage continuous_srad)
  have cf : ContinuousOn f B := by
    intro x hx
    exact ((niceBL x hx.2).continuousAt.prodMk (continuousAt_pi.mpr fun i =>
      ((niceBL.D i) x hx.2).continuousAt)).continuousWithinAt
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn cf
  have shift (x t) : f (shiftT t x) = f x := by
    have e : (fun y => Kerr.bl 0 (y + t • dt)) = Kerr.bl 0 :=
      funext fun y => by rw [← shiftT_eq_add_smul]; exact (Kerr.BLTheory.toric_bl _ _).time t
    rw [shiftT_eq_add_smul]
    refine Prod.ext (congrFun e x) (funext fun i => ?_)
    change Cal.D i (Kerr.bl 0) _ = Cal.D i (Kerr.bl 0) _
    rw [Cal.D_real, Cal.D_real, ← fderiv_comp_add_right, e]
  have hb (x) (hx : x ∈ belt) : ‖f x‖ ≤ D := by
    rw [← shift x (-x 0)]
    let y := shiftT (-x 0) x
    have hy : y ∈ belt := by
      change srad (shiftT _ _) ∈ Set.Icc _ _
      rwa [srad_shiftT]
    apply hD y
    refine ⟨?_, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num [y, shiftT_eq_add_smul, dt_eq]
    · exact (norm_le_pi_norm (sp y) j).trans ((norm_le_rad _).trans hy.2)
  refine ⟨D, fun x hx => (norm_fst_le (f x)).trans (hb x hx), ?_, ?_⟩
  · intro x hx; rw [detBL hx]; norm_num
  · intro i x hx
    exact (norm_le_pi_norm (f x).2 i).trans ((norm_snd_le (f x)).trans (hb x hx))

omit [Kerr.BLTheory] in
theorem perturb (D : ℝ) :
    ∃ ζ > 0, ∀ {A E : Mat 4 4}, ‖A-E‖ ≤ ζ → ‖E‖ ≤ D →
      ‖A‖ ≤ 1 + D ∧ A.det ≤ E.det + 1/4 := by
  have u : UniformContinuousOn Matrix.det (Metric.closedBall (0 : Mat 4 4) (1+D)) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      continuous_id.matrix_det.continuousOn
  obtain ⟨δ, dp, hd⟩ := Metric.uniformContinuousOn_iff.mp u (1/4) (by norm_num)
  simp only [Metric.mem_closedBall, dist_zero_right] at hd
  refine ⟨min 1 (δ/2), by positivity, fun {A E} h k => ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp h
  have a : ‖A‖ ≤ 1+D :=
    (sub_add_cancel A E) ▸ (norm_add_le _ _).trans (add_le_add h₁ k)
  refine ⟨a, ?_⟩
  have r := hd A a E (k.trans (by karith)) (by rw [dist_eq_norm]; karith [dp, h₂])
  karith [(abs_lt.mp r).2]

private theorem controlOfClose :
    ∃ ζ > 0, ∃ D, ∀ {α h g}, BeltNice g → X α h ζ (g - Kerr.bl 0) → Control D g := by
  obtain ⟨D, b⟩ := controlBL
  obtain ⟨ζ, p, s⟩ := perturb D
  refine ⟨ζ, p, 1 + D, ?_⟩
  intro α h g nice close
  refine ⟨fun x hx => (s (close.bound x hx) (b.bound x hx)).1, ?_, ?_⟩
  · intro x hx
    exact (s (close.bound x hx) (b.bound x hx)).2.trans (by rw [detBL hx]; norm_num)
  · intro i x hx
    have d := (close.der i).bound x hx
    rw [Cal.D_real, fderiv_sub (nice x hx).differentiableAt (niceBL x hx).differentiableAt] at d
    exact (s d (b.der i x hx)).1

end

section
variable [Respond]

private theorem shrink {α e d C h : ℝ} (le : d ≤ e) (w : RawWorks α e C h) :
    RawWorks α d C h where
  zero _ p := w.zero _ (p.trans le)
  sol p := w.sol (p.mono le)
  lip p q := w.lip (p.mono le) (q.mono le)
  gauge p := w.gauge (p.mono le)
  edit p q r k := w.edit (p.mono le) (q.mono le) r (k.mono le)

private theorem mixedClose [Kerr.BLTheory] {α ε C M h : ℝ}
    (rwk : RawWorks α ε C h) (mx : Mixed α ε M h)
    {a Λ S H} (ok : Allowed α ε h a Λ S H) :
    X α h (M*ε) (cr h a Λ S H - Kerr.bl 0) := by
  have x : X _ _ _ (cr h a Λ S H - cr h 0 0 0 0) :=
    mx ok le_rfl SourceM.zero SourceV.zero (by rw [sub_zero]; exact ok.spin)
      (by rw [sub_zero]; exact ok.cosmo)
      (by rw [sub_zero]; exact ok.boundS) (by rw [sub_zero]; exact ok.boundH)
  have n : BeltNice (cr h a Λ S H) := fun _ hx =>
    Cal.niceM_real.mp ((rwk.sol ok).metric _ hx).nice
  have z : BeltNice (cr h 0 0 0 0) := fun _ hx =>
    Cal.niceM_real.mp ((rwk.sol (Allowed.zero.mono ok.nonneg)).metric _ hx).nice
  apply x.congr _ (n.sub z) (n.sub niceBL)
  intro y hy
  rw [Pi.sub_apply, Pi.sub_apply, rwk.zero 0 (by simpa using ok.nonneg) hy]

theorem fillTank [Kerr.BLTheory] [ForgeTheory] [MoreTheory] [RawTheory]
    (κ : Knob) : Nonempty (Tank κ) := by
  obtain ⟨r, rp, C, -, rc⟩ := RawTheory.uniform κ.property.1 κ.property.2
  obtain ⟨m, mp, M, Mp, mi⟩ := MoreTheory.mixed κ.property.1 κ.property.2
  obtain ⟨f, fp, rate⟩ := ForgeTheory.rule
  obtain ⟨ζ, zp, D, ctrl⟩ := controlOfClose
  obtain ⟨ε, ep, es, er, em, ef, ez⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ε ≤ r ∧ ε ≤ m ∧ M * ε ≤ f ∧ M * ε ≤ ζ := by
    simp only [mul_comm M, ← le_div_iff₀ Mp, ← le_min_iff]
    exact ⟨_, by positivity, le_rfl⟩
  let pass := fun h => h ∈ Set.Ioc (0:ℝ) 1 ∧ RawWorks κ.val r C h
  have raw {h} (p : pass h) := shrink er p.2
  have mixed {h} (p : pass h) : Mixed κ.val ε M h :=
    fun ok _ hb => mi _ p.1 (ok.mono em) (hb.trans em)
  refine ⟨⟨ε, ep, es, C, M, D, pass, ?_, fun p => p.1, raw, mixed, ?_, ?_⟩⟩
  · exact (Filter.eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and rc
  · intro h a Λ S H p ok
    exact ctrl (fun _ hx => Cal.niceM_real.mp (((raw p).sol ok).metric _ hx).nice)
      ((mixedClose (raw p) (mixed p) ok).mono ez)
  · intro _ hK h a Λ S H ph ok rh hp
    refine rate (a := a) (Λ := Λ) ?_ rh hp
    exact (ph.and ok).mono fun ⟨p, q⟩ =>
      ⟨(raw p).sol q, q.sourceS, q.sourceH, p.1.1,
       q.spin.trans es, q.cosmo.trans (es.trans (by norm_num)),
       κ.val, Kerr.bl 0, (mixedClose (raw p) (mixed p) q).mono ef, fun _ _ => rfl⟩

@[instance_reducible] def plant [Kerr.BLTheory] [ForgeTheory] [MoreTheory] [RawTheory] : Plant :=
  ⟨fun κ => Classical.choice (fillTank κ)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Boiler.plant

variable [Plant]

@[instance_reducible] def nozzle : Nozzle where
  warm h := (tank base).pass h ∧ h ^ (0.01 : ℝ) ≤ (tank base).ε
  enough := by
    apply (tank base).enough.and
    have c : ContinuousAt (fun h : ℝ => h ^ (0.01 : ℝ)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by norm_num))
    exact c.continuousWithinAt.eventually (ge_mem_nhds (by
      dsimp only
      rw [Real.zero_rpow (by norm_num)]
      exact (tank base).pos))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Boiler.nozzle

end

/-! ## Lifting -/

theorem Control.lip {D} {g : FieldM} (c : Control D g) (n : BeltNice g)
    {x y : V 4} (b : Metric.closedBall x ‖y-x‖ ⊆ belt) :
    ‖g y - g x‖ ≤ 4 * D * ‖y-x‖ := by
  apply (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (n _ (b hz)).differentiableAt) _
    (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall, dist_eq_norm])
  intro z hz
  have dp := (norm_nonneg _).trans (c.bound _ (b hz))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Cal.fderiv_eq_sum_D]
  calc
    _ ≤ ∑ _i : Fin 4, ‖v‖ * D := norm_sum_le_of_le _ fun i _ =>
      (norm_smul_le ..).trans (mul_le_mul (norm_le_pi_norm v i) (c.der i _ (b hz))
        (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp; karith []

section
variable [Zoom]

theorem model_of_control [AxK.Theory] {D} {g : Hy FieldM}
    (c : Ev (Control D g)) (n : Ev (BeltNice g)) :
    ModelsOn (shadowZ _ (KMat 4 4) g) g kBelt := by
  intro x hx y ry
  have f := reads_iff_flat_norm.mp ry
  have b : Ev (Metric.closedBall (rep x) ‖y - rep x‖ ⊆ belt) := by
    change Ev (∀ z ∈ Metric.closedBall (rep x) ‖y - rep x‖, z ∈ belt)
    refine ev_forall.mpr fun z => ev_imp.mpr fun h => kBelt_belt (reads_iff_flat_norm.mpr ?_) hx
    apply f.of_bound (.of_abs_le (h.mono ?_))
    intro _ hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    simpa using hz
  have m : Moderate ‖g (rep x)‖ :=
    (Moderate.const D).of_bound (.of_abs_le
      ((c.and (kBelt_belt (.rep _) hx)).mono fun ⟨c, h⟩ =>
        (by simpa using c.bound _ h : |‖_‖| ≤ D).trans (le_abs_self _)))
  refine m.reads_ofZ.of_flat_norm ((f.mul_left (.const (4 * D))).of_bound ?_)
  refine .of_abs_le ((c.and (n.and b)).mono fun ⟨c, n, b⟩ => ?_)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (c.lip n b).trans (le_abs_self _)

def pickM (S : KFieldM) : Hy FieldM :=
  Classical.epsilon (α := Hy FieldM) (fun x => MatchesM S x)

def pickV (H : KFieldV) : Hy FieldV :=
  Classical.epsilon (α := Hy FieldV) (fun x => MatchesV H x)

theorem pick_matches {S : KFieldM} {Sr : Hy FieldM} (s : MatchesM S Sr) :
    MatchesM S (pickM S) :=
  Classical.epsilon_spec (p := fun x : Hy FieldM => MatchesM S x) ⟨_, s⟩

theorem pick_matches' {H : KFieldV} {Hr : Hy FieldV} (s : MatchesV H Hr) :
    MatchesV H (pickV H) :=
  Classical.epsilon_spec (p := fun x : Hy FieldV => MatchesV H x) ⟨_, s⟩

@[instance_reducible] def receiver [Respond] : KRespond where
  kcr _ a Λ S H := shadowZ _ _ (cr 0 (rep a) (rep Λ) (pickM S) (pickV H))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Boiler.receiver

theorem ev_small {x : K} {xr : Hy ℝ} (h : High 0 x) (r : Reads x xr)
    {δ : ℝ} (p : 0 < δ) : Ev (|xr| < δ) :=
  r.abs.ev_lt (.real δ) (by
    have : 0 < K.real δ := by simpa using K.real_strictMono p
    simpa [abs_of_pos this] using h.abs_lt (ExactPrice.real p.ne').low)

attribute [local instance] receiver nozzle

omit [Zoom] in
theorem Knob.pos (κ : Knob) : 0 < κ.val := κ.property.1
omit [Zoom] in
theorem Knob.le (κ : Knob) : κ.val ≤ 1 := κ.property.2.trans (by norm_num)

variable [Respond] [Plant]

structure Fueled (κ : Knob) (h a Λ : K) (S : KFieldM) (H : KFieldV)
    (hr ar Λr : Hy ℝ) (Sr : Hy FieldM) (Hr : Hy FieldV) : Prop where
  reads : Reads h hr
  pos : 0 < h
  spin : Reads a ar
  cosmo : Reads Λ Λr
  pass : Ev ((tank κ).pass hr)
  matchS : MatchesM S Sr
  matchH : MatchesV H Hr
  ok : Ev (Allowed κ.val (tank κ).ε hr ar Λr Sr Hr)

structure Lit (κ : Knob) (w : ℝ) (h a Λ : K) (S : KFieldM) (H : KFieldV)
    (hr ar Λr : Hy ℝ) (Sr : Hy FieldM) (Hr : Hy FieldV) : Prop
    extends Fueled κ h a Λ S H hr ar Λr Sr Hr where
  width : Low w h
  sourceS : KSourceM w S
  sourceH : KSourceV w H

variable {κ : Knob} {w : ℝ} {h a Λ : K} {S : KFieldM} {H : KFieldV}
    {hr ar Λr : Hy ℝ} {Sr : Hy FieldM} {Hr : Hy FieldV}

namespace Fueled
variable (b : Fueled κ h a Λ S H hr ar Λr Sr Hr)
include b

theorem scale : h ≤ 1 := b.reads.le .one
  (b.pass.mono fun p => ((tank κ).scale p).2)

theorem raw : Ev (RawWorks κ.val (tank κ).ε (tank κ).C hr) :=
  b.pass.mono fun p => (tank κ).raw p

theorem ctrl : Ev (Control (tank κ).D (cr hr ar Λr Sr Hr)) :=
  (b.pass.and b.ok).mono fun ⟨p, o⟩ => (tank κ).control p o

theorem sol : Ev (RawSol ar Λr Sr Hr (cr hr ar Λr Sr Hr)) :=
  (b.raw.and b.ok).mono fun ⟨r, o⟩ => r.sol o

variable [BoxTheory] [MoreTheory]

theorem models [AxK.Theory] : ModelsOn (kcr h a Λ S H) (cr hr ar Λr Sr Hr) kBelt := by
  have m := model_of_control b.ctrl (b.sol.mono fun s x hx =>
    Cal.niceM_real.mp (s.metric x hx).nice)
  obtain ⟨w, lw⟩ := exists_low b.pos.ne'
  have ms := pick_matches b.matchS
  have mh := pick_matches' b.matchH
  have ds := b.matchS.sub ms
  have dh := b.matchH.sub mh
  rw [sub_self] at ds dh
  have ys := ds.buy (fun _ => .const _) b.reads b.pos b.scale lw κ.pos κ.le
  have yh := dh.buy (fun _ => .const _) b.reads b.pos b.scale lw κ.pos κ.le
  intro x hx y ry
  have ref := m hx (.rep _)
  suffices e : kcr h a Λ S H x = shadowZ _ (KMat 4 4) (cr hr ar Λr Sr Hr) x from
    e.symm ▸ m hx ry
  apply Reads.ofZ_eq
  refine ref.of_flat_norm (flat_iff.mpr fun p => ?_)
  obtain ⟨r, rp, pr⟩ : ∃ r : ℝ, 0 < r ∧ p < r :=
    ⟨max 0 p + 1, (lt_add_one _).trans_le' (le_max_left ..),
      (lt_add_one _).trans_le' (le_max_right ..)⟩
  have small := ev_small ((Price.mon r).high rp) (.mon _) (tank κ).pos
  have mprice : Price r (K.real (tank κ).M * mon r) :=
    ((Price.real _).mul (.mon _)).mono (by karith)
  have mb := ((Reads.real _).mul (.mon _)).price_raw_iff.mp mprice p pr
  let q := r + 1 + κ.val*w
  have rq : r < q - κ.val*w := by unfold q; karith
  obtain ⟨cs, ps, ss⟩ := ys.y (p := q) (fun _ _ _ _ => Price.zero)
  obtain ⟨ch, ph, hh⟩ := yh.y1 (p := q)
    ⟨fun _ _ => Price.zero, fun i x _ _ _ => by
      rw [show Cal.D i (0 : KFieldV) x = 0 from difZ_const _ _ _]
      exact Price.zero⟩
  filter_upwards [small, mb, b.pass, b.ok, ms.source, mh.source, ss, hh,
    thin_lt ps rq, thin_lt ph rq,
    flat_iff.mp (reads_iff_flat.mp b.spin) r, flat_iff.mp (reads_iff_flat.mp b.cosmo) r,
    kBelt_belt (.rep _) hx] with i ep me pa ok s h yy zz cs ch da dl xb
  have v := ((tank κ).mixed pa ok ((le_abs_self _).trans ep.le)
    s h da.le dl.le (yy.mono ((le_abs_self _).trans cs.le))
    (zz.mono ((le_abs_self _).trans ch.le))).bound _ xb
  rw [abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  rw [MoreTheory.same 0 hr]
  exact lt_of_le_of_lt (v.trans (le_abs_self _)) me

end Fueled

section Seal
variable [Threshold] [Fed]

theorem bench_fuel (b : OnBench h hr ar Λr Sr Hr) :
    Ev ((tank base).pass hr) ∧ Ev (Allowed base.val (tank base).ε hr ar Λr Sr Hr) :=
  ⟨b.fine.mono (fun f => (Fed.pass _ f).2.1),
    (b.fine.and b.safe).mono fun ⟨f, o⟩ => o.mono (Fed.pass _ f).2.2⟩

theorem lit_hot (b : Hot w h a Λ S H hr ar Λr Sr Hr) :
    Lit base w h a Λ S H hr ar Λr Sr Hr :=
  let u := bench_fuel b.toOnBench
  ⟨⟨b.reads, b.pos, b.spin, b.cosmo, u.1, b.matchS, b.matchH, u.2⟩,
    b.width, b.sourceS, b.sourceH⟩

omit [Zoom] in
theorem seal_ok [AxK.Theory] [BoxTheory] [MoreTheory] : SealTheory where
  eventually_fine := Fed.enough
  rawOK f := (Fed.pass _ f).1
  models b sp cm ms ts mh th :=
    let u := bench_fuel b
    Fueled.models (κ := base)
      ⟨b.reads, b.pos, sp, cm, u.1,
       ⟨b.safe.mono (·.sourceS), ms, ts⟩,
       ⟨b.safe.mono (·.sourceH), mh, th⟩, u.2⟩
  rate b := (tank base).rate (bench_fuel b).1 (bench_fuel b).2 b.reads b.pos

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Boiler.seal_ok

end Seal

end

attribute [local instance] receiver

/-! ## Light inputs: every sufficiently small exponent -/

open Filter

def cold : Filter Knob :=
  comap Subtype.val (𝓝[>] (0 : ℝ))

instance : cold.NeBot := by
  apply comap_neBot
  intro t ht
  obtain ⟨x, hx, xm⟩ :=
    nonempty_of_mem (inter_mem ht (Ioc_mem_nhdsGT (show (0 : ℝ) < 0.01 by norm_num)))
  exact ⟨⟨x, xm⟩, hx⟩

theorem cold_loss (w : ℝ) {p q : ℝ} (l : p < q) : ∀ᶠ κ in cold, p < q - κ.val * w :=
  (tendsto_comap : Tendsto _ cold _).eventually <|
    ((continuous_const.sub (continuous_id.mul continuous_const)).continuousWithinAt).eventually
      (lt_mem_nhds (by simpa))

section
variable [Zoom]

structure Elixir (w : ℝ) (h a Λ : K) (S : KFieldM) (H : KFieldV)
    (hr ar Λr : Hy ℝ) (Sr : Hy FieldM) (Hr : Hy FieldV) : Prop where
  light : Light w h a Λ S H
  reads : Reads h hr
  spin : Reads a ar
  cosmo : Reads Λ Λr
  matchS : MatchesM S Sr
  matchH : MatchesV H Hr

variable {κ : Knob} {w : ℝ} {h a Λ : K} {S : KFieldM} {H : KFieldV}
    {hr ar Λr : Hy ℝ} {Sr : Hy FieldM} {Hr : Hy FieldV}

theorem small_thin {x : Hy ℝ} {p : ℝ} (h : x ≲[thin] stepR p) (hp : 0 < p)
    {δ : ℝ} (dp : 0 < δ) : Ev (x ≤ δ) := by
  obtain ⟨a, ra⟩ := (Moderate.of_thin h).exists_value
  exact (ev_small ((ra.price_iff.mpr h).high hp) ra dp).mono fun hx =>
    (le_abs_self _).trans hx.le

variable [BoxTheory]

theorem elixir (l : Light w h a Λ S H) :
    Elixir w h a Λ S H (rep h) (rep a) (rep Λ) (pickM S) (pickV H) := by
  obtain ⟨_, ms⟩ := BoxTheory.makeM l.sourceS
  obtain ⟨_, mh⟩ := BoxTheory.makeV l.sourceH
  exact ⟨l, .rep _, .rep _, .rep _, pick_matches ms, pick_matches' mh⟩

namespace Elixir
variable (b : Elixir w h a Λ S H hr ar Λr Sr Hr)
include b

omit [BoxTheory] in
theorem ev {P : ℝ → Prop} (p : ∀ᶠ t in 𝓝[>] 0, P t) : Ev (P hr) := by
  obtain ⟨δ, dp, hp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp p
  exact ((ev_small b.light.high b.reads dp).and (b.reads.ev_pos b.light.pos)).mono
    fun ⟨s, h⟩ => hp ⟨h, (abs_lt.mp s).2⟩

omit [BoxTheory] in
theorem scale : h ≤ 1 := b.reads.le .one
  (b.ev (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun _ h => h.2))

theorem allowed :
    ∀ᶠ κ in cold, ∀ ε > 0, Ev (Allowed κ.val ε hr ar Λr Sr Hr) := by
  obtain ⟨p, pp, bs⟩ := b.light.highS
  obtain ⟨q, qp, bh⟩ := b.light.highH
  filter_upwards [cold_loss w pp, cold_loss w qp] with κ l m
  intro ε ep
  obtain ⟨_, ps, s⟩ := (b.matchS.buy b.light.sourceS.hol b.reads b.light.pos b.scale
    b.light.width κ.pos κ.le).y bs
  obtain ⟨_, ph, h⟩ := (b.matchH.buy b.light.sourceH.hol b.reads b.light.pos b.scale
    b.light.width κ.pos κ.le).y1 bh
  filter_upwards [b.matchS.source, b.matchH.source, ev_small b.light.spin b.spin ep,
    ev_small b.light.cosmo b.cosmo ep, s, h, small_thin ps l ep, small_thin ph m ep]
    with i s h a Λ y z l m using ⟨s, h, a.le, Λ.le, y.mono l, z.mono m⟩

variable [Respond] [Plant]

theorem lit : ∀ᶠ κ in cold, Lit κ w h a Λ S H hr ar Λr Sr Hr :=
  b.allowed.mono fun κ ok =>
    ⟨⟨b.reads, b.light.pos, b.spin, b.cosmo, b.ev (tank κ).enough,
      b.matchS, b.matchH, ok _ (tank κ).pos⟩, b.light.width, b.light.sourceS, b.light.sourceH⟩

theorem models [AxK.Theory] [MoreTheory] : ModelsOn (kcr h a Λ S H) (cr hr ar Λr Sr Hr) kBelt := by
  obtain ⟨κ, l⟩ := b.lit.exists
  exact l.models

end Elixir

end

/-! ## Taylor solution on polynomial paths

Lift the coefficients once. Use the Taylor estimate for the raw
response, picking a common positive exponent for this finite list.
Transfer the estimate at each parameter separately.
-/

namespace Series

variable [Zoom]

def trunc {E : Type} [AddCommGroup E] [Module K E]
    (n : ℕ) (c : ℕ → E) (z : K) : E :=
  ∑ i ∈ Finset.range (n+1), z^i • c i

private theorem match_sumM {f : ℕ → KFieldM} {fr : Hy (ℕ → FieldM)}
    (h : ∀ i, MatchesM (f i) (fr i)) (s : Finset ℕ) :
    MatchesM (∑ i ∈ s, f i) (∑ i ∈ s, fr i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

private theorem match_sumV {f : ℕ → KFieldV} {fr : Hy (ℕ → FieldV)}
    (h : ∀ i, MatchesV (f i) (fr i)) (s : Finset ℕ) :
    MatchesV (∑ i ∈ s, f i) (∑ i ∈ s, fr i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

variable {w : ℝ} {h : K}
  {a Λ : ℕ → K} {S : ℕ → KFieldM} {H : ℕ → KFieldV}
  {hr : Hy ℝ} {ar Λr : Hy (ℕ → ℝ)} {Sr : Hy (ℕ → FieldM)} {Hr : Hy (ℕ → FieldV)}
  (b : ∀ i, Elixir w h (a i) (Λ i) (S i) (H i) hr (ar i) (Λr i) (Sr i) (Hr i))

include b

private theorem evaluate {n : ℕ} {z : K} {zr : Hy ℝ} (rz : Reads z zr)
    (l : Light w h (trunc n a z) (trunc n Λ z) (trunc n S z) (trunc n H z)) :
    Elixir w h (trunc n a z) (trunc n Λ z) (trunc n S z) (trunc n H z)
      hr (crPoly n ar zr) (crPoly n Λr zr) (crPoly n Sr zr) (crPoly n Hr zr) where
  light := l
  reads := (b 0).reads
  spin := Reads.sum fun i _ => (rz.pow i).smul (b i).spin
  cosmo := Reads.sum fun i _ => (rz.pow i).smul (b i).cosmo
  matchS := match_sumM (fun i => (b i).matchS.smul (rz.pow i)) _
  matchH := match_sumV (fun i => (b i).matchH.smul (rz.pow i)) _

variable [Respond] [MoreTheory] [BoxTheory] [AxK.Theory]
  {x : KV 4} {xr : Hy (V 4)}

private theorem approximate (n : ℕ) (hx : x ∈ kBelt) (rx : Reads x xr) :
    ∃ C : ℝ, Ev (∃ g : ℕ → Mat 4 4,
      (∀ i ≤ n, ‖g i‖ ≤ C) ∧ ∀ t : ℝ, |t| ≤ 1 →
      SourceM (crPoly n Sr t) → SourceV (crPoly n Hr t) →
      ‖cr hr (crPoly n ar t) (crPoly n Λr t) (crPoly n Sr t) (crPoly n Hr t) xr
        - crPoly n g t‖ ≤ C * |t|^(n+1)) := by
  obtain ⟨κ, kb⟩ := ((eventually_all_finite (Set.finite_Iic n)).mpr
    (fun i _ => (b i).allowed)).exists
  obtain ⟨ε, ep, C, -, tay⟩ := MoreTheory.taylor n κ.pos κ.property.2
  have es := (eventually_all_finite (Set.finite_Iic n)).mpr fun i hi => kb i hi ε ep
  refine ⟨C, ?_⟩
  filter_upwards [es, kBelt_belt rx hx, (b 0).ev (Ioc_mem_nhdsGT zero_lt_one)]
    with j ok xb hp
  obtain ⟨g, bound, err⟩ := tay _ hp ar Λr Sr Hr ok
  refine ⟨fun i => g i xr, fun i hi => bound i hi _ xb, ?_⟩
  intro t tp sm sv
  have aux := err tp ep.le sm sv (a' := crPoly n ar t) (Λ' := crPoly n Λr t)
    (by simp) (by simp)
    (by rw [sub_self]; exact .zero) (by rw [sub_self]; exact .zero)
    _ xb
  simpa only [add_zero, crPoly, Finset.sum_apply, Pi.smul_apply] using aux

variable [Plant]

private theorem taylor (n : ℕ) (hx : x ∈ kBelt) {r : ℝ} (rp : 0 < r) :
    ∃ c : ℕ → KMat 4 4, ∀ z, Price r z →
      Light w h (trunc n a z) (trunc n Λ z) (trunc n S z) (trunc n H z) →
      Price (n*r) (kcr h (trunc n a z) (trunc n Λ z) (trunc n S z) (trunc n H z) x -
        trunc n c z) := by
  obtain ⟨C, u⟩ := approximate b n hx (.rep _)
  obtain ⟨g, hg⟩ := ev_exists.mp u
  let c := fun i => ofZ (KMat 4 4) (g i)
  refine ⟨c, fun z p l => ?_⟩
  have rz := Reads.rep z
  have e := evaluate b rz l
  have tr : Reads (trunc n c z) (crPoly n g (rep z)) := by
    refine Reads.sum fun i hi => (rz.pow i).smul ?_
    have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact ((Moderate.const C).of_bound (.of_le (.of_forall (norm_nonneg _))
      (hg.mono fun u => u.1 i hi))).reads_ofZ
  have cost := ((Reads.real C).mul (rz.abs.pow (n+1))).price_iff.mp
    (((Price.real _).mul (p.abs.pow (n+1))).mono (show n*r ≤ _ by push_cast; karith [rp]))
  apply ((e.models hx (.rep _)).sub tr).price_norm_iff.mpr
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) cost
  filter_upwards [hg, ev_small (p.high rp) rz zero_lt_one, e.matchS.source, e.matchH.source]
    with j u small s h using u.2 _ small.le s h

omit b in
theorem taylor_of_light (l : ∀ i, Light w h (a i) (Λ i) (S i) (H i))
    (n : ℕ) (hx : x ∈ kBelt) {r : ℝ} (rp : 0 < r) :
    ∃ c : ℕ → KMat 4 4, ∀ z, Price r z →
      Light w h (trunc n a z) (trunc n Λ z) (trunc n S z) (trunc n H z) →
      Price (n*r) (kcr h (trunc n a z) (trunc n Λ z) (trunc n S z) (trunc n H z) x -
        trunc n c z) :=
  taylor (ar := fun i => rep (a i)) (Λr := fun i => rep (Λ i))
    (Sr := fun i => pickM (S i)) (Hr := fun i => pickV (H i))
    (fun i => elixir (l i)) n hx rp

end Series

end Boiler

end

section

open Ultra ZoomCalc

namespace Boiler

open EE.Spot Filter
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local instance] receiver nozzle

/-! ## Divergence sources -/

section
variable [Zoom] {B g : KFieldM} {Br gr : Hy FieldM}
  [AxK.Theory] [Cal.ZoomTheory]

theorem matches_div [TransferTheory] [EE.Theory] (s : Sell g gr)
    (det : ∀ x ∈ kBelt, (g x).det ≠ 0) (body : Ev (Transport.Body gr))
    (m : MatchesM B Br) : MatchesV (divDen g B) (divDen gr Br) := by
  have d (x) (_ : x ∈ Set.univ) : DrawsAt (divDen g B) (divDen gr Br) x := by
    by_cases hx : x ∈ kBelt
    · exact (s x hx).spot_divDen (det x hx) (m.draws x)
    have n {x} (h : x ∉ kBelt) : kBeltᶜ ∈ nhdsZ x :=
      mem_nhdsZ.mpr ⟨0, kBelt_disc_compl h⟩
    have off {x} (h : x ∉ kBelt) {y : Hy (V 4)} (ry : Reads x y) :
        Ev (y ∉ sourceAnn) :=
      ev_not.mpr fun e => h (kBelt_sourceAnn ry e)
    have z {x} (h : x ∉ kBelt) : B x = 0 :=
      (m.models (Set.mem_univ _) (.rep x)).eq .zero
        ((m.source.and (off h (.rep x))).mono fun ⟨a, b⟩ =>
          not_ne_iff.mp fun ne => b (a.support ne))
    refine (DrawsAt.const Reads.zero).congr ?_ |>.congr_raw ?_
    · exact mem_of_superset (n hx) fun _ h =>
        divDen_of_vanish _ (mem_of_superset (n h) fun _ h' => z h')
    · exact fun _ ry => (m.source.and (off hx ry)).mono fun ⟨a, b⟩ =>
        (Transport.off_ann a.support _ b).self_of_nhds
  exact ⟨(body.and m.source).mono fun ⟨b, t⟩ => b.source_div t,
    modelsOn_of_drawsAt d, tameZ_of_drawsAt d⟩

theorem source_div [CRToolsTheory] [ArcTheory]
    {w} (wp : 0 ≤ w) (hol : ∀ x ∈ kBelt, Hol g (disc w x))
    (det : ∀ x ∈ kBelt, ExactPrice 0 (g x).det)
    (s : KSourceM w B) (m : MatchesV (divDen g B) (divDen gr Br)) :
    KSourceV w (divDen g B) := by
  have off (x) (h : x ∉ kSourceAnn) : divDen g B x = 0 :=
    divDen_of_vanish _ ((ev_kSourceAnn_compl h).mono fun _ y =>
      not_ne_iff.mp fun ne => y (s.support ne))
  refine ⟨m.models.symV (m.source.mono (·.toSymV)), ⟨_, m.models⟩, ?_,
    fun x h => by_contra fun n => h (off x n)⟩
  intro x
  have inc : disc w x ⊆ disc 0 x := fun _ h => High.mono h wp
  by_cases hx : x ∈ kBelt
  case neg =>
    exact (Hol.const 0).congr fun y h =>
      (off y (fun n => kBelt_disc_compl hx (inc h) (kSourceAnn_subset n))).symm
  have D {f : KFieldM} (a : Hol f (disc w x)) (i j k) :
      Hol (fun y => dm f y i j k) (disc w x) :=
    (hol_matrix_iffZ.mp a j k).hol_difZ_const (.disc ..) _
  have hi := hol_matrix_iffZ.mp ((hol x hx).matrix_invZ
    (fun _ h => det _ (kBelt_disc hx (inc h))))
  have c (i j k) : Hol (fun y => christ g y i j k) (disc w x) := by
    have d := D (hol x hx)
    exact (Hol.const _).mul (.sum fun _ _ =>
      (hi _ _).mul (((d ..).add (d ..)).sub (d ..)))
  apply hol_pi_iff.mpr
  intro i
  exact Hol.add (.sum fun _ _ => D (s.hol x) ..)
    (.sum fun _ _ => .sum fun _ _ => (c ..).mul (hol_matrix_iffZ.mp (s.hol x) _ _))

end

/-! ## Steam -/

section
variable [Zoom] [Respond] [Plant]
variable {κ : Knob} {w : ℝ} {h a Λ : K} {S : KFieldM} {H : KFieldV}
    {hr ar Λr : Hy ℝ} {Sr : Hy FieldM} {Hr : Hy FieldV}

namespace Lit
variable (l : Lit κ w h a Λ S H hr ar Λr Sr Hr)
include l

theorem size : BeltSize h w := ⟨l.pos, l.scale, l.width⟩

local notation "gg" => kcr h a Λ S H
local notation "gr" => (fun [UIdx] => cr hr ar Λr Sr Hr)

theorem spin_small : |a| ≤ 1/2 :=
  l.spin.abs.le (Reads.one.div (.ofNat _) (by norm_num))
    (l.ok.mono fun o => o.spin.trans (tank κ).small)

variable [AxK.Theory]

theorem disc_mem {x} (hx : x ∈ kBelt) : disc w x ⊆ kBelt :=
  fun _ hy => kBelt_disc hx (High.mono hy l.size.nonneg)

variable [TransferTheory]

theorem rate : RateZ gr kBelt 0 w := by
  have wp := l.size.nonneg
  have e := (Reads.real _).price_iff.mp (Price.real (tank κ).ε)
  have s := l.matchS.sell.y l.pos l.reads e (l.ok.mono (·.boundS))
  have v := l.matchH.sell.y1 l.pos l.reads e (l.ok.mono (·.boundH))
  intro x hx
  have u := l.disc_mem hx
  have m := Set.subset_univ (disc w x)
  have rs := (l.matchS.models.mono m).rate_of_hol (l.matchS.tame.mono m)
    (l.sourceS.hol x) (p := -2*w)
    (fun y hy => (s.price l.size _ (u hy)).mono (by karith [wp]))
  have rv := (l.matchH.models.mono m).rate_of_hol (l.matchH.tame.mono m)
    (l.sourceH.hol x) (p := -w)
    (fun y hy => (v.bound _ (u hy)).mono (by karith [wp]))
  exact (tank κ).rate l.pass l.ok l.reads l.pos hx wp (.inl (l.width.mono (by karith [wp])))
    rs rv mem_disc_self

variable [MoreTheory] [BoxTheory]

theorem hol (x) (hx : x ∈ kBelt) : Hol gg (disc w x) :=
  (l.models.mono (l.disc_mem hx)).hol_of_rate (l.rate.mono (l.disc_mem hx))

theorem sell : Sell gg gr :=
  fun _ hx => l.models.drawsAt l.rate.tame (kBelt_wide.near hx)

theorem bound (x) (hx : x ∈ kBelt) : Price 0 (gg x) :=
  l.sell.bound ((Reads.real _).price_iff.mp (Price.real (tank κ).D))
    (l.ctrl.mono (·.bound)) x hx

theorem det_le (x) (hx : x ∈ kBelt) : (gg x).det ≤ -1/2 :=
  ((l.sell x hx).det.reads (.rep x)).le (.div Reads.one.neg (.ofNat _) (by norm_num))
    ((l.ctrl.and (kBelt_belt (.rep x) hx)).mono fun ⟨c, m⟩ => c.det _ m)

theorem det_neg (x) (hx : x ∈ kBelt) : (gg x).det < 0 :=
  lt_of_le_of_lt (l.det_le _ hx) (by norm_num)

theorem det (x) (hx : x ∈ kBelt) : ExactPrice 0 (gg x).det :=
  ⟨by simpa using (l.bound _ hx).detZ, by zprice +sign [l.det_le x hx]⟩

theorem metric (x) (hx : x ∈ kBelt) : IsMetricAt gg x := by
  refine ⟨Cal.niceM_zoom.mpr ⟨_, l.hol x hx⟩, ?_, (l.det_neg _ hx).ne⟩
  apply mem_of_superset (mem_nhdsZ.mpr (kBelt_wide.near hx))
  intro y hy
  have r := l.models hy (.rep y)
  have rt : Reads (gg y)ᵀ ((gr) (rep y))ᵀ := fun i j => r j i
  exact rt.eq r ((l.sol.and (kBelt_belt (.rep y) hy)).mono fun ⟨s, m⟩ =>
    (s.metric _ m).isSymm)

theorem dm_bound [Cal.ZoomTheory] (x) (hx : x ∈ kBelt) : Price 0 (dm gg x) := by
  intro i
  rw [show dm gg x i = Cal.D i gg x from
    Matrix.ext fun _ _ => ((l.metric x hx).nice.difZ_D ..).symm]
  exact (l.sell.der i).bound ((Reads.real _).price_iff.mp (Price.real (tank κ).D))
    (l.ctrl.mono (·.der i)) x hx

omit [TransferTheory] in
theorem toric (x) (hx : x ∈ kBelt) : AxK.ToricAt gg x := by
  have gx := l.models hx (.rep x)
  have m := l.sol.and (kBelt_belt (.rep x) hx)
  constructor
  · intro t
    have r := AxK.model_shiftT (Set.mem_univ _) ((Reads.rep t).pair (.rep x))
    exact (l.models ((kBelt_shiftT _).mpr hx) r).eq gx
      (m.mono fun ⟨s, h⟩ => (s.toric _ h).time _)
  · intro z
    have r := AxK.model_rot (Set.mem_univ _) ((Reads.rep z).pair (.rep x))
    have a := AxK.model_rotM (Set.mem_univ _) (.rep z)
    have t : Reads (AxK.rotM z)ᵀ (Ax.rotM (rep z))ᵀ := fun i j => a j i
    exact (l.models ((kBelt_rot _).mpr hx) r).eq ((a.mul gx).mul t)
      (m.mono fun ⟨s, h⟩ => (s.toric _ h).axial _)

omit [TransferTheory] in
theorem rev (x) (hx : x ∈ kBelt) : AxK.ReversibleAt gg x := by
  have r := AxK.model_rev (Set.mem_univ _) (.rep x)
  exact (l.models (kBelt_rev.mpr hx) r).eq
    ((AxK.reads_revM.mul (l.models hx (.rep x))).mul AxK.reads_revM)
    ((l.sol.and (kBelt_belt (.rep x) hx)).mono fun ⟨s, h⟩ => s.rev _ h)

variable [KerrK.Theory]

omit [TransferTheory] [MoreTheory] [BoxTheory] [AxK.Theory] in
theorem outer {x} (hx : x ∈ kBelt) : (a, x) ∈ KerrK.outer :=
  ⟨lt_of_le_of_lt l.spin_small (by norm_num),
    lt_of_le_of_lt (KerrK.rplus_le a)
      (lt_trans (by norm_num) (kBelt_margin hx).1)⟩

omit [TransferTheory] [MoreTheory] [BoxTheory] in
theorem bg (x) (hx : x ∈ kBelt) :
    DrawsAt (KerrK.bl a) (Kerr.bl ar) x := by
  have n : NearZ (a, x) KerrK.outer := by
    refine ⟨0, ?_⟩
    rintro ⟨u, y⟩ (h : High 0 _)
    have m := kBelt_disc hx h.snd
    have s : High 0 (u-a) := h.fst
    have t : |u-a| < 1/2 := by zprice +sign [s]
    have u1 : |u| < 1 := by
      karith [abs_sub_abs_le_abs_sub u a, t, l.spin_small]
    exact ⟨u1,
      lt_of_le_of_lt (KerrK.rplus_le u)
        (lt_trans (by norm_num) (kBelt_margin m).1)⟩
  have e : DrawsAt (fun y => (a, y)) (fun y => (ar, y)) x :=
    (DrawsAt.const l.spin).pair .id
  have m := KerrK.model_bl.drawsAt KerrK.tame_bl n
  have e' := DrawsAt.comp (f := fun y => (a, y)) m e
  exact e'

variable [CRToolsTheory]

theorem solves : kSolves a Λ S H gg := by
  intro x hx
  have d := l.sell _ hx
  have n := (l.metric _ hx).det_ne
  exact ((d.redDen (l.bg _ hx) (l.matchH.draws x) l.cosmo (d.spot_vol n) n
    (KerrK.metric_bl (l.outer hx)).det_ne).reads (.rep x)).eq
    ((l.matchS.draws x).reads (.rep x))
    ((l.sol.and (kBelt_belt (.rep x) hx)).mono fun ⟨s,m⟩ => s.solves m)

theorem sell_gauge : Sell (DeT.w gg (KerrK.bl a) - H)
    (DeT.w (cr hr ar Λr Sr Hr) (Kerr.bl ar) - Hr) :=
  fun x hx => ((l.sell _ hx).w (l.bg _ hx) (l.metric _ hx).det_ne
    (KerrK.metric_bl (l.outer hx)).det_ne).sub (l.matchH.draws x)

variable [Cal.ZoomTheory] [EE.Theory] [ArcTheory]

theorem steam : Steam w a Λ S H gg gr := by
  have dv {B} {Br : Hy FieldM} (m : MatchesM B Br) :=
    matches_div l.sell (fun _ h => (l.metric _ h).det_ne)
      (l.sol.mono fun s => ⟨s.metric, s.toric, s.rev⟩) m
  exact {
    lifts := ⟨_, l.models⟩
    hol := l.hol
    metric := l.metric
    toric := l.toric
    rev := l.rev
    solves := l.solves
    bound := l.bound
    dm_bound := l.dm_bound
    det_neg := l.det_neg
    det_low := fun _ h => (l.det _ h).low
    models := l.models
    rate := l.rate
    div := dv
    force := source_div l.size.nonneg l.hol l.det l.sourceS (dv l.matchS) }

theorem gauge {p} (b : KY h p (divDen gg S)) :
    KX h (p-κ.val*w) (DeT.w gg (KerrK.bl a) - H) := by
  obtain ⟨c, hc, y⟩ := ((l.steam.div l.matchS).buy l.steam.force.hol
    l.reads l.pos l.scale l.width κ.pos κ.le).y b
  exact l.sell_gauge.x l.pos l.reads (C := (tank κ).C * c) (by price [hc])
    ((l.raw.and (l.ok.and y)).mono fun ⟨r,o,b⟩ => r.gauge o b)

end Lit

variable [AxK.Theory] [TransferTheory] [MoreTheory] [BoxTheory]

theorem Lit.lip {Λ' S' H' Λr' Sr' Hr'}
    (l : Lit κ w h a Λ S H hr ar Λr Sr Hr)
    (l' : Lit κ w h a Λ' S' H' hr ar Λr' Sr' Hr')
    {p} (u : Price p (Λ - Λ')) (s : KY h p (S - S')) (v : KY1 h p (H - H')) :
    KX h (p-κ.val*w) (kcr h a Λ S H - kcr h a Λ' S' H') := by
  obtain ⟨c, hc, y⟩ := ((l.matchS.sub l'.matchS).buy (l.sourceS.sub l'.sourceS).hol
    l.reads l.pos l.scale l.width κ.pos κ.le).y s
  obtain ⟨d, hd, y'⟩ := ((l.matchH.sub l'.matchH).buy (l.sourceH.sub l'.sourceH).hol
    l.reads l.pos l.scale l.width κ.pos κ.le).y1 v
  have z := (l.cosmo.sub l'.cosmo).price_iff.mp
    (u.mono (sub_le_self _ (mul_nonneg κ.pos.le l.size.nonneg)))
  refine Sell.x (fun _ m => (l.sell _ m).sub (l'.sell _ m)) l.pos l.reads
    (C := (tank κ).C * max |Λr-Λr'| (max c d)) (by price [z, hc, hd])
    (α := κ.val) ?_
  filter_upwards [l.raw, l.ok, l'.ok, y, y'] with i r a b u v
  exact r.lip a b (le_max_left ..)
    (u.mono ((le_max_left ..).trans (le_max_right ..)))
    (v.mono ((le_max_right ..).trans (le_max_right ..)))

end

/-! ## Hot -/

theorem to_light [Threshold] [Zoom] [TransferTheory] [AxK.Theory]
    {w h a Λ S H hr ar Λr Sr Hr}
    (b : Hot w h a Λ S H hr ar Λr Sr Hr) (hi : High 0 h) : Light w h a Λ S H := by
  obtain ⟨p, pp, hp⟩ := hi
  obtain ⟨q, qp, l⟩ := exists_between pp
  have u := b.reads.ev_pos b.pos
  have eq : Ev (hr ^ (0.01 : ℝ) ≤ stepR (q * 0.01)) := by
    filter_upwards [b.reads.price_raw_iff.mp hp q l, u] with i iq ip
    rw [stepR_eq, Real.rpow_mul Zoom.pos.le, ← stepR_eq]
    exact Real.rpow_le_rpow ip.le (le_of_lt (abs_lt.mp iq).2) (by norm_num)
  have y := Budget.Bound.of_le (b := thin)
    (u.mono fun i => Real.rpow_nonneg i.le _) eq
  have z : 0 < q * 0.01 := by positivity
  refine ⟨⟨b.pos, ⟨_, pp, hp⟩, b.width, ?_⟩, b.sourceS, b.sourceH, ?_,
    ⟨_, z, b.matchS.sell.y b.pos b.reads y (b.safe.mono (·.boundS))⟩,
    ⟨_, z, b.matchH.sell.y1 b.pos b.reads y (b.safe.mono (·.boundH))⟩⟩
  · exact (b.spin.price_iff.mpr (by price [y, b.safe.mono (·.spin)])).high z
  · exact (b.cosmo.price_iff.mpr (by price [y, b.safe.mono (·.cosmo)])).high z

section
variable [Respond] [Plant] [MoreTheory] [BoxTheory] [CRToolsTheory]
  [AxK.Theory] [KerrK.Theory] [EE.Theory]
  [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [Threshold] [Fed]

theorem hot : HotTheory where
  steam b := (lit_hot b).steam
  light := to_light
  gauge b := (lit_hot b).gauge

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Boiler.hot

end

/-! ## Fixed-price response -/

namespace Small

variable [Zoom]
variable {κ : Knob} {w : ℝ} {h a Λ : K} {S : KFieldM} {H : KFieldV}
    {hr ar Λr : Hy ℝ} {Sr : Hy FieldM} {Hr : Hy FieldV}

variable [Respond] [Plant] [MoreTheory] [BoxTheory] [AxK.Theory]

theorem zero [KerrK.Theory] (c : LightCore w h a) :
    Set.EqOn (kcr h a 0 0 0) (KerrK.bl a) kBelt := by
  have e : Elixir w h a 0 0 0 (rep h) (rep a) 0 0 0 :=
    ⟨c.zero, .rep _, .rep _, .zero, .zero, .zero⟩
  obtain ⟨κ, l⟩ := e.lit.exists
  intro x hx
  apply (l.models hx (.rep x)).eq ((l.bg _ hx).reads (.rep x))
  filter_upwards [l.raw, l.ok, kBelt_belt (.rep x) hx] with i r o m
  exact r.zero _ o.spin m

theorem lifts [AverageTheory] [FilterTheory]
    {P R : Type} [Reps P R] {U : Set P}
    {Λ : P → K} {S : P → KFieldM} {H : P → KFieldV}
    (l : ∀ t ∈ U, Light w h a (Λ t) (S t) (H t))
    (lv : LiftsOn Λ U)
    (ls : LiftsOn (Function.uncurry S) (U ×ˢ Set.univ))
    (lh : LiftsOn (Function.uncurry H) (U ×ˢ Set.univ)) :
    LiftsOn (fun z => kcr h a (Λ z.1) (S z.1) (H z.1) z.2) (U ×ˢ kBelt) := by
  obtain ⟨v, mv⟩ := lv
  obtain ⟨s, ms⟩ := ls
  obtain ⟨g, mg⟩ := lh
  obtain ⟨t, ht⟩ := exists_gt (max (max w 0) 0)
  refine ⟨fun z => cr (rep h) (rep a) (v z.1)
    (paintM sourceAnn (stepR t) (fun x => s (z.1, x)))
    (paintV sourceAnn (stepR t) (fun x => g (z.1, x))) z.2, ?_⟩
  intro z hz zr rz
  have good := l z.1 hz.1
  have qs := matchM good.sourceS ht (fr := fun x => s (zr.1, x)) fun x hx _ rx =>
    ms (a := (z.1,x)) ⟨hz.1,hx⟩ (rz.fst.pair rx)
  have qh := matchV good.sourceH ht (fr := fun x => g (zr.1, x)) fun x hx _ rx =>
    mg (a := (z.1,x)) ⟨hz.1,hx⟩ (rz.fst.pair rx)
  have e := Elixir.mk good (.rep _) (.rep _) (mv hz.1 rz.fst) qs qh
  exact e.models hz.2 rz.snd

variable [TransferTheory]

theorem lip {Λ' S' H' p}
    (l : Light w h a Λ S H) (l' : Light w h a Λ' S' H')
    (u : Price p (Λ - Λ')) (s : KY h p (S - S')) (v : KY1 h p (H - H')) :
    KX h p (kcr h a Λ S H - kcr h a Λ' S' H') := by
  apply KX.close
  intro q lt
  obtain ⟨κ, r, f, g⟩ := ((cold_loss w lt).and
    ((elixir l).lit.and (elixir l').lit)).exists
  exact (f.lip g u s v).mono r.le

variable [KerrK.Theory] [CRToolsTheory] [EE.Theory] [ArcTheory] [Cal.ZoomTheory]

theorem steam (e : Elixir w h a Λ S H hr ar Λr Sr Hr) :
    Steam w a Λ S H (kcr h a Λ S H) (cr hr ar Λr Sr Hr) := by
  obtain ⟨_, l⟩ := e.lit.exists
  exact l.steam

theorem sol (l : Light w h a Λ S H) : KSol w a Λ S H (kcr h a Λ S H) :=
  (steam (elixir l)).toKSol

theorem gauge (l : Light w h a Λ S H) {p}
    (b : KY h p (divDen (kcr h a Λ S H) S)) :
    KX h p (DeT.w (kcr h a Λ S H) (KerrK.bl a) - H) := by
  apply KX.close
  intro q lt
  obtain ⟨κ, r, f⟩ := ((cold_loss w lt).and (elixir l).lit).exists
  exact (f.gauge b).mono r.le

end Small

/-! ## Arc regularity -/

namespace Series

variable [Zoom] {p q w : ℝ} {h a : K}

abbrev Seed := K × KFieldM × KFieldV

def atPoint (x : KV 4) : Seed →ₗ[K] K × KMat 4 4 × KV 4 where
  toFun e := (e.1, e.2.1 x, e.2.2 x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Good (w : ℝ) (h a : K) (e : Seed) :=
  Light w h a e.1 e.2.1 e.2.2

variable [ArcTheory] {e d : Seed}

lemma Good.add (he : Good w h a e) (hd : Good w h a d) : Good w h a (e+d) :=
  ⟨he.toLightCore, he.sourceS.add hd.sourceS, he.sourceH.add hd.sourceH,
    he.cosmo.add hd.cosmo,
    by
      obtain ⟨s, ps, bs⟩ := he.highS
      obtain ⟨t, pt, bt⟩ := hd.highS
      exact ⟨_, lt_min ps pt, (bs.mono (min_le_left ..)).add (bt.mono (min_le_right ..))⟩,
    by
      obtain ⟨s, ps, bs⟩ := he.highH
      obtain ⟨t, pt, bt⟩ := hd.highH
      exact ⟨_, lt_min ps pt,
        (bs.mono (min_le_left ..)).add (bt.mono (min_le_right ..))
          (fun x _ => ⟨w, he.sourceH.hol x⟩) (fun x _ => ⟨w, hd.sourceH.hol x⟩)⟩⟩

lemma Good.smul (he : Good w h a e) {c : K} (hc : Price 0 c) :
    Good w h a (c • e) := by
  obtain ⟨s, ps, bs⟩ := he.highS
  obtain ⟨t, pt, bt⟩ := he.highH
  exact ⟨he.toLightCore, he.sourceS.smul c, he.sourceH.smul c,
    (hc.mul_high he.cosmo).mono (by simp),
    ⟨_, (zero_add s).symm ▸ ps, bs.smul hc⟩,
    ⟨_, (zero_add t).symm ▸ pt, bt.smul hc (fun x _ => ⟨w, he.sourceH.hol x⟩)⟩⟩

lemma Good.sum (core : LightCore w h a)
    {ι : Type} (s : Finset ι) {f : ι → Seed} (hf : ∀ i, Good w h a (f i)) :
    Good w h a (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Good.add) core.zero (fun i _ => hf i)

lemma Good.trunc (n) {c : ℕ → Seed} (hc : ∀ i, Good w h a (c i))
    {z : K} (hz : Price 0 z) : Good w h a (trunc n c z) :=
  Good.sum (hc 0).toLightCore _ fun i => (hc i).smul (by simpa using hz.pow i)

/-- Bounds to establish at a fixed observation point on the belt. -/
structure Expands (w : ℝ) (h a : K) (F : Seed → KMat 4 4) : Prop where
  lip {d e : Seed} {p : ℝ} : Good w h a d → Good w h a e →
    Price p (d.1 - e.1) → KY h p (d.2.1 - e.2.1) → KY1 h p (d.2.2 - e.2.2) →
    Price p (F d - F e)
  taylor (n : ℕ) (c : ℕ → Seed) : (∀ i, Good w h a (c i)) →
    ∀ r > 0, ∃ b : ℕ → KMat 4 4, ∀ z, Price r z →
      Price (n*r) (F (trunc n c z) - trunc n b z)

variable [AxK.Theory]

omit [ArcTheory] in
lemma Good.bound (h₁ : Good w h a e) (x : KV 4) (m : x ∈ kBelt) :
    Price (-w) (atPoint x e) := by
  obtain ⟨_, ps, s⟩ := h₁.highS
  obtain ⟨_, pt, t⟩ := h₁.highH
  have pw := h₁.size.nonneg
  exact ⟨h₁.cosmo.price.mono (by karith [pw]),
    (s.price h₁.size x m).mono (by karith [ps,pw]), (t.bound x m).mono (by karith [pt,pw])⟩

variable {F : Seed → KMat 4 4}

lemma Expands.approx (hF : Expands w h a F) (hex : kBelt.Nonempty)
    (hd : Good w h a d) (he : Good w h a e)
    (b : ∀ x ∈ kBelt, Price (p+w) (atPoint x d - atPoint x e)) :
    Price p (F d - F e) := by
  have l : p ≤ p+w := le_add_of_nonneg_right hd.size.nonneg
  have c := hd.size
  obtain ⟨x, m⟩ := hex
  exact hF.lip hd he ((b x m).1.mono l)
    (.of_price c.pos c.price fun y m => (b y m).2.1.mono l)
    (((KY.of_price c.pos c.price fun y m => (b y m).2.2).toKY1 c
      (fun y _ => (hd.sourceH.sub he.sourceH).hol y)).mono (by simp))

variable {f : K → Seed}

lemma sample
    (good : ∀ t ∈ delta, Good w h a (f t))
    (ar : ∀ x ∈ kBelt, Arc fun t => atPoint x (f t))
    {s : ℝ} (hs : 0 < s) (q : ℝ) (m : ℕ) :
    ∃ c : Seed, Good w h a c ∧ ∀ x ∈ kBelt,
      Price q (mon s ^ m • coeffZ (fun t => atPoint x (f t)) m - atPoint x c) := by
  obtain ⟨n, u, v, bu, bv, g⟩ := arc_interp_coeffZ
    (fun x : kBelt => ar x x.2)
    (fun t ht => ⟨_, fun x => (good t ht).bound x x.2⟩) hs q m
  have psm := (Price.mon s).pow m
  refine ⟨∑ j, (mon s ^ m * v j) • f (u j), ?_, fun x hx => ?_⟩
  · exact Good.sum (good 0 High.zero).toLightCore _ fun j =>
      (good _ ((bu j).high hs)).smul ((psm.mul (bv j)).mono (by simp))
  · simp only [map_sum, map_smul, mul_smul, ← Finset.smul_sum, ← smul_sub]
    exact (psm.smul (g ⟨x, hx⟩)).mono (le_add_of_nonneg_left (by positivity))

lemma Expands.arc (hF : Expands w h a F) (hex : kBelt.Nonempty)
    (good : ∀ t ∈ delta, Good w h a (f t))
    (ar : ∀ x ∈ kBelt, Arc fun t => atPoint x (f t)) :
    Arc (fun t => F (f t)) := by
  apply arc_of_approx
  intro r hr p
  let s := r / 2
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨n, ln⟩ := exists_nat_gt (max p (p + 2*w) / s)
  rw [div_lt_iff₀ hs, max_lt_iff] at ln
  choose c hc sample_c using sample good ar hs (p+w)
  obtain ⟨b, hb⟩ := hF.taylor n c hc s hs
  refine ⟨fun t => trunc n b (t * (mon s)⁻¹), ?_, ?_⟩
  · exact Arc.sum fun i _ => ((Arc.id.mul (Arc.const _)).pow i).smul (.const _)
  intro t ht
  let z := t * (mon s)⁻¹
  have pz : Price s z := by dsimp [z,s]; zprice [ht]
  have pz₀ := pz.mono hs.le
  have approx : Price p (F (f t) - F (trunc n c z)) := by
    apply hF.approx hex (good t (ht.high hr)) (Good.trunc n hc pz₀)
    intro x hx
    have tail := (ar x hx).price_sub_sum_range
      (fun u hu => (good u hu).bound _ hx) hr ht (n+1)
    have l : p+w ≤ -w + ↑(n+1)*r := by
      dsimp [s] at ln
      push_cast
      karith [ln.2, hr, hr * Nat.cast_nonneg (α := ℝ) n]
    apply (tail.mono l).sub_trans
    unfold trunc
    rw [map_sum, ← Finset.sum_sub_distrib]
    apply Price.sum
    intro i _
    rw [map_smul]
    have eq : z * mon s = t := by unfold z; rw [mul_assoc, inv_mul_cancel₀, mul_one]; zprice []
    rw [← eq, mul_pow, mul_smul, ← smul_sub]
    exact ((pz₀.pow i).smul (sample_c i x hx)).mono (by simp)
  exact approx.sub_trans ((hb z pz).mono ln.1.le)

variable [Respond] [Plant] [MoreTheory] [BoxTheory] [TransferTheory]
    {x : KV 4}

theorem expands (m : x ∈ kBelt) :
    Expands w h a (fun e => kcr h a e.1 e.2.1 e.2.2 x) where
  lip l l' u s v := (Small.lip l l' u s v).bound x m
  taylor n c l r rp := by
    let A := fun i : ℕ => if i = 0 then a else 0
    let L := fun i => (c i).1
    let S := fun i => (c i).2.1
    let H := fun i => (c i).2.2
    have lo (i) : Light w h (A i) (L i) (S i) (H i) :=
      { l i with spin := by unfold A; split; exact (l i).spin; exact .zero }
    obtain ⟨b, hb⟩ := taylor_of_light lo n m rp
    refine ⟨b, fun z p => ?_⟩
    have e : trunc n c z = (trunc n L z, trunc n S z, trunc n H z) := by
      simp only [trunc]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [Prod.fst_sum]; rfl
      · rw [Prod.snd_sum, Prod.fst_sum]; rfl
      · rw [Prod.snd_sum, Prod.snd_sum]; rfl
    have ea : trunc n A z = a := by
      unfold trunc
      rw [Finset.sum_eq_single 0]
      · simp [A]
      · intro i _ hi; simp [A, hi]
      · simp
    have g := Good.trunc n l (p.mono rp.le)
    specialize hb z p
    rw [ea] at hb
    rw [e] at g ⊢
    exact hb g

theorem response_arc {Λ : K → K} {S : K → KFieldM} {H : K → KFieldV}
    (l : ∀ t ∈ delta, Light w h a (Λ t) (S t) (H t))
    (v : Arc Λ) (s : ∀ x, Arc fun t => S t x) (t : ∀ x, Arc fun t => H t x)
    (x) (m : x ∈ kBelt) :
    Arc (fun t => kcr h a (Λ t) (S t) (H t) x) :=
  (expands (w := w) m).arc ⟨_, m⟩ (f := fun z => (Λ z, S z, H z)) l fun y _ =>
    v.pair ((s y).pair (t y))

end Series

end Boiler

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

theorem Steam.div_source [Zoom] [CRToolsTheory] [ArcTheory] [BoxTheory]
    [Cal.ZoomTheory] [AxK.Theory]
    {w a Λ S H g} {gr : Hy FieldM} (s : Steam w a Λ S H g gr)
    {v} (vp : 0 ≤ v) (vw : w ≤ v)
    {B} (b : KSourceM v B) :
    KSourceV v (EE.Spot.divDen g B) := by
  obtain ⟨_, m⟩ := BoxTheory.makeM b
  exact Boiler.source_div vp
    (fun x hx => (s.hol x hx).mono fun _ h => High.mono h vw)
    (fun x hx => ⟨by simpa using (s.bound x hx).detZ, s.det_low x hx⟩)
    b (s.div m)

end

open Ultra ZoomCalc

namespace Boiler

open EE.Spot Filter
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local instance] receiver nozzle

/-! ## Raw source correction -/

section

open Cal Ax
open scoped Topology

def reshaped (Λ : ℝ) (g b : FieldM) (H : FieldV) : FieldM :=
  DeT.redDen Λ (vol g) g b H

variable {Λ : ℝ} {g b : FieldM} {H : FieldV}

theorem reshaped_nice [GaugeTheory]
    {x} (hg : IsMetricAt g x) (hb : IsMetricAt b x) (hs : SourceV H) :
    IsSymmAt (reshaped Λ g b H) x :=
  hg.reduced.redDen_nice Λ hg.nice_vol hb (niceV_real.mpr (.of_contDiff hs.cd))

variable [GaugeTheory]

/-- Orthogonal affine covariance (including locality, by identity). -/
theorem reshaped_affine {φ : V 4 → V 4} {A : Mat 4 4}
    (ha : A * Aᵀ = 1) (v) (e : ∀ y, φ y = A *ᵥ y + v)
    {x} (hg : IsMetricAt g (φ x)) (hb : IsMetricAt b (φ x)) (hs : SourceV H)
    {g' b' : FieldM} {H' : FieldV}
    (eg : ∀ᶠ y in 𝓝 x, g (φ y) = A * g' y * Aᵀ)
    (eb : ∀ᶠ y in 𝓝 x, b (φ y) = A * b' y * Aᵀ)
    (eh : ∀ᶠ y in 𝓝 x, H (φ y) = A *ᵥ H' y) :
    reshaped Λ g b H (φ x) = A * reshaped Λ g' b' H' x * Aᵀ := by
  have ia : Aᵀ * A = 1 := mul_eq_one_comm.mpr ha
  have d := congrArg Matrix.det ha
  rw [Matrix.det_mul, Matrix.det_one] at d
  have c : IsChartAt φ x :=
    ⟨(affine_jac v e x).1, by
      rw [(affine_jac v e x).2]
      exact left_ne_zero_of_mul (ne_zero_of_eq_one d)⟩
  have j (y) : EE.Spot.jac ℝ φ y = A :=
    (jac_self _ _).trans (affine_jac v e y).2
  have pb {u u' : FieldM} (p : ∀ᶠ y in 𝓝 x, u (φ y) = A * u' y * Aᵀ) :
      u' =ᶠ[hood x] EE.Spot.pull φ u := by
    rw [hood_real]
    filter_upwards [p] with y py
    rw [EE.Spot.pull, j, py, EE.pull, ← mul_assoc, ← mul_assoc, ia, one_mul, mul_assoc, ia, mul_one]
  have ph : H' =ᶠ[hood x] Reduced.pullOne φ H := by
    rw [hood_real]
    filter_upwards [eh] with y py
    rw [Reduced.pullOne, j, py, Matrix.mulVec_mulVec, ia, Matrix.one_mulVec]
  have pv : vol g' x = 1 * vol g (φ x) := by
    rw [one_mul, vol, vol, eg.self_of_nhds, Matrix.det_mul, Matrix.det_mul,
      mul_comm A.det, mul_assoc, d, mul_one]
  have law := (c.reduced hg (pb eg)).redDen_push hb
    (niceV_real.mpr (.of_contDiff hs.cd)) (pb eb) ph Λ _ _ pv
  rw [j, one_smul] at law
  exact law.symm

theorem reshaped_congr {x} (hg : IsMetricAt g x) (hb : IsMetricAt b x)
    (hs : SourceV H) {g' H'} (eg : g' =ᶠ[𝓝 x] g) (eh : H' =ᶠ[𝓝 x] H) :
    reshaped Λ g' b H' x = reshaped Λ g b H x := by
  have r := reshaped_affine (φ := id) (Λ := Λ) (A := 1) (x := x)
    (g' := g') (b' := b) (H' := H') (by simp) 0 (by simp)
    hg hb hs (by simp; exact eg.symm) (by simp) (by simp; exact eh.symm)
  simpa using r.symm

def crop (f : FieldM) : FieldM := sourceAnn.indicator f

open Transport

theorem crop_ok (g0 : Body g) (b0 : Body b) (hs : SourceV H)
    (off : ∀ x ∈ belt, x ∉ sourceAnn → reshaped Λ g b H x = 0) :
    SourceM (crop (reshaped Λ g b H)) ∧
      Set.EqOn (reshaped Λ g b H) (crop (reshaped Λ g b H)) belt := by
  let f := reshaped Λ g b H
  have z {x} (hx : x ∉ sourceAnn) : crop f x = 0 :=
    Set.indicator_of_notMem hx _
  have law : Set.EqOn f (crop f) belt := by
    intro x hx
    by_cases h : x ∈ sourceAnn
    · exact (Set.indicator_of_mem h _).symm
    · exact (off x hx h).trans (z h).symm
  have cov (φ : V 4 → V 4) (A : Mat 4 4)
      (ha : A * Aᵀ = 1) (v) (e : ∀ y, φ y = A *ᵥ y + v)
      (sr : ∀ y, srad (φ y) = srad y)
      (eg : ∀ y ∈ belt, g (φ y) = A * g y * Aᵀ)
      (eb : ∀ y ∈ belt, b (φ y) = A * b y * Aᵀ)
      (eh : ∀ y, H (φ y) = A *ᵥ H y)
      (x) : crop f (φ x) = A * crop f x * Aᵀ := by
    have m : φ x ∈ sourceAnn ↔ x ∈ sourceAnn := by simp only [sourceAnn, Set.mem_ofPred, sr]
    by_cases h : x ∈ sourceAnn
    · have b' := ann_belt (m.mpr h)
      rw [← law b', ← law (ann_belt h)]
      exact reshaped_affine ha v e (g0.metric _ b') (b0.metric _ b') hs
        ((near_belt h).mono eg) ((near_belt h).mono eb) (.of_forall eh)
    · rw [z (mt m.mp h), z h, mul_zero, zero_mul]
  have n {x} (hx : x ∈ belt) : IsSymmAt f x :=
    reshaped_nice (g0.metric _ hx) (b0.metric _ hx) hs
  refine ⟨⟨⟨?_, fun x => ⟨?_, ?_⟩, ?_⟩, ?_,
    fun _ h => by_contra fun c => h (z c)⟩, law⟩
  · intro x
    change (crop f x).IsSymm
    by_cases hx : x ∈ sourceAnn
    · rw [← law (ann_belt hx)]
      exact (n (ann_belt hx)).isSymm
    · rw [z hx]; exact Matrix.isSymm_zero
  · intro t
    simpa [f] using cov (shiftT t) 1 (by simp) (t • dt)
      (by simp [shiftT_eq_add_smul]) (srad_shiftT t)
      (fun y h => by simpa using (g0.toric _ h).time t)
      (fun y h => by simpa using (b0.toric _ h).time t)
      (fun y => by simpa using hs.time y t) x
  · intro t
    exact cov (rot t) (rotM t) (by rw [transpose_rotM, ← rotM_add]; simp)
      0 (by simp [rotM_mulVec]) (srad_rot t)
      (fun _ h => (g0.toric _ h).axial t) (fun _ h => (b0.toric _ h).axial t)
      (hs.axial t) x
  · intro x
    simpa only [transpose_revM, ReversibleAt] using cov rev revM
      (by rw [transpose_revM, revM_mul_self]) 0 (by simp [revM_mulVec]) srad_rev
      (fun y h => by rw [transpose_revM]; exact g0.rev y h)
      (fun y h => by rw [transpose_revM]; exact b0.rev y h) hs.rev x
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ sourceAnn
    · exact (niceM_real.mp (n (ann_belt hx)).nice).contDiffAt.congr_of_eventuallyEq
        ((near_belt hx).mono fun _ h => (law h).symm)
    · have c : IsClosed sourceAnn := isClosed_Icc.preimage continuous_srad
      exact contDiffAt_const.congr_of_eventuallyEq
        ((c.isOpen_compl.eventually_mem hx).mono fun _ h => z h)

def feed (a Λ : ℝ) (g : FieldM) (H : FieldV) : FieldM :=
  crop (reshaped Λ g (Kerr.bl a) H)

omit [GaugeTheory] in
private theorem kerr_body [Kerr.BLTheory] {a : ℝ} (ha : |a| < 1) : Body (Kerr.bl a) where
  toric _ _ := Kerr.BLTheory.toric_bl _ _
  rev _ _ := Kerr.BLTheory.rev_bl _ _
  metric x hx := by
    have r : Kerr.rplus a < srad x :=
      lt_of_le_of_lt (Kerr.rplus_le a)
        (lt_of_lt_of_le (by norm_num) hx.1)
    refine ⟨niceM_real.mpr ?_, .of_forall (Kerr.BLTheory.symm_bl _),
      (Kerr.BLTheory.metric_bl ha r).det_ne⟩
    exact (continuous_srad.continuousAt.eventually (lt_mem_nhds r)).mono fun _ h =>
      (Kerr.BLTheory.metric_bl ha h).contDiffAt.of_le le_top

omit [GaugeTheory] in
private theorem body_add (b : Body g) {k} (m : SourceM k)
    (d : ∀ x ∈ belt, ((g+k) x).det ≠ 0) : Body (g+k) where
  metric x hx :=
    ⟨(b.metric x hx).nice.add (niceM_real.mpr (.of_contDiff m.cd)),
     (b.metric x hx).eventually_isSymm.mono fun y hy => hy.add (m.symm y), d x hx⟩
  toric x hx := by
    constructor
    · intro t
      rw [Pi.add_apply, Pi.add_apply, (b.toric _ hx).time, (m.toric x).time]
    · intro t
      rw [Pi.add_apply, Pi.add_apply, (b.toric _ hx).axial, (m.toric x).axial, mul_add, add_mul]
  rev x hx := by
    rw [ReversibleAt, Pi.add_apply, Pi.add_apply, b.rev _ hx, m.rev x, mul_add, add_mul]

theorem feed_ok [Kerr.BLTheory] {a S} (ha : |a| < 1)
    (sol : RawSol a Λ S H g) (s : SourceM S) (h : SourceV H)
    {k H'} (m : SourceM k) (h' : SourceV H')
    (d : ∀ x ∈ belt, ((g+k) x).det ≠ 0) :
    SourceM (feed a Λ (g+k) H') ∧ solves a Λ (feed a Λ (g+k) H') H' (g+k) := by
  have b := body_add ⟨sol.metric, sol.toric, sol.rev⟩ m d
  have bg := kerr_body ha
  refine crop_ok b bg h' ?_
  intro x hx n
  have c : IsClosed sourceAnn := isClosed_Icc.preimage continuous_srad
  have o := c.isOpen_compl.eventually_mem n
  have eg : (g+k) =ᶠ[𝓝 x] g := o.mono fun y ny => by
    have : k y = 0 := not_ne_iff.mp fun v => ny (m.support v)
    rw [Pi.add_apply, this, add_zero]
  have eh : H' =ᶠ[𝓝 x] H := o.mono fun _ ny =>
    (not_ne_iff.mp fun v => ny (h'.support v)).trans
      (not_ne_iff.mp fun v => ny (h.support v)).symm
  rw [reshaped_congr (sol.metric _ hx) (bg.metric _ hx) h eg eh]
  exact (sol.solves hx).trans (not_ne_iff.mp fun v => n (s.support v))

end

/-! ## Match the edited source -/

section
variable [Zoom] [Respond] [Plant] [BoxTheory]
variable {κ : Knob} {w : ℝ} {h a Λ : K} {S : KFieldM} {H : KFieldV}
    {hr ar Λr : Hy ℝ} {Sr : Hy FieldM} {Hr : Hy FieldV}
variable (e : Elixir w h a Λ S H hr ar Λr Sr Hr)
  {k : KFieldM} {kr : Hy FieldM}
  (src : KSourceM w k) (high : ∃ p > 0, KX h p k) (m : MatchesM k kr)

namespace Elixir
include e src high m

local notation "G" => (kcr h a Λ S H + k)
local notation "R" => (cr hr ar Λr Sr Hr + kr)

omit [Respond] [Plant] in
theorem cold_x : ∀ᶠ κ in cold, ∀ d > 0, Ev (X κ.val hr d kr) := by
  obtain ⟨p, pp, kp⟩ := high
  filter_upwards [cold_loss w pp] with κ loss
  obtain ⟨_, hc, x⟩ := (m.buy src.hol e.reads e.light.pos e.scale e.light.width κ.pos κ.le).x kp
  exact fun _ dp => ((small_thin hc loss dp).and x).mono fun ⟨h, b⟩ => b.mono h

theorem perturbed : Ev (∀ x ∈ belt, (R x).det ≤ -1/4) := by
  obtain ⟨κ, l, b⟩ := (e.lit.and (e.cold_x src high m)).exists
  obtain ⟨ζ, p, s⟩ := perturb (tank κ).D
  filter_upwards [l.ctrl, b _ p] with i c t
  intro x hx
  have y : ‖R x - cr hr ar Λr Sr Hr x‖ ≤ ζ := by
    rw [Pi.add_apply, add_sub_cancel_left]
    exact t.bound _ hx
  karith [(s y (c.bound _ hx)).2, c.det _ hx]

variable [MoreTheory] [AxK.Theory] [Kerr.BLTheory] [KerrK.Theory]
    [GaugeTheory] [CRToolsTheory] [TransferTheory]

theorem correction {H'} {H'r : Hy FieldV} (m' : MatchesV H' H'r)
    {S'} (sup : Function.support S' ⊆ kSourceAnn)
    (sol : kSolves a Λ S' H' G) :
    MatchesM S' (feed ar Λr R H'r) ∧ Ev (solves ar Λr (feed ar Λr R H'r) H'r R) := by
  obtain ⟨κ, l⟩ := e.lit.exists
  have d := e.perturbed src high m
  obtain ⟨s, u⟩ : Ev (SourceM (feed ar Λr R H'r)) ∧
      Ev (solves ar Λr (feed ar Λr R H'r) H'r R) := by
    apply ev_and.mp
    filter_upwards [l.sol, l.ok, m.source, m'.source, d] with i sl o k h b
    exact feed_ok
      (lt_of_le_of_lt (o.spin.trans (tank κ).small) (by norm_num))
      sl o.sourceS o.sourceH k h
      (fun _ hx => (lt_of_le_of_lt (b _ hx) (by norm_num)).ne)
  suffices t : ∀ x ∈ Set.univ, DrawsAt S' (feed ar Λr R H'r) x from
    ⟨⟨s, modelsOn_of_drawsAt t, tameZ_of_drawsAt t⟩, u⟩
  intro x _
  by_cases hx : x ∈ kBelt
  case pos =>
    have g : DrawsAt G R x := (l.sell _ hx).add (m.draws x)
    have a : (G x).det ≤ -1/4 :=
      (g.det.reads (.rep x)).le (.div Reads.one.neg (.ofNat _) (by norm_num))
        ((d.and (kBelt_belt (.rep x) hx)).mono fun ⟨b,m⟩ => b _ m)
    have n : (G x).det ≠ 0 := (lt_of_le_of_lt a (by norm_num)).ne
    have r := g.redDen (l.bg _ hx) (m'.draws x) l.cosmo (g.spot_vol n) n
      (KerrK.metric_bl (l.outer hx)).det_ne
    refine (r.congr ?_).congr_raw ?_
    · exact mem_of_superset (mem_nhdsZ.mpr (kBelt_wide.near hx))
        fun _ m => (sol m).symm
    · exact fun _ ry => (u.and (kBelt_belt ry hx)).mono fun ⟨t,m⟩ => (t m).symm
  refine (DrawsAt.const Reads.zero).congr ?_ |>.congr_raw ?_
  · exact (ev_kSourceAnn_compl (fun m => hx (kSourceAnn_subset m))).mono fun _ h =>
      not_ne_iff.mp fun p => h (sup p)
  · intro y ry
    have off : Ev (y ∉ sourceAnn) :=
      ev_not.mpr fun b => hx (kBelt_sourceAnn ry b)
    exact (s.and off).mono fun ⟨t,b⟩ => not_ne_iff.mp fun p => b (t.support p)

theorem edit {S' H'} (l' : Light w h a Λ S' H')
    (sol : kSolves a Λ S' H' G) :
    Set.EqOn (kcr h a Λ S' H') G kBelt := by
  obtain ⟨_, m'⟩ := BoxTheory.makeV l'.sourceH
  obtain ⟨t, u⟩ := e.correction src high m m' l'.sourceS.support sol
  have e' := Elixir.mk l' e.reads e.spin e.cosmo t m'
  obtain ⟨κ, xk, f, g⟩ := ((e.cold_x src high m).and (e.lit.and e'.lit)).exists
  intro x hx
  apply (e'.models hx (.rep x)).eq ((e.models hx (.rep x)).add (m.models (Set.mem_univ x) (.rep x)))
  filter_upwards [f.raw, f.ok, g.ok, m.source, xk _ (tank κ).pos, u,
    kBelt_belt (.rep x) hx] with i raw a b k kx solves m
  exact raw.edit a b k kx solves m

end Elixir
end

/-! ## Providers -/

section
variable [Respond] [Plant] [BoxTheory] [MoreTheory]
  [AxK.Theory] [Kerr.BLTheory] [KerrK.Theory] [GaugeTheory]
  [CRToolsTheory] [TransferTheory]

theorem feed_edit : FeedEdit where
  certify l pp src kx src' _ _ sup sol := by
    obtain ⟨_, m⟩ := BoxTheory.makeM src
    obtain ⟨_, m'⟩ := BoxTheory.makeV src'
    have t := ((elixir l).correction src ⟨_, pp, kx⟩ m m' sup sol).1
    exact ⟨⟨_, t.models⟩, t.models.symM (t.source.mono (·.toSymM))⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Boiler.feed_edit

variable [ArcTheory] [EE.Theory] [Cal.ZoomTheory] [FilterTheory] [AverageTheory]

theorem light : LightTheory where
  zero := Small.zero
  sol := Small.sol
  lip := Small.lip
  gauge l := Small.gauge l
  edit l l' src high sol := by
    obtain ⟨_, m⟩ := BoxTheory.makeM src
    exact (elixir l).edit src high m l' sol
  lifts := Small.lifts
  arc := Series.response_arc

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Boiler.light

end

end Boiler

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
