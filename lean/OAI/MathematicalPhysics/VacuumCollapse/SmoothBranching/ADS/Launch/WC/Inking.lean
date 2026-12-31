module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Spool.PEC
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc

/-!
# From a compatible metric to an inked gauge

Part of the trial evolution method for wall launches (ADg, `Matter`).
The trial g may fail to solve the vacuum equations, but if it solves to
all orders at the wall (`Compatible`), it solves Einstein with a smooth
stress-energy tensor `dye g` flat on the wall. Thus it lifts to a CEFE
solution with matter (`tintRaw g`).

The lift comes with its own PEC geometry on the wall. Here we make a
gauge adjustment to restore the **fixed** geometry from the empty lift.
This is possible as g is normalized at the wall. Since we are perturbing
empty space, we can interpolate this gauge to identity inward, all by
explicit smooth formulas. The result `ink g` still reads out to g and
the fixed defining function z, but now is a trial for a fixed PEC
shadow.

For estimates and continuity later on, we will use estimates of pairs
relative to a standard model (`Couple`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Spool
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Ultra Canvas Sweep Sweep.Gauge CEFE Cartan
open scoped _root_.ContDiff Real Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

-- Internal development over fixed upstream APIs

set_option linter.unusedSectionVars false

/-! ## Trial on an open time interval -/

section Scale

variable [Canvas.API] [EmptyAPI] [CoreAPI]
variable {T : ℝ} {p : V 4} {g : Tensor}

structure Clear (T : ℝ) (g : Tensor) : Prop where
  basic ⦃p : V 4⦄ : InBox T p → Basic 1 ∞ g p
  normal ⦃p : V 4⦄ : InBox T p → Normalized g p
  compat ⦃p : V 4⦄ : InBox T p → Compatible g p
  time ⦃p : V 4⦄ : InBox T p → g p 0 0 < 0

lemma bil_tt (m : Mat 4 4) : bil m (tx 1 0) (tx 1 0) = m 0 0 := by
  have e : (tx 1 0 : V 4) = Pi.single 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [e, bil_single]

lemma empty_tt (p : V 4) : emptyMetric p 0 0 = -1 := by
  rw [← bil_tt (emptyMetric p), EmptyAPI.bil_eq]
  simp

lemma clear_empty : Clear T emptyMetric where
  basic _ hp := (EmptyAPI.valid hp.mem).toBasic
  normal _ _ := normalized_empty
  compat _ hp := .of_order fun _ _ => order_empty hp.mem
  time _ _ := by rw [empty_tt]; exact neg_one_lt_zero

lemma Clear.mono {t} (h : Clear T g) (hl : t ≤ T) : Clear t g where
  basic _ hp := h.basic (hp.mono hl)
  normal _ hp := h.normal (hp.mono hl)
  compat _ hp := h.compat (hp.mono hl)
  time _ hp := h.time (hp.mono hl)

def dye (g : Tensor) : Tensor := WC.peel 4 (Q g)

namespace Clear
variable (h : Clear T g)
include h

lemma metric (hp : InBox T p) : MetricHere g p := CoreAPI.basic_metric (h.basic hp)

lemma thick (hp : InBox T p) (k : ℕ) : Thick k (Q g) p := by
  have hl : χ p < π := (show χ p ≤ _ from hp.mem).trans_lt (half_lt_self Real.pi_pos)
  apply Thick.of_wall (h.metric hp).Q_tensor.smooth hl
  filter_upwards [(continuous_apply _).abs.continuousAt.eventually
    (gt_mem_nhds hp.time)] with q ht hq
  have hi : InBox T q := ⟨ht, hq.le⟩
  exact (h.compat hi).order (h.metric hi) hq k

lemma tensor (hp : InBox T p) : IsTensor (dye g) p :=
  (h.thick hp 4).tensor_peel (h.metric hp).Q_tensor

lemma thick_dye (hp : InBox T p) (k : ℕ) : Thick k (dye g) p :=
  (h.thick hp _).peel_more

lemma dye_formula (hp : InBox T p) :
    dye g p = (z p ^ 4)⁻¹ • Q g p := by
  by_cases e : z p = 0
  · rw [(h.thick_dye hp 1).val e, (h.thick hp 1).val e, smul_zero]
  rw [← (h.thick hp 4).smul_peel, inv_smul_smul₀ (pow_ne_zero _ e)]
  rfl

lemma dye_zero (hp : InBox T p) (e : Q g p = 0) : dye g p = 0 := by
  rw [h.dye_formula hp, e, smul_zero]

end Clear

/-! ## Lift -/

def cloth (g : Tensor) : Wall (flat 4) := { wall 1 g with Ω := z }

lemma cloth_eq (g : Tensor) : cloth g = wall 1 g := by
  unfold cloth wall
  simp only [z, div_one]

lemma cloth_phys (hp : χ p < π / 2) :
    (cloth g).g.mat =ᶠ[𝓝 p] phys 1 g := by
  rw [cloth_eq]
  filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  rw [Lor.mat, Canvas.API.wall_phys g one_pos (by rw [one_mul]; exact hq),
    one_pow, one_smul]
  rfl

lemma tube_open : RelOpen {p | InBox T p} tube := ⟨fun _ h => h.mem, fun _ h => h.hood⟩

lemma cloth_open : Canvas.Open 1 {p | InBox T p} := by
  have e : ball 1 = tube := by simp only [ball, one_mul]; rfl
  unfold Canvas.Open
  rw [e]
  exact tube_open

lemma Clear.sheet (h : Clear T g) : Sheet drum (cloth g) ∞ {p | InBox T p} where
  dirichlet := by
    rw [cloth_eq]
    exact Canvas.API.wall_dirichlet one_pos (by decide) le_rfl cloth_open
      (fun _ hp => h.basic hp) fun _ hp he => ⟨1, one_pos, h.normal hp (by rwa [one_mul] at he)⟩
  tube := tube_open
  time _ hp :=
    ⟨(bil_tt _).trans_lt (h.time hp), by rw [tx_zero]; exact one_pos⟩
  sliced _ hp := (h.basic hp).sliced

lemma Clear.source (h : Clear T g) : HasSource (cloth g) ∞ {p | InBox T p} (dye g) where
  reg _ hp := (h.tensor hp).smooth
  einstein p hp := by
    rw [Canvas.API.interior_eq one_pos cloth_open] at hp
    have hi : InBox T p := hp.1
    have hl : χ p < π / 2 := (one_mul _).symm.trans_lt hp.2
    have hn := (z_pos hl).ne'
    rw [Coord.einstein_congr (cloth_phys hl), (cloth_phys hl).eq_of_nhds,
      ← sub_eq_iff_eq_add', h.dye_formula hi, CoreAPI.phys_Q (h.metric hi) hn]
    rw [smul_smul, smul_smul]
    have e : z p ^ 2 * (z p ^ 4)⁻¹ * z p ^ 2 = 1 := by field_simp
    rw [show (cloth g).Ω p = z p from rfl]
    rw [e, one_smul]

def tintRaw (g : Tensor) : V 4 → Raw := Gauge.lift false g z (dye g)

def tintPlate (g : Tensor) := liftPlate drum false (cloth g) (dye g)

def juice (g : Tensor) (u : V 4 → Raw) (p : V 4) : Current := current (u p).cof (dye g p)

def ratio (g : Tensor) (p : V 4) : Mat 6 6 :=
  bridgeNick (drum.conormal p) (tintRaw g p) (tintRaw emptyMetric p)

namespace Clear
variable [SheetAPI] [LiftAPI] [WallFrameAPI] (h : Clear T g)
include h

lemma liftable (hp : InBox T p) : LiftAt 3 g z (dye g) p :=
  (show LiftAt ∞ g z (dye g) p from
    ⟨(h.basic hp).cd, smooth_z.cd, (h.tensor hp).cd, (h.basic hp).near_sliced⟩).of_le (by decide)

lemma tintInk (hp : InBox T p) :
    (tintPlate g).Ink drum ∞ (tintRaw g) p (juice g (tintRaw g) p) :=
  ink_lift false h.sheet h.source hp

lemma lifted (hp : InBox T p) : Lifted g z (tintRaw g) p := Gauge.lifted false (h.liftable hp)

lemma valid (hp : InBox T p) : (tintPlate g).Valid drum 1 p :=
  (h.tintInk hp).valid.of_le (by decide)

lemma tracks (hp : InBox T p) (hw : p ∈ drum.wall) :
    Tracks drum (tintPlate g).H p (tintRaw g p) :=
  (h.tintInk hp).tracks hw

lemma ortho (hp : InBox T p) (hw : p ∈ drum.wall) : IsOrtho ((tintPlate g).H p) :=
  ((h.valid hp).nick hw |>.self_of_nhdsWithin hw).ortho

lemma same_tag :
    (tintPlate g).z =ᶠ[𝓝[drum.wall] p] (tintPlate emptyMetric).z := by
  have identity (w : Tensor) : (tintPlate w).z = (fun q =>
      cylMap (Canvas.mark 1 (drum.retract q))) := rfl
  exact EventuallyEq.of_eq ((identity g).trans (identity emptyMetric).symm)

lemma tint (hp : InBox T p) (hw : p ∈ drum.wall) :
    tint ((tintPlate g).z p) ((tintPlate g).H p) =
    tint ((tintPlate emptyMetric).z p) ((tintPlate emptyMetric).H p) := by
  apply tint_eq hw (h.valid hp) (clear_empty.valid hp) (h.tracks hp hw)
    (clear_empty.tracks hp hw) (h.tintInk hp).thread h.same_tag
  have ht : sp p ⬝ᵥ sp (tx 1 0) = 0 := by rw [sp_tx, dotProduct_zero]
  rw [(h.lifted hp).metric, (clear_empty.lifted hp).metric,
    ← bil_tt (g p), ← bil_tt (emptyMetric p),
    h.normal hp hw _ _ ht ht, clear_empty.normal hp hw _ _ ht ht]

lemma bridge (hp : InBox T p) (hw : p ∈ drum.wall) :
    ratio g p = adj ((tintPlate emptyMetric).H p) * (tintPlate g).H p ∧
    IsGauge (ratio g p) ∧ Cartan.factor (ratio g p) = 1 := by
  apply bridgeNick_eq hw (h.valid hp) (clear_empty.valid hp) (h.tracks hp hw)
    (clear_empty.tracks hp hw) (h.tintInk hp).thread (clear_empty.tintInk hp).thread h.same_tag
  filter_upwards [hp.wall, eventually_mem_nhdsWithin] with q hq hw
  exact h.tint hq hw

lemma cd_bridge (hp : InBox T p) (hw : p ∈ drum.wall) :
    ContDiffAt ℝ ∞ (fun s : V 4 × Raw × Raw => bridgeNick s.1 s.2.1 s.2.2)
      (drum.conormal p, tintRaw g p, tintRaw emptyMetric p) :=
  cd_bridgeNick hw (h.valid hp) (clear_empty.valid hp) (h.tracks hp hw)
    (clear_empty.tracks hp hw) (h.tintInk hp).thread (clear_empty.tintInk hp).thread

lemma cd_ratio (hp : InBox T p) (hw : p ∈ drum.wall) :
    ContDiffAt ℝ ∞ (ratio g) p :=
  (h.cd_bridge hp hw).comp p (f := fun x => (drum.conormal x, tintRaw g x,
    tintRaw emptyMetric x)) (drum.contDiff_conormal.contDiffAt.prodMk
    ((h.tintInk hp).reg.self_of_nhds.prodMk (clear_empty.tintInk hp).reg.self_of_nhds))

end Clear

variable [SheetAPI] [LiftAPI] [WallFrameAPI]

lemma inBox_some (hp : p ∈ tube) : InBox (|p 0|+1) p :=
  ⟨lt_add_one _, hp⟩

lemma ratio_empty (hw : p ∈ drum.wall) : ratio emptyMetric p = 1 :=
  let hp := inBox_some (drum.wall_subset_tube hw)
  (clear_empty.bridge hp hw).1.trans (isOrtho_iff_adj.mp (clear_empty.ortho hp hw))

/-! ## Gauge interpolation

Scale the Cayley coordinate by t.
-/

def den (t : ℝ) (A : Mat 6 6) : Mat 6 6 := ((1+t)/2) • 1 + ((1-t)/2) • A

def bend (t : ℝ) (A : Mat 6 6) : Mat 6 6 := 1 + t • ((A - 1) * (den t A)⁻¹)

lemma den_one (t : ℝ) : den t 1 = 1 := by
  rw [den, ← add_smul, show (1+t)/2 + (1-t)/2 = 1 by ring, one_smul]

lemma bend_one (t : ℝ) : bend t 1 = 1 := by
  rw [bend, sub_self, zero_mul, smul_zero, add_zero]

lemma bend_start (A : Mat 6 6) : bend 0 A = 1 := by rw [bend, zero_smul, add_zero]

lemma bend_end (A : Mat 6 6) : bend 1 A = A := by
  norm_num [bend, den]

lemma cd_den : ContDiff ℝ ∞ (Function.uncurry den) :=
  ((((contDiff_const.add contDiff_fst).div_const 2).smul contDiff_const).add
    (((contDiff_const.sub contDiff_fst).div_const 2).smul contDiff_snd))

lemma cd_bend {t A} (hn : (den t A).det ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry bend) (t, A) :=
  contDiffAt_const.add (contDiffAt_id.fst.smul
    ((contDiffAt_id.snd.sub contDiffAt_const).matrix_mul (cd_den.contDiffAt.matrix_inv hn)))

lemma den_gram {A} (ha : IsOrtho A) (t : ℝ) :
    adj (den (-t) A) * den (-t) A = adj (den t A) * den t A := by
  simp only [den, ← sub_eq_add_neg, sub_neg_eq_add, adj_add, adj_smul, adj_one, add_mul,
    mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, isOrtho_iff_adj.mp ha, smul_smul]
  rw [mul_comm ((1-t)/2) ((1+t)/2)]
  abel

lemma bend_eq {t A} (hn : (den t A).det ≠ 0) :
    bend t A = den (-t) A * (den t A)⁻¹ := by
  have e : den (-t) A = den t A + t • (A - 1) := by
    unfold den
    module
  rw [e, add_mul, mat_mul_inv hn, Matrix.smul_mul, bend]

lemma bend_gauge {t A} (hn : (den t A).det ≠ 0) (ha : IsGauge A) (hf : Cartan.factor A = 1) :
    IsGauge (bend t A) ∧ Cartan.factor (bend t A) = 1 := by
  have ho : IsOrtho (bend t A) := by
    rw [isOrtho_iff_adj, bend_eq hn, adj_mul, mul_assoc, ← mul_assoc (adj (den (-t) A)),
      den_gram ha.ortho, mul_assoc (adj (den t A)), mat_mul_inv hn, mul_one,
      ← adj_mul, mat_mul_inv hn, adj_one]
  have e (s : ℝ) : den s A *ᵥ X = X := by
    rw [den, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ha.map_X, hf, inv_one, one_smul, ← add_smul, show (1+s)/2+(1-s)/2=1 by ring, one_smul]
  have hx : bend t A *ᵥ X = X := by
    conv_lhs => rw [bend_eq hn, ← e t, Matrix.mulVec_mulVec, mul_assoc, mat_inv_mul hn,
      mul_one, e]
  have he : bend t A *ᵥ X = (1:ℝ) • X := by rw [hx, one_smul]
  exact ⟨⟨ho, _, he⟩, (Cartan.factor_eq he).trans inv_one⟩

/-! ## Bridge gauge -/

def cut (p : V 4) := Real.smoothTransition (1 - 2 * z p)
def land (p : V 4) := tap (p, 0)
def twist (g : Tensor) (p : V 4) := bend (cut p) (ratio g (land p))

lemma cd_cut : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul cd_z))

lemma twist_high (g : Tensor) (hz : 1/2 < z p) :
    twist g =ᶠ[𝓝 p] fun _ => 1 := by
  filter_upwards [smooth_z.continuousAt.eventually (lt_mem_nhds hz)] with q hq
  have e : cut q = 0 :=
    Real.smoothTransition.zero_of_nonpos (by show 1 - 2*z q ≤ 0; linarith only [hq])
  rw [twist, e, bend_start]

lemma branch (p : V 4) : 1/2 < z p ∨ sp p ≠ 0 := by
  by_cases e : sp p = 0
  · left
    rw [z_eq, e, rad_zero, Real.cos_zero]
    norm_num
  · right; exact e

lemma land_wall (hn : sp p ≠ 0) : land p ∈ drum.wall := tap_wall hn

lemma land_time (p : V 4) : land p 0 = p 0 := tap_time p 0

lemma land_in (ht : |p 0| < T) (hn : sp p ≠ 0) : InBox T (land p) :=
  ⟨by rwa [land_time], drum.wall_subset_tube (land_wall hn)⟩

lemma cd_land (hn : sp p ≠ 0) : ContDiffAt ℝ ∞ land p :=
  (cd_tap hn (t := 0) (by simp)).comp p (contDiffAt_id.prodMk contDiffAt_const)

lemma twist_wall (hw : p ∈ drum.wall) : twist g p = ratio g p := by
  have hz := z_wall (p := p) hw
  have h : χ p ≤ π := by
    rw [show χ p = _ from hw]; exact (half_lt_self Real.pi_pos).le
  rw [twist, cut, hz, mul_zero, sub_zero,
    Real.smoothTransition.one_of_one_le le_rfl, bend_end,
    land, ← hz, tap_z h]

lemma twist_empty : twist emptyMetric = fun _ => 1 := by
  funext p
  rcases branch p with h|h
  · exact (twist_high _ h).eq_of_nhds
  rw [twist, ratio_empty (land_wall h), bend_one]

structure Turns (T : ℝ) (g : Tensor) : Prop extends Clear T g where
  det ⦃p : V 4⦄ : InBox T p → p ∈ drum.wall → ∀ r ∈ Icc (0:ℝ) 1, (den r (ratio g p)).det ≠ 0

lemma turns_empty : Turns T emptyMetric := by
  refine ⟨clear_empty, fun p _ hw r _ => ?_⟩
  rw [ratio_empty hw, den_one, Matrix.det_one]
  exact one_ne_zero

def ink (g : Tensor) : V 4 → Raw := gaugeRaw (tintRaw g) (twist g)

namespace Turns
variable (h : Turns T g)
include h

lemma det_cut (ht : |p 0| < T) (hn : sp p ≠ 0) :
    (den (cut p) (ratio g (land p))).det ≠ 0 :=
  h.det (land_in ht hn) (land_wall hn) _ ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩

lemma cd_twist (ht : |p 0| < T) : ContDiffAt ℝ ∞ (twist g) p := by
  rcases branch p with hn|hn
  · exact contDiffAt_const.congr_of_eventuallyEq (twist_high _ hn)
  exact (cd_bend (h.det_cut ht hn)).comp p (f := fun q => (cut q, ratio g (land q)))
    (cd_cut.contDiffAt.prodMk ((h.cd_ratio (land_in ht hn) (land_wall hn)).comp p (cd_land hn)))

lemma is_twist (ht : |p 0| < T) : IsGauge (twist g p) ∧ Cartan.factor (twist g p) = 1 := by
  rcases branch p with hn|hn
  · rw [(twist_high g hn).eq_of_nhds]
    exact ⟨isGauge_one, factor_one⟩
  · have hb := (h.bridge (land_in ht hn) (land_wall hn)).2
    exact bend_gauge (h.det_cut ht hn) hb.1 hb.2

lemma near_twist (hp : InBox T p) : ∀ᶠ q in 𝓝 p, IsGauge (twist g q) := by
  filter_upwards [(continuous_apply _).abs.continuousAt.eventually
    (gt_mem_nhds hp.time)] with q hq
  exact (h.is_twist hq).1

lemma d_twist (hp : InBox T p) : DifferentiableAt ℝ (twist g) p :=
  (h.cd_twist hp.time).differentiableAt (by decide)

lemma smooth (hp : InBox T p) : Smooth (ink g) p := by
  filter_upwards [(h.tintInk hp).reg, h.near_twist hp,
    (continuous_apply _).abs.continuousAt.eventually (gt_mem_nhds hp.time)] with q hr hg ht
  exact cd_gaugeRaw hr (h.cd_twist ht) hg

lemma metric_ink (hp : InBox T p) : (ink g p).metric = g p := by
  rw [ink, gaugeRaw_metric _ (h.d_twist hp) (h.near_twist hp), (h.is_twist hp.time).2,
    one_pow, one_smul, (h.lifted hp).metric]

lemma scale (hp : InBox T p) : (ink g p).I.Ω = z p := by
  rw [ink, gaugeRaw_I, gaugeI_Ω _ (h.is_twist hp.time).1, (h.is_twist hp.time).2,
    one_mul, (h.lifted hp).scale]

lemma exact_ink [TransformAPI] (hp : InBox T p) :
    Exact (ink g) 1 p (juice g (ink g) p) := by
  have he := (h.tintInk hp).exact_eq
  have hg := he.gauge ((h.tintInk hp).reg.self_of_nhds.differentiableAt (by decide))
    ((h.cd_twist hp.time).of_le (by decide)) (h.near_twist hp)
  rw [juice, ← current_gauge he.det (h.is_twist hp.time).1, (h.is_twist hp.time).2,
    inv_one, one_pow, one_smul, ← gaugeRaw_cof _ (h.d_twist hp) (h.near_twist hp)] at hg
  exact hg

lemma sync (hp : InBox T p) (hw : p ∈ drum.wall) :
    (tintPlate emptyMetric).H p * twist g p = (tintPlate g).H p := by
  have ho := clear_empty.ortho hp hw
  rw [twist_wall hw, (h.bridge hp hw).1, ← mul_assoc, ho.adj_eq,
    mat_mul_inv ho.det_ne, one_mul]

lemma tracks_ink (hp : InBox T p) (hw : p ∈ drum.wall) :
    Gauge.Tracks drum (tintPlate emptyMetric).H p (ink g p) := by
  refine tracks_gaugeRaw hw (h.valid hp) (clear_empty.valid hp) (h.tracks hp hw)
    (h.near_twist hp) (h.d_twist hp) ?_
  filter_upwards [hp.wall, eventually_mem_nhdsWithin] with q hq hw
  exact h.sync hq hw

end Turns

/-- Fixed plate H, marking; variable temporal gauge. -/
def onPlate (a : V 4 → TAlg) : Plate :=
  { tintPlate emptyMetric with a }

def shade : V 4 → Shadow := shadow drum (tintPlate emptyMetric).H

lemma tint_empty_valid (hp : p ∈ tube) :
    (tintPlate emptyMetric).Valid drum ∞ p :=
  (clear_empty.tintInk (inBox_some hp)).valid

lemma onPlate_valid {a} (hp : p ∈ tube) (hr : Smooth a p)
    (hs : p ∈ drum.wall → a p = (shade p).A 0) :
    (onPlate a).Valid drum ∞ p :=
  { tint_empty_valid hp with
    reg := hr
    sync := fun hw => (hs hw).symm }

def knob (g : Tensor) (p : V 4) : TAlg := (ink g p).A 0

lemma pull_zero (p : V 4) (A : Frm TAlg) : pull₁ (drum.tang p) A 0 = A 0 := by
  simp [pull₁, push, sum4, Drum.tang_apply]

lemma Turns.knob_shade (h : Turns T g) (hp : InBox T p) (hw : p ∈ drum.wall) :
    knob g p = (shade p).A 0 :=
  calc
    _ = pull₁ (drum.tang p) (ink g p).A 0 := (pull_zero ..).symm
    _ = pull₁ (drum.tang p) (shade p).A 0 := congrFun (h.tracks_ink hp hw).A 0
    _ = _ := pull_zero ..

lemma cd_knob : ContDiff ℝ ∞ (fun u : Raw => u.A 0) :=
  contDiff_pi.mp contDiff_snd.fst _

lemma Turns.knob_reg (h : Turns T g) (hp : InBox T p) : Smooth (knob g) p :=
  (smooth_of cd_knob).comp (h.smooth hp)

structure Inked (T : ℝ) (g : Tensor) : Prop extends Turns T g where
  thread ⦃p : V 4⦄ : InBox T p → Thread (ink g p).cof 0

variable [TransformAPI]

lemma Inked.writes (h : Inked T g) (hp : InBox T p) :
    (onPlate (knob g)).Ink drum ∞ (ink g) p (juice g (ink g) p) where
  valid := onPlate_valid hp.mem (h.knob_reg hp) (h.knob_shade hp)
  reg := h.smooth hp
  thread := h.thread hp
  exact_eq := h.exact_ink hp
  temporal := rfl
  tracks := h.tracks_ink hp

lemma ink_empty : ink emptyMetric = tintRaw emptyMetric := by
  rw [ink, twist_empty, gaugeRaw_one]

lemma inked_empty : Inked T emptyMetric :=
  ⟨turns_empty, fun _ hp => by rw [ink_empty]; exact (clear_empty.tintInk hp).thread⟩

lemma tube_after (hp : p ∈ tube) {q} (e : sp q = sp p) : q ∈ tube :=
  (congrArg rad e).trans_le hp

lemma wall_after (hp : p ∈ drum.wall) {q} (e : sp q = sp p) : q ∈ drum.wall :=
  (congrArg rad e).trans hp

lemma j_tick {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V 4 → F) (b : ℝ) :
    jetOne f ∘ WC.tick b = jetOne (f ∘ WC.tick b) :=
  funext fun p => Prod.ext rfl (funext fun i => (congrFun (pd_tick f i) p).symm)

lemma dye_empty (hp : p ∈ tube) : dye emptyMetric p = 0 :=
  clear_empty.dye_zero (inBox_some hp) (CoreAPI.Q_empty hp)

lemma ink_empty_static_tick (hp : p ∈ tube) (b : ℝ) :
    ink emptyMetric (WC.tick b p) = ink emptyMetric p := by
  have hp' (r) (hr : r ∈ tube) := inBox_some (tube_after hr (tick_sp b r))
  have hc (r) (hr : r ∈ tube) := (inked_empty.smooth (inBox_some hr)).continuousAt
  let f := triple emptyMetric z (dye emptyMetric)
  obtain ⟨s, -, hs⟩ := lift_slots false
  have hs' (r) (hr : r ∈ tube) : ink emptyMetric r = s (jetThree f r) := by
    rw [ink_empty]
    exact hs (clear_empty.liftable (inBox_some hr))
  refine tendsto_nhds_unique_of_frequently_eq
    ((hc _ (hp' _ hp).mem).comp smooth_tick.continuousAt) (hc _ hp) ?_
  refine (frequently_interior hp).mono fun q hq => ?_
  rw [Function.comp_apply, hs' _ (hp' _ hq.le).mem, hs' _ hq.le]
  apply congrArg
  change (jetOne (jetOne (jetOne f)) ∘ WC.tick b) q = _
  rw [j_tick, j_tick, j_tick]
  apply jetThree_congr
  filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hq)] with r hr
  exact Prod.ext (emptyMetric_eq_of_sp (tick_sp b r)) (Prod.ext (z_tick b r)
    ((dye_empty (hp' _ hr.le).mem).trans (dye_empty hr.le).symm))

lemma ink_empty_static (hp : p ∈ tube) {q} (e : sp q = sp p) :
    ink emptyMetric q = ink emptyMetric p := by
  have i : WC.tick (q 0 - p 0) p = q := by
    rw [← tx_sp (WC.tick _ p), tick_time, tick_sp,
      add_sub_cancel _ _, ← e, tx_sp]
  rw [← i, ink_empty_static_tick hp]

end Scale

/-! ## Comparing lifted trials -/

variable [Canvas.API] [EmptyAPI] [CoreAPI] [SheetAPI] [LiftAPI] [WallFrameAPI] [TransformAPI]
section Comparison

variable {b : Budget} {A T : Hy ℝ} {T₀ : ℝ} {p : Hy (V 4)} {p₀ : V 4}

structure Over (T : Hy ℝ) (T₀ : ℝ) (p : Hy (V 4)) (p₀ : V 4) : Prop where
  box : Ev (InBox T p)
  std : InBox T₀ p₀
  near : Near (𝓝 p₀) p

lemma Over.mem (h : Over T T₀ p p₀) : Ev (p ∈ tube) :=
  h.box.mono fun t => t.mem

lemma Over.replace (h : Over T T₀ p p₀) {q : Hy (V 4)} (hq : Near (𝓝 p₀) q)
    (hm : Ev (q 0 = p 0 ∧ χ q ≤ π / 2)) : Over T T₀ q p₀ := by
  refine ⟨?_, h.std, hq⟩
  filter_upwards [h.box, hm] with i h hm
  exact ⟨by rw [hm.1]; exact h.time, hm.2⟩

lemma Over.land (h : Over T T₀ p p₀) (hn : sp p₀ ≠ 0) : Over T T₀ (land p) (land p₀) := by
  refine ⟨?_, land_in h.std.time hn, h.near.map_nhds (cd_land hn).continuousAt⟩
  filter_upwards [h.box, h.near.ev (continuous_sp.continuousAt.eventually_ne hn)] with i h hn
    using land_in h.time hn

/-- Compare two trials to each other at the given rate, with common
standard trial along these points. -/
structure Weave (b : Budget) (A T : Hy ℝ) (T₀ : ℝ) (g g' : Hy Tensor) (g₀ : Tensor) : Prop where
  clear₁ : Ev (Clear T g)
  clear₂ : Ev (Clear T g')
  std : Inked T₀ g₀
  metric {x : Hy (V 4)} {x₀} : Over T T₀ x x₀ → Couple b A g g' g₀ x x₀
  stain {x : Hy (V 4)} {x₀} : Over T T₀ x x₀ → Couple b A (dye g) (dye g') (dye g₀) x x₀

variable {g g' : Hy Tensor} {g₀ : Tensor}

lemma dye_diff (hl : Ev (Clear T g)) (hr : Ev (Clear T g'))
    (hs : Clear T₀ g₀)
    (hc : ∀ {x : Hy (V 4)} {x₀}, Over T T₀ x x₀ → Couple b A g g' g₀ x x₀)
    (hp : Over T T₀ p p₀) : AllJetAt b A (dye g - dye g') p := by
  have hm := hs.metric hp.std
  have he : AllJetAt b A (WC.peel 4 (Q g - Q g')) p := by
    rcases (show χ p₀ ≤ _ from hp.std.mem).lt_or_eq with h|h
    · exact all_peel_away hp.near (z_pos h).ne' ((hc hp).Q hm.det).cost
    · refine all_peel_collar hp.near h hp.mem fun q hq eq => ?_
      have ho := hp.replace hq eq
      refine ⟨?_, ((hc ho).Q hm.det).cost⟩
      filter_upwards [hl, hr, ho.box] with i hl hr hb
        using (hl.thick hb _).sub (hr.thick hb _)
  apply he.congr
  filter_upwards [hl, hr, hp.box] with i hl hr hb
    using ((hl.thick hb _).peel_sub (hr.thick hb _)).symm

/-- Single changing trial. This applies in particular to ordinary
continuity, by taking a standard trial as the second one. -/
lemma weave_std (ha : A ≺[b] 1)
    (hl : Ev (Clear T g)) (hr : Ev (Clear T g₀)) (hs : Inked T₀ g₀)
    (he : ∀ {x : Hy (V 4)} {x₀}, Over T T₀ x x₀ → AllJetAt b A (g - g₀) x) :
    Weave b A T T₀ g g₀ g₀ := by
  have hm : ∀ {x : Hy (V 4)} {x₀}, Over T T₀ x x₀ → Couple b A g g₀ g₀ x x₀ :=
    fun hx => Couple.of_sub hx.near (hs.basic hx.std).cd ha (he hx)
  refine ⟨hl, hr, hs, hm, fun hx => .of_sub hx.near (hs.tensor hx.std).cd ha ?_⟩
  exact dye_diff hl hr hs.toClear hm hx

/-- Comparing two trials using their common standard limit. -/
lemma Weave.pair {c B}
    (hl : Weave c B T T₀ g g₀ g₀) (hr : Weave c B T T₀ g' g₀ g₀)
    (he : ∀ {x : Hy (V 4)} {x₀}, Over T T₀ x x₀ → AllJetAt b A (g - g') x) :
    Weave b A T T₀ g g' g₀ := by
  have hm : ∀ {x : Hy (V 4)} {x₀}, Over T T₀ x x₀ → Couple b A g g' g₀ x x₀ :=
    fun hx => ⟨(hl.metric hx).left, (hr.metric hx).left, he hx⟩
  refine ⟨hl.clear₁, hr.clear₁, hl.std, hm,
    fun hx => ⟨(hl.stain hx).left, (hr.stain hx).left, ?_⟩⟩
  exact dye_diff hl.clear₁ hr.clear₁ hl.std.toClear hm hx

omit [Canvas.API] [EmptyAPI] [CoreAPI] [SheetAPI] [LiftAPI] [WallFrameAPI] [TransformAPI] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Couple.gaugeJet
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f v : Hy (V 4 → F)} {f₀ : V 4 → F}
    (h : Couple b A f v f₀ p p₀) : Couple b A (jetOne f) (jetOne v) (jetOne f₀) p p₀ :=
  h.prodMk (.pi h.left.point (fun i => h.pd i))

lemma clear_realize (s : JetThree Triple → Raw)
    (he : ∀ ⦃g Ω d q⦄, LiftAt 3 g Ω d q →
      Gauge.lift false g Ω d q = s (jetThree (triple g Ω d) q))
    (h : Clear T₀ g₀) (hp : InBox T₀ p₀) :
    (fun q => s (jetThree (triple g₀ z (dye g₀)) q)) =ᶠ[𝓝 p₀] tintRaw g₀ :=
  ((h.liftable hp).eventually (by decide)).mono fun _ h => (he h).symm

namespace Weave
open Ultra.Extensions
variable (h : Weave b A T T₀ g g' g₀)
include h

lemma raw (hp : Over T T₀ p p₀) :
    Couple b A (tintRaw g) (tintRaw g') (tintRaw g₀) p p₀ := by
  obtain ⟨s, hs, he⟩ := lift_slots false
  have ht : Couple b A (triple g z (dye g)) (triple g' z (dye g'))
      (triple g₀ z (dye g₀)) p p₀ :=
    (h.metric hp).prodMk ((Couple.standard hp.near smooth_z.cd).prodMk (h.stain hp))
  refine (ht.gaugeJet.gaugeJet.gaugeJet.post (hs _ (h.std.basic hp.std).sliced)).congr
    ?_ ?_ (clear_realize s he h.std.toClear hp.std)
  · filter_upwards [h.clear₁, hp.box] with i h hp using clear_realize s he h hp
  · filter_upwards [h.clear₂, hp.box] with i h hp using clear_realize s he h hp

protected lemma ratio (hp : Over T T₀ p p₀) (hw : p₀ ∈ drum.wall) :
    Couple b A (ratio g) (ratio g') (ratio g₀) p p₀ :=
  ((Couple.standard hp.near drum.contDiff_conormal.contDiffAt).prodMk
    ((h.raw hp).prodMk (.standard hp.near
      (clear_empty.tintInk hp.std).reg.self_of_nhds))).post (h.std.cd_bridge hp.std hw)

protected lemma twist (hp : Over T T₀ p p₀) :
    Couple b A (twist g) (twist g') (twist g₀) p p₀ := by
  rcases branch p₀ with hz|hn
  · have e := hp.near.ev (smooth_z.continuousAt.eventually (lt_mem_nhds hz))
    exact (Couple.standard hp.near contDiffAt_const).congr
      (e.mono fun ht => (twist_high _ ht).symm) (e.mono fun ht => (twist_high _ ht).symm)
      (twist_high _ hz).symm
  · have hr := (h.ratio (hp.land hn) (land_wall hn)).pre
      (.standard hp.near (cd_land hn))
    exact ((Couple.standard hp.near cd_cut.contDiffAt).prodMk hr).post
      (cd_bend (h.std.det_cut hp.std.time hn))

def throughGauge (s : JetOne (Mat 6 6) × Raw) := gaugeRawAt s.1.1 s.1.2 s.2

protected lemma ink (hp : Over T T₀ p p₀) :
    Couple b A (ink g) (ink g') (ink g₀) p p₀ :=
  ((h.twist hp).gaugeJet.prodMk (h.raw hp)).post (v := throughGauge)
    (cd_gaugeRawAt contDiffAt_id.fst.fst (h.std.is_twist hp.std.time).1
      contDiffAt_id.fst.snd contDiffAt_id.snd)

protected lemma knob (hp : Over T T₀ p p₀) :
    Couple b A (knob g) (knob g') (knob g₀) p p₀ :=
  (h.ink hp).post cd_knob.contDiffAt

lemma inked (hw : ∀ q : Hy (V 4), Ev (InBox T q) → ∃ q₀, Over T T₀ q q₀) :
    Ev (Inked T g) := by
  have ht : Ev (∀ q : V 4, InBox T q → Thread (ink g q).cof 0) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    obtain ⟨q₀, ho⟩ := hw q hq
    exact Robust.thread ⟨_, h.std.thread ho.std, (h.ink ho).left.near.map_nhds
      ((cd_rawcof (k := ∞) contDiffAt_id).continuousAt)⟩
  have hd : Ev (∀ q : V 4, InBox T q → q ∈ drum.wall →
      ∀ r ∈ Icc (0:ℝ) 1, (den r (ratio g q)).det ≠ 0) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ev_imp.mpr fun hw' =>
      ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
    obtain ⟨q₀, ho⟩ := hw q hq
    have he := ho.near.closed drum.isClosed_wall hw'
    obtain ⟨r₀, hr₀, hn⟩ := isCompact_Icc.exists_near hr
    exact (hn.prodMk (h.ratio ho he).left.near).ev
      (cd_den.continuous.matrix_det.continuousAt.eventually_ne (h.std.det ho.std he r₀ hr₀))
  filter_upwards [h.clear₁, ht, hd] with i hc ht hd
    using ⟨⟨hc, hd⟩, ht⟩

end Weave

end Comparison

/-! ## PEC reading of the ink -/

variable [StateAPI] [PlateAPI] [InkAPI] [InitialAPI]

def tape (g : Tensor) : Stream := writeState (ink g)

/-- Unforced PEC residual of the trial. -/
def noise (g : Tensor) : Stream := nominal (knob g) (tape g)

def blot (g : Tensor) : V 4 → Current := juice g (ink g)

section
variable {p : V 4} {T : ℝ} {g : Tensor}

lemma tape_legs : legsField (knob g) (tape g) p = (ink g p).cof :=
  stateOf_spatial_cof _

lemma smooth_nominal {v : Stream} {a : V 4 → TAlg}
    (ha : Smooth a p) (hv : Smooth v p) (ht : Thread (legsField a v p) 0) :
    Smooth (nominal a v) p := by
  have hc : ContinuousAt (legsField a v) p :=
    Sweep.cd_coframe.contDiffAt.comp p (hv.cd.prodMk ha.cd) |>.continuousAt
  filter_upwards [ha, hv, hc.matrix_det.eventually_ne ht.det] with q ha hv hd
  exact Problem.cd_resid hv ha contDiffAt_const hd

lemma tape_write (g : Tensor) :
    noise g = ((onPlate (knob g)).problem drum).resid (writeState (ink g)) := rfl

lemma cd_pair_current (m s : Mat 4 4) (hm : m.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => current x.1 x.2) (m, s) :=
  cd_current (x := (m,s)) contDiffAt_id.fst hm contDiffAt_id.snd

lemma flat_current {m s : Tensor} (hm : ContDiffAt ℝ ∞ m p) (h : (m p).det ≠ 0)
    (hs : FlatAt s p) : FlatAt (fun y => current (m y) (s y)) p := by
  have e := (Agree.refl hm).prodMk hs.agree
  refine (e.post (i := Function.uncurry current) (cd_pair_current (m p) (s p) h)).flat_left ?_
  exact FlatAt.zero.congr (Eventually.of_forall fun y => (current_zero _).symm)

namespace Inked
variable (h : Inked T g)
include h

lemma tape_reg (hp : InBox T p) : Smooth (tape g) p :=
  reg_writeState (h.smooth hp) (h.thread hp).toTimeFrame

lemma tape_thread (hp : InBox T p) : Thread (legsField (knob g) (tape g) p) 0 := by
  rw [tape_legs]
  exact h.thread hp

lemma noise_reg (hp : InBox T p) : Smooth (noise g) p :=
  smooth_nominal (h.knob_reg hp) (h.tape_reg hp) (h.tape_thread hp)

lemma read (hp : InBox T p) : readout (knob g) (tape g) p = g p := by
  change pull (eta 4) (legsField (knob g) (tape g) p) = _
  rw [tape_legs]
  exact h.metric_ink hp

lemma trace (hp : InBox T p) (hw : p ∈ drum.wall) :
    traceGap drum (sp p) (shade p) (tape g p) = 0 :=
  ink_gap (B := onPlate (knob g)) (k := ∞) (u := ink g) (by decide) hw
    (hp.wall.mono fun _ hq => ⟨_, h.writes hq⟩)

lemma cd_blot (hp : InBox T p) : ContDiffAt ℝ ∞ (blot g) p :=
  cd_current (cd_rawcof (h.smooth hp).cd) (h.thread hp).det (h.tensor hp).cd

lemma flat_noise (hp : InBox T p) (hd : FlatAt (dye g) p) : FlatAt (noise g) p := by
  rw [tape_write]
  refine flat_ink hp.mem (Y := blot g) (hp.hood.mono fun _ hq => h.writes hq) ?_
  exact flat_current (cd_rawcof (h.smooth hp).cd) (h.thread hp).det hd

lemma wall_noise (hp : InBox T p) (hw : p ∈ drum.wall) : FlatAt (noise g) p :=
  h.flat_noise hp ⟨(h.tensor hp).cd, fun k =>
    ((h.thick_dye hp (k+1)).order (z_wall hw)).jnorm_eq k.lt_succ_self⟩

lemma quiet (hp : InBox T p) (he : ∀ᶠ q in 𝓝[tube] p, Q g q = 0) :
    noise g p = 0 :=
  (h.flat_noise hp (.of_zero_rel drum.uniqueDiffOn_tube hp.mem (h.tensor hp).cd
    ((hp.hood.and he).mono fun _ hq => h.dye_zero hq.1 hq.2))).val

lemma blot_zero (hp : InBox T p) (hs : OnShell g p) : blot g p 0 = 0 := by
  apply (current_zero_iff (h.thread hp).toTimeFrame _).mpr
  change dye g p *ᵥ sliceNormal (ink g p).metric = 0
  rw [h.dye_formula hp, h.metric_ink hp, sliceNormal, Matrix.smul_mulVec, Matrix.mulVec_smul,
    hs, smul_zero, smul_zero]

lemma initial (P : Problem) (hc : P.c = 1) {x} (hp : InBox T (tx 0 x)) (hs : OnShell g (tx 0 x)) :
    P.Initial (tape g ∘ tx 0) 1 x :=
  initial_writeState (h.exact_ink hp) (h.thread hp).toTimeFrame (h.blot_zero hp hs)
    (h.smooth hp).diff hc

end Inked

end

section

variable {b : Budget} {A T : Hy ℝ} {p : Hy (V 4)} {p₀ : V 4}
variable {g g' : Hy Tensor} {u₀ : V 4 → Raw}

lemma all_blot_vs_zero (ha : A ≺[b] 1)
    (hm : MatchJet (ink g) u₀ p p₀) (ht : TimeFrame (u₀ p₀).cof)
    (hd : AllJetAt b A (dye g) p) :
    Couple b A (blot g) 0 0 p p₀ := by
  have he : Couple b A (ink g) (ink g) u₀ p p₀ := .same hm
  have hc : Couple b A (dye g) 0 0 p p₀ :=
    .of_sub hm.point contDiffAt_const ha (by simp only [sub_zero]; exact hd)
  have hl := ((he.post (v := Raw.cof) (cd_rawcof contDiffAt_id)).prodMk hc).post
    (v := Function.uncurry current) (cd_pair_current _ _ ht.det)
  exact hl.congr (.of_forall .rfl) (.of_forall (.of_forall fun _ => current_zero _))
    (.of_forall fun _ => current_zero _)

lemma jet_zeroCurrent : jetOne (0 : V 4 → Current) = 0 :=
  funext fun _ => Prod.ext rfl (funext fun _ => pd_zero)

lemma all_noise (ha : A ≺[b] 1)
    (h : Ev (Inked T g)) (hp : Ev (InBox T p))
    (hm : MatchJet (ink g) u₀ p p₀) (ht : TimeFrame (u₀ p₀).cof)
    (hd : AllJetAt b A (dye g) p) :
    AllJetAt b A (noise g) p := by
  obtain ⟨f, hs, hf⟩ := resid_ink
  have he : Couple b A (ink g) (ink g) u₀ p p₀ := .same hm
  have hc := (all_blot_vs_zero ha hm ht hd).gaugeJet
  simp only [jet_zeroCurrent] at hc
  have ht' := (hs (jetOne u₀ p₀) ht).1 0
  refine all_on drum.uniqueDiffOn_tube (hp.mono fun h => h.mem) ?_
    ((he.gaugeJet.prodMk hc).post ht').cost ?_
  · filter_upwards [h, hp] with i h hp using h.noise_reg hp
  filter_upwards [h, hp] with i h hp
  filter_upwards [hp.hood] with q hq
  rw [Pi.sub_apply, Pi.zero_apply, (hs _ (h.thread hq).toTimeFrame).2, sub_zero]
  rw [tape_write]
  exact hf hq.mem (Y := blot _) (hq.hood.mono fun _ hr => (h.writes hr).of_le (by decide))
    ((h.cd_blot hq).differentiableAt (by decide))

lemma Weave.tape {T₀ g₀} (h : Weave b A T T₀ g g' g₀) (hp : Over T T₀ p p₀) :
    Couple b A (tape g) (tape g') (tape g₀) p p₀ := by
  have ht := (h.std.thread hp.std).toTimeFrame
  rw [← stateOf_spatial_cof] at ht
  exact ((h.ink hp).post rawSpCL.contDiff.contDiffAt).post (cd_stateOf ∞ ht)

end

/-! ## Tractor equation in time

We will clamp the trial in time before evolution on a longer slab.
On the clamped parts the unforced residual need not have the properties
above, but we want to preserve the homogeneous tractor equation in time.
Here we provide an algebraic device to do that while keeping the
temporal connection close to that of the empty model.
-/

def needleCL : State →L[ℝ] V 6 :=
  Tcr.vecCL.comp ((ContinuousLinearMap.fst ℝ Tcr _).comp (ContinuousLinearMap.fst ℝ _ _))

def needle (v : Stream) : V 4 → V 6 := needleCL ∘ v

def caliper (a : TAlg) (i : V 6) : TAlg :=
  TAlg.ofMat (Cartan.wedge i (a.mat *ᵥ i))

lemma cd_caliper : ContDiff ℝ ∞ (Function.uncurry caliper) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact TAlg.cd_ofMat (cd_wedge contDiffAt_id.snd
    ((TAlg.cd_mat contDiffAt_id.fst).matrix_mulVec contDiffAt_id.snd))

lemma caliper_eq (a : TAlg) (i : V 6) (hi : pair i i = 1) :
    (caliper a i).mat *ᵥ i = -(a.mat *ᵥ i) := by
  rw [caliper, TAlg.mat_ofMat (skew_wedge ..), wedge_mulVec, hi, one_smul,
    a.skew_mat.pair_self_left, zero_smul, zero_sub]

lemma caliper_zero (a : TAlg) (i : V 6) (h : a.mat *ᵥ i = 0) :
    caliper a i = 0 := by
  apply TAlg.mat_injective
  rw [caliper, TAlg.mat_ofMat (skew_wedge ..), TAlg.mat_zero, h]
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [wedge_mulVec, pair_zero_left, smul_zero, zero_smul, sub_self, Matrix.zero_mulVec]

def brake (g : Tensor) : V 4 → TAlg :=
  Function.uncurry caliper ∘ fun p => (knob g p, needle (tape g) p)

variable {p q : V 4} {g : Tensor} {T : ℝ}

lemma der_time {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → F} {t : ℝ} {x : V 3} (hf : DifferentiableAt ℝ f (tx t x)) :
    HasDerivAt (fun s => f (tx s x)) (pd 0 f (tx t x)) t := by
  rw [pd, show (Pi.single 0 1 : V 4) = tx 1 0 by funext i; fin_cases i <;> rfl]
  exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id _).tx (hasDerivAt_const _ _))

lemma needle_diff {v : Stream} (hv : Smooth v p) : DifferentiableAt ℝ (needle v) p :=
  needleCL.differentiableAt.comp p hv.diff

lemma needle_nominal {v : Stream} (hv : Smooth v p) (a) :
    needleCL (nominal a v p) = pd 0 (needle v) p + (a p).mat *ᵥ needle v p := by
  have hd : pd 0 (needle v) p = needleCL (pd 0 v p) :=
    pd_clm_comp _ hv.diff
  rw [hd]
  rw [nominal, Problem.resid]
  change needleCL (_ - 0) = _ + (a p).mat *ᵥ (v p).I.vec
  rw [sub_zero, map_add, TAlg.mulVec_vec]
  congr 1
  change needleCL (slowParts 1 v p 0) = _
  rw [slowParts, show slow 1 0 = 1 from rfl, one_smul]
  rfl

lemma Inked.spin (h : Inked T g) (hp : InBox T p) :
    pd 0 (needle (tape g)) p + (knob g p).mat *ᵥ needle (tape g) p = 0 :=
  congrFun ((h.exact_ink hp).parallel (h.smooth hp).diff) 0

lemma Inked.brake_eq (h : Inked T g) (hp : InBox T p) :
    (brake g p).mat *ᵥ needle (tape g) p = -((knob g p).mat *ᵥ needle (tape g) p) :=
  caliper_eq _ _ (h.exact_ink hp).pair_self

lemma Inked.brake_reg (h : Inked T g) (hp : InBox T p) : Smooth (brake g) p :=
  (smooth_of cd_caliper).comp ((h.knob_reg hp).prodMk
    ((smooth_of needleCL.contDiff).comp (h.tape_reg hp)))

/-! ## More properties at the empty trial -/

lemma tape_static (hp : p ∈ tube) (e : sp q = sp p) :
    tape emptyMetric q = tape emptyMetric p := by
  simp only [tape, writeState, ink_empty_static hp e]

lemma knob_static (hp : p ∈ tube) (e : sp q = sp p) :
    knob emptyMetric q = knob emptyMetric p := by
  simp only [knob, ink_empty_static hp e]

lemma noise_empty (hp : p ∈ tube) : noise emptyMetric p = 0 :=
  inked_empty.quiet (inBox_some hp)
    (eventually_mem_nhdsWithin.mono fun _ h => CoreAPI.Q_empty h)

lemma brake_empty (hp : p ∈ tube) : brake emptyMetric p = 0 := by
  have hs := inked_empty.spin (inBox_some hp)
  have hd : pd 0 (needle (tape emptyMetric)) p = 0 := by
    have hf : DifferentiableAt ℝ (needle (tape emptyMetric)) (tx (p 0) (sp p)) := by
      rw [tx_sp]
      exact needle_diff (inked_empty.tape_reg (inBox_some hp))
    have e := der_time hf
    rw [tx_sp] at e
    exact e.unique ((hasDerivAt_const _ (needle (tape emptyMetric) p)).congr_of_eventuallyEq
      (.of_forall fun _ => congrArg needleCL (tape_static hp (sp_tx ..))))
  rw [hd, zero_add] at hs
  exact caliper_zero _ _ hs

lemma shade_time (hp : p ∈ drum.wall) : (shade p).A 0 = knob emptyMetric p :=
  (inked_empty.knob_shade (inBox_some (drum.wall_subset_tube hp)) hp).symm

lemma Inked.needle_shade (h : Inked T g) (hp : InBox T p) (hw : p ∈ drum.wall) :
    needle (tape g) p = (shade p).I.vec :=
  congrArg Tcr.vec (h.tracks_ink hp hw).I

lemma Inked.brake_wall (h : Inked T g) (hp : InBox T p) (hw : p ∈ drum.wall) :
    brake g p = 0 := by
  rw [← brake_empty hp.mem]
  simp only [brake, Function.comp_apply, h.knob_shade hp hw, shade_time hw,
    h.needle_shade hp hw, inked_empty.needle_shade hp hw]

lemma Weave.brake {b A} {t : Hy ℝ} {v w : Hy Tensor} {r : Hy (V 4)}
    (h : Weave b A t T v w g) (hr : Over t T r p) :
    Couple b A (brake v) (brake w) (brake g) r p :=
  ((h.knob hr).prodMk ((h.tape hr).post needleCL.contDiff.contDiffAt)).post
    cd_caliper.contDiffAt

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC
