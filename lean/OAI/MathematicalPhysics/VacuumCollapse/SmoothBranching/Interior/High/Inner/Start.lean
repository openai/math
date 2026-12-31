module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed

/-!
# Limiting setup for high frequency suppression

`Lab` contains parameters on which the energy level threshold
can depend. In a `Scene`, we also have a rate `S` and the limiting
setup of a window. We aim, in each lab, for a rate large enough
to make suppression hold in any such scene.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped FastInstances.Normed

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow

open Ultra

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "Mat4" => Mat 4 4

/-! ## Reduction -/

class Lab where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [fin : FiniteDimensional ℝ E]
  l : Bounds
  hl : l.Good

attribute [instance_reducible] Lab.group Lab.space
attribute [scoped instance] Lab.group Lab.space Lab.fin
export Lab (E l hl)

section
variable [Lab]

class Scene where
  S : ℝ
  hS : 0 < S
  q : Params
  hq : q.Good l
  level : 110 ≤ q.m
  high : 32 * (S+1) ≤ q.m * l.κ
  w : Hy (Window E)
  hw : Ev (w.Good q l)
  huge : Huge 0 w.h⁻¹
  data : Ev (w.TypeCase q UIdx.index) ∨ Ev (w.RoughCase q UIdx.index)

export Scene (S hS q hq w hw)

def Goal [Scene] : Prop :=
  (∀ n : ℕ, Ev (w.Descends q n)) ∧
    (Ev (w.RoughCase q UIdx.index) →
      Ev (sob (w.target q) q.m w.u ≤ w.h ^ q.A))

def HasRate : Prop :=
  ∃ s > 0, ∀ [Scene], S = s → Goal

private def Sufficient (w : Window E) (q : Params) (n N : ℕ) : Prop :=
  (w.TypeCase q N → w.Descends q n) ∧
    (w.RoughCase q N → sob (w.target q) q.m w.u ≤ w.h ^ q.A)

private theorem HasRate.apply (hr : HasRate) :
    ∃ m₀ : ℕ, ∀ q : Params, q.Good l → m₀ ≤ q.m → ∀ n : ℕ,
    ∃ N : ℕ, ∃ δ > 0, ∀ w : Window E, w.h < δ → w.Good q l →
      Sufficient w q n N := by
  obtain ⟨s, hs, hs'⟩ := hr
  obtain ⟨m, hm⟩ := exists_nat_gt (32 * (s+1) / l.κ)
  refine ⟨max 110 m, fun q hq hm₀ n => ?_⟩
  obtain ⟨hm₁, hm₂⟩ := max_le_iff.mp hm₀
  have high := (div_le_iff₀ hl.κ).mp (hm.le.trans (Nat.cast_le.mpr hm₂))
  by_contra! hn
  have h : Ev (∃ w : Window E, w.h < ((UIdx.index : ℝ) + 1)⁻¹ ∧
      w.Good q l ∧ ¬ Sufficient w q n UIdx.index) :=
    .of_forall (hn _ _ (by positivity))
  obtain ⟨w, hw⟩ := ev_exists.mp h
  have huge : Huge 0 w.h⁻¹ := by
    intro x hx
    obtain ⟨a, ha⟩ := std_zero_iff.mp hx
    obtain ⟨j, hj⟩ := exists_nat_gt a
    filter_upwards [ha, ev_index j, hw] with i ha hj' hw
    rw [ha]
    calc
      a < UIdx.index + (1:ℝ) :=
        (hj.trans_le (Nat.cast_le.mpr hj')).trans (lt_add_one _)
      _ < w.h⁻¹ := (lt_inv_comm₀ (by positivity) hw.2.1.h.1).mpr hw.1
  have bad : ¬ Ev (Sufficient w q n UIdx.index) :=
    ev_not.mp hw.right.right
  unfold Sufficient at bad
  rw [ev_and, ev_imp, ev_imp] at bad
  have data : Ev (w.TypeCase q UIdx.index) ∨ Ev (w.RoughCase q UIdx.index) := by
    by_contra! he
    exact bad ⟨fun h => (he.1 h).elim, fun h => (he.2 h).elim⟩
  have good := @hs'
    ⟨s, hs, q, hq, hm₁, high, w, hw.right.left, huge, data⟩ rfl
  exact bad ⟨fun _ => good.1 n, good.2⟩

end

theorem reduction (h : ∀ [Lab], HasRate) : Theory where
  suppression E _ _ _ l hl := by
    let : Lab := { E := E, l := l, hl := hl }
    exact h.apply

/-! ## Scales -/

section
variable [Lab] [Scene]

abbrev h : Hy ℝ := w.h
def L : Hy ℝ := logTime h
abbrev b : Budget := .subpow 0 h⁻¹

theorem hp : Ev (0 < h) := hw.mono fun hi => hi.h.1
theorem hlt : Ev (h < 1) := hw.mono fun hi => hi.h.2

theorem hpow_lt {r s : ℝ} (hrs : r < s) : h ^ s ≺[b] h ^ r := by
  have hi := (Scene.huge.rpow_lt_rpow (.const (-s)) (.const (-r))).mpr
    (.of_forall (neg_lt_neg hrs))
  have he (a : ℝ) : Ev (h⁻¹ ^ (-a) = h ^ a) :=
    hp.mono fun hi => Real.inv_rpow hi.le _ |>.trans (by rw [Real.rpow_neg hi.le, inv_inv])
  ugrow [hi, he s, he r]

theorem hpow (r : Hy ℝ) : Ev (0 < h ^ r) := hp.mono fun hi => Real.rpow_pos_of_pos hi _

theorem hsmall {r : ℝ} (hr : 0 < r) : h ^ r ≺[b] 1 := by
  simpa only [Real.rpow_zero] using hpow_lt hr

theorem small_h : h ≺[b] 1 := by
  simpa only [Real.rpow_one] using hsmall one_pos

theorem Lhuge : Huge 0 L := Scene.huge.log
theorem Lp : Ev (0 < L) := Lhuge.pos
theorem Lbig : 1 ≺ L := Lhuge.one_strict.strict
theorem Lsub : L ≲[b] 1 := Scene.huge.log_subpow

theorem hpow_log (r : Hy ℝ) : Ev (h ^ r = Real.exp (-r*L)) := by
  unfold L logTime
  filter_upwards [hp] with i hi
  rw [Real.log_inv, neg_mul_neg, Real.rpow_def_of_pos hi, mul_comm]

theorem index_small (r : ℝ) : h ^ UIdx.index ≲[b] h ^ r := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine .of_le (hp.mono fun hi => pow_nonneg hi.le _) ?_
  filter_upwards [hp, hlt, ev_index n] with i hi hi' hin
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hi hi'.le (hn.le.trans (Nat.cast_le.mpr hin))

/-! ## Subcylinders

`core`: cylinder inset by the indicated number of collars;
`halo`: target outset by that many collars.
-/

def pad : ℝ := min (min q.d (q.r₁-q.r)) (q.R-q.r₁) / 100

theorem pad_pos : 0 < pad :=
  div_pos (lt_min (lt_min hq.d (sub_pos.mpr hq.r₁))
    (sub_pos.mpr hq.R)) (by norm_num)

theorem pad_time : 100 * pad ≤ q.d := by
  unfold pad
  rarith [(min_le_left _ (q.R-q.r₁)).trans (min_le_left q.d (q.r₁-q.r))]

theorem pad_r : 100 * pad ≤ q.r₁ - q.r := by
  unfold pad
  rarith [(min_le_left _ (q.R-q.r₁)).trans (min_le_right q.d (q.r₁-q.r))]

theorem pad_R : 100 * pad ≤ q.R - q.r₁ := by
  unfold pad
  rarith [min_le_right (min q.d (q.r₁-q.r)) (q.R-q.r₁)]

theorem D_pos : 0 < q.D := by
  have hp : 0 < 100 / l.κ := div_pos (by norm_num) hl.κ
  rarith [hq.D, hq.A, hq.P₀, hq.C, hp]

theorem long : Ev (4*q.d ≤ w.t - w.s) := by
  filter_upwards [hw, Lhuge.const_lt (4*q.d / q.D)] with i hi hL
  exact ((div_lt_iff₀' D_pos).mp hL).le.trans hi.length.1

section
variable [UIdx]

def core (j : ℝ) : Set X :=
  cyl (q.R-j*pad) (w.s+j*pad) (w.t-j*pad)

def halo (j : ℝ) : Set X :=
  cyl (q.r+j*pad) (w.t-2*q.d-j*pad) (w.t-q.d+j*pad)

theorem core_zero : core 0 = w.full q := by
  simp [core, Window.full]

theorem halo_zero : halo 0 = w.target q := by
  simp [halo, Window.target]

omit [Lab] [Scene] [UIdx] in
theorem time_lip (x y : X) : |x 0 - y 0| ≤ dist x y := by
  rw [dist_eq_norm]
  exact norm_le_pi_norm (x-y) 0

omit [Lab] [Scene] [UIdx] in
theorem rad_lip (x y : X) :
    rad (sp x) - rad (sp y) ≤ 2*dist x y := by
  refine (rad_sub_rad_le ..).trans ((rad_le _).trans ?_)
  rw [← dist_eq_norm]
  exact mul_le_mul ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num)) (dist_sp_le ..) dist_nonneg (by norm_num)

theorem core_near {i j : ℝ} {x y : X} (hx : x ∈ core j)
    (hd : dist y x ≤ (j-i)*pad/2) : y ∈ core i := by
  refine ⟨?_, ?_, ?_⟩
  · rarith [hx.1, hd, rad_lip y x]
  · rarith [hx.2.1, hd, (abs_le.mp (time_lip y x)).1, dist_nonneg (x:=y) (y:=x)]
  · rarith [hx.2.2, hd, (abs_le.mp (time_lip y x)).2, dist_nonneg (x:=y) (y:=x)]

theorem core_mono {i j : ℝ} (hij : i ≤ j) : core j ⊆ core i :=
  fun _ hx => core_near hx (by rw [dist_self]; rarith [hij * pad_pos])

theorem core_sub {j : ℝ} (hj : 0 ≤ j) : core j ⊆ w.full q := by
  rw [← core_zero]
  exact core_mono hj

theorem halo_near {i j : ℝ} {x y : X} (hx : x ∈ halo i)
    (hd : dist y x ≤ (j-i)*pad/2) : y ∈ halo j := by
  refine ⟨?_, ?_, ?_⟩
  · rarith [hx.1, hd, rad_lip y x]
  · rarith [hx.2.1, hd, (abs_le.mp (time_lip y x)).1, dist_nonneg (x:=y) (y:=x)]
  · rarith [hx.2.2, hd, (abs_le.mp (time_lip y x)).2, dist_nonneg (x:=y) (y:=x)]

theorem halo_mono {i j : ℝ} (hij : i ≤ j) : halo i ⊆ halo j :=
  fun _ hx => halo_near hx (by rw [dist_self]; rarith [hij * pad_pos])

end

theorem halo_core : Ev (halo 10 ⊆ core 10) := by
  filter_upwards [long] with i hi x hx
  refine ⟨?_, ?_, ?_⟩
  · rarith [hx.1, pad_r, pad_R, pad_pos]
  · rarith [hx.2.1, hi, pad_time, hq.d]
  · rarith [hx.2.2, pad_time, hq.d]

end

/-! ## Positive smoothing and masks -/

namespace Mol

open scoped Convolution Topology
open Metric ContinuousLinearMap

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G]

section

variable {H F : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B : H →L[ℝ] ℝ →L[ℝ] F)
  {φ : G → H} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
include hc hφ

private lemma conv_bound :
    ∃ C : ℝ, ∀ (f : G → ℝ) (M : ℝ), (∀ x, ‖f x‖ ≤ M) →
      ∀ x, ‖(φ ⋆[B, Measure.addHaar] f) x‖ ≤ C*M := by
  refine ⟨∫ y, ‖B‖ * ‖φ y‖ ∂Measure.addHaar, fun f M hM x => ?_⟩
  rw [convolution_def, ← integral_mul_const]
  have hi : Integrable φ Measure.addHaar :=
    hφ.continuous.integrable_of_hasCompactSupport hc
  refine norm_integral_le_of_norm_le ((hi.norm.const_mul _).mul_const _)
    (.of_forall fun y => (B.le_opNorm₂ ..).trans ?_)
  exact mul_le_mul_of_nonneg_left (hM _) (by positivity)

private lemma conv_jet (k : ℕ) :
    ∃ C : ℝ, ∀ (f : G → ℝ) (M : ℝ), LocallyIntegrable f Measure.addHaar →
      (∀ x, ‖f x‖ ≤ M) → ∀ x, jnorm k (φ ⋆[B, Measure.addHaar] f) x ≤ C*M := by
  induction k generalizing H F with
  | zero =>
    obtain ⟨C, hC⟩ := conv_bound B hc hφ
    exact ⟨C, fun f M _ => by simpa only [jnorm_zero] using hC f M⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := conv_bound B hc hφ
    obtain ⟨D, hD⟩ := ih (B.precompL G) (hc.fderiv ℝ) (hφ.fderiv_right (by simp))
    refine ⟨max C D, fun f M hi hM x => ?_⟩
    have he : fderiv ℝ (φ ⋆[B, Measure.addHaar] f) =
        fderiv ℝ φ ⋆[B.precompL G, Measure.addHaar] f :=
      funext fun y =>
        (hc.hasFDerivAt_convolution_left B (hφ.of_le (by simp)) hi y).fderiv
    rw [jnorm_succ', he]
    have hn := (norm_nonneg _).trans (hM x)
    exact max_le
      ((hC f M hM x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn))
      ((hD f M hi hM x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hn))

end

def bump : ContDiffBump (0:G) := ⟨1/2, 1, by norm_num, by norm_num⟩

def Ready (r : ℝ) (f : G → ℝ) : Prop :=
  LocallyIntegrable (fun y => f (r • y)) Measure.addHaar

def avg (r : ℝ) (f : G → ℝ) (x : G) : ℝ :=
  (bump.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar]
    fun y => f (r • y)) (r⁻¹ • x)

variable {r : ℝ} {f g : G → ℝ}

theorem ready (r : ℝ) (hf : Continuous f) : Ready r f :=
  (hf.comp (continuous_const.smul continuous_id)).locallyIntegrable

theorem Ready.smooth (hf : Ready r f) : ContDiff ℝ ∞ (avg r f) := by
  have h := (bump.hasCompactSupport_normed (μ:=Measure.addHaar)).contDiff_convolution_left
    (lsmul ℝ ℝ) (bump.contDiff_normed (n:=⊤)) hf
  exact h.comp (contDiff_const.smul contDiff_id)

theorem avg_jet (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G] (k : ℕ) :
    ∃ C : ℝ, ∀ (r : ℝ) (f : G → ℝ), Ready r f → ∀ (M : ℝ), (∀ x, ‖f x‖ ≤ M) →
      ∀ x, jnorm k (avg r f) x ≤ max 1 |r⁻¹| ^ k * (C * M) := by
  let c : ContDiffBump (0:G) := bump
  obtain ⟨C, hC⟩ := conv_jet (lsmul ℝ ℝ)
    (c.hasCompactSupport_normed (μ:=Measure.addHaar)) c.contDiff_normed k
  refine ⟨C, fun r f hf M hM x => ?_⟩
  let d : G →L[ℝ] G := r⁻¹ • ContinuousLinearMap.id ℝ G
  have h := (c.hasCompactSupport_normed (μ:=Measure.addHaar)).contDiff_convolution_left
    (lsmul ℝ ℝ) (c.contDiff_normed (n:=⊤)) hf
  refine (jnorm_comp_clm d (y:=x)
    ((h.of_le (m:=k) (WithTop.coe_le_coe.mpr le_top)).contDiffAt)).trans ?_
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) (max_le_max_left 1 ?_) k)
    (hC _ M hf (fun _ => hM _) _) (jnorm_nonneg ..) (by positivity)
  dsimp [d]
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) norm_id_le

theorem Ready.compare (hf : Ready r f) (hg : Ready r g) (hr : 0 < r)
    {c : ℝ} {x y : G}
    (hc : ∀ v : G, ‖v‖ < r → f (x-v) + c ≤ g (y-v)) :
    avg r f x + c ≤ avg r g y := by
  let b : ContDiffBump (0:G) := bump
  let φ := b.normed Measure.addHaar
  have integ {f : G → ℝ} (h : Ready r f) (z : G) :
      Integrable (fun v => φ v * f (r • (r⁻¹ • z - v))) Measure.addHaar :=
    (b.hasCompactSupport_normed (μ:=Measure.addHaar)).convolutionExists_left
      (lsmul ℝ ℝ) b.continuous_normed h _
  have ic : ∫ v, φ v * c ∂Measure.addHaar = c := by
    rw [integral_mul_const, show (∫ v, φ v ∂Measure.addHaar)=1 from b.integral_normed, one_mul]
  change (∫ v, φ v * f (r • (r⁻¹ • x - v)) ∂Measure.addHaar) + c ≤
    ∫ v, φ v * g (r • (r⁻¹ • y - v)) ∂Measure.addHaar
  have hi : Integrable (fun v => φ v * c) Measure.addHaar :=
    b.integrable_normed.mul_const _
  rw [← ic, ← integral_add (integ hf x) hi]
  apply integral_mono ((integ hf x).add hi) (integ hg y)
  intro v
  dsimp only [Pi.add_apply]
  rw [← mul_add, smul_sub, smul_inv_smul₀ hr.ne', smul_sub, smul_inv_smul₀ hr.ne']
  by_cases e : φ v = 0
  · rw [e, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left (hc _ ?_) (b.nonneg_normed _)
  have he : v ∈ ball (0:G) 1 := (b.support_normed_eq (μ:=Measure.addHaar)) ▸
    show v ∈ Function.support φ from e
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp he)

theorem avg_zero (r : ℝ) (x : G) : avg r 0 x = 0 := by
  unfold avg
  change (_ ⋆[lsmul ℝ ℝ, Measure.addHaar] (0 : G → ℝ)) _ = 0
  rw [convolution_zero]
  rfl

theorem Ready.lower (hf : Ready r f) (hr : 0 < r)
    {c : ℝ} {x : G} (hc : ∀ y, dist y x < r → c ≤ f y) :
    c ≤ avg r f x := by
  have hz : Ready r (0 : G → ℝ) := ready _ continuous_const
  rw [← zero_add c, ← avg_zero r x]
  exact hz.compare hf hr (fun v hv => by simpa using hc (x-v) (by simpa using hv))

theorem Ready.upper (hf : Ready r f) (hr : 0 < r)
    {c : ℝ} {x : G} (hc : ∀ y, dist y x < r → f y ≤ c) :
    avg r f x ≤ c := by
  have hz : Ready r (0 : G → ℝ) := ready _ continuous_const
  rw [← sub_nonpos, sub_eq_add_neg, ← avg_zero r x]
  exact hf.compare hz hr (fun v hv =>
    sub_nonpos.mpr (hc (x-v) (by simpa using hv)))

end Mol

open Metric
open scoped Topology

section
variable [Lab] [Scene]

/-- Physical mask, equals one in a neighborhood of the given set. -/
def mask (s : Set X) : X → ℝ :=
  Mol.avg (pad/100) ((thickening (pad/20) s).indicator (fun _ => 1))

theorem mask_ready (s : Set X) :
    Mol.Ready (pad/100) ((thickening (pad/20) s).indicator (fun _ => 1)) := by
  have hm : MeasurableSet {x | (pad/100) • x ∈ thickening (pad/20) s} :=
    isOpen_thickening.measurableSet.preimage
      ((continuous_const (y:=pad/100)).smul continuous_id).measurable
  simp only [Mol.Ready, ← indicator_comp_right]
  exact (continuous_const (y:= (1:ℝ))).locallyIntegrable.indicator hm

theorem mask_smooth (s : Set X) : ContDiff ℝ ∞ (mask s) :=
  (mask_ready s).smooth

theorem mask_range (s : Set X) (x : X) : mask s x ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < pad/100 := by rarith [pad_pos]
  refine ⟨(mask_ready s).lower hp ?_, (mask_ready s).upper hp ?_⟩ <;>
    intro y hy <;> rw [indicator] <;> split <;> norm_num

theorem mask_jet (k : ℕ) : ∃ C : ℝ, ∀ (s : Set X) x, jnorm k (mask s) x ≤ C := by
  obtain ⟨C, hC⟩ := Mol.avg_jet X k
  refine ⟨_, fun s x => hC _ _ (mask_ready s) 1 ?_ x⟩
  intro y
  rw [indicator]
  split <;> norm_num

theorem mask_one {s : Set X} {x : X} (hx : x ∈ s) :
    mask s =ᶠ[𝓝 x] (fun _ => 1) := by
  have hp : 0 < pad/100 := by rarith [pad_pos]
  filter_upwards [ball_mem_nhds x hp] with y hy
  refine (mask_range s y).2.antisymm ((mask_ready s).lower hp fun z hz => ?_)
  rw [indicator_of_mem (mem_thickening_iff.mpr ⟨x, hx, ?_⟩)]
  rarith [dist_triangle z y x, mem_ball.mp hy, hz, pad_pos]

theorem mask_zero {s : Set X} {x : X}
    (hx : ∀ y ∈ s, ¬dist x y ≤ pad/10) : mask s =ᶠ[𝓝 x] 0 := by
  have hp : 0 < pad/100 := by rarith [pad_pos]
  filter_upwards [ball_mem_nhds x hp] with y hy
  change mask s y = 0
  refine (mask_range s y).1.antisymm' ((mask_ready s).upper hp fun z hz => ?_)
  rw [indicator_of_notMem ?_]
  rintro h'
  obtain ⟨p, hp', hd⟩ := mem_thickening_iff.mp h'
  apply hx p hp'
  rarith [dist_triangle x z p, hd, dist_comm x z, dist_triangle z y x,
    mem_ball.mp hy, hz, pad_pos]

theorem mask_core_zero [UIdx] {i j : ℝ} {x : X}
    (hx : x ∉ core i) (hij : i+1 ≤ j) : mask (core j) =ᶠ[𝓝 x] 0 :=
  mask_zero fun _ hy hd => hx (core_near hy (hd.trans (by rarith [pad_pos, hij * pad_pos])))

theorem mask_halo_zero [UIdx] {i j : ℝ} {x : X}
    (hx : x ∉ halo j) (hij : i+1 ≤ j) : mask (halo i) =ᶠ[𝓝 x] 0 :=
  mask_zero fun _ hy hd => hx (halo_near hy (hd.trans (by rarith [pad_pos, hij * pad_pos])))

theorem mask_sym (s : Hy (Set X)) (x : Hy X) :
    AllJetAt b 1 (mask s) x := by
  intro k
  obtain ⟨C, hC⟩ := mask_jet k
  exact .of_bound (.const C) (.of_forall
    ⟨((mask_smooth _).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, hC _ _⟩)

/-! ## Log weight criterion

`core` regions:
* physical solution cutoff mask on core 2;
* multiplier for equation mask on core 4;
* positivity edge correction outside core 6.
-/

abbrev Z := X × X × ℝ

omit [Lab] [Scene] in
def quad (a : Mat4) (n : X) : ℝ :=
  n ⬝ᵥ a.mulVec n

omit [Lab] [Scene] in
def kick (n v f : X) : Z :=
  (v, f - (n ⬝ᵥ f) • n, n ⬝ᵥ f)

def ag : Hy (X → Mat4) := fun x => (w.g x)⁻¹

/-- Where the milder weight smallness suffices. -/
def early : Hy (Set X) :=
  {x ∈ core 1 | x 0 ≤ w.s + q.d/3}

/-- Approximate normalized characteristic motion.
The time speed must be one. `r` models the normalization factor,
approximately the τ derivative of the principal symbol. -/
structure RayStep (x n v f : Hy X) (r : Hy ℝ) : Prop where
  mem : Ev (x ∈ core 4)
  unit : n ⬝ᵥ n - 1 ≺[b] 1
  char : quad (ag x) n ≺[b] 1
  time : Ev (v 0 = 1)
  vel : ‖r • v - (2:ℝ) • (ag x).mulVec n‖ ≺[b] 1
  force : ‖r • f + (fun i => quad (grad ag x i) n)‖ ≺[b] 1

structure Escape (ψ : Hy (Z → ℝ)) : Prop where
  reg : ∀ z : Hy Z, AllJetAt b 1 ψ z
  trim : Ev (∀ z : Z, z.1 ∉ core 1 → ψ z = -L^2)
  upper : ∃ C : ℝ, ∀ z : Hy Z, Real.exp (ψ z) ≲[b] h ^ (-C)
  low (N : ℝ) (z : Hy Z) : Ev (z.2.2 ≤ (1+q.ε/3)*L) →
    Real.exp (ψ z) ≲[b] h ^ N
  edge (z : Hy Z) : Ev (z.1 ∉ core 6) →
    Real.exp (ψ z) ≲[b] h ^ (q.A + q.P₀ + 2)
  far (N : ℝ) (z : Hy Z) : Ev (z.1 ∉ core 6) → Ev (z.1 ∉ early) →
    Real.exp (ψ z) ≲[b] h ^ N
  final (z : Hy Z) : Ev (z.1 ∈ halo 2) → Ev ((1+2*q.ε/3)*L ≤ z.2.2) →
    1 ≲[b] Real.exp (ψ z)
  decrease (x n v f : Hy X) (r s : Hy ℝ) : RayStep x n v f r →
    Ev (fderiv ℝ ψ (x,n,s) (kick n v f) + (q.m-1/2:ℝ)*(n ⬝ᵥ f) ≤ -S)

end

class WeightTheory : Prop where
  escape [Lab] [Scene] : ∃ ψ : Hy (Z → ℝ), Escape ψ

/-!
# Compact frames for normalized symbols

These are used for the commutator positivity estimate as well as
the construction of the escape weight.
-/

/-! ## Values agreeing at a given accuracy -/

lemma near_zero {x : Hy ℝ} (hx : x ≺ 1) : Near (𝓝 0) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change Ev (dist x 0 < ε)
  simp only [Real.dist_eq, sub_zero]
  ugrow [hx, hε]

section

variable {F : Type} [NormedAddCommGroup F] {x : Hy F} {a : F}

lemma near_norm_bound (hx : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C,hC,h⟩ := hx.bounded
  ugrow [h]

lemma near_bound {x : Hy ℝ} {a : ℝ} (hx : Near (𝓝 a) x) : x ≲ 1 := by
  have h := near_norm_bound hx
  simp only [Real.norm_eq_abs] at h
  ugrow [h]

lemma near_unit {x : Hy ℝ} {a : ℝ} (hx : Near (𝓝 a) x) (ha : a ≠ 0) :
    x ≐ 1 := by ugrow [near_bound hx, near_bound (hx.inv ha), hx.ev_ne (.const 0) ha]

lemma near_of_norm (hx : ‖x‖ ≺ 1) : Near (𝓝 0) x :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero hx)

end

structure Accuracy where
  u : Budget
  e : Hy ℝ
  pos : Ev (0 < e)
  bound : e ≲[u] 1

def Accuracy.unit (u : Budget) : Accuracy :=
  ⟨u,1,.of_forall one_pos,.rfl⟩

/-- `x` and `y` agreeing at accuracy `a`, with ordinary value `p`. -/
structure Match (a : Accuracy) {F : Type} [PseudoMetricSpace F]
    (p : F) (x y : Hy F) : Prop where
  left : Near (𝓝 p) x
  error : dist x y ≺[a.u] a.e

namespace Match

variable {a : Accuracy}

section

variable {F : Type} [PseudoMetricSpace F] {p : F} {x y z : Hy F}

lemma distp (x y : Hy F) : Ev (0 ≤ dist x y) := .of_forall dist_nonneg

lemma right (h : Match a p x y) : Near (𝓝 p) y :=
  h.left.trans_dist (near_zero (by ugrow [h.error, a.bound]))

lemma symm (h : Match a p x y) : Match a p y x :=
  ⟨h.right, by simpa only [dist_comm] using h.error⟩

lemma refl (a : Accuracy) (h : Near (𝓝 p) x) : Match a p x x :=
  ⟨h, by simp only [dist_self]; ugrow [a.pos]⟩

lemma const (a : Accuracy) (p : F) : Match a p p p := refl a (.const p)

lemma trans_dist (h : Match a p x y) (he : dist y z ≺[a.u] a.e) :
    Match a p x z := by
  have hd : Ev (dist x z ≤ dist x y + dist y z) := .of_forall (dist_triangle ..)
  exact ⟨h.left, by ugrow [hd, h.error, he, distp x z]⟩

lemma trans {p' : F} (h : Match a p x y) (h' : Match a p' y z) :
    Match a p x z :=
  h.trans_dist h'.error

lemma replace (h : Match a p x y) (he : Ev (y = z)) : Match a p x z := by
  have hz : Ev (dist y z = 0) := he.mono fun hi => by rw [hi, dist_self]
  exact h.trans_dist (by ugrow [hz,a.pos])

lemma prod {G : Type} [PseudoMetricSpace G] {q : G} {v w : Hy G}
    (h : Match a p x y) (k : Match a q v w) :
    Match a (p,q) (x,v) (y,w) := by
  refine ⟨h.left.prodMk k.left, ?_⟩
  simp only [Prod.dist_eq]
  rcases ev_or.mp (show Ev (dist x y ≤ dist v w ∨ dist v w ≤ dist x y) from
    .of_forall (le_total ..)) with he|he
  · ugrow [k.error, he.mono max_eq_right]
  · ugrow [h.error, he.mono max_eq_left]

end

section

variable {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G] {p : F} {x y : Hy F}

lemma sub_err (h : Match a p x y) : ‖x-y‖ ≺[a.u] a.e := by
  simpa only [← dist_eq_norm] using h.error

lemma zero_err (h : Match a p 0 x) : ‖x‖ ≺[a.u] a.e := by
  simpa only [dist_zero_left] using h.error

variable [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma map (h : Match a p x y) (f : F → G) (hf : ContDiffAt ℝ 1 f p) :
    Match a (f p) (f x) (f y) := by
  obtain ⟨C,s,hs,hl⟩ := hf.exists_lipschitzOnWith
  have hd : Ev (dist (f x) (f y) ≤ C * dist x y) :=
    filter_all _ => hl.dist_le_mul _ ¡(h.left.mem hs) _ ¡(h.right.mem hs)
  exact ⟨h.left.map_nhds hf.continuousAt, by ugrow [hd,h.error, distp (f x) (f y)]⟩

protected lemma smul {r : ℝ} {c d : Hy ℝ} (k : Match a r c d) (h : Match a p x y) :
    Match a (r • p) (c • x) (d • y) :=
  (k.prod h).map (fun w => w.1 • w.2) (contDiffAt_fst.smul contDiffAt_snd)

protected lemma fst {p : F × G} {x y : Hy (F × G)} (h : Match a p x y) :
    Match a p.1 x.1 y.1 := h.map _ contDiffAt_fst

protected lemma snd {p : F × G} {x y : Hy (F × G)} (h : Match a p x y) :
    Match a p.2 x.2 y.2 := h.map _ contDiffAt_snd

protected lemma neg (h : Match a p x y) :
    Match a (-p) (-x) (-y) :=
  h.map _ contDiffAt_id.neg

protected lemma add {r : F} {u v : Hy F} (h : Match a p x y) (k : Match a r u v) :
    Match a (p+r) (x+u) (y+v) :=
  (h.prod k).map _ (contDiffAt_fst.add contDiffAt_snd)

protected lemma sub {r : F} {u v : Hy F} (h : Match a p x y) (k : Match a r u v) :
    Match a (p-r) (x-u) (y-v) :=
  (h.prod k).map _ (contDiffAt_fst.sub contDiffAt_snd)

end

lemma diff {p : ℝ} {x y : Hy ℝ} (h : Match a p x y) : x-y ≺[a.u] a.e := by
  have he := h.sub_err
  simp only [Real.norm_eq_abs] at he
  ugrow [he]

protected lemma inv {r : ℝ} {x y : Hy ℝ} (h : Match a r x y) (hr : r ≠ 0) :
    Match a r⁻¹ x⁻¹ y⁻¹ :=
  h.map _ (contDiffAt_id.inv hr)

protected lemma sp {p : X} {x y : Hy X} (h : Match a p x y) :
    Match a (sp p) (sp x) (sp y) :=
  h.map sp contDiff_sp.contDiffAt

end Match

/-! ## Phase operations -/

abbrev GradMat := Fin 4 → Mat4

def rise (A : Mat4) (n : X) : X :=
  (2:ℝ) • A.mulVec n

def α (A : Mat4) (n : X) : ℝ :=
  rise A n 0

def qGrad (D : GradMat) (n : X) : X :=
  fun i => quad (D i) n

lemma rise_cd : ContDiff ℝ 1 (fun w : Mat4 × X => rise w.1 w.2) :=
  (contDiff_const (c:=(2:ℝ))).smul (contDiff_fst.matrix_mulVec contDiff_snd)

lemma α_cd : ContDiff ℝ 1 (fun w : Mat4 × X => α w.1 w.2) :=
  contDiff_pi.mp rise_cd 0

lemma quad_cd : ContDiff ℝ 1 (fun w : Mat4 × X => quad w.1 w.2) :=
  contDiff_snd.dotProduct (contDiff_fst.matrix_mulVec contDiff_snd)

lemma qGrad_cd : ContDiff ℝ 1 (fun w : GradMat × X => qGrad w.1 w.2) :=
  contDiff_pi.mpr fun i =>
    contDiff_snd.dotProduct ((contDiff_pi.mp contDiff_fst i).matrix_mulVec contDiff_snd)

namespace Match

variable {a : Accuracy}
    {N : X} {n m : Hy X}
    {A : Mat4} {B C : Hy Mat4}
    {D : GradMat} {F H : Hy GradMat}

protected lemma rise (ha : Match a A B C) (hn : Match a N n m) :
    Match a (rise A N) (rise B n) (rise C m) :=
  (ha.prod hn).map _ rise_cd.contDiffAt

protected lemma α (ha : Match a A B C) (hn : Match a N n m) :
    Match a (α A N) (α B n) (α C m) :=
  (ha.prod hn).map _ α_cd.contDiffAt

protected lemma quad (ha : Match a A B C) (hn : Match a N n m) :
    Match a (quad A N) (quad B n) (quad C m) :=
  (ha.prod hn).map _ quad_cd.contDiffAt

protected lemma qGrad (ha : Match a D F H) (hn : Match a N n m) :
    Match a (qGrad D N) (qGrad F n) (qGrad H m) :=
  (ha.prod hn).map _ qGrad_cd.contDiffAt

end Match

/-! ## First-jet control -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def jet (f : X → F) (x : X) : F × (Fin 4 → F) :=
  (f x, grad f x)

lemma deriv_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : G → F) (x : G) : ‖fderiv ℝ f x‖ ≤ jnorm 1 f x :=
  (norm_le_jnorm 0 (fderiv ℝ f) x).trans jnorm_fderiv_le

lemma grad_bound (f : X → F) (x : X) :
    ‖grad f x‖ ≤ jnorm 1 f x :=
  (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i =>
    (norm_pd_le i f x).trans (deriv_bound f x)

lemma jet_bound (f : X → F) (x : X) :
    ‖jet f x‖ ≤ jnorm 1 f x :=
  max_le (norm_le_jnorm 1 f x) (grad_bound f x)

lemma jet_dist {f g : X → F} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dist (jet f x) (jet g x) ≤ jnorm 1 (f-g) x := by
  have he : jet (f-g) x = jet f x - jet g x :=
    Prod.ext rfl (funext fun _ => pd_sub hf hg)
  rw [dist_eq_norm, ← he]
  exact jet_bound ..

lemma jet_lip {s : Set X} (hs : Convex ℝ s)
    {f : X → F} (hf : Nice s f)
    {C : ℝ} (hC : ∀ x ∈ s, jnorm 2 f x ≤ C)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    dist (jet f x) (jet f y) ≤ C * dist x y := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  apply max_le
  · exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf z hz).differentiableAt (by simp))
      (fun z hz => le_trans (deriv_bound ..) ((jnorm_mono (by decide)).trans (hC z hz))) hs hy hx
  · have fd : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz =>
      ((hf z hz).fderiv_right (m:=1) (by decide)).differentiableAt (by simp)
    refine le_trans ?_ (Convex.norm_image_sub_le_of_norm_fderiv_le fd
      (fun z hz => le_trans (deriv_bound ..) (jnorm_fderiv_le.trans (hC z hz))) hs hy hx)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    apply le_trans ((fderiv ℝ f x - fderiv ℝ f y).le_opNorm (Pi.single i 1))
    rw [Pi.norm_single, norm_one, mul_one]

end

/-! ## Lab frames -/

variable [Lab]

abbrev AJ := Mat4 × GradMat

abbrev Frame := AJ × Lower E × X

def invRange : Set Mat4 := (·⁻¹) '' l.K

open Metric

def frames : Set Frame :=
  {p ∈ ((invRange ×ˢ closedBall 0 l.B) ×ˢ
       (closedBall 0 l.B ×ˢ {n | rad n = 1})) | quad p.1.1 p.2.2 = 0}

lemma invRange_compact : IsCompact invRange := by
  refine hl.compact.image_of_continuousOn fun G hG => ?_
  exact ((contDiffAt_id (n:=1)).matrix_inv
    (hl.sliced G hG).det_ne).continuousAt.continuousWithinAt

lemma frames_compact : IsCompact frames :=
  ((invRange_compact.prod (isCompact_closedBall ..)).prod
    ((isCompact_closedBall ..).prod (isCompact_rad_eq _))).inter_right
    (isClosed_eq (quad_cd.continuous.comp
      (continuous_fst.fst.prodMk continuous_snd.snd)) continuous_const)

namespace Frame

abbrev A (p : Frame) : Mat4 := p.1.1
abbrev D (p : Frame) : GradMat := p.1.2
abbrev N (p : Frame) : X := p.2.2

variable {p : Frame}

lemma N_ne (hp : p ∈ frames) : p.N ≠ 0 :=
  rad_pos_iff.mp (show 0 < rad p.N from hp.1.2.2.symm ▸ one_pos)

lemma sp_ne (hp : p ∈ frames) : sp p.N ≠ 0 := by
  have hz : bil p.A p.N p.N = 0 := hp.2
  obtain ⟨G,hG,e⟩ : ∃ G ∈ l.K, G⁻¹ = p.A := hp.1.1.1
  rw [← e] at hz
  exact (hl.sliced G hG).sp_ne_zero_of_null hz (N_ne hp)

lemma α_ne (hp : p ∈ frames) : α p.A p.N ≠ 0 := by
  have hz : bil p.A p.N p.N = 0 := hp.2
  obtain ⟨G,hG,e⟩ : ∃ G ∈ l.K, G⁻¹ = p.A := hp.1.1.1
  rw [← e] at hz ⊢
  apply mul_ne_zero (by norm_num : (2:ℝ)≠0)
  intro hf
  have h := hl.sliced G hG
  have he : G⁻¹.mulVec p.N = 0 :=
    h.spacelikeTime _ (by rw [h.bil_raise]; exact hz.le) hf
  exact N_ne hp (by rw [← mulVec_inv_mulVec₀ h.det_ne p.N, he, Matrix.mulVec_zero])

end Frame

/-! ## Passing to a lab frame -/

variable [Scene]

abbrev fast : Accuracy := .unit b

variable {x n : Hy X}

lemma coeff_close (hx : Ev (x ∈ w.full q)) :
    dist (jet w.a x) (jet ag x) ≺[b] 1 := by
  have hc : Ev (dist (jet w.a x) (jet ag x) ≤ h ^ q.ρ) := by
    filter_upwards [hx, hw] with i hx hw
    have hg := hw.regular _ hx
    exact (jet_dist ((hw.nice_a _ hx).differentiableAt (by simp))
      ((hg.cd.matrix_inv hg.sliced.det_ne).differentiableAt (by decide))).trans (hw.close _ hx)
  ugrow [hc, hsmall hq.ρ, Match.distp (jet w.a x) (jet ag x)]

lemma coeff_lip (hx : Ev (x ∈ core 4)) {y : Hy X} (hy : Ev (dist x y ≤ pad)) :
    Ev (dist (jet w.a x) (jet w.a y) ≤ l.B * dist x y) := by
  filter_upwards [hx, hy, hw] with i hx hy hw
  have hs : closedBall x pad ⊆ w.full q :=
    fun z hz => core_zero ▸ core_near hx (i:=0)
      ((mem_closedBall.mp hz).trans (by rarith [pad_pos]))
  exact jet_lip (convex_closedBall x pad)
    (fun z hz => hw.nice_a z (hs hz))
    (fun z hz => (jnorm_mono (by decide)).trans (hw.low_a z (hs hz)))
    (mem_closedBall_self pad_pos.le)
    (mem_closedBall.mpr (by rwa [dist_comm]))

structure OnFrame (x n : Hy X) (p : Frame) : Prop where
  mem : p ∈ frames
  direction : Near (𝓝 p.N) n
  principal : Match fast p.1 (jet w.a x) (jet ag x)
  lower : Near (𝓝 p.2.1) (w.b x)

omit [Lab] [Scene] in
lemma near_direction (n : Hy X) (h : n ⬝ᵥ n - 1 ≺ 1) :
    ∃ N : X, rad N = 1 ∧ Near (𝓝 N) n := by
  have hn := near_zero h
  have hq : Near (𝓝 1) (n ⬝ᵥ n) := by
    simpa only [zero_add, sub_add_cancel] using hn.add (.const 1)
  have hr : Near (𝓝 1) (rad n) := by
    simpa only [id_eq, Real.sqrt_one] using! hq.map_nhds continuousAt_id.sqrt
  have hb := hr.ev_lt (.const 2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_near_of_norm_le (x:=n) (C:=2)
    (hb.mono fun hi => (norm_le_rad n).trans hi.le)
  exact ⟨N, (hN.map_nhds continuous_rad.continuousAt).unique hr, hN⟩

lemma exists_frame (hx : Ev (x ∈ w.full q))
    (hn : n ⬝ᵥ n - 1 ≺[b] 1) (hc : quad (ag x) n ≺[b] 1) :
    ∃ p, OnFrame x n p := by
  obtain ⟨N,hr,hN⟩ := near_direction n hn.strict
  have ha : Ev (jet w.a x ∈ closedBall 0 l.B) := by
    filter_upwards [hx, hw] with i hx hw
    exact mem_closedBall_zero_iff.mpr ((jet_bound _ _).trans
      ((jnorm_mono (by decide)).trans (hw.low_a _ hx)))
  obtain ⟨P,hP,hA⟩ := (isCompact_closedBall ..).exists_near ha
  have hb : Ev (w.b x ∈ closedBall 0 l.B) := by
    filter_upwards [hx, hw] with i hx hw
    exact mem_closedBall_zero_iff.mpr ((norm_le_jnorm 20 _ _).trans (hw.low_b _ hx))
  obtain ⟨B,hB,hb⟩ := (isCompact_closedBall ..).exists_near hb
  have hm : Match fast P (jet w.a x) (jet ag x) := ⟨hA, coeff_close hx⟩
  have hG : Near (𝓝 P.1) (ag x) := hm.right.fst
  have hmem := hG.closed invRange_compact.isClosed
    (filter_all _ => ⟨_, (¡hw).range _ ¡hx, rfl⟩)
  refine ⟨(P,B,N), ?_, hN, hm, hb⟩
  refine ⟨⟨⟨hmem, ?_⟩, hB, hr⟩, ?_⟩
  · rw [mem_closedBall_zero_iff] at hP ⊢
    exact (show ‖P.2‖ ≤ ‖P‖ from le_max_right ..).trans hP
  · exact ((hG.prodMk hN).map_nhds quad_cd.continuous.continuousAt).unique
      (near_zero hc.strict)

lemma RayStep.alpha {v f : Hy X} {c : Hy ℝ} (hs : RayStep x n v f c) :
    dist c (α (ag x) n) ≺[b] 1 := by
  have hv : ‖c • v - rise (ag x) n‖ ≺[b] 1 := hs.vel
  have hd : Ev (dist c (α (ag x) n) ≤ ‖c • v - rise (ag x) n‖) := by
    filter_upwards [hs.time] with i hi
    rw [α, dist_eq_norm]
    apply le_trans _ (norm_le_pi_norm (c • v - rise (ag x) n) 0)
    rw [Pi.sub_apply, Pi.smul_apply, hi, smul_eq_mul, mul_one]
  ugrow [hd,hv,Match.distp c (α (ag x) n)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner
