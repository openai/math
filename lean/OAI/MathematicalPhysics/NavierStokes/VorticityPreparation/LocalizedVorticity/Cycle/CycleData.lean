module

public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.Analysis.NormEstimates.Triangle
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.TruncatedKernel
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
public import OAI.Analysis.VectorCalculus.Identities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Cartan
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Scale choices and building blocks for the cycle

* We use explicit weight hierarchies. Apart from the exponential tail,
  the `CycleData` scales are polynomials in N, separated by huge powers (so
  each level can be used to pay losses from earlier ones). Comparisons
  are usually left to the tropical solver; here we supply the relations
  it needs, as `Trigger`s.
* Some jet helpers.
* The shear model. We identify the shear pushforward (for one
  elementary sine) via an integral of a curl, the swept flux. This
  also gives preservation of solenoidality. We give linearity, jet
  estimates, etc.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open _root_.MeasureTheory Set
open scoped ContDiff Real

namespace VorticityPreparation.LocalizedVorticity.Cycle
open scoped FastNormed FastVector
open Trop

/-! ## Scales -/

namespace CycleData

scoped notation:80 a:80 " ^ᵣ " b:75 => (a : ℝ) ^ (b : ℝ)
scoped notation "Sm" => ContDiff ℝ ∞
scoped notation:max "CJ " k:max => JetBoundAt k 2 1

end CycleData
open scoped CycleData

def fee (N : ℝ) := Real.exp (-(N ^ᵣ 0.03))

/-- Data to design one cycle. -/
structure CycleData where
  N : ℝ
  ker : KernelOK N
  d : Design
  design : DesignOK N d
  gear : R3 → ℝ
  gear_ok : GearOK N gear

namespace CycleData
variable (p : CycleData)

@[scoped trop_rule] theorem N_rule : Trigger p.N (2 ^ᵣ 1000000 ≤ p.N) := p.ker.big

@[scoped trop_rule] theorem radius_rule (N : ℝ) : radius N = N ^ᵣ 0.04 := rfl

@[scoped trop_rule] theorem pitch_rule :
    Trigger p.d.pitch (1 ≤ p.d.pitch ∧ p.d.pitch ≤ p.N ^ 3) :=
  ⟨p.design.pitch_pos, p.design.pitch_le⟩

@[scoped trop_rule] theorem pi_rule : Trigger π (2 ≤ π ∧ π ≤ 4) :=
  ⟨Real.two_le_pi, Real.pi_le_four⟩

/-- Frequencies must be tuned: a whole number of cycles per pitch. -/
def Tuned (pitch freq : ℝ) : Prop :=
  ∃ k : ℤ, freq * pitch = k * (2 * π)

/-- Round up to a tuned frequency. -/
def tune (x : {x : ℝ // 8 ≤ x}) : ℝ :=
  ⌈x * p.d.pitch / (2 * π)⌉₊ * (2 * π) / p.d.pitch

theorem tuned (x) : Tuned p.d.pitch (p.tune x) := by
  unfold tune
  refine ⟨↑⌈x * p.d.pitch / (2 * π)⌉₊, ?_⟩
  rw [div_mul_cancel₀ _ (by pay), Int.cast_natCast]

@[scoped trop_rule] theorem tune_rule (x) :
    Trigger (p.tune x) (x.val ≤ p.tune x ∧ p.tune x ≤ 2 * x.val) := by
  have hx := x.property
  have hlo := Nat.le_ceil (x.val * p.d.pitch / (2 * π))
  have hhi := Nat.ceil_le_two_mul (show _ ≤ x.val * p.d.pitch / (2 * π) by pay)
  unfold tune
  constructor <;> pay

/-!
Scale ladder. To indicate size separation, the jump between any
two successive rungs is at least raising to the 10^12-th power.
`H` covers design cost; `F`, `G`, `L` control the short heats; then we
have the three frequencies; then pulse budget `q` and total budget `price`.
-/

abbrev H := p.N ^ᵣ 1000000
abbrev F := p.N ^ᵣ 1e20
abbrev G := p.N ^ᵣ 1e34
abbrev L := p.N ^ᵣ 1e48
abbrev ν := p.tune ⟨p.N ^ᵣ 1e62, by pay⟩
abbrev κ := p.tune ⟨p.N ^ᵣ 1e76, by pay⟩
abbrev ℓ := p.tune ⟨p.N ^ᵣ 1e90, by pay⟩
abbrev q := p.N ^ᵣ 1e104

def rounds : ℕ := ⌈p.G ^ 40⌉₊
abbrev δ := (p.rounds : ℝ)⁻¹

@[scoped trop_rule] theorem rounds_rule :
    Trigger p.rounds (p.G ^ 40 ≤ p.rounds ∧ (p.rounds : ℝ) ≤ 2 * p.G ^ 40) :=
  ⟨Nat.le_ceil _, Nat.ceil_le_two_mul (by pay)⟩

abbrev kickHeat := p.F ^ᵣ -10
abbrev driftHeat := p.G ^ᵣ -30
abbrev postHeat := p.L ^ᵣ -100

@[scoped trop_rule] theorem tail :
    Trigger (fee p.N) (0 < fee p.N ∧ price p.N ≤ (fee p.N)⁻¹) := by
  have hlog := Real.log_le_rpow_div (show 0 ≤ p.N by pay) (show (0 : ℝ) < 0.01 by norm_num)
  refine ⟨Real.exp_pos _, ?_⟩
  rw [price, Real.rpow_def_of_pos (by pay), fee, Real.exp_neg, inv_inv, Real.exp_le_exp]
  pay [hlog, Real.log_nonneg (show 1 ≤ p.N by pay)]

@[scoped trop_rule] theorem negligible_le :
    Trigger (negligible p.N) (0 < negligible p.N ∧ negligible p.N ≤ fee p.N ^ 100) := by
  refine ⟨negligible_pos, ?_⟩
  rw [negligible, fee, ← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
  push_cast
  pay

/-- The additional scales supplied by a physical realization. -/
structure Stage (p : CycleData) where
  E : ℝ
  D : ℝ
  R : ℝ
  S : ℝ
  roomy : Roomy p.N E D R S

variable {p} (s : Stage p)

@[scoped trop_rule] theorem E_rule :
    Trigger s.E (price p.N ≤ s.E ∧ s.E ≤ (fee p.N)⁻¹) := by
  refine ⟨s.roomy.left, ?_⟩
  have hp : 0 < s.E := lt_of_lt_of_le (by pay []) s.roomy.left
  rw [fee, Real.exp_neg, inv_inv, ← Real.log_le_iff_le_exp hp]
  exact s.roomy.right.trans (by pay)

@[scoped trop_rule] theorem R_rule : Trigger s.R (s.E ^ 2 ≤ s.R) := s.roomy.aperture
@[scoped trop_rule] theorem S_rule : Trigger s.S (s.R ≤ s.S) := s.roomy.outer

end CycleData

/-! ## Jet helpers -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {A B : ℝ} {f : E → F}

theorem jet_lip (hf : ∀ x, CJ 1 f x A) (x y) :
    ‖f x - f y‖ ≤ A * ‖x - y‖ :=
  JetBoundOn.norm_sub_le_unit (fun z _ => hf z) le_rfl convex_univ (mem_univ _) (mem_univ _)

theorem dd (hf : Sm f) {x} : DifferentiableAt ℝ f x :=
  hf.differentiable (by simp) x

theorem jet_unit {x r} (h : JetBoundAt k 2 r f x A) (hr : 0 < r) (hr' : r ≤ 1) :
    CJ k f x (r⁻¹ ^ k * A) := by
  simpa [hr.ne'] using h.scale (by pay : 1 ≤ r⁻¹)

theorem Cost.jet (h : Cost B f) (hb : 1 ≤ B) (k x) :
    CJ k f x (B ^ k * B) := by
  simpa only [inv_inv] using jet_unit (h k x) (by pay) (by pay)

theorem sm_pd {f : R3 → E} (i) (hf : Sm f) : Sm (partialDeriv i f) :=
  contDiff_partialDeriv hf i (by simp)

theorem sm_curl {f : VF} (hf : Sm f) : Sm (curl f) :=
  contDiff_curl hf (by simp)

theorem sm_axis (i : Fin 3) {f : ℝ → E} (hf : Sm f) :
    Sm (fun x : R3 => f (x i)) :=
  hf.comp (divgCoeff (𝕜 := ℝ) i).contDiff

theorem sm_coord {𝕜 : Type} [RCLike 𝕜] (i : Fin 3) {f : E → V 3 𝕜} (hf : Sm f) :
    Sm (fun x => f x i) :=
  ((divgCoeff (𝕜 := 𝕜) i).restrictScalars ℝ).contDiff.comp hf

theorem pd_axis {f : ℝ → E} (hf : Sm f) (i j : Fin 3) (x : R3) :
    partialDeriv j (fun y : R3 => f (y i)) x = if i = j then deriv f (x i) else 0 := by
  rw [partialDeriv_comp (f := fun y => y i) j (dd hf)
    (dd (sm_coord i contDiff_id)), partialDeriv_coord]
  split <;> simp

theorem hjet_disp {x : E} {r} {g : E → E}
    (hg : JetBoundAt k 2 r (fun y => g y - y) x B) :
    ContDiffAt ℝ k g x ∧ jetSeminorm k 2 r g x ≤ max 0 r + B := by
  constructor
  · simpa using hg.smooth.add contDiffAt_id
  · simpa using (jetSeminorm_add contDiffAt_id hg.smooth).trans (add_le_add jetSeminorm_id hg.hle)

theorem jet_after_disp {x : E} {g : E → E}
    (hg : CJ k (fun y => g y - y) x B) (hf : CJ k f (g x) A) :
    CJ k (fun y => f (g y)) x ((1 + B) ^ k * A) := by
  refine hf.comp_scale (hjet_disp hg).1 (le_add_of_nonneg_right hg.nonneg) ?_
  simpa using (hjet_disp hg).2

end

namespace CycleData

attribute [scoped trop_rule] norm_cross_le norm_unitVec norm_ofRealVec PiLp.norm_apply_le

section

variable {D 𝕜 : Type*} [NormedAddCommGroup D] [RCLike 𝕜]

@[scoped trop_rule] theorem sin_rule (x : ℝ) : ‖Real.sin x‖ ≤ 1 := Real.abs_sin_le_one x
@[scoped trop_rule] theorem cos_rule (x : ℝ) : ‖Real.cos x‖ ≤ 1 := Real.abs_cos_le_one x

@[scoped trop_rule] theorem coord_err {K : Type} [RCLike K]
    (x y : V 3 K) (i : Fin 3) : ‖x i - y i‖ ≤ ‖x - y‖ :=
  PiLp.norm_apply_le (x - y) i

@[scoped trop_rule] theorem self_err (x : D) : ‖x - x‖ = 0 := by simp

@[scoped trop_rule] theorem pdCost_rule (k : ℕ) (r : ℝ) :
    pdCost k 2 r = ((k : ℝ) + 1) ^ 2 / r := by
  simp [pdCost]

-- Activated locally for errors through products of bounded factors.
namespace DiffRules

@[scoped trop_rule] theorem smul_err [NormedSpace 𝕜 D]
    (a b : 𝕜) (x y : D) :
    ‖a • x - b • y‖ ≤ ‖a‖ * ‖x - y‖ + ‖a - b‖ * ‖y‖ := by
  apply err_via (a • y)
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul]

@[scoped trop_rule] theorem mul_err (a b x y : 𝕜) :
    ‖a * x - b * y‖ ≤ ‖a‖ * ‖x - y‖ + ‖a - b‖ * ‖y‖ :=
  smul_err a b x y

end DiffRules

end

/-! ## Shears -/

variable {p : CycleData} {W : VF}

theorem cross_real (a : ℝ) (x y : C3) : cross x (a • y) = a • cross x y := by
  simpa using cross_smul_right (a : ℂ) x y

theorem curl_axis (hw : Sm W) (i : Fin 3) (x) :
    curl (fun y => cross (unitVec i) (W y)) x =
    coordDivergence W x • unitVec i - partialDeriv i W x := by
  rw [curl_const_cross _ (dd hw), jacobian_unitVec]

theorem curl_scalar_axis {s : R3 → ℝ} (hs : Sm s) (hw : Sm W) (i : Fin 3) (x) :
    curl (fun y => s y • cross (unitVec i) (W y)) x =
      ((∑ j, partialDeriv j s x • W x j) + s x • coordDivergence W x) • unitVec i -
        (partialDeriv i s x • W x + s x • partialDeriv i W x) := by
  simp_rw [← cross_real]
  rw [curl_axis (hs.fun_smul hw)]
  simp [coordDivergence, partialDeriv_smul _ (dd hs) (dd hw), Finset.sum_add_distrib, Finset.smul_sum]

theorem pd_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {y : R3} (h : Function.Periodic f y) (i) :
    Function.Periodic (partialDeriv i f) y := by
  intro x
  rw [← partialDeriv_comp_add_right, funext h]

theorem pd_invariant {s : R3 → ℝ} (hs : Sm s) {i : Fin 3}
    (h : ∀ x (t : ℝ), s (x + t • unitVec i) = s x) (x) :
    partialDeriv i s x = 0 := by
  have ht : HasDerivAt (fun t : ℝ => x + t • unitVec i) (unitVec i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (unitVec i)).const_add x
  have hd := (dd hs).hasFDerivAt.comp_hasDerivAt _ ht
  simp only [Function.comp_def, h, zero_smul, add_zero] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- Preimage through a fraction of a sine. -/
def foot (s : Sine) (o : R3) (t : ℝ) (x : R3) : R3 :=
  x - t • (s.disp o x • unitVec s.move)

theorem foot_dist {s : Sine} {t : ℝ} (ht : t ∈ Icc 0 1) (o x) :
    ‖foot s o t x - x‖ ≤ ‖s.disp o x‖ := by
  simp only [foot, sub_sub_cancel_left, norm_neg]
  pay [ht.1, ht.2]

/-! ### Sine pulses -/

/-- The sine properties we will verify for each pulse. -/
structure Ready (p : CycleData) (s : Sine) : Prop where
  good : s.Good p.q
  lattice (o q) : p.d.Lattice q → Function.Periodic (s.disp o) q
  small (o x) : ‖s.disp o x‖ ≤ p.L ^ᵣ -1000
  plateau (o) : 2 ≤ p.gear o → s.mask o = 1

namespace Ready
variable {s : Sine} (h : Ready p s)

include h

theorem sm_disp (o) : Sm (s.disp o) :=
  contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun x =>
    (h.good.disp_jet (by pay) k o x).smooth

theorem jet_disp (o x) :
    CJ 3 (s.disp o) x (p.q ^ 20) :=
  (jet_unit (h.good.disp_jet (by pay) _ _ _) (by pay) (by pay)).weaken (by pay)

theorem invariant (o x) (t : ℝ) : s.disp o (x + t • unitVec s.move) = s.disp o x := by
  simp [Sine.disp, unitVec_apply, h.good.move_key.symm, h.good.move_aux.symm]

theorem push_formula (o) (W : VF) :
    s.push o W = fun x => W (s.pre o x) +
      (∑ j, partialDeriv j (s.disp o) x • W (s.pre o x) j) • unitVec s.move := by
  funext x
  have hd j : partialDeriv j (s.disp o) (s.pre o x) = partialDeriv j (s.disp o) x := by
    rw [Sine.pre, sub_eq_add_neg, ← neg_smul]
    exact pd_periodic (fun y => h.invariant o y _) j x
  simp only [Sine.push, hd]

theorem push_plateau {o} (ho : 2 ≤ p.gear o) : s.push o = s.push 0 := by
  have he : s.disp o = s.disp 0 := by
    funext
    simp [Sine.disp, h.plateau o ho, h.plateau 0 p.gear_ok.center]
  unfold Sine.push Sine.pre
  rw [he]

theorem pre_small (o x) : ‖s.pre o x - x‖ ≤ p.L ^ᵣ -1000 := by
  simpa [Sine.pre, norm_smul] using h.small o x

theorem jet_push {o x A} (hw : CJ 2 W (s.pre o x) A) :
    CJ 2 (s.push o W) x (p.q ^ 100 * A) := by
  have hd := h.jet_disp o x
  have hb : CJ 2 (fun y => W (s.pre o y)) x (p.q ^ 42 * A) := by
    have hj := ((hd.order (show 2 ≤ 3 by decide)).smul
      (JetBoundAt.const (unitVec s.move : R3))).neg
    refine (jet_after_disp (B := p.q ^ 20) ?_ hw).weaken ?_
    · simpa [Sine.pre] using hj
    · pay [hw.nonneg]
  rw [h.push_formula]
  refine (hb.add ((JetBoundAt.sum_fin fun j => ((hd.partialDeriv j zero_lt_one).smul
    (hb.coord j))).smul (JetBoundAt.const (unitVec s.move : C3)))).weaken ?_
  pay [hw.nonneg]

/-! ### Swept flux -/

variable (o : R3)

/-- Rate potential from the displacement crossed with the field under
partial push (we only see W composed with the foot: the tilt term
is along the shear so disappears). -/
private def sweep (s : Sine) (o : R3) (W : VF) (t : ℝ) (x : R3) :=
  s.disp o x • cross (unitVec s.move) (W (foot s o t x))

private def flux (s : Sine) (o : R3) (W : VF) (x : R3) :=
  ∫ t in Icc 0 1, sweep s o W t x

private theorem joint (hw : Sm W) (x) : JointC ∞ (Icc 0 1) (sweep s o W) x := by
  have hd := (h.sm_disp o).comp (contDiff_snd (E := ℝ))
  have hu := hw.comp (contDiff_snd.sub (contDiff_fst.fun_smul
    (hd.fun_smul (contDiff_const (c := (unitVec s.move : R3))))))
  exact fun t _ => (hd.fun_smul (contDiff_cross contDiff_const hu)).contDiffAt

private theorem smooth_flux (hw : Sm W) : Sm (flux s o W) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (h.joint o hw x).integral_contDiffAt volume isCompact_Icc le_rfl

/-- The differential added to component `move` by the shear. -/
private def tilt (s : Sine) (o x : R3) : C3 →L[ℝ] ℂ :=
  ∑ j, partialDeriv j (s.disp o) x • (divgCoeff j).restrictScalars ℝ

omit h in
private theorem tilt_eq (x v) :
    tilt s o x v = ∑ j, partialDeriv j (s.disp o) x • v j := by
  simp [tilt]

/-- VF pushed by fractional shear. -/
private def act (s : Sine) (o : R3) (W : VF) (t : ℝ) (x) :=
  W (foot s o t x) + (t • tilt s o x (W (foot s o t x))) • unitVec s.move

/-- Differentiating the transported field. At `y = foot ... t x`,
the point sampled is moving with constant velocity along the
axis of the shear. The resulting spatial divergence contribution is exactly
what's needed for the time derivative acting on the input
of the tilt term. -/
private theorem deriv_act (hw : Sol W) (t x) :
    HasDerivAt (fun r => act s o W r x) (curl (sweep s o W t) x) t := by
  let y := foot s o t x
  let U z := W (foot s o t z)
  let A := partialDeriv s.move W y
  have hs := h.sm_disp o
  have hd := pd_invariant hs (h.invariant o) x
  have hb := (hs.fun_smul (contDiff_const (c := (unitVec s.move : R3)))).const_smul t
  have hf : Sm (foot s o t) := contDiff_id.sub hb

  have dp j :
      partialDeriv j U x = partialDeriv j W y - t • partialDeriv j (s.disp o) x • A := by
    have hv : partialDeriv j (foot s o t) x = unitVec j -
      t • partialDeriv j (s.disp o) x • unitVec s.move := by
      unfold foot
      rw [partialDeriv_sub j (f := fun z => z) differentiableAt_id (dd hb), partialDeriv_id,
        partialDeriv_const_smul, partialDeriv_smul j (dd hs) (differentiableAt_const _)]
      simp
    unfold U
    rw [partialDeriv_comp j (dd hw.smooth) (dd hf), hv, map_sub, map_smul, map_smul]
    rfl
  have dv : coordDivergence U x = -(t • tilt s o x A) := by
    rw [← zero_sub, ← show coordDivergence W y = 0 from congrFun hw.div y]
    simp [coordDivergence, dp, tilt_eq, Finset.sum_sub_distrib, Finset.smul_sum]

  have dt : HasDerivAt (fun r => W (foot s o r x)) (-(s.disp o x • A)) t := by
    have hv : HasDerivAt (fun r => foot s o r x) (-(s.disp o x • unitVec s.move)) t := by
      simpa [foot] using ((hasDerivAt_id' t).smul_const (s.disp o x • unitVec s.move)).const_sub x
    have hd' := (dd hw.smooth).hasFDerivAt.comp_hasDerivAt t hv
    rw [map_neg, map_smul] at hd'
    exact hd'
  have dt' := (hasDerivAt_id' t).smul ((tilt s o x).hasFDerivAt.comp_hasDerivAt t dt)
  rw [one_smul, map_neg, map_smul, smul_neg, smul_comm t, ← smul_neg, add_comm] at dt'

  have hU : Sm U := hw.smooth.comp hf
  unfold sweep
  rw [curl_scalar_axis hs hU, dv, dp, hd, zero_smul, zero_smul, smul_zero, sub_zero, zero_add,
    ← tilt_eq, sub_eq_neg_add]
  exact dt.add (dt'.smul_const _)

private theorem curl_flux (hw : Sol W) :
    s.push o W = W + curl (flux s o W) := by
  funext x
  have he := Bog.viaFTC (D := Bog.dc ℂ) ((h.joint o hw.smooth x).of_le (by simp))
    (r := fun _ => 0) continuousOn_const (H := fun t => act s o W t x) (fun t _ => by
      rw [Bog.dc_op, add_zero]; exact h.deriv_act o hw t x)
  rw [Bog.dc_op, integral_zero, add_zero] at he
  change curl (flux s o W) x = _ at he
  rw [Pi.add_apply, h.push_formula, he]
  simp [act, foot, tilt_eq, Sine.pre]

theorem nice : Nice p.d (s.push o) where
  sol hw := by
    rw [h.curl_flux o hw]
    have hs := h.smooth_flux o hw.smooth
    refine ⟨hw.smooth.add (sm_curl hs), ?_⟩
    funext x
    rw [coordDivergence_op.add_pi (dd hw.smooth) (dd (sm_curl hs)), hw.div,
      coordDivergence_curl ((hs.of_le (by decide)).contDiffAt), add_zero]
  add _ _ := by
    funext x
    simp [Sine.push, smul_add, Finset.sum_add_distrib, add_smul]
    abel
  smul _ b := by
    funext x
    simp [Sine.push, Finset.mul_sum, smul_add, smul_smul, mul_left_comm]
  conj _ := by
    funext x
    ext j
    simp [Sine.push, unitVec_apply, apply_ite (starRingEnd ℂ)]
  translate _ q hq := by
    funext x
    have he : s.pre o (x + q) = s.pre o x + q := by
      simp [Sine.pre, h.lattice o q hq x, sub_add_eq_add_sub]
    simp [h.push_formula, he, fun j => pd_periodic (h.lattice o q hq) j x]

private theorem flux_close (hw : Sm W) {x v A}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖sweep s o W t x - v‖ ≤ A) :
    ‖flux s o W x - v‖ ≤ A := by
  have hi := (h.joint o hw x).integrableOn volume isCompact_Icc
  have hn := norm_setIntegral_le_of_norm_le_const (μ := volume) isCompact_Icc.measure_lt_top hb
  rw [integral_sub hi (integrableOn_const isCompact_Icc.measure_lt_top.ne)] at hn
  simpa [flux, setIntegral_const] using hn

end Ready

/-! ### Testing at the post-heat length

We use this operator to evaluate the weak effect of a shear.
-/

def test (p : CycleData) (y : R3) (F : VF) : C3 :=
  curl (filterK p.N p.postHeat F) y

variable (p) {F G : VF} {y : R3} {A : ℝ}

theorem test_zero (y) : p.test y (fun _ => 0) = 0 := by
  rw [test, KernelOK.filt_zero, curl_op.const]

theorem test_add (hF : Sm F) (hG : Sm G) (y) :
    p.test y (fun x => F x + G x) = p.test y F + p.test y G := by
  rw [test, p.ker.filt_add hF.continuous hG.continuous]
  exact curl_op.add (dd (p.ker.filt_smooth hF _)) (dd (p.ker.filt_smooth hG _))

theorem test_sub (hF : Sm F) (hG : Sm G) (y) :
    p.test y (fun x => F x - G x) = p.test y F - p.test y G := by
  rw [test, p.ker.filt_sub hF.continuous hG.continuous]
  exact curl_op.sub (dd (p.ker.filt_smooth hF _)) (dd (p.ker.filt_smooth hG _))

theorem test_bound (hF : Sm F) (hb : ∀ x, ‖x - y‖ ≤ p.L ^ᵣ -20 → ‖F x‖ ≤ A) :
    ‖p.test y F‖ ≤ p.L ^ 101 * A := by
  have hj := p.ker.jet_filt hF (by pay : 0 < p.postHeat)
    (y := y) (fun x hx => hb x (by pay [hx])) 1
  have ha : 0 ≤ A := (norm_nonneg _).trans (hb y (by pay))
  exact (hj.curl (k := 0) (by pay [])).norm_le.trans (by pay [ha])

theorem test_pd_bound (hF : Sm F)
    (hb : ∀ x, ‖x - y‖ ≤ p.L ^ᵣ -20 → ‖F x‖ ≤ A) (i) :
    ‖p.test y (partialDeriv i F)‖ ≤ p.L ^ 201 * A := by
  have hr : 0 < p.postHeat := by pay
  have hj := p.ker.jet_filt hF hr (y := y) (fun x hx => hb x (by pay [hx])) 2
  have ha : 0 ≤ A := (norm_nonneg _).trans (hb y (by pay))
  rw [test, ← p.ker.op_filt (partialDeriv_op ℝ _) hF]
  exact ((hj.partialDeriv (k := 1) i hr).curl (k := 0) hr).norm_le.trans (by pay [ha])

variable {p}

/-- Swept flux test. If we can predict the potential pointwise during
the shear, we can filter the output with error control: roughly a
loss of one inverse diffusion length. -/
theorem Ready.test_push {s : Sine} (h : Ready p s) (hw : Sol W)
    (hF : Sm F) {o}
    (hb : ∀ t ∈ Icc 0 1, ∀ x, ‖x - y‖ ≤ p.L ^ᵣ -20 →
      ‖s.disp o x • cross (unitVec s.move) (W (foot s o t x)) - F x‖ ≤ A) :
    ‖filterK p.N p.postHeat (s.push o W) y -
      (filterK p.N p.postHeat W y + p.test y F)‖ ≤ p.L ^ 101 * A := by
  have hs := h.smooth_flux o hw.smooth
  have he : filterK p.N p.postHeat (s.push o W) y =
      filterK p.N p.postHeat W y + p.test y (Ready.flux s o W) := by
    rw [h.curl_flux o hw, Pi.add_def, p.ker.filt_add hw.cont (sm_curl hs).continuous,
      ← p.ker.op_filt curl_op.restrict hs]
    rfl
  rw [he, add_sub_add_left_eq_sub, ← p.test_sub hs hF]
  exact p.test_bound (hs.sub hF)
    (fun x hx => h.flux_close o hw.smooth (fun t ht => hb t ht x hx))

/-- Quiet-shear case, when the swept flux is itself small. -/
theorem Ready.quiet {s : Sine} (h : Ready p s) (hw : Sol W) {o}
    (hb : ∀ t ∈ Icc 0 1, ∀ x, ‖x - y‖ ≤ p.L ^ᵣ -20 →
      ‖s.disp o x‖ * ‖W (foot s o t x)‖ ≤ A) :
    ‖filterK p.N p.postHeat (s.push o W) y - filterK p.N p.postHeat W y‖ ≤ p.L ^ 101 * A := by
  rw [← add_zero (filterK p.N _ W y), ← p.test_zero y]
  apply h.test_push hw contDiff_const
  intro t ht x hx
  rw [sub_zero]
  pay [hb t ht x hx]

end CycleData
end VorticityPreparation.LocalizedVorticity.Cycle

end

end OAI.MathematicalPhysics.NavierStokes
