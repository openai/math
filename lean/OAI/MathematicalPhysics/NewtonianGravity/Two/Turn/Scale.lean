module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Bridge
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Transport
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.Attitude

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
open Real Filter Transmission Triple
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Pair FastNormed FastBox
set_option maxSynthPendingDepth 3
open Euler hiding State
open Hom
attribute [local instance] boxCenter

/-- Fixed energy. -/
def energy : ℝ := -1/2

structure Setup (m : Wedge) : Prop where
  pos : m.Pos
  nu : 11/8 ≤ m.nu
  frame : m.frame.Good
  space : Space.Good m
  leg : Leg.Spec
  arm : ArmCutSpec
  radial : RadialSpec

variable (m : Wedge)

/-- Decay weight of the second outer variable. -/
def weight : ℝ := m.p - 3/2

def rate : ℝ := weight m * period m

/-- Outer variables as functions of cut radius and amplitude. -/
def outer (ρ c : ℝ) : Pair := (√ρ, c * ρ ^ weight m)

/-- Energy for a step at outer variables a. -/
def unitH (a : Pair) : ℝ := energy * (a.1 ^ 2) ^ 2

def unitB (a : Pair) : ℝ := a.1 * a.2

/-- Longitudinal data at a cut. -/
def armBase (s : Side) (ρ c : ℝ) : Pair :=
  (armCuts.armAt s m ρ energy c).2

/-- Convert a state to port variation (per σ). -/
def toCut (ρ : ℝ) : State →L[ℝ] Port 3 :=
  (√ρ)⁻¹ • raw m.frame.b

/-- Physical bridge point with arm amplitude c. -/
def site (s : Side) (ρ σ u c : ℝ) (x : State) : RPt 3 :=
  Space.red m s ρ energy (σ*u, (0, armBase m s ρ c) + σ • toCut m ρ x)

/-- Physical cut point with zero base data. -/
def bare (s : Side) (ρ σ u : ℝ) (x : State) : RPt 3 :=
  Space.red m s ρ energy (σ*u, σ • toCut m ρ x)

/-- Inputs to one bridge step. -/
def stepAt (ρ σ u c : ℝ) (x : State) : StepInput :=
  (u, outer m ρ c, σ/ρ, x)

/-- Test of the step on an edge with zero arm: it gives exact linear transport
along the given complete profile. -/
def Step.Test (m : Wedge) (s : Side) (F : Step) (u : ℝ) (a : Pair) (v : ℝ) : Prop :=
  ∀ (P : Track), P.Complete m.frame.b (unitH a) (v*u) →
    ∀ t t', P.Span m.frame.b (unitH a) (v*u) t t' s s 1 (exp (period m))
      (radialFee s m.frame.b (unitH a) (v*u) 1 (exp (period m))) →
    ∀ x, Transfer m.nu P.V P.S t t' x (F.run u a v x)

/-- Exact realization through one step. -/
def Step.Physical (m : Wedge) (s : Side) (F : Step) (fee : ℝ → StepInput → Pair) : Prop :=
  ∀ ρ σ u c x, 0 < ρ → 0 < σ →
    let t := stepAt m ρ σ u c x
    t ∈ F.domain →
      ContinuousAt (fee ρ) t ∧ 0 < s.time (fee ρ t).1 ∧
      Hop m energy (site m s ρ σ u c x)
        (site m s (ρ * exp (period m)) σ u c (F.next t)) (fee ρ t)

/-- A good step, including physical realization and linear transport tests. -/
structure Step.Works (m : Wedge) (s : Side) (F : Step) : Prop where
  good : F.Good
  physical : ∃ fee, F.Physical m s fee
  test : ∀ᶠ t in 𝓝 ((1, 0, 0) : ℝ × Pair × ℝ),
    (t.2.1 = 0 ∨ t.2.2 = 0) → t.2.1.2 = 0 → F.Test m s t.1 t.2.1 t.2.2

/-! ### Scalar slopes -/

section
variable {E G : Type} [FastBox G]

/-- Divided difference from zero in last variable, defined also for nonsmooth
functions, with an unconditional remainder identity. -/
def rise (f : E × ℝ → G) (p : E × ℝ) : G :=
  if p.2 = 0 then deriv (fun t => f (p.1, t)) 0 else p.2⁻¹ • (f p - f (p.1, 0))

theorem rise_mul (f : E × ℝ → G) (x : E) (t : ℝ) :
    t • rise f (x, t) = f (x, t) - f (x, 0) := by
  by_cases ht : t = 0
  · subst t; rw [zero_smul, sub_self]
  · rw [rise, ite_eq_right ht, smul_inv_smul₀ ht]

theorem rise_zero (f : E × ℝ → G) (x : E) :
    rise f (x, 0) = deriv (fun t => f (x, t)) 0 :=
  ite_eq_left rfl

variable [FastBox E]

theorem rise_deriv {f : E × ℝ → G} {x : E} (hf : DifferentiableAt ℝ f (x, 0)) :
    HasDerivAt (fun t => f (x, t)) (rise f (x, 0)) 0 := by
  rw [rise_zero]
  exact (hf.comp (f := fun t => (x, t)) 0
    ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt

theorem cat_rise {f : E × ℝ → G} {x : E} (hf : CAt ∞ f (x, 0)) :
    CAt ∞ (rise f) (x, 0) := by
  refine (hf.divLast le_rfl).congr_of_eventuallyEq ?_
  have hd := ContDiffAt.eventually_smul_divLast hf.contDiffAt (by simp)
  filter_upwards [hf.ev, hd] with ⟨y, t⟩ hy h
  by_cases ht : t = 0
  · subst t
    rw [divLast_zero, rise_zero]
    exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      0 ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_id 0))).deriv
  · rw [rise, ite_eq_right ht, ← h, inv_smul_smul₀ ht]

end

/-! ### Full inputs for reduced passages -/

/-- Pulse parameters:
* j spin
* a longitudinal base
* w port perturbation
* l latitude coefficient (maintain j*l=ρ*t)
* t small scale -/
abbrev Pulse := ℝ × Pair × Port 3 × ℝ × ℝ

/-- Latitude argument. -/
def tilt (p : Pulse) : ℝ :=
  p.2.2.2.2 * p.2.2.2.1 * Center.area 3 p.2.2.1.1

/-- Full input. -/
def send (p : Pulse) : FullPort :=
  (((0, p.1), (arcsin (tilt p), 0)), (0, p.2.1) + p.2.2.2.2 • p.2.2.1)

section
variable {ρ j l t : ℝ}

theorem tilt_zero (j a w l) : tilt (j, a, w, l, 0) = 0 := by
  simp only [tilt, zero_mul]

theorem send_zero (j a w l) :
    send (j, a, w, l, 0) = (((0, j), 0), 0, a) := by
  simp only [send, tilt_zero, arcsin_zero, zero_smul, add_zero]
  rfl

theorem cd_tilt : ContDiff ℝ ∞ tilt := by
  unfold tilt
  have hc : ContDiff ℝ ∞ (Center.area 3) := by
    rw [funext Center.area_three]
    change ContDiff ℝ ∞ (fun x : Bend => x.1.1 * x.2.2 - x.2.1 * x.1.2)
    cd
  cd [hc]

theorem cat_send (j a w l) : CAt ∞ send (j, a, w, l, 0) := by
  have hc : CAt ω arcsin 0 :=
    ContDiffAt.cAt (contDiffAt_arcsin (by norm_num) zero_ne_one) (by simp)
  unfold send
  cd [hc, cd_tilt]
  exact tilt_zero ..

theorem hasDerivAt_send (j a w l) :
    HasDerivAt (fun t => send (j, a, w, l, t))
      (((0, (l * Center.area 3 w.1, 0)), w) : FullPort) 0 := by
  let r := l * Center.area 3 w.1
  have ha : HasDerivAt arcsin 1 0 := by
    simpa using hasDerivAt_arcsin (show (0 : ℝ) ≠ -1 by norm_num) zero_ne_one
  have ht : HasDerivAt (fun t => tilt (j, a, w, l, t)) r 0 := by
    simpa only [one_mul] using!
      ((hasDerivAt_id' (0 : ℝ)).mul_const l).mul_const (Center.area 3 w.1)
  have hr := ha.comp_of_eq 0 ht (tilt_zero ..).symm
  rw [one_mul] at hr
  have hw : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const w
  have h₁ := (hasDerivAt_const _ ((0, j) : Pair)).prodMk
    (hr.prodMk (hasDerivAt_const _ (0 : ℝ)))
  have h := h₁.prodMk (hw.const_add (0, a))
  exact h

theorem send_red {a w} (hj : j ≠ 0) (he : ρ * t = j * l)
    (hs : |tilt (j, a, w, l, t)| < 1) :
    let q := (j, (0, a) + t • w)
    FullPort.RedOK ρ q ∧ send (j, a, w, l, t) = FullPort.red ρ q := by
  have h : ρ * Center.area 3 ((0, a) + t • w).1 / j = tilt (j, a, w, l, t) := by
    rw [Prod.fst_add, zero_add, Prod.smul_fst, Center.area_smul]
    simp only [tilt]
    est [he, hj]
  dsimp only
  constructor
  · rw [← h, abs_div] at hs
    exact (div_lt_one (abs_pos.mpr hj)).mp hs
  · exact Prod.ext (Prod.ext rfl (Prod.ext (congrArg arcsin h.symm) rfl)) rfl

end

variable {m}

/-! ### Fee and plane helpers -/

namespace Leg
variable {L : Leg} {s s' : Side} {ρ ρ' h j : ℝ} {z : FullPort}

theorem At.fee_cont (hz : L.At m s ρ s' ρ' h z) (k : ℝ) :
    ContinuousAt (fun p : ℝ × FullPort => L.fee k p.1 p.2) (h, z) :=
  (continuousAt_const.mul hz.analytic_time.continuousAt).prodMk
    hz.analytic.continuousAt.fst.fst.fst

theorem fee_sign {d : Side} {k : ℝ} (ht : 0 < d.time (L.time h z)) (hk : 0 < k) :
    0 < d.time (L.fee k h z).1 := by
  cases d
  · exact mul_pos (pow_pos hk 3) ht
  · change 0 < -(k^3 * _)
    rw [← mul_neg]
    exact mul_pos (pow_pos hk 3) ht

theorem Around.every {δ} (ha : L.Around m s ρ s' ρ' h j δ) {d : Side}
    (hs : 0 < d.time δ.1) :
    ∀ᶠ p in 𝓝 (h, FullPort.plane (j, 0)),
      L.At m s ρ s' ρ' p.1 p.2 ∧ 0 < d.time (L.time p.1 p.2) := by
  rw [← ha.planar.time_plane] at hs
  have c := ha.eventually_at.self_of_nhds.analytic_time.continuousAt
  cases d
  · exact ha.eventually_at.and (c.eventually (lt_mem_nhds hs))
  · exact ha.eventually_at.and (c.neg.eventually (lt_mem_nhds hs))

theorem Planar.port {w w' δ} (hp : L.Planar h j w w' δ) :
    (L.out h (FullPort.plane (j, w))).2 = Port.incl w' := by
  rw [hp.out_plane]
  exact add_zero _

theorem Planar.port_zero {w δ} (hp : L.Planar h j w 0 δ) :
    (L.out h (FullPort.plane (j, w))).2 = 0 :=
  hp.port.trans (map_zero _)

end Leg

theorem send_plane {q : W} (hq : q.1 = 0) (j w l) :
    send (j, q.2, w, l, 0) = FullPort.plane (j, q) := by
  obtain ⟨v, a⟩ := q
  change v = _ at hq
  subst v
  rw [send_zero]
  rfl

theorem send_center (j w l) :
    send (j, 0, w, l, 0) = FullPort.plane (j, 0) :=
  send_plane (q := 0) rfl _ _ _

/-! ### Scale identities -/

namespace Setup
variable (g : Setup m)
include g

theorem b_pos : 0 < m.frame.b := g.frame.b_pos
theorem k₁ : -1/8 < m.frame.k₁ := by rw [m.frame_k₁]; est [g.nu]
theorem k₂ : m.frame.k₂ < -1/8 := k₂_lt g.nu

theorem per_pos : 0 < Turn.period m := period_pos g.nu
theorem weight_pos : 0 < weight m := by unfold weight Wedge.p; est [g.nu]
theorem rate_pos : 0 < rate m := mul_pos g.weight_pos g.per_pos

end Setup

theorem unitH_zero : unitH 0 = 0 := by simp [unitH]
theorem unitB_zero : unitB 0 = 0 := by simp [unitB]
theorem cd_unitH : ContDiff ℝ ∞ unitH := by unfold unitH; cd
theorem cd_unitB : ContDiff ℝ ∞ unitB := by unfold unitB; cd

section
variable (m) {ρ : ℝ}

theorem outer_zero_amp (ρ : ℝ) : outer m ρ 0 = (√ρ, 0) :=
  Prod.ext rfl (zero_mul _)

theorem cd_outer (ρ : ℝ) : ContDiff ℝ ∞ (outer m ρ) :=
  contDiff_const.prodMk (contDiff_id.mul contDiff_const)

theorem unitH_outer (hρ : 0 < ρ) (c) :
    unitH (outer m ρ c) = energy * ρ^2 := by simp only [unitH, outer, sq_sqrt hρ.le]

theorem unitB_outer (hρ : 0 < ρ) (c) :
    unitB (outer m ρ c) = c * ρ ^ (m.p - 1) := by
  simp only [unitB, outer]
  rw [mul_left_comm, sqrt_eq_rpow, ← rpow_add hρ,
    show 1/2 + weight m = m.p - 1 by unfold weight; ring]

theorem armBase_outer (hρ : 0 < ρ) (s c) :
    armBase m s ρ c =
      (armCuts.arm s m (unitH (outer m ρ c)) (unitB (outer m ρ c))).2 := by
  rw [unitH_outer m hρ, unitB_outer m hρ]
  rfl

private theorem mul_exp_rpow (hρ : 0 < ρ) (c t p : ℝ) :
    c * (ρ * exp t) ^ p = c * ρ ^ p * exp (p*t) := by
  rw [mul_rpow hρ.le (exp_pos t).le, ← exp_mul, mul_comm t, mul_assoc]

theorem armBase_next (hρ : 0 < ρ) (s c t) :
    armBase m s (ρ * exp t) c =
      (armCuts.arm s m
        (unitH (outer m ρ c) * exp (2*t))
        (unitB (outer m ρ c) * exp ((m.p - 1)*t))).2 := by
  unfold armBase ArmCuts.armAt
  rw [unitH_outer m hρ, unitB_outer m hρ, mul_pow, mul_exp_rpow hρ, ← mul_assoc,
    two_mul t, exp_add, ← sq]

theorem sqrt_mul_exp (hρ : 0 < ρ) (t) :
    √(ρ * exp t) = √ρ * exp (t/2) := by
  rw [sqrt_mul hρ.le, sqrt_eq_rpow (x := exp t), ← exp_mul, mul_one_div]

theorem fromRight_outer (hρ : 0 < ρ) (c j) :
    fromRight (period m) (rate m) j (outer m ρ c) =
      outer m (ρ * exp (-period m * j)) c := by
  unfold outer
  rw [sqrt_mul_exp hρ, mul_exp_rpow hρ,
      show -period m * j / 2 = -(period m / 2) * j by ring,
      show weight m * (-period m * j) = -rate m * j by unfold rate; ring]
  exact Prod.ext (mul_comm ..) (mul_comm ..)

end

theorem Setup.outer_tends (g : Setup m) (c : ℝ) :
    Tendsto (fun q : Pair => outer m q.1 q.2) (𝓝 (0, c)) (𝓝 0) := by
  have h : ContinuousAt (fun q : Pair => outer m q.1 q.2) (0, c) :=
    continuousAt_fst.sqrt.prodMk
      (continuousAt_snd.mul (continuousAt_fst.rpow_const (.inr g.weight_pos.le)))
  simpa [ContinuousAt, outer, g.weight_pos.ne', Prod.mk_zero_zero] using h

/-! ### Port scaling -/

def fromCut (m : Wedge) (ρ : ℝ) : Port 3 →L[ℝ] State :=
  √ρ • normalized m.frame.b

section
variable {ρ : ℝ}

theorem toCut_apply (m : Wedge) (ρ x) :
    toCut m ρ x = (√ρ)⁻¹ • raw m.frame.b x := rfl

theorem fromCut_apply (m : Wedge) (ρ x) :
    fromCut m ρ x = √ρ • normalized m.frame.b x := rfl

theorem Setup.to_from (g : Setup m) (hρ : 0 < ρ) (w) :
    toCut m ρ (fromCut m ρ w) = w := by
  rw [toCut_apply, fromCut_apply, map_smul, inv_smul_smul₀ (sqrt_pos.mpr hρ).ne',
    raw_normalized g.b_pos.ne']

theorem Setup.from_to (g : Setup m) (hρ : 0 < ρ) (x) :
    fromCut m ρ (toCut m ρ x) = x := by
  rw [fromCut_apply, toCut_apply, map_smul, smul_inv_smul₀ (sqrt_pos.mpr hρ).ne',
    normalized_raw g.b_pos.ne']

theorem toCut_mul (m : Wedge) (hρ : 0 < ρ) (r x) :
    toCut m (ρ*r) x = (√ρ)⁻¹ • toCut m r x := by
  rw [toCut_apply, toCut_apply, sqrt_mul hρ.le, mul_inv, smul_smul]

private theorem bendD_flip (b : ℝ) (x : Bend) :
    bendD b (bendFlip x) = bendFlip (bendD b x) :=
  Prod.ext rfl (map_neg (velocity b) x.2)

theorem raw_flip (b : ℝ) (x) :
    raw b (stateFlip x) = Port.equator 3 (raw b x) :=
  Prod.ext (bendD_flip b _) rfl

theorem fromCut_flip (m : Wedge) (ρ x) :
    fromCut m ρ (Port.equator 3 x) = stateFlip (fromCut m ρ x) := by
  rw [fromCut_apply, fromCut_apply, map_smul]
  exact congrArg (√ρ • ·) (raw_flip _ _)

theorem Setup.toCut_split (g : Setup m) (hρ : 0 < ρ) {f : Bend → State}
    (hf : SplitBend (fun x => (f x).1)) :
    SplitBend (fun x => (toCut m ρ (f x)).1) := by
  let L : Bend →L[ℝ] Bend := (√ρ)⁻¹ • bendD m.frame.b
  let K (x : Bend) := (fromCut m ρ (x, 0)).1
  have hi : Function.LeftInverse K L := fun x => by
    change (fromCut m ρ (toCut m ρ (x, 0))).1 = x
    rw [g.from_to hρ]
  have hL : SplitBend L := ⟨mixes_clm _, fun x => by
    simp only [L, smul_apply, map_smul]
    exact congrArg ((√ρ)⁻¹ • ·) (bendD_flip _ _), hi.injective⟩
  exact hL.comp hf

end

/-! ### Arm contribution at the ends -/

theorem Setup.cat_arm (g : Setup m) (s : Side) :
    CAt ∞ (fun p : Pair => armCuts.arm s m p.1 p.2) (0, 0) :=
  AnalyticAt.cAt (g.arm.analytic s (g.arm.zero g.pos))

theorem Setup.arm_zero (g : Setup m) (s : Side) :
    ∀ᶠ H in 𝓝 0, armCuts.arm s m H 0 = 0 := by
  have h : ContinuousAt (fun H : ℝ => (H, (0 : ℝ))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  exact (h.eventually ((g.arm.open_small m).mem_nhds (g.arm.zero g.pos))).mono
    fun _ h => g.arm.arm_zero s h

theorem Setup.site_zero (g : Setup m) (s : Side) :
    ∀ᶠ ρ in 𝓝 0, ∀ σ u x, site m s ρ σ u 0 x = bare m s ρ σ u x := by
  have h : Tendsto (fun ρ : ℝ => energy * ρ^2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ)) |>.pow 2).const_mul energy
  filter_upwards [h.eventually (g.arm_zero s)] with ρ hρ σ u x
  rw [site, armBase, ArmCuts.armAt, zero_mul, hρ, Prod.snd_zero, Prod.mk_zero_zero, zero_add]
  rfl

private def adjust (m : Wedge) (s : Side) (B : ℝ) (a : Pair) : Port 3 :=
  let k := rise (fun p : Pair => (armCuts.arm s m p.1 p.2).2) (unitH a, unitB a)
  (0, (B*a.2) • k)

private theorem cat_adjust (g : Setup m) (s B) :
    CAt ∞ (adjust m s B) 0 := by
  have h := cat_rise (g.cat_arm s).snd
  rw [show ((0, 0) : Pair) = (unitH 0, unitB 0) by rw [unitH_zero, unitB_zero]] at h
  exact CAt.const.prodMk ((CAt.const.mul CAt.id.snd).smul
    (h.fun_comp (f := fun a => (unitH a, unitB a)) 0 ((ContDiff.cAt cd_unitH).prodMk
      (ContDiff.cAt cd_unitB))))

private theorem adjust_eq (s : Side) {B ρ σ : ℝ} (c)
    (he : ρ = σ * B) (hρ : 0 < ρ)
    (hz : armCuts.arm s m (energy * ρ^2) 0 = 0) :
    (σ * (√ρ)⁻¹) • adjust m s B (outer m ρ c) = (0, armBase m s ρ c) := by
  rw [armBase_outer m hρ, adjust, unitH_outer m hρ]
  refine Prod.ext (smul_zero _) ?_
  have e : σ * (√ρ)⁻¹ * (B * (outer m ρ c).2) = unitB (outer m ρ c) := by
    have u : σ * (√ρ)⁻¹ * B = √ρ := by est [hρ, he]
    rw [← mul_assoc, u]
    rfl
  dsimp only [Prod.smul_snd]
  rw [smul_smul, e, rise_mul]
  simp only [hz, Prod.snd_zero, sub_zero]

private theorem conv_outer (g : Setup m) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    {P : Type} [FastBox P] {p : P} {c : P → ℝ} (hc : CAt ∞ c p) :
    CConv ∞ atTop p (fun n t => outer m (ρ n) (c t)) (fun _ => 0) := by
  have h₁ : Tendsto (fun n => √(ρ n)) atTop (𝓝 0) := by simpa using hρ.sqrt
  have h₂ : Tendsto (fun n => ρ n ^ weight m) atTop (𝓝 0) := by
    simpa [g.weight_pos.ne'] using hρ.rpow_const (.inr g.weight_pos.le)
  exact conv_limit ((cConv_const h₁).prodMk ((cConv_fixed hc).mul (cConv_const h₂)))
    (.of_forall fun _ => Prod.ext rfl (mul_zero _))

/-- Move the inner endpoint to bare coordinates. The arm term drops out of the
limiting law by the positive decay weight. -/
theorem Setup.bare_inner (g : Setup m) (s : Side)
    {σ : ℕ → ℝ} (hs : ∀ n, 0 < σ n) (ht : Tendsto σ atTop (𝓝 0)) {B : ℝ} (hB : 0 < B)
    {P : Type} [FastBox P] {p : P} {c : P → ℝ} (hc : CAt ∞ c p)
    {x : ℕ → P → State} {f} (hx : CConv ∞ atTop p x f) :
    ∃ y, CConv ∞ atTop p y f ∧ ∀ᶠ n in atTop, ∀ u t,
      site m s (σ n * B) (σ n) u (c t) (x n t) = bare m s (σ n * B) (σ n) u (y n t) := by
  have hρ : Tendsto (fun n => σ n * B) atTop (𝓝 0) := by simpa using ht.mul_const B
  have ha : adjust m s B 0 = 0 := by
    simp only [adjust, Prod.snd_zero, mul_zero, zero_smul, Prod.mk_zero_zero]
  have hw := ((conv_outer g hρ hc).post (cConv_fixed (cat_adjust g s B))).clm
    (normalized m.frame.b)
  refine ⟨_, conv_limit (hw.add hx) ?_, ?_⟩
  · apply Eventually.of_forall
    intro t
    simp only [ha, map_zero, zero_add]
  have hH : Tendsto (fun n => energy * (σ n * B)^2) atTop (𝓝 0) := by
    simpa using (hρ.pow 2).const_mul energy
  filter_upwards [hH.eventually (g.arm_zero s)] with n hn u t
  rw [site, bare, map_add, smul_add,
    toCut_apply _ _ (normalized _ _), raw_normalized g.b_pos.ne', smul_smul,
    adjust_eq s (c t) rfl (mul_pos (hs _) hB) hn]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
