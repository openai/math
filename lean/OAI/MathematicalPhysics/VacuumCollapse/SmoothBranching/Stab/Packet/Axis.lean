module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet.TraceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet.Flag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Horizon dynamics and profile test

Physical indicial model, recurrence and vanishing, for Hg3.
See `Model.visible`. Includes transport growth calculus; see `Band`.

* Nonpole angles are dense. In the past they approach the source summably
  fast, locally uniformly.
* The scalar contact cocycle, divided by its source rate, converges there
  to a positive continuous ratio.
* The model solution off the horizon obeys an approximate recurrence,
  reducing Sobolev regularity to a test on its scaled limits.
* At the zoom, rewrite scaled limit as a function on a slot; along
  longitudinal lines this limit decays toward either infinity. A
  visibility criterion in terms of longitudinal moments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Geometry Set Filter
open scoped Topology ContDiff
open scoped FastInstances

abbrev Ang := {x : V 3 // rad x = 1}

scoped instance : CompactSpace Ang :=
  isCompact_iff_compactSpace.mp (isCompact_rad_eq 1)

namespace Axis

variable {a : Axis}

/-- Marked angles (normalized so available without hypotheses). -/
def N (a : Axis) : Ang := ⟨angle (a.src 0), rad_angle _⟩

def S (a : Axis) : Ang := ⟨angle (a.sink 0), rad_angle _⟩

def step (a : Axis) (x : Ang) (t : ℝ) : Ang :=
  ⟨_, a.h.rad_step a.g 0 x t⟩

def f (a : Axis) (n : ℤ) (x : Ang) :=
  a.step x (n * a.P)

def r (a : Axis) (n : ℤ) (x : Ang) :=
  a.h.m a.g 0 x (n * a.P)

def Nonpole (a : Axis) (x : Ang) : Prop := x ≠ a.N ∧ x ≠ a.S

namespace Good

variable (ha : a.Good)
include ha

lemma P_pos : 0 < a.P := ha.pole.periodic.pos

lemma kappa_pos : 0 < a.κ := ha.pole.numbers.valid.κ_pos

lemma time : Tendsto (fun n : ℕ => n * a.P) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const ha.P_pos

lemma coe_N : a.N.1 = a.src 0 := angle_eq (ha.pole.ns.sourcePole.orbit.rad _)

lemma coe_S : a.S.1 = a.sink 0 := angle_eq (ha.pole.ns.sinkPole.orbit.rad _)

lemma step_N (t) : (a.step a.N t).1 = a.src t := by
  change a.h.step a.g 0 a.N t = _
  rw [ha.coe_N, ha.pole.ns.sourcePole.orbit.step]

lemma step_S (t) : (a.step a.S t).1 = a.sink t := by
  change a.h.step a.g 0 a.S t = _
  rw [ha.coe_S, ha.pole.ns.sinkPole.orbit.step]

lemma r_N : a.r 1 a.N = Real.exp (a.κ * a.P) := by
  rw [r, ha.coe_N, Int.cast_one, one_mul, ha.pole.m_src]

lemma r_S : a.r 1 a.S = Real.exp (a.k * a.P) := by
  rw [r, ha.coe_S, Int.cast_one, one_mul, ha.pole.m_sink]

variable [Sheet.PoleAPI]

lemma f_N (n) : a.f n a.N = a.N := by
  apply Subtype.ext
  rw [f, ha.step_N, ha.coe_N, ha.pole.laws.periodic_src.int_mul_eq]

lemma f_S (n) : a.f n a.S = a.S := by
  apply Subtype.ext
  rw [f, ha.step_S, ha.coe_S, ha.pole.laws.periodic_sink.int_mul_eq]

lemma tends_N {x : Ang} (hx : x ≠ a.S) :
    Tendsto (fun n : ℕ => a.f (-n) x) atTop (𝓝 a.N) := by
  have hn : x.1 ≠ a.sink 0 := ha.coe_S ▸ fun h => hx (Subtype.ext h)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨T,hT⟩ := ha.pole.ns.backward x.2 hn _ (half_pos hε)
  filter_upwards [ha.time.eventually (eventually_ge_atTop T)] with n h
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [Subtype.dist_eq, ha.coe_N, ←ha.pole.laws.periodic_src.int_mul_eq (-n)]
  exact hT _ (by simpa using h)

lemma tends_S {x : Ang} (hx : x ≠ a.N) :
    Tendsto (fun n : ℕ => a.f n x) atTop (𝓝 a.S) := by
  have hn : x.1 ≠ a.src 0 := ha.coe_N ▸ fun h => hx (Subtype.ext h)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨T,hT⟩ := ha.pole.ns.forward x.2 hn _ (half_pos hε)
  filter_upwards [ha.time.eventually (eventually_ge_atTop T)] with n h
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [Subtype.dist_eq, ha.coe_S, ←ha.pole.laws.periodic_sink.int_mul_eq n]
  exact hT _ (by simpa using h)

end Good

/-! ## Flow identities -/

structure Laws (a : Axis) : Prop where
  step_self (x) : a.step x 0 = x
  m_self (x : Ang) : a.h.m a.g 0 x 0 = 1
  m_pos (x : Ang) (t) : 0 < a.h.m a.g 0 x t
  f_add (n m x) : a.f (n + m) x = a.f n (a.f m x)
  r_add (n m x) : a.r (n + m) x = a.r n (a.f m x) * a.r m x
  step_reg (x : Ang) (t) :
    ContDiffAt ℝ 1 (Function.uncurry (a.h.step a.g 0)) (x.1,t)
  m_reg (x : Ang) (t) :
    ContDiffAt ℝ 1 (Function.uncurry (a.h.m a.g 0)) (x.1,t)

private lemma period_iter {E : Type} {g : ℝ → V 3 → ℝ → E} {P : ℝ}
    (h : ∀ s x t, g (s+P) x (t+P) = g s x t)
    (n : ℤ) (x) (t) : g (n * P) x (t + n * P) = g 0 x t := by
  have hp : Function.Periodic (fun r => g r x (t+r)) P :=
    fun r => by simp only [←add_assoc, h]
  simpa only [add_zero] using hp.int_mul_eq n

open Geometry.Sheet Bichar in
private lemma cd_mult {g : Met} {h : Sheet} (hh : h.Raw g) (x : Ang) (t : ℝ) :
    ContDiffAt ℝ 1 (tri (h.m g)) (0,x.1,t) := by
  exact (hh.lives 0 x t).mult_cd1.comp _ (f := fun v : StepArg =>
    (v.1, h.phase v.1 v.2.1, v.2.2)) (hh.cd_phase_input _ x.2 t)

open Geometry.Sheet in
private lemma slice0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → V 3 → ℝ → E} {x : V 3} {t : ℝ} (h : ContDiffAt ℝ 1 (tri g) (0,x,t)) :
    ContDiffAt ℝ 1 (Function.uncurry (g 0)) (x,t) :=
  h.comp _ (f := fun p => ((0:ℝ),p)) (contDiffAt_const.prodMk contDiffAt_id)

lemma Good.laws [Sheet.RayAPI] (ha : a.Good) : a.Laws := by
  have hv := ha.pole.valid.raw
  refine ⟨?_, fun x => hv.m_self .., fun x t => hv.m_pos .., ?_, ?_, ?_, ?_⟩
  · intro x
    exact Subtype.ext ((hv.step_self ..).trans (angle_eq x.2))
  · intro n m x
    apply Subtype.ext
    change a.h.step a.g 0 x _ = a.h.step a.g 0 (a.h.step a.g 0 x _) _
    rw [Int.cast_add, add_mul, ← hv.step_comp _ _ (m*a.P),
      period_iter (hv.step_period ha.pole.periodic)]
  · intro n m x
    change a.h.m a.g 0 x _ = a.h.m a.g 0 (a.h.step a.g 0 x _) _ * a.h.m a.g 0 x _
    rw [Int.cast_add, add_mul, hv.m_comp 0 _ (m*a.P),
      period_iter (hv.m_period ha.pole.periodic), mul_comm]
  · exact fun x t => slice0 (hv.cd_step 0 x.2 t)
  · exact fun x t => slice0 (cd_mult hv x t)

namespace Good

variable [Sheet.RayAPI] (ha : a.Good)
include ha

lemma f_zero (x) : a.f 0 x = x := by
  rw [f, Int.cast_zero, zero_mul, ha.laws.step_self]

lemma r_zero (x) : a.r 0 x = 1 := by
  rw [r, Int.cast_zero, zero_mul, ha.laws.m_self]

lemma r_pos (n x) : 0 < a.r n x :=
  ha.laws.m_pos x _

omit ha [Sheet.RayAPI] in
lemma angles_cont {E : Type} [TopologicalSpace E] (g : V 3 → ℝ → E)
    (hg : ∀ (x : Ang) t, ContinuousAt (Function.uncurry g) (x.1,t)) :
    Continuous (fun z : Ang × ℝ => g z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,t⟩
  have h : ContinuousAt (fun z : Ang × ℝ => (z.1.1,z.2)) (x,t) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt
  exact (hg x t).tendsto.comp h.tendsto

lemma c_m : Continuous (fun z : Ang × ℝ => a.h.m a.g 0 z.1 z.2) :=
  angles_cont (a.h.m a.g 0) (fun x t => (ha.laws.m_reg x t).continuousAt)

lemma c_step : Continuous (fun z : Ang × ℝ => a.step z.1 z.2) := by
  unfold step
  apply Continuous.subtype_mk
  exact angles_cont (a.h.step a.g 0) (fun x t => (ha.laws.step_reg x t).continuousAt)

omit ha [Sheet.RayAPI] in
lemma angles_fixed {E : Type} [TopologicalSpace E] (g : Ang → ℝ → E)
    (hg : Continuous (fun z : Ang × ℝ => g z.1 z.2)) (t) :
    Continuous (fun x => g x t) :=
  hg.comp₂ continuous_id continuous_const

lemma c_f (n) : Continuous (a.f n) :=
  angles_fixed a.step ha.c_step (n*a.P)

lemma c_r (n) : Continuous (a.r n) :=
  angles_fixed (fun x => a.h.m a.g 0 x) ha.c_m (n*a.P)

variable [Sheet.PoleAPI]

omit [Sheet.PoleAPI] in
lemma r_neg (n x) : a.r (-n) (a.f n x) * a.r n x = 1 := by
  rw [← ha.laws.r_add, neg_add_cancel, ha.r_zero]

lemma expands (x) : Tendsto (fun n : ℕ => a.r n x) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let c := max b 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨T,hT⟩ := ha.pole.laws.decay_mult ha.kappa_pos _ (inv_pos.mpr hc)
  filter_upwards [ha.time.eventually (eventually_ge_atTop T)] with n hn
  apply (le_max_left b 1).trans
  have h : a.r (-n) (a.f n x) ≤ c⁻¹ := by
    unfold r
    simpa [Sheet.exponential] using
      hT 0 (a.f n x) ((-(n:ℤ) : ℝ)*a.P) (a.f n x).2 (by simpa using hn)
  rw [←mul_le_mul_iff_right₀ (ha.r_pos (-n) (a.f n x)), ha.r_neg, ←le_div_iff₀ hc]
  simpa using h

lemma dense : Dense {x | a.Nonpole x} := by
  let x : Ang := ⟨Sheet.hor 0, Sheet.rad_hor 0⟩
  have hN : x ≠ a.N := by
    intro h
    have hc := ha.pole.near_src 0
    rw [← ha.coe_N, ← h] at hc
    have := ((norm_le_pi_norm _ (0 : Fin 3)).trans (norm_le_rad _)).trans_lt hc
    norm_num [x, Sheet.hor, Sheet.N] at this
  have hS : x ≠ a.S := by
    intro h
    have hc := ha.pole.near_sink 0
    rw [← ha.coe_S, ← h] at hc
    have := ((norm_le_pi_norm _ (0 : Fin 3)).trans (norm_le_rad _)).trans_lt hc
    norm_num [x, Sheet.hor, Sheet.N] at this
  have h (n) : a.Nonpole (a.f n x) := by
    have hh : a.f (-n) (a.f n x) = x := by
      rw [← ha.laws.f_add, neg_add_cancel, ha.f_zero]
    constructor <;> intro hn
    · rw [hn, ha.f_N] at hh; exact hN hh.symm
    · rw [hn, ha.f_S] at hh; exact hS hh.symm
  intro y
  by_cases hn : y = a.N
  · rw [hn]
    exact mem_closure_of_tendsto (ha.tends_N hS) (Eventually.of_forall fun _ => h _)
  by_cases hs : y = a.S
  · rw [hs]
    exact mem_closure_of_tendsto (ha.tends_S hN) (Eventually.of_forall fun _ => h _)
  exact subset_closure ⟨hn,hs⟩

/-! ## Summability along the past -/

omit ha [Sheet.RayAPI] [Sheet.PoleAPI] in
lemma slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : V 3 → ℝ → E}
    {x : V 3} {t : ℝ} (h : ContDiffAt ℝ 1 (Function.uncurry g) (x,t)) :
    ContDiffAt ℝ 1 (fun y => g y t) x :=
  h.comp (f := fun y => (y,t)) x (contDiffAt_id.prodMk contDiffAt_const)

lemma contraction : ∃ m : ℕ, m ≠ 0 ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ x, dist x a.N < δ → dist (a.f (-m) x) a.N ≤ (1/2) * dist x a.N := by
  obtain ⟨T,hT⟩ := ha.pole.ns.sourcePole.decays (1/4) (by norm_num)
  obtain ⟨m,hm,mt⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ha.time.eventually (eventually_ge_atTop T))).exists
  refine ⟨m,hm.ne',?_⟩
  let t : ℝ := ((-(m:ℤ) : ℤ) : ℝ) * a.P
  have hb := hT 0 t (by simpa [t] using mt)
  rw [← ha.coe_N] at hb
  obtain ⟨s,hs,h⟩ := (slice (ha.laws.step_reg a.N t)).exists_lipschitzOnWith_of_nnnorm_lt
    ⟨1/2,by norm_num⟩ (show a.h.b a.g 0 a.N t < 1/2 from lt_of_le_of_lt hb (by norm_num))
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ,pos,fun x hx => ?_⟩
  nth_rw 1 [← ha.f_N (-m)]
  rw [Subtype.dist_eq, Subtype.dist_eq]
  exact h.dist_le_mul x (sub hx) a.N (mem_of_mem_nhds hs)

lemma summable_back {x : Ang} (hx : x ≠ a.S) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ᶠ y in 𝓝 x, ∀ n : ℕ, dist (a.f (-n) y) a.N ≤ g n := by
  obtain ⟨m,hm,δ,hδ,h⟩ := ha.contraction
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (ha.tends_N hx) δ hδ)
  have ev : ∀ᶠ y in 𝓝 x, ∀ n ∈ Ico K (K+m), dist (a.f (-n) y) a.N < δ := by
    rw [eventually_all_finite (finite_Ico ..)]
    exact fun n hn => (ha.c_f (-n)).continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds (hK n hn.1))
  let q := (1/2:ℝ) ^ (m:ℝ)⁻¹
  have qp : 0 < q := by unfold q; positivity
  have qlt : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hm))
  have qm : q ^ m = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) hm
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((continuous_id.dist (continuous_const (y:=a.N))).continuousOn)
  have Cp := (norm_nonneg _).trans (hC a.N trivial)
  let B := C / q ^ (K+m)
  have init (z : Ang) {n : ℕ} (hn : n < K+m) : dist z a.N ≤ B * q^n := by
    apply (le_abs_self _).trans ((hC z trivial).trans _)
    unfold B
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos qp _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one qp.le qlt.le hn.le) Cp
  refine ⟨_,(summable_geometric_of_lt_one qp.le qlt).mul_left B,?_⟩
  filter_upwards [ev] with y hy
  intro n
  suffices dist (a.f (-n) y) a.N ≤ B * q^n ∧
      (K ≤ n → dist (a.f (-n) y) a.N < δ) from this.1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < K+m
    · exact ⟨init _ hn, fun hn' => hy n ⟨hn',hn⟩⟩
    obtain ⟨p,hp,rfl⟩ : ∃ p, K ≤ p ∧ n = p+m := ⟨n-m,by omega,by omega⟩
    obtain ⟨lo,hi⟩ := ih p (by omega)
    have hh := h _ (hi hp)
    rw [Nat.cast_add, neg_add_rev, ha.laws.f_add, pow_add, qm, ← mul_assoc,
      mul_comm _ (1/2:ℝ)]
    refine ⟨hh.trans (mul_le_mul_of_nonneg_left lo (by norm_num)), fun _ => hh.trans_lt ?_⟩
    linarith only [hδ, hi hp]

variable {E : Type} [NormedAddCommGroup E]

lemma errors {x : Ang} (hx : x ≠ a.S) {b : Ang → E} (hb : LocallyLipschitz b) :
    ∃ g : ℕ → ℝ, Summable g ∧ ∀ᶠ y in 𝓝 x, ∀ n : ℕ,
      ‖b (a.f (-n) y) - b a.N‖ ≤ g n := by
  obtain ⟨C,hC⟩ := hb.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ
  obtain ⟨g,hg,ev⟩ := ha.summable_back hx
  refine ⟨_, hg.mul_left (C:ℝ), ?_⟩
  filter_upwards [ev] with y hy
  intro n
  rw [← dist_eq_norm_sub]
  exact (hC.dist_le_mul _ trivial _ trivial).trans
    (mul_le_mul_of_nonneg_left (hy n) C.coe_nonneg)

omit ha [Sheet.RayAPI] [Sheet.PoleAPI] in
lemma angular [NormedSpace ℝ E] {g : V 3 → E}
    (h : ∀ x : Ang, ContDiffAt ℝ 1 g x) : LocallyLipschitz fun x : Ang => g x := by
  intro x
  obtain ⟨C,s,hs,hC⟩ := (h x).exists_lipschitzOnWith
  exact ⟨C,_,continuous_subtype_val.continuousAt.preimage_mem_nhds hs,
    fun _ hy _ hz => hC hy hz⟩

lemma series [CompleteSpace E] {x : Ang} (hx : x ≠ a.S)
    {b : Ang → E} (hb : LocallyLipschitz b) :
    let F := fun (n : ℕ) y => b (a.f (-n) y) - b a.N
    ContinuousAt (fun y => ∑' n, F n y) x ∧
    Tendsto (fun z : ℕ × Ang => ∑ i ∈ Finset.range z.1, F i z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (∑' i, F i x)) := by
  intro F
  obtain ⟨g,hg,s,hs,h⟩ : ∃ g : ℕ → ℝ, Summable g ∧
      ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ n, ‖F n y‖ ≤ g n :=
    let ⟨g,hg,h⟩ := ha.errors hx hb
    ⟨g,hg,_,h,fun _ hy => hy⟩
  have u := tendstoUniformlyOn_tsum_nat hg (fun n y hy => h y hy n)
  have c : ContinuousAt (fun y => ∑' n, F n y) x :=
    (u.continuousOn (Frequently.of_forall fun _ => Continuous.continuousOn
      (continuous_finsetSum _ fun _ _ => (hb.continuous.comp
        (ha.c_f _)).sub continuous_const))).continuousAt hs
  refine ⟨c, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.mp u _ (half_pos hε)),
    tendsto_snd.eventually (Metric.tendsto_nhds.mp c _ (half_pos hε)),
    tendsto_snd.eventually (eventually_mem_set.mpr hs)] with z hn hc hz
  specialize hn _ hz
  rw [dist_comm] at hn
  exact (dist_triangle _ _ _).trans_lt (add_halves ε ▸ add_lt_add hn hc)

end Good

/-! ## Contact ratio -/

def ratio (a : Axis) (x : Ang) : ℝ :=
  Real.exp (∑' n : ℕ, (Real.log (a.r (-1) (a.f (-n) x)) - Real.log (a.r (-1) a.N)))

lemma ratio_pos (a : Axis) (x : Ang) : 0 < a.ratio x := Real.exp_pos _

namespace Good

variable [Sheet.RayAPI] (ha : a.Good)
include ha

lemma ll_log (n : ℤ) : LocallyLipschitz fun x : Ang => Real.log (a.r n x) := by
  apply angular (g := fun x => Real.log (a.h.m a.g 0 x (n*a.P)))
  intro x
  exact (slice (ha.laws.m_reg x _)).log (ha.r_pos n x).ne'

variable [Sheet.PoleAPI]

lemma c_ratio {x : Ang} (hx : x ≠ a.S) : ContinuousAt a.ratio x :=
  (ha.series hx (ha.ll_log (-1))).1.rexp

lemma ratio_tends {x : Ang} (hx : x ≠ a.S) :
    Tendsto (fun z : ℕ × Ang => Real.exp (z.1 * (a.κ * a.P)) * a.r (-z.1) z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (a.ratio x)) := by
  apply (ha.series hx (ha.ll_log (-1))).2.rexp.congr
  rintro ⟨n,y⟩
  change Real.exp (∑ i ∈ Finset.range n,
    (Real.log (a.r (-1) (a.f (-i) y)) - Real.log (a.r (-1) a.N))) =
      Real.exp (n * (a.κ * a.P)) * a.r (-n) y
  induction n with
  | zero => simp [ha.r_zero]
  | succ n ih =>
    have hv := ha.r_neg 1 a.N
    rw [ha.f_N, ha.r_N] at hv
    rw [Finset.sum_range_succ, Real.exp_add, ih, Real.exp_sub, Real.exp_log (ha.r_pos ..),
      Real.exp_log (ha.r_pos ..), div_eq_mul_inv, (inv_eq_of_mul_eq_one_right hv),
      Nat.cast_succ, Nat.cast_succ, neg_add_rev, ha.laws.r_add, add_mul, one_mul, Real.exp_add]
    ring

end Good

lemma loc_zero (a : Axis) (t x) : a.loc t x 0 = (a.h.phase t x).1 := by
  rw [loc, zero_div, add_zero, Sheet.phase_fst]

namespace Good

variable (ha : a.Good)
include ha

lemma loc_seam (x b) : a.loc a.P x b = a.loc 0 x b := by
  have h := congrArg (fun h : Sheet => h.state (0,x)) ha.pole.periodic.sheet
  change a.h.state (0+a.P,x) = a.h.state (0,x) at h
  rw [zero_add] at h
  simp only [loc, Sheet.facing, Sheet.r, Sheet.p, h]

lemma loc_cont (t) : Continuous (fun z : Ang × ℝ => a.loc t z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hx : ContinuousAt (fun z : Ang × ℝ => z.1.1) z :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  have hs : ContinuousAt (fun z : Ang × ℝ => a.h.state (t,z.1)) z :=
    (ha.reg t z.1.2).continuousAt.comp
      (f := fun z : Ang × ℝ => (t,z.1.1)) (continuousAt_const.prodMk hx)
  have hg : ContinuousAt (fun z : Ang × ℝ => angle z.1) z := by
    simp_rw [show ∀ x : Ang, angle x = x.1 from fun x => angle_eq x.2]
    exact hx
  have hf : ContinuousAt (fun z : Ang × ℝ => a.h.facing t z.1) z :=
    (continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp (hs.snd.prodMk hg).tendsto
  exact (hs.fst.add (continuousAt_snd.div hf (ha.facing _ _ z.1.2).ne')).smul hg

variable [Sheet.RayAPI]

lemma path_zero (x : Ang) (b) : a.path 0 x b 0 = a.loc 0 x b := by
  change a.loc _ (a.step x 0) _ = _
  rw [ha.laws.step_self, ha.laws.m_self, one_mul]

lemma ll_f (n) : LocallyLipschitz (a.f n) := by
  have h : LocallyLipschitz (fun x : Ang => a.h.step a.g 0 x (n*a.P)) :=
    angular (fun x => slice (ha.laws.step_reg x _))
  intro x
  obtain ⟨K,s,hs,h⟩ := h x
  refine ⟨K,s,hs,?_⟩
  intro y hy z hz
  rw [Subtype.edist_eq]
  exact h hy hz

end Good

lemma path_P (x : Ang) (b) : a.path 0 x b a.P = a.loc a.P (a.f 1 x) (a.r 1 x * b) := by
  rw [f, r, Int.cast_one, one_mul]
  rfl

end Axis

/-! ## Collaring on the torus -/

open Micro

lemma cell_compact : IsCompact cell := by
  simpa only [cell, Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : V 3) (1/2)

lemma cell_repr (x : V 3) : ∃ y ∈ cell, ∃ k, x = y + grid k := by
  let k : Λ 3 := fun i => round (x i)
  refine ⟨x - grid k, ?_, k, (sub_add_cancel ..).symm⟩
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
    fun i => abs_sub_round (x i)

namespace Tube.Good

variable {a : Axis} {u : Tube} (hu : u.Good a)
include hu

lemma on (t x) (hx : rad x = 1) : u.b t (a.h.phase t x).1 = 0 := by
  rw [← a.loc_zero]
  exact hu.loc_b _ _ _ hx (by rw [abs_zero]; exact hu.pos.le)

lemma grad_ne (ha : a.Good) (t x) (hx : u.b t x = 0) :
    SmoothBranching.grad (u.b t) x ≠ 0 := by
  obtain ⟨y,hy,k,rfl⟩ := cell_repr x
  rw [hu.smooth_b.per] at hx
  have h : SmoothBranching.grad (u.b t) (y+grid k) = SmoothBranching.grad (u.b t) y := by
    funext i
    unfold SmoothBranching.grad pd
    rw [← fderiv_comp_add_right, show (fun x => u.b t (x+grid k)) = u.b t from
      funext fun x => hu.smooth_b.per t x k]
  obtain ⟨he,hr⟩ := hu.repr t y hy (by rw [hx, abs_zero]; exact hu.pos.le)
  rw [hx, a.loc_zero] at hr
  rw [h, ← hr, hu.grad _ _ he]
  exact ha.pole.valid.p_ne _ _

end Tube.Good

/-! ## Matching to an angular cocycle -/

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The lower-order term is constant transversally. With seam factor
`z`, the angular transport has the one-step matrix of `F`. -/
structure Match (a : Axis) (u : Tube) (F : FlagCocycle I Ang)
    (L : ℝ → V 3 → Matrix I I ℂ) (z : ℂ) : Prop where
  step : F.f = a.f
  unit : ‖z‖ = 1
  collar (t x b) : rad x = 1 → |b| ≤ u.ε →
    L t (a.loc t x b) = L t (a.h.phase t x).1
  along (x : Ang) (v : I → ℂ) : ∃ w : ℝ → I → ℂ, z • w 0 = v ∧
    w a.P = F.a 1 x *ᵥ v ∧ ∀ t,
      HasDerivAt w (L t (a.h.phase t (a.step x t)).1 *ᵥ w t) t

/-- Model solution matching the angular cocycle on the collar. -/
structure Model (a : Axis) (u : Tube) (F : FlagCocycle I Ang)
    (s : Singular I) : Prop where
  axis : a.Good
  tube : u.Good a
  good : s.Good
  P : s.P = a.P
  b : s.b = u.b
  v : s.v = u.v
  link : Match a u F s.L s.z
  hyp : F.Hyperbolic

namespace Model

private lemma gronwall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P D K C : ℝ} {y : ℝ → E} (hp : 0 ≤ P) (hy : ‖y 0‖ ≤ D)
    (hd : ∀ t ∈ Icc 0 P, ∃ v, HasDerivWithinAt y v (Icc 0 P) t ∧ ‖v‖ ≤ K * ‖y t‖ + C) :
    ‖y P‖ ≤ gronwallBound D K C (P-0) := by
  choose! v h1 h2 using hd
  exact norm_le_gronwallBound_of_norm_deriv_right_le
    (fun _ ht => (h1 _ ht).continuousWithinAt)
    (fun t ht => (h1 _ (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) hy
    (fun _ ht => h2 _ (Ico_subset_Icc_self ht)) P ⟨hp,le_rfl⟩

variable {a : Axis} {u : Tube} {F : FlagCocycle I Ang} {s : Singular I}
variable (h : Model a u F s) {w : ℝ → V 3 → I → ℂ} (hw : s.Representative w)

include h

lemma T : s.T = Icc 0 a.P := by rw [Singular.T,h.P]

lemma loc_b (x : Ang) {b} (hb : |b| ≤ u.ε) :
    s.b s.P (a.loc a.P x b) = b := by
  rw [h.P, h.b]
  exact h.tube.loc_b _ _ _ x.2 hb

lemma bounded_L : ∃ C, ∀ t ∈ Icc 0 a.P, ∀ x, matSize (s.L t x) ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=a.P) |>.prod cell_compact)
    |>.exists_bound_of_continuousOn
      (matSize_continuous.comp h.good.reg_L.cd.continuous).continuousOn
  refine ⟨C,fun t ht x => ?_⟩
  obtain ⟨y,hy,k,rfl⟩ := cell_repr x
  rw [h.good.reg_L.per]
  exact (le_abs_self _).trans (hC (t,y) ⟨ht,hy⟩)

include hw

lemma off {δ} (hp : 0 < δ) : ∃ C, ∀ x, δ ≤ |s.b s.P x| → ‖w s.P x‖ ≤ C := by
  have cb : Continuous (s.b s.P) :=
    h.good.reg_b.cd.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := (cell_compact.inter_right
    (isClosed_le (continuous_const (y:=δ)) cb.abs)).exists_bound_of_continuousOn
      (hw.cont.mono (fun _ hx => abs_pos.mp (hp.trans_le hx.2)))
  refine ⟨C,fun x hx => ?_⟩
  obtain ⟨y,hy,k,rfl⟩ := cell_repr x
  rw [h.good.reg_b.per] at hx
  rw [hw.per]
  exact hC _ ⟨hy,hx⟩

lemma estimate [Sheet.RayAPI] :
    ∃ C, ∀ (x : Ang) (b : ℝ), b ≠ 0 →
      (∀ t ∈ Icc 0 a.P, |a.h.m a.g 0 x t * b| ≤ u.ε) →
      ‖w s.P (a.loc a.P (F.f 1 x) (a.r 1 x * b)) -
        F.a 1 x *ᵥ w s.P (a.loc a.P x b)‖ ≤ C := by
  obtain ⟨D,j⟩ := hw.jump
  obtain ⟨K,k⟩ := h.bounded_L
  obtain ⟨C,c⟩ := hw.transport
  rw [h.T, h.v, h.b] at c
  refine ⟨gronwallBound D K C (a.P-0), fun x b hb hm => ?_⟩
  obtain ⟨y,y0,yP,yd⟩ := h.link.along x (w s.P (a.loc a.P x b))
  let p := a.path 0 x b
  have hp0 : p 0 = a.loc a.P x b := by rw [h.axis.loc_seam]; exact h.axis.path_zero _ _
  rw [← yP, h.link.step, ← Axis.path_P, h.P]
  apply gronwall (y := fun t => w t (p t) - y t) h.axis.P_pos.le
  · have he := hm 0 (left_mem_Icc.mpr h.axis.P_pos.le)
    rw [h.axis.laws.m_self, one_mul] at he
    rw [hp0]
    specialize j _ (show s.b _ _ ≠ 0 from (h.loc_b x he).symm ▸ hb)
    rwa [← y0, norm_sub_rev, ← smul_sub, norm_smul, h.link.unit, one_mul] at j
  · intro t ht
    have loc : p t = a.loc t (a.step x t) (a.h.m a.g 0 x t * b) := rfl
    have hn : u.b t (p t) ≠ 0 := by
      rw [loc, h.tube.loc_b _ _ _ (a.step x t).2 (hm t ht)]
      exact mul_ne_zero (h.axis.laws.m_pos x t).ne' hb
    obtain ⟨e,he,hd⟩ := c t ht p (h.tube.path 0 _ _ _ x.2
      (hm t ht)).hasDerivWithinAt hn
    refine ⟨_, hd.sub (yd t).hasDerivWithinAt, ?_⟩
    have hL := h.link.collar t _ _ (a.step x t).2 (hm t ht)
    rw [← loc] at hL
    rw [← hL, add_sub_right_comm, ← Matrix.mulVec_sub]
    exact (norm_add_le _ _).trans (add_le_add ((vec_le _ _).trans
      (mul_le_mul_of_nonneg_right (k t ht _) (norm_nonneg _))) he)

private structure Extension (a : Axis) (u : Tube) (s : Singular I)
    (w : ℝ → V 3 → I → ℂ) (W : Ang → ℝ → I → ℂ) : Prop where
  near (x : Ang) (b : ℝ) : b ≠ 0 → |b| ≤ u.ε/2 →
    W x b = w s.P (a.loc a.P x b)
  cont (x b) : b ≠ 0 → ContinuousAt (Function.uncurry W) (x,b)
  zero (x) : W x 0 = 0
  far (x b) : u.ε ≤ |b| → W x b = 0
  away (δ : ℝ) : 0 < δ → ∃ C, ∀ x b, δ ≤ |b| → ‖W x b‖ ≤ C

private lemma extend : ∃ W, Extension a u s w W := by
  let c := fun b : ℝ => min 1 (max 0 (2 - |b| / (u.ε/2)))
  let W := fun (x : Ang) b => if b = 0 then 0 else c b • w s.P (a.loc a.P x b)
  have far (x b) (hb : u.ε ≤ |b|) : W x b = 0 := by
    have hc : 2 ≤ |b| / (u.ε/2) :=
      (le_div_iff₀ (half_pos h.tube.pos)).mpr (by linarith only [hb])
    simp [W, c, max_eq_left (sub_nonpos.mpr hc)]
  refine ⟨W, ?_, ?_, fun _ => ite_eq_left rfl, far, ?_⟩
  · intro x b hb he
    have hc : c b = 1 := by
      apply min_eq_left
      apply le_max_of_le_right
      linarith only [(div_le_one (half_pos h.tube.pos)).mpr he]
    rw [show W x b = c b • _ from ite_eq_right hb, hc, one_smul]
  · intro x b hb
    rcases lt_or_ge u.ε |b| with he | he
    · have ev : ∀ᶠ z in 𝓝 (x,b), u.ε < |z.2| :=
        (continuous_snd.abs.continuousAt.eventually (lt_mem_nhds he))
      exact continuousAt_const.congr (ev.mono fun z hz => (far _ _ hz.le).symm)
    · have cb : Continuous (s.b s.P) :=
        h.good.reg_b.cd.continuous.comp (continuous_const.prodMk continuous_id)
      have cw := hw.cont.continuousAt ((isOpen_ne_fun cb continuous_const).mem_nhds
        (show s.b s.P (a.loc a.P x b) ≠ 0 by rw [h.loc_b x he]; exact hb))
      have cg : Continuous c := continuous_const.min (continuous_const.max
        (continuous_const.sub (continuous_id.abs.div_const _)))
      have cw' : ContinuousAt (fun z : Ang × ℝ => w s.P (a.loc a.P z.1 z.2)) (x,b) :=
        cw.tendsto.comp (h.axis.loc_cont a.P).continuousAt.tendsto
      apply (((cg.comp continuous_snd).continuousAt).smul cw').congr
      filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds hb)] with z hz
      exact (ite_eq_right hz).symm
  · intro δ hp
    obtain ⟨C,hC⟩ := h.off hw hp
    refine ⟨max C 0, fun x b hb => ?_⟩
    rcases le_total u.ε |b| with he | he
    · rw [far _ _ he, norm_zero]; exact le_max_right ..
    rw [show W x b = c b • _ from ite_eq_right (abs_pos.mp (hp.trans_le hb)), norm_smul]
    have hc : ‖c b‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (le_min (by norm_num) (le_max_left ..))]
      exact min_le_left ..
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      ((hC _ (by rw [h.loc_b x he]; exact hb)).trans (le_max_left ..))

variable [Sheet.RayAPI]

omit hw in
private lemma narrow : ∃ δ, 0 < δ ∧ ∀ (x : Ang) b, |b| ≤ δ →
    ∀ t ∈ Icc 0 a.P, |a.h.m a.g 0 x t * b| ≤ u.ε/2 := by
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_Icc (a:=0) (b:=a.P)))
    |>.exists_bound_of_continuousOn h.axis.c_m.continuousOn
  have hp : 0 < max C 1 := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨_, div_pos (half_pos h.tube.pos) hp, ?_⟩
  intro x b hb t ht
  rw [abs_mul]
  have hm : |a.h.m a.g 0 x t| ≤ max C 1 := (hC (x,t) ⟨trivial,ht⟩).trans (le_max_left ..)
  exact (mul_le_mul_of_nonneg_right hm (abs_nonneg b)).trans ((le_div_iff₀' hp).mp hb)

private lemma step {W} (he : Extension a u s w W) : ∃ C, ∀ x b,
    ‖W (F.f 1 x) (a.r 1 x * b) - F.a 1 x *ᵥ W x b‖ ≤ C := by
  obtain ⟨δ,hδ,hd⟩ := h.narrow
  obtain ⟨C,hC⟩ := h.estimate hw
  let : Nonempty Ang := ⟨a.N⟩
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (h.axis.c_r 1).continuousOn
  obtain ⟨A,hA⟩ := he.away δ hδ
  obtain ⟨B,hB⟩ := he.away _ (mul_pos (h.axis.r_pos 1 x₀) hδ)
  obtain ⟨K,hK,k⟩ := matSize_bounded (F.ca 1)
  refine ⟨max (max C 0) (B + K*A), fun x b => ?_⟩
  rcases le_total δ |b| with hb | hb
  · apply le_max_of_le_right
    apply (norm_sub_le ..).trans
    refine add_le_add (hB _ _ ?_) ((vec_le ..).trans (mul_le_mul (k _) (hA x b hb)
      (norm_nonneg _) hK))
    rw [abs_mul, abs_of_pos (h.axis.r_pos 1 x)]
    exact mul_le_mul (hmin trivial) hb hδ.le (h.axis.r_pos 1 x).le
  apply le_max_of_le_left
  by_cases hn : b = 0
  · simp [hn, he.zero]
  apply le_max_of_le_left
  specialize hd x b hb
  have hp : |a.r 1 x * b| ≤ u.ε / 2 := by
    rw [Axis.r, Int.cast_one, one_mul]
    exact hd _ ⟨h.axis.P_pos.le,le_rfl⟩
  have ho := hd 0 ⟨le_rfl,h.axis.P_pos.le⟩
  rw [h.axis.laws.m_self, one_mul] at ho
  rw [he.near _ _ hn ho, he.near _ _ (mul_ne_zero (h.axis.r_pos 1 x).ne' hn) hp]
  exact hC x b hn (fun t ht => (hd t ht).trans (half_le_self h.tube.pos.le))

/-- Reduce regularity to the past endpoints of a recurrence on angles. -/
theorem recurrence [Sheet.PoleAPI] :
    ∃ R : Recurrence F, R.r = a.r ∧
      (∀ x b, b ≠ 0 → |b| ≤ u.ε/2 → R.w x b = w s.P (a.loc a.P x b)) ∧
      ((∀ x, a.Nonpole x → R.Clears x) → Fits (vsob (29/100)) (s.y s.P)) := by
  obtain ⟨W,he⟩ := h.extend hw
  let R : Recurrence F := {
    r := a.r
    w := W
    hyp := h.hyp
    cr := h.axis.c_r
    r_pos := h.axis.r_pos
    r_zero := h.axis.r_zero
    r_add := by rw [h.link.step]; exact h.axis.laws.r_add
    expand := h.axis.expands
    cw := he.cont
    zero := he.zero
    far := ⟨_, he.far⟩
    step := h.step hw he
  }
  refine ⟨R,rfl,he.near,fun hc => hw.regularize ?_⟩
  obtain ⟨A,hA⟩ := R.bound (h.axis.dense.mono (fun x => hc x))
  obtain ⟨C,hC⟩ := h.off hw (half_pos h.tube.pos)
  refine ⟨max A C,fun y hy => ?_⟩
  obtain ⟨y,ym,k,rfl⟩ := cell_repr y
  rw [h.good.reg_b.per] at hy
  rw [hw.per]
  rcases le_total (u.ε/2) |s.b s.P y| with ge | le
  · exact le_max_of_le_right (hC y ge)
  apply le_max_of_le_left
  rw [h.b,h.P] at hy le
  obtain ⟨angle_y,eq⟩ := h.tube.repr a.P y ym (le.trans (half_le_self h.tube.pos.le))
  have hn := he.near ⟨_,angle_y⟩ _ hy le
  rw [eq] at hn
  rw [← hn]
  exact hA _ _

end Model

/-! ## Moment test -/

section

open MeasureTheory Filter Set
open scoped Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def derive (v : E) : (E → ℝ) → E → ℝ :=
  fun f x => fderiv ℝ f x v

private theorem derive_aux (v : E) (n : ℕ) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ ((derive v)^[n] g) ∧ tsupport ((derive v)^[n] g) ⊆ tsupport g := by
  induction n with
  | zero => exact ⟨hg, Subset.rfl⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(ih.1.fderiv_right (by simp)).clm_apply contDiff_const,
        (tsupport_fderiv_apply_subset _ v).trans ih.2⟩

private theorem derive_shift (v a : E) (n : ℕ) (g : E → ℝ) :
    (derive v)^[n] (fun x => g (x + a)) = fun x => ((derive v)^[n] g) (x + a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      rw [Function.iterate_succ_apply']
      unfold derive
      rw [fderiv_comp_add_right]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem vanish_of_moment (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U)
    (v : E) (c : ℝ)
    (hray : ∀ t : ℝ, 0 ≤ t → MapsTo (fun x => x + t • c • v) U U)
    (hdec : ∀ K : Set E, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
        ∃ t : ℝ, 0 ≤ t ∧ ∀ x ∈ K, ‖f (x + t • c • v)‖ ≤ ε)
    (N : ℕ)
    (hmom : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
        ∫ x, ((derive v)^[N] g x) • f x ∂μ = 0) : EqOn f 0 U := by
  induction N with
  | zero =>
      have hae : ∀ᵐ x ∂μ, x ∈ U → f x = 0 :=
        hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn hU.measurableSet)
          hmom
      exact Measure.eqOn_open_of_ae_eq (ae_restrict_iff' hU.measurableSet |>.mpr hae)
        hU hf continuousOn_const
  | succ n ih =>
      -- Lower moments propagate: their pairing along a translated test has derivative
      -- given by a higher moment, hence zero. Translate until that pairing is tiny.
      apply ih
      intro g hg hK hKU
      let G := (derive v)^[n] g
      let H := derive v G
      obtain ⟨hG, hGK⟩ := derive_aux v n hg
      have hH := derive_aux v (n + 1) hg
      rw [Function.iterate_succ_apply'] at hH
      change ContDiff ℝ ∞ H ∧ tsupport H ⊆ tsupport g at hH
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hG.continuous.continuousOn
      have hsmall (ε : ℝ) (hε : 0 < ε) :
          ‖∫ x, G x • f x ∂μ‖ ≤ B * ε * μ.real (tsupport g) := by
        obtain ⟨T, hT, hfT⟩ := hdec _ hK hKU _ hε
        let w := c • v
        let a (t : ℝ) := -(t • w)
        -- Integrate over the compact cylinder L swept by the support.
        let L := (fun p : E × ℝ => p.1 + p.2 • w) '' (tsupport g ×ˢ Icc 0 T)
        have hL : IsCompact L :=
          (hK.prod isCompact_Icc).image (continuous_fst.add (continuous_snd.smul continuous_const))
        have hLU : L ⊆ U := by
          rintro _ ⟨p, ⟨hx, ht⟩, rfl⟩
          exact hray _ ht.1 (hKU hx)
        have hc := hf.mono hLU
        have hLt (t : ℝ) (ht : t ∈ Icc 0 T) {x : E} (hx : x + a t ∈ tsupport g) : x ∈ L :=
          ⟨(x + a t, t), ⟨hx, ht⟩, neg_add_cancel_right x _⟩
        have cut {p : E → ℝ} (hp : tsupport p ⊆ tsupport g)
            (t : ℝ) (ht : t ∈ Icc 0 T) :
            ∫ x in L, p (x + a t) • f x ∂μ = ∫ x, p (x + a t) • f x ∂μ :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            have hz : p (x + a t) = 0 := by_contra fun h => hx (hLt t ht (hp (subset_tsupport p h)))
            rw [hz, zero_smul]
        let Fg (t : ℝ) (x : E) := G (x + a t) • f x
        let Fh (t : ℝ) (x : E) := (-c) • H (x + a t) • f x
        let I (t : ℝ) := ∫ x in L, Fg t x ∂μ
        have hcG (t : ℝ) : Integrable (Fg t) (μ.restrict L) :=
          ((hG.continuous.comp (continuous_id.add continuous_const)).continuousOn.smul hc)
            |>.integrableOn_compact hL
        have hcH (t : ℝ) : Integrable (Fh t) (μ.restrict L) :=
          ((hH.1.continuous.comp (continuous_id.add continuous_const)).continuousOn.smul hc)
            |>.const_smul _ |>.integrableOn_compact hL
        obtain ⟨D, hD⟩ := HasCompactSupport.exists_bound_of_continuous
          (hK.of_isClosed_subset (isClosed_tsupport H) hH.2) hH.1.continuous
        have hI (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt I 0 t := by
          have zero : ∫ x in L, Fh t x ∂μ = 0 := by
            have hs : tsupport (fun x => g (x + a t)) ⊆ L :=
              (tsupport_comp_subset_preimage g (continuous_id.add continuous_const)).trans
                (fun _ => hLt t ht)
            have hh := hmom (fun x => g (x + a t)) (hg.comp (contDiff_id.add contDiff_const))
              (hL.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hLU)
            rw [derive_shift, Function.iterate_succ_apply'] at hh
            unfold Fh
            rw [integral_smul, cut hH.2 t ht, hh, smul_zero]
          rw [← zero]
          apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Fg) (F' := Fh)
            univ_mem (Eventually.of_forall fun s => (hcG s).aestronglyMeasurable) (hcG t)
            (hcH t).aestronglyMeasurable _
            ((hc.norm.const_mul D).const_mul ‖-c‖ |>.integrableOn_compact hL) _).2
          · exact Eventually.of_forall fun x s _ => by
              unfold Fh
              simp only [norm_smul]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
                (norm_nonneg _)
          · exact Eventually.of_forall fun x s _ => by
              have dh : HasDerivAt (fun t => x + a t) ((-c) • v) s := by
                simpa [a, w] using (((hasDerivAt_id' s).smul_const w).neg.const_add x)
              have d := (((hG.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _ dh)
                |>.smul_const (f x)
              rw [map_smul, smul_assoc] at d
              exact d
        have same := norm_image_sub_le_of_norm_deriv_le_segment'
          (fun x hx => (hI x hx).hasDerivWithinAt) (C := 0) (fun _ _ => by simp) T ⟨hT, le_rfl⟩
        rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at same
        unfold I Fg at same
        rw [cut hGK T ⟨hT, le_rfl⟩, cut hGK 0 ⟨le_rfl, hT⟩,
            ← integral_add_right_eq_self _ (T • w)] at same
        simp only [a, add_neg_cancel_right, zero_smul, neg_zero, add_zero] at same
        rw [← same, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport g)]
        · apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
          intro x hx
          rw [norm_smul]
          exact mul_le_mul (hB x hx) (hfT x hx) (norm_nonneg _)
            ((norm_nonneg _).trans (hB x hx))
        · intro x hx
          have hz : (derive v)^[n] g x = 0 := by_contra fun h => hx (hGK (subset_tsupport G h))
          rw [hz, zero_smul]
      have hid : Tendsto (fun x => x) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      have h := ge_of_tendsto ((hid.const_mul B).mul_const (μ.real (tsupport g)))
        (eventually_mem_nhdsWithin.mono hsmall)
      simpa [G] using h

end

/-! ## Sampling at source scale -/

/-- A zoom exhibiting angular labels and a limiting linear gap function on
each longitudinal line. -/
structure Scan where
  image : ℕ → V 3 → V 3
  label : V 2 → Ang
  gap : V 3 → ℝ
  slope : ℝ

lemma continuous_sp : Continuous (sp : V 3 → V 2) :=
  continuous_pi fun i => continuous_apply i.succ

def long : V 3 := Pi.single 0 1

theorem sp_shift_long (z : V 3) (t : ℝ) : sp (z + t • long) = sp z := by
  funext i
  change (_ : ℝ) + t * long i.succ = _
  simp [long]
  rfl

namespace Scan

variable (D : Scan) (a : Axis) (u : Tube)

def θ (z : V 3) := D.label (sp z)

def safe : Set (V 3) := {z | sp z ≠ 0 ∧ D.gap z ≠ 0}

def coord (z : V 3) : Ang × ℝ := (D.θ z, a.ratio (D.θ z) / D.gap z)

def direction (n : ℕ) (z : V 3) : Ang :=
  a.f n ⟨angle (D.image n z), rad_angle _⟩

def height (n : ℕ) (z : V 3) : ℝ :=
  Real.exp (n * (a.κ*a.P)) * u.b 0 (D.image n z)

structure Good : Prop where
  label : Continuous D.label
  ne (y) : D.label y ≠ a.S
  onto (x) : a.Nonpole x → ∃ y, y ≠ 0 ∧ D.label y = x
  gap : Continuous D.gap
  slope : D.slope ≠ 0
  shift (z t) : D.gap (z + t • long) = D.gap z + D.slope * t
  focus (z) : Tendsto (Function.uncurry D.image) (atTop ×ˢ 𝓝 z) (𝓝 a.source.1)
  direction (z) : Tendsto (Function.uncurry (D.direction a)) (atTop ×ˢ 𝓝 z) (𝓝 (D.θ z))
  height (z) : Tendsto (Function.uncurry (D.height a u)) (atTop ×ˢ 𝓝 z) (𝓝 (D.gap z))

namespace Good
open SmoothBranching.Extensions

variable {D a u} (hd : D.Good a u)
include hd

lemma safe_open : IsOpen D.safe :=
  (isOpen_ne_fun continuous_sp continuous_const).inter
    (isOpen_ne_fun hd.gap continuous_const)

lemma cθ : Continuous D.θ := hd.label.comp continuous_sp

lemma θ_ne (z) : D.θ z ≠ a.S := hd.ne _

lemma covers (x : Ang) (hx : a.Nonpole x) (t : ℝ) (ht : t ≠ 0) :
    ∃ z ∈ D.safe, D.coord a z = (x,t) := by
  obtain ⟨y,hy,he⟩ := hd.onto x hx
  let z : V 3 := tx 0 y + ((a.ratio x / t - D.gap (tx 0 y)) / D.slope) • long
  have hs : sp z = y := by rw [sp_shift_long, sp_tx]
  have hg : D.gap z = a.ratio x / t := by
    rw [hd.shift, mul_div_cancel₀ _ hd.slope]; ring
  have hr := (a.ratio_pos x).ne'
  exact ⟨z, ⟨hs.symm ▸ hy, hg.symm ▸ div_ne_zero hr ht⟩, by
    rw [coord,θ, hs, he, hg, div_div_cancel₀ hr]⟩

lemma off {z} (hz : z ∈ D.safe) :
    ∀ᶠ y : ℕ × V 3 in atTop ×ˢ 𝓝 z, u.b 0 (D.image y.1 y.2) ≠ 0 := by
  filter_upwards [(hd.height z).eventually (eventually_ne_nhds hz.2)] with y hy
  exact right_ne_zero_of_mul hy

variable (ha : a.Good)
include ha

lemma near (hu : u.Good a) (z) :
    ∀ᶠ y : ℕ × V 3 in atTop ×ˢ 𝓝 z,
      |u.b 0 (D.image y.1 y.2)| ≤ u.ε/2 ∧ ‖D.image y.1 y.2‖ ≤ 1/2 := by
  have r := ha.pole.ns.sourcePole.orbit.rad 0
  have hzero : u.b 0 a.source.1 = 0 := hu.on _ _ r
  have hi : ‖a.source.1‖ < 1/2 := by
    apply (norm_le_rad _).trans_lt
    rw [Axis.source, ha.pole.valid.rad_phase]
    exact (ha.inside _ _ r).trans (by norm_num)
  have cb : Continuous (u.b 0) :=
    hu.smooth_b.cd.continuous.comp (continuous_const.prodMk continuous_id)
  suffices ∀ᶠ y in 𝓝 a.source.1, |u.b 0 y| ≤ u.ε/2 ∧ ‖y‖ ≤ 1/2 from
    (hd.focus z).eventually this
  filter_upwards [cb.abs.continuousAt.eventually_lt_const
    (show |u.b 0 a.source.1| < u.ε/2 by rw [hzero, abs_zero]; exact half_pos hu.pos),
    continuous_norm.continuousAt.eventually_lt_const hi] with x hx hn
  exact ⟨hx.le,hn.le⟩

variable [Sheet.PoleAPI] [Sheet.RayAPI]

lemma c_coord {z} (hz : z ∈ D.safe) : ContinuousAt (D.coord a) z :=
  hd.cθ.continuousAt.prodMk (((ha.c_ratio (hd.θ_ne z)).comp hd.cθ.continuousAt).div
    hd.gap.continuousAt hz.2)

lemma ray {z} (hz : z ∈ D.safe) (y : V 3) :
    Tendsto (fun p : ℝ × V 3 => D.coord a (p.2 + p.1 • (D.gap z / D.slope) • long))
      (atTop ×ˢ 𝓝 y) (𝓝 (D.θ y, 0)) := by
  simp only [coord, θ, smul_smul, sp_shift_long, hd.shift,
    show ∀ t, D.slope * (t * (D.gap z / D.slope)) = t * D.gap z from
      fun t : ℝ => by field_simp [hd.slope]]
  refine ((hd.cθ.tendsto y).comp tendsto_snd).prodMk_nhds ?_
  have hr := (ha.c_ratio (hd.θ_ne y)).tendsto.comp ((hd.cθ.tendsto y).comp
    (tendsto_snd (f := (atTop : Filter ℝ))))
  have hg := (hd.gap.tendsto y).comp (tendsto_snd (f := (atTop : Filter ℝ)))
  rcases hz.2.lt_or_gt with h | h
  · exact hr.div_atBot (hg.add_atBot (tendsto_fst.atTop_mul_const_of_neg h))
  · exact hr.div_atTop (hg.add_atTop (tendsto_fst.atTop_mul_const h))

open MeasureTheory

lemma vanish (g : Ang × ℝ → ℂ)
    (hc : ∀ x, x ≠ a.S → ∀ t, ContinuousAt g (x,t))
    (hz : ∀ x, g (x,0) = 0) (N : ℕ)
    (hm : ∀ f : V 3 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ D.safe →
      ∫ z, (derive long)^[N] f z • g (D.coord a z) = 0)
    (x : Ang) (hx : a.Nonpole x) (t : ℝ) : g (x,t) = 0 := by
  by_cases ht : t = 0
  · exact ht.symm ▸ hz x
  obtain ⟨z,hs,he⟩ := hd.covers x hx t ht
  rw [← he]
  let U := {y | sp y ≠ 0 ∧ 0 < D.gap y * D.gap z}
  have sub : U ⊆ D.safe := fun y hy => ⟨hy.1,left_ne_zero_of_mul hy.2.ne'⟩
  have hu : IsOpen U := (isOpen_ne_fun continuous_sp continuous_const).inter
    (isOpen_lt continuous_const (hd.gap.mul continuous_const))
  apply vanish_of_moment volume hu (f := g ∘ D.coord a) _ long (D.gap z / D.slope) _ _ N
    (fun f cf k i => hm f cf k (i.trans sub)) (show z ∈ U from
      ⟨hs.1,mul_self_pos.mpr hs.2⟩)
  · exact fun y hy => ((hc _ (hd.θ_ne y) _).comp (f := D.coord a)
      (hd.c_coord ha (sub hy))).continuousWithinAt
  · intro r hr y hy
    rw [smul_smul]
    refine ⟨by rw [sp_shift_long]; exact hy.1, ?_⟩
    rw [hd.shift, add_mul]
    apply add_pos_of_pos_of_nonneg hy.2
    have he : D.slope * (r * (D.gap z / D.slope)) = r * D.gap z := by
      field_simp [hd.slope]
    rw [he, mul_assoc]
    exact mul_nonneg hr (mul_self_nonneg _)
  · intro K hK _ ε hp
    refine ((eventually_ge_atTop 0).and (hK.eventually_all ?_)).exists
    intro y _
    have h := (hc _ (hd.θ_ne y) _).tendsto.comp (hd.ray ha hs y)
    rw [hz] at h
    exact (Metric.tendsto_nhds.mp h ε hp).mono (fun _ h => by
      rw [dist_zero_right] at h
      exact h.le)

end Good
end Scan

namespace Model

variable [Sheet.PoleAPI] [Sheet.RayAPI] {a : Axis} {u : Tube} {F : FlagCocycle I Ang}
  {s : Singular I} {D : Scan}
  (h : Model a u F s)
  (hd : D.Good a u)
  {r : ℝ} (hr : ∀ x, x ≠ a.S → F.Sharp r a.N x)
  {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)

include h hd hr hl

lemma limit {w : ℝ → V 3 → I → ℂ}
    {R : Recurrence F} (e : R.r = a.r)
    (hw : ∀ x b, b ≠ 0 → |b| ≤ u.ε/2 → R.w x b = w s.P (a.loc a.P x b))
    {z : V 3} (hz : z ∈ D.safe) :
    Tendsto (fun p : ℕ × V 3 => r ^ p.1 • w s.P (D.image p.1 p.2))
      ((l : Filter ℕ) ×ˢ 𝓝 z) (𝓝 (R.profile l r (D.coord a z))) := by
  let f := Function.uncurry (D.direction a)
  let B := fun (p : ℕ × V 3) => a.r (-p.1) (f p) / u.b 0 (D.image p.1 p.2)
  have hf : Tendsto f (atTop ×ˢ 𝓝 z) (𝓝 (D.θ z)) := hd.direction _
  have hb : Tendsto B (atTop ×ˢ 𝓝 z) (𝓝 (a.ratio (D.θ z) / D.gap z)) := by
    have hg := (h.axis.ratio_tends (hd.θ_ne z)).comp (tendsto_fst.prodMk hf)
    refine (hg.div (hd.height z) hz.2).congr (fun p => ?_)
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  have hp : Tendsto (fun p : ℕ × V 3 => R.rescale r p.1 (f p, B p))
      ((l : Filter ℕ) ×ˢ 𝓝 z) (𝓝 (R.profile l r (D.coord a z))) :=
    (R.tendsto_profile hl (hr _ (hd.θ_ne z)) _).comp
      (tendsto_fst.prodMk ((hf.prodMk_nhds hb).mono_left (prod_mono hl le_rfl)))
  apply hp.congr'
  apply Eventually.filter_mono (prod_mono hl le_rfl)
  filter_upwards [hd.off hz, hd.near h.axis h.tube z] with p hn hm
  let y := D.image p.1 p.2
  have hy : a.f (-p.1) (f p) = ⟨angle y, rad_angle _⟩ := by
    change a.f _ (a.f p.1 _) = _
    rw [← h.axis.laws.f_add, neg_add_cancel, h.axis.f_zero]
  have hb' : a.r (-p.1) (f p) * (B p)⁻¹ = u.b 0 y := by
    rw [show B p = _ from rfl, inv_div, mul_div_cancel₀ _ (h.axis.r_pos ..).ne']
  have he := (h.tube.repr _ _ hm.2 (hm.1.trans (half_le_self h.tube.pos.le))).2
  rw [Recurrence.rescale, e, h.link.step, hy, hb', hw _ _ hn hm.1, h.axis.loc_seam, he]

/-- Final criterion in the singular model. `K` contains visible polarizations
at the source: orthogonality to these detects the TT output once the gauge-dual
output is known to vanish. Test the scaled limits on longitudinal moments of
an arbitrary fixed order, locally away from a limiting zero-height set and the
longitudinal axis. -/
theorem visible {w : ℝ → V 3 → I → ℂ} (hw : s.Representative w)
    (K : Set (I → ℂ))
    (detect : ∀ v, F.p a.N 0 *ᵥ v = 0 → (∀ u ∈ K, star v ⬝ᵥ u = 0) →
      F.p a.N 1 *ᵥ v = 0)
    (N : ℕ)
    (moments : ∀ g : V 3 → I → ℂ, ContinuousOn g D.safe →
      (∀ z ∈ D.safe,
        Tendsto (fun p : ℕ × V 3 => r ^ p.1 • w s.P (D.image p.1 p.2))
          ((l : Filter ℕ) ×ˢ 𝓝 z) (𝓝 (g z))) →
      ∀ v ∈ K, ∀ f : V 3 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ D.safe →
        ∫ z, (derive long)^[N] f z • (star (g z) ⬝ᵥ v) = 0) :
    Fits (vsob (29/100)) (s.y s.P) := by
  obtain ⟨R,e,hR,hfits⟩ := h.recurrence hw
  have m := moments (fun z => R.profile l r (D.coord a z))
    (fun z hz => ((R.continuousAt_profile hl (hr _ (hd.θ_ne z)) _).comp (f := D.coord a)
      (hd.c_coord h.axis hz)).continuousWithinAt)
    (fun _ hz => h.limit hd hr hl e hR hz)
  apply hfits
  intro x hx
  refine R.clears hl (hr x hx.2) (fun t => detect _ (R.gauge_profile hl (hr x hx.2) _) ?_)
  intro v hv
  exact hd.vanish h.axis (fun z => star (R.profile l r z) ⬝ᵥ v)
    (fun z hz b => ((continuous_id.star.dotProduct continuous_const).tendsto _).comp
      (R.continuousAt_profile hl (hr z hz) b).tendsto)
    (fun z => by rw [R.profile_zero, star_zero, zero_dotProduct])
    N (m v hv) x hx t

end Model

end

/-!
## Transport growth algebra

For the dual signs of the packet lemma. At a periodic ray in the
chamber we use a sharp property of the one-period matrix (here called
`Band`). There are three flag blocks on the dual, lower triangular.
Backwards:

* full growth at rate ≤ r, no epsilon loss;
* same for the TT-diagonal at rate ≤ −r going forwards;
* faster decay (relative) for the two other diagonal blocks.

At base (undifferentiated half-density transport) r=1. We track how r
changes for rough levels, for conjugations used in conormal regularity
and in the horizon model.

We include here some rules for matrix amplitude ODEs.
-/

open Micro.Extensions
open scoped RealArith

open Micro Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B : Matrix I I ℂ} {π : Fin 3 → Matrix I I ℂ}
variable {P r : ℝ}

/-- Non-strict growth bound on powers. -/
def Growth (P r : ℝ) (A : Matrix I I ℂ) : Prop :=
  ∃ C, ∀ n : ℕ, ‖A ^ n‖ ≤ C * Real.exp (r * n * P)

lemma Growth.mono (h : Growth P r A) (hp : 0 ≤ P) {r' : ℝ} (hr : r ≤ r') :
    Growth P r' A := by
  obtain ⟨C, h⟩ := h
  refine ⟨max C 0, fun n => (h n).trans ?_⟩
  gcongr
  exact le_max_left _ _

lemma Growth.decay (h : Growth P r A) (hp : 0 < P) (hr : r < 0) :
    Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0) := by
  obtain ⟨C, h⟩ := h
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hr hp))
  refine squeeze_zero_norm (fun n => h n) ?_
  simpa [← Real.exp_nat_mul, ← mul_assoc, mul_comm _ r] using ht.const_mul C

lemma Growth.const (h : Growth P 0 A) :
    ∃ C, ∀ n : ℕ, ‖A ^ n‖ ≤ C := by
  simpa [Growth] using h

lemma Growth.phase (h : Growth P r A) {z : ℂ} (hz : ‖z‖ = 1) :
    Growth P r (z • A) := by
  simpa [Growth, smul_pow, norm_smul, hz] using h

lemma Growth.scale (h : Growth P r A) (x : ℝ) :
    Growth P (r+x) (Real.exp (x * P) • A) := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun n => ?_⟩
  rw [smul_pow, norm_smul, ← Real.exp_nat_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [show (r + x) * n * P = (n:ℝ) * (x * P) + r * n * P by ring, Real.exp_add,
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h n) (Real.exp_pos _).le

lemma Growth.conjTranspose (h : Growth P r A) : Growth P r Aᴴ := by
  simpa [Growth, ← conjTranspose_pow] using h

lemma Lower.diag_power (h : Lower π π A) (hp : Splits π) (i : Fin 3) :
    ∀ n : ℕ, Lower π π (A^(n+1)) ∧
    (diagonalPart π π A i)^(n+1) = diagonalPart π π (A^(n+1)) i
  | 0 => by rw [pow_one, pow_one]; exact ⟨h,rfl⟩
  | n+1 => by
    obtain ⟨hl, hd⟩ := h.diag_power hp i n
    rw [pow_succ, pow_succ (diagonalPart π π A i) (n+1), hd]
    exact ⟨hl.mul h hp, (hl.diag h hp i).symm⟩

lemma Lower.diag_growth (h : Lower π π A) (hp : Splits π) {i : Fin 3}
    (hb : ∃ C, ∀ n : ℕ, ‖π i * A^n * π i‖ ≤ C * Real.exp (r * n * P)) :
    Growth P r (diagonalPart π π A i) := by
  obtain ⟨C, hb⟩ := hb
  refine ⟨max C ‖(1 : Matrix I I ℂ)‖, fun n => ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [(h.diag_power hp i n).2]
    exact (hb _).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)

lemma Lower.scale {π' : Fin 3 → Matrix I I ℂ} (h : Lower π π' A) (x : ℝ) :
    Lower π π' (x • A) := by
  intro i j hij
  rw [mul_smul_comm, smul_mul_assoc, h hij, smul_zero]

/-- Band input, ordered (forward, backward). -/
structure Band (P r : ℝ) (π : Fin 3 → Matrix I I ℂ) (A B : Matrix I I ℂ) : Prop where
  full : Growth P r B
  fast (i) : i ≠ 1 → Growth P (r-5) (diagonalPart π π B i)
  tt : Growth P (-r) (diagonalPart π π A 1)

lemma Band.scale (h : Band P r π A B) (x : ℝ) :
    Band P (r+x) π (Real.exp (-x * P) • A) (Real.exp (x * P) • B) where
  full := h.full.scale x
  fast i hi := by
    rw [diagonalPart, mul_smul_comm, smul_mul_assoc, show r+x-5 = r-5+x by ring]
    exact (h.fast _ hi).scale _
  tt := by
    rw [diagonalPart, mul_smul_comm, smul_mul_assoc, neg_add]
    exact h.tt.scale _

lemma Band.phase (h : Band P r π A B) {z z' : ℂ} (h1 : ‖z‖ = 1) (h2 : ‖z'‖ = 1) :
    Band P r π (z • A) (z' • B) where
  full := h.full.phase h2
  fast i hi := by
    rw [diagonalPart, mul_smul_comm, smul_mul_assoc]
    exact (h.fast _ hi).phase h2
  tt := by
    rw [diagonalPart, mul_smul_comm, smul_mul_assoc]
    exact h.tt.phase h1

namespace FlagCocycle

variable {X : Type} [TopologicalSpace X] (F : FlagCocycle I X)

lemma d_iterate {q} (hq : ∀ n, F.f n q = q) (i : Fin 3) (k : ℤ) (n : ℕ) :
    F.d i (((n:ℤ)+1) * k) q = (diagonalPart (F.p q) (F.p q) (F.a k q) i)^(n+1) := by
  induction n with
  | zero => simp [d, hq]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, F.d_add, hq, ih, pow_succ _ (n+1)]
    rw [d, hq]

lemma fixed_decay {q} (hp : 0 < P) (hq : ∀ n, F.f n q = q)
    (hr : r ∈ Ioo (0 : ℝ) 5)
    (hb : Band P r (F.p q) (F.a 1 q) (F.a (-1) q)) (i) :
    Tendsto (fun n => F.d i (dir i n) q) atTop (𝓝 0) := by
  let k := dir i 1
  have ht : Tendsto (fun n : ℕ => diagonalPart (F.p q) (F.p q) (F.a k q) i ^ n) atTop (𝓝 0) := by
    by_cases hi : i = 1
    · subst i; exact hb.tt.decay hp (neg_lt_zero.mpr hr.1)
    · simpa only [k, dir, ite_eq_right hi, Nat.cast_one] using
        (hb.fast i hi).decay hp (sub_neg.mpr hr.2)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← F.d_iterate hq i k m]
  congr 2
  unfold k dir
  split <;> simp

lemma sharp_power {q} (hq : ∀ n, F.f n q = q)
    (hb : Band P r (F.p q) (F.a 1 q) (F.a (-1) q)) :
    (∃ C, ∀ n : ℕ, ‖(F.past (Real.exp (-r * P)) q)^n‖ ≤ C) ∧
    (∃ C, ∀ n : ℕ, ‖(F.tt (Real.exp (-r * P)) q)^n‖ ≤ C) := by
  constructor
  · apply Growth.const (P := P)
    simpa only [past, add_neg_cancel] using hb.full.scale (-r)
  · rw [tt, hq, d, hq]
    apply Growth.const (P := P)
    rw [← Real.exp_neg, neg_mul, neg_neg]
    simpa only [neg_add_cancel] using hb.tt.scale r

end FlagCocycle

/-! ## Transport rules -/

def dual (A : Matrix I I ℂ) := -Aᴴ

variable {a : ℝ → Matrix I I ℂ}

lemma ampDeriv (ha : Continuous a) (s t) :
    HasDerivAt (ampAlong a s) (a t * ampAlong a s t) t :=
  hasDerivWithinAt_univ.mp (ampAlong_hasDerivWithinAt isPreconnected_univ
    ha.continuousOn (mem_univ s) (mem_univ t))

lemma ampDual (ha : Continuous a) (s t : ℝ) :
    ampAlong (dual ∘ a) s t = (ampAlong a t s)ᴴ := by
  have hb : Continuous (dual ∘ a) := ha.matrix_conjTranspose.neg
  have step (x) : HasDerivAt (fun y => (ampAlong a t y)ᴴ * ampAlong (dual ∘ a) s y) 0 x := by
    simpa only [conjTranspose_mul, Function.comp_apply, dual, neg_mul, mul_neg, mul_assoc,
      add_neg_cancel] using (ampDeriv ha t x).cmat_star.cmat_mul (ampDeriv hb s x)
  simpa only [ampAlong_self, conjTranspose_one, one_mul, mul_one] using
    is_const_of_deriv_eq_zero (fun x => (step x).differentiableAt)
      (fun x => (step x).deriv) t s

lemma ampScale (ha : Continuous a) {r : ℝ → ℝ} (hr : Continuous r) (s t : ℝ) :
    ampAlong (fun x => a x + r x • 1) s t =
      Real.exp (∫ x in s..t, r x) • ampAlong a s t := by
  refine ampAlong_eq (b := fun x => a x + r x • 1) isPreconnected_univ
    ((ha.add (hr.smul continuous_const)).continuousOn)
    (g := fun y => Real.exp (∫ x in s..y, r x) • ampAlong a s y) ?_
    (mem_univ s) (by simp [ampAlong_self]) (mem_univ t)
  intro y _
  have step := intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable s y)
    (hr.stronglyMeasurableAtFilter ..) hr.continuousAt
  rw [add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, one_mul, smul_smul]
  exact (step.exp.smul (ampDeriv ha s y)).hasDerivWithinAt

open scoped Kronecker

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Tensor transport coupling (Kronecker sum). -/
def couple (A : Matrix I I ℂ) (B : Matrix J J ℂ) : Matrix (I × J) (I × J) ℂ :=
  A ⊗ₖ 1 + 1 ⊗ₖ B

section
omit [Fintype I] [Fintype J]

lemma couple_apply (M : Matrix I I ℂ) (N : Matrix J J ℂ) (i i' : I) (j j' : J) :
    couple M N (i,j) (i',j') =
      M i i' * (1 : Matrix J J ℂ) j j' + (1 : Matrix I I ℂ) i i' * N j j' := rfl

lemma dual_couple (M : Matrix I I ℂ) (N : Matrix J J ℂ) :
    dual (couple M N) = couple (dual M) (dual N) := by
  simp only [dual, couple, conjTranspose_add, conjTranspose_kronecker, conjTranspose_one]
  ext ⟨i,j⟩ ⟨i',j'⟩
  simp only [Matrix.neg_apply, Matrix.add_apply, kronecker_apply, mul_neg, neg_mul, neg_add]

lemma couple_continuous {X : Type} [TopologicalSpace X]
    {m : X → Matrix I I ℂ} {n : X → Matrix J J ℂ}
    (hm : Continuous m) (hn : Continuous n) :
    Continuous (fun x => couple (m x) (n x)) := by
  apply continuous_matrix
  rintro ⟨i,j⟩ ⟨i',j'⟩
  simp only [couple_apply]
  exact ((hm.matrix_elem i i').mul continuous_const).add
    (continuous_const.mul (hn.matrix_elem j j'))

lemma couple_add_diag (M : Matrix I I ℂ) (N : Matrix J J ℂ) (x : ℝ) :
    couple M (N + x • 1) = couple M N + x • 1 := by
  rw [couple, couple, kronecker_add, kronecker_smul, one_kronecker_one, add_assoc]

end

lemma ampCouple (ha : Continuous a) {b : ℝ → Matrix J J ℂ}
    (hb : Continuous b) (s t : ℝ) :
    ampAlong (fun x => couple (a x) (b x)) s t = ampAlong a s t ⊗ₖ ampAlong b s t := by
  refine ampAlong_eq isPreconnected_univ (couple_continuous ha hb).continuousOn
    (g := fun y => ampAlong a s y ⊗ₖ ampAlong b s y) ?_
    (mem_univ s) (by rw [ampAlong_self, ampAlong_self, one_kronecker_one]) (mem_univ t)
  intro y _
  rw [couple, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul]
  apply hasDerivWithinAt_univ.mpr
  refine (hasDerivAt_pi (φ := fun y i j => (ampAlong a s y ⊗ₖ ampAlong b s y) i j)).mpr ?_
  rintro ⟨i,j⟩
  apply hasDerivAt_pi.mpr
  rintro ⟨i',j'⟩
  exact ((ampDeriv ha s y).cmat_entry i i').mul ((ampDeriv hb s y).cmat_entry j j')

lemma Growth.tensor {C : Matrix J J ℂ} {r'} (h : Growth P r A) (hc : Growth P r' C) :
    Growth P (r+r') (A ⊗ₖ C) := by
  obtain ⟨X, h⟩ := h
  obtain ⟨Y, hc⟩ := hc
  refine ⟨X*Y, fun n => ?_⟩
  rw [show (A ⊗ₖ C) ^ n = (A^n) ⊗ₖ (C^n) from ?_]
  · rw [add_mul, add_mul, Real.exp_add, mul_mul_mul_comm X]
    refine le_trans ?_ (mul_le_mul (h n) (hc n) (norm_nonneg _)
      ((norm_nonneg _).trans (h n)))
    refine (norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ?_
    rintro ⟨i,j⟩ ⟨i',j'⟩
    rw [kronecker_apply, norm_mul]
    exact mul_le_mul (norm_entry_le_entrywise_sup_norm _) (norm_entry_le_entrywise_sup_norm _)
      (norm_nonneg _) (norm_nonneg _)
  · induction n with
    | zero => rw [pow_zero, pow_zero, pow_zero, one_kronecker_one]
    | succ n ih => rw [pow_succ, ih, ← mul_kronecker_mul, ← pow_succ, ← pow_succ]

/-! ## Exponents

`q` is the contact exponent at a fixed ray. `halfRate j q` is the
transport rate after Sobolev shifting of the primal variables to
wave level j; equivalently, the bound for backward dual transport to
the same level.
-/

def halfRate (j q : ℝ) : ℝ :=
  1 - (j - (1/2)) * q

structure Range (S κ : ℝ) : Prop where
  pos : 0 < κ
  small : κ ≤ 1
  match_s : |κ⁻¹ + (1/2) - (S - (1/5))| ≤ (1/1000)

def poleQ (κ : ℝ) : Set ℝ := Icc κ (κ + (1/50) * κ^2)

namespace Range

variable {S κ : ℝ} (h : Range S κ) {q j : ℝ}
include h

lemma at_kappa : halfRate S κ ∈ Icc (-(201/1000) * κ) (-(199/1000) * κ) := by
  obtain ⟨lo,hi⟩ := abs_le.mp h.match_s
  unfold halfRate
  constructor
  · rarith [lo * h.pos, inv_mul_cancel₀ h.pos.ne']
  · rarith [hi * h.pos, inv_mul_cancel₀ h.pos.ne']

lemma large : (3/2) ≤ S := by
  rarith [(one_le_inv₀ h.pos).mpr h.small, (abs_le.mp h.match_s).2]

lemma at_pole (hq : q ∈ poleQ κ) :
    halfRate S q ∈ Icc (-(23/100) * κ) (-(199/1000) * κ) := by
  have hj : 0 ≤ S - (1/2) := by rarith [h.large]
  obtain ⟨lo,hi⟩ := h.at_kappa
  have hp := h.pos
  unfold halfRate at *
  constructor
  · rarith [hj * hq.2, lo * hp, h.small * hp, lo, hp]
  · rarith [hj * hq.1, hi]

/-- Hyperbolic all the way from the rough levels to S − 0.29. -/
lemma rough (hj : j ∈ Icc (1/2) (S - 29/100))
    (hq : q = 0 ∨ q ∈ poleQ κ) : halfRate j q ∈ Ioo (0:ℝ) 5 := by
  rcases hq with rfl | hq
  · rw [halfRate, mul_zero, sub_zero]; constructor <;> rarith
  have lo := (h.at_pole hq).1
  have qp := h.pos.trans_le hq.1
  unfold halfRate at *
  constructor
  · rarith [h.pos, lo, hj.2 * qp, hq.1]
  · rarith [hj.1 * qp]

lemma q_small (hq : q ∈ poleQ κ) : q ≤ 102/100 * κ := by
  rarith [hq.2, h.pos * h.small]

/-- Negative rates on poles (including up to four conormal slots). -/
lemma renewed (hj : j ≤ 12/100) {d : ℝ} (hd : d ≤ 4)
    (hq : q ∈ poleQ κ) :
    halfRate (S - j) q + d * ((2/1000) * κ) < -(6/100) * κ := by
  have qp := h.pos.trans_le hq.1
  have hi := (h.at_pole hq).2
  unfold halfRate at *
  rarith [h.pos, hi, hj * qp, hd * h.pos, h.q_small hq]

lemma renewed_bridge (j : ℝ) {d : ℝ} (hd : d ≤ 4) :
    halfRate (S - j) 0 + d * ((2/1000) * κ) < 11/10 := by
  unfold halfRate
  rarith [hd * h.pos, h.small]

/-- Hyperbolic again after passing to the physical indicial model. -/
lemma physical (hq : q ∈ poleQ κ) {δ : ℝ}
    (hδ : |δ - q| ≤ 3/100 * κ) :
    halfRate S q + δ/2 ∈ Ioo (0:ℝ) 5 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hδ
  constructor
  · rarith [lo, hq.1, (h.at_pole hq).1, h.pos]
  · rarith [hi, h.q_small hq, (h.at_pole hq).2, h.small]

end Range

/-- Physical model rate, including half-divergence shift. -/
def indicial (S q : ℝ) (a : Axis) (u : Tube) (θ : ℝ → V 3) :=
  halfRate S q + u.logJac a θ / a.P / 2

namespace Axis

variable {u : Tube} {S : ℝ}

lemma kappa_q (a : Axis) : a.κ ∈ poleQ a.κ :=
  ⟨le_rfl, by rarith [sq_nonneg a.κ]⟩

lemma Good.sink_q {a : Axis} (ha : a.Good) : a.k ∈ poleQ a.κ := by
  have lo := ha.pole.numbers.k_lo
  have hi := ha.pole.numbers.k_hi
  rw [show (0.002 : ℝ) = 2/1000 by norm_num] at lo
  rw [show (0.02 : ℝ) = 1/50 by norm_num] at hi
  exact ⟨by rarith [lo, sq_nonneg a.κ], hi.le⟩

lemma Good.indicial_sink {a : Axis} (ha : a.Good) (hu : u.Good a) (h : Range S a.κ) :
    indicial S a.k a u a.sink ∈ Ioo (0:ℝ) 5 := by
  apply h.physical ha.sink_q
  rw [div_sub' ha.pole.periodic.pos.ne', mul_comm a.P, abs_div, abs_of_pos ha.pole.periodic.pos,
    div_le_iff₀ ha.pole.periodic.pos]
  have hi := hu.log_sink
  rw [show (0.002 : ℝ) = 2/1000 by norm_num] at hi
  exact hi.trans (by rarith [h.pos * ha.pole.periodic.pos])

lemma Good.indicial_src {a : Axis} (ha : a.Good) (hu : u.Good a) (h : Range S a.κ) :
    indicial S a.κ a u a.src ∈ Ioo (0:ℝ) 5 := by
  apply h.physical a.kappa_q
  rw [hu.log_src, mul_div_cancel_right₀ _ ha.pole.periodic.pos.ne']
  have hp (i) : 0 < a.slow i := ha.pole.numbers.valid.b_pos i
  have hi (i) : a.slow i < 11/1000 * a.κ := by
    rw [← div_lt_iff₀ h.pos, show (11:ℝ)/1000 = 0.011 by norm_num]
    exact ha.pole.numbers.valid.α_small i
  rw [abs_le]
  constructor
  · rarith [hp 0, hp 1, h.pos]
  · rarith [hi 0, hi 1, h.pos]

end Axis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet
