module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpaceFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Levels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs

/-!
# Render system

Defs for the spacetime retraction and linear solver.
Cf. V.C and Ma2, Zb, Xf1 of the branching manuscript.

* `Reg` notion of regularity of a stationary vacuum (including a
  baseline damping condition). We encode density by an intrinsic
  range test on conserved tensors.
* Unified with gas via `Plot`; `GasReg`.
* `incOp`, `linOp`, `modOp`: joint system. Solve for a stress
  on the cap simultaneously with the metric and controls. This avoids
  separate projections. In addition to the reduced Einstein equation
  with its gauge term, ask that this stress have vanishing divergence.
* `JointDense`: approximation hypothesis for this system; gauges held fixed.
* `Setup`, `NearData`: compact family of such data, closeness also allowing
  slow phase variation on the entire cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Damping Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut

/-! ## Vacuum stations -/

def Vac (α : ℝ) (g : Tensor) : Prop :=
  Cap α (grav g)

/-- All twists. The *input* stress is globally conserved (at all nonzero points).
Solve the linearized equation with given source on the open vacuum region. -/
def Intrinsic (α : ℝ) (p : ℕ) (g : Tensor) : Prop :=
  ∀ (z : Circle) (R : Fin 2 → Tensor), LoopTwist p z R →
    (∀ i, IsCd (densityLevel + 20 : ℕ) (R i)) → (∀ i, divert g (R i) = 0) →
    ∃ h : Fin 2 → Tensor, LoopTwist p z h ∧ (∀ i, IsCd densityLevel (h i)) ∧
      ∀ i, Cap α (gravLin g (h i) - R i)

/-- A coercivity test on the cap; vacuous in the uncapped case. -/
def CapTest (α : ℝ) (g : Tensor) : Prop :=
  Witness α g ∨ 1 < α

/-- A regular dyadic vacuum station (in particular damped at the baseline order). -/
structure Reg (α : ℝ) (p : ℕ) (g : Tensor) : Prop where
  hα : IsCut α
  hp : 0 < p
  echo : Echo p g
  cd : IsCd coreLevel g
  damped : Damped coreLevel g
  vac : Vac α g
  witness : CapTest α g
  intrinsic : Intrinsic α p g

/-! ## With gas -/

/-- Normalized Einstein density minus matter stress. No matter if launch is zero.
Launch data are square roots. -/
def stressOp (y : Seed) : Tensor :=
  grav y.1 - Gas.stressSeed y

def stressLin (y x : Seed) : Tensor :=
  gravLin y.1 x.1 - Gas.dStressSeed y x

attribute [irreducible] stressOp stressLin

def ExactSeed (α : ℝ) (y : Seed) : Prop :=
  Cap α (stressOp y)

/-- Case `vacMode` requires zero launch in the solution too. -/
def IntrinsicSeed (c : Mode) (p : ℕ) (y : Seed) : Prop :=
  ∀ (z : Circle) (R : Fin 2 → Tensor), LoopTwist p z R →
    (∀ i, IsCd (densityLevel + 20 : ℕ) (R i)) → (∀ i, divert y.1 (R i) = 0) →
    ∃ x : Fin 2 → Seed, LoopTwist p z x ∧ (∀ i, (seedC c densityLevel).mem (x i)) ∧
      ∀ i, Cap c.α (stressLin y (x i) - R i)

/-- Weaker test. Solve up to an error small in sufficiently many derivatives.
This too is enough for the joint density upgrade. -/
def PhysicalDense (c : Mode) (p : ℕ) (y : Seed) : Prop :=
  ∀ (z : Circle) (R : Fin 2 → Tensor), LoopTwist p z R →
    (∀ i, IsCd (1000000 + baseLevel : ℕ) (R i)) → (∀ i, divert y.1 (R i) = 0) →
    ∀ ε > (0 : ℝ), ∃ (x : Fin 2 → Seed) (T : Fin 2 → Tensor),
      LoopTwist p z x ∧ (∀ i, (seedC c (900 + baseLevel)).mem (x i)) ∧
      LoopTwist p z T ∧ (∀ i, cdGauge (800 + baseLevel) (T i) ε) ∧
      ∀ i, Cap c.α (stressLin y (x i) - R i - T i)

/-- Regular seed. In gas mode we impose also gentleness through a
higher budget order. This is an estimate on geometry, not an additional
derivative requirement on the metric. -/
structure Plot (c : Mode) (p : ℕ) (y : Seed) : Prop where
  hα : IsCut c.α
  hp : 0 < p
  loops : Loops p y
  mem : (seedC c coreLevel).mem y
  damped : Damped coreLevel y.1
  gentle : c.gas = true → Gentle (gasBudget coreLevel) y.1
  exactSeed : ExactSeed c.α y
  witness : CapTest c.α y.1
  intrinsic : IntrinsicSeed c p y

abbrev GasReg (α : ℝ) (p : ℕ) (y : Seed) : Prop :=
  Plot (gasMode α) p y

/-! ## Joint system

Base data are `d = (seed, S, block)`, where `S` lives on the cap.
`block` fixes a positive elliptic gauge mechanism. Correction uses
`x = (seed change, cap stress change, gauge command)`.
The gauge driver ought to vanish when correcting *true* residuals.
-/

def ExactData (d : Data) : Prop := stressOp d.1 = d.2.1

/-- Canonical encoding when seed is exact. -/
def stationed (y : Seed) : Data :=
  (y, stressOp y, canonical y.1)

def driver (d : Data) (x : Ctrl) : VField :=
  gaugeC d.2.2 x.1.1 - x.2.2

def residual (d : Data) : Force :=
  (stressOp d.1 - d.2.1, divert d.1.1 d.2.1)

def incOp (d : Data) (x : Ctrl) : Force :=
  (stressOp (d.1 + x.1) - stressOp d.1 - x.2.1 + gaugeZ d.2.2 (driver d x),
   divert (d.1.1 + x.1.1) (d.2.1 + x.2.1) - divert d.1.1 d.2.1)

def linOp (d : Data) (x : Ctrl) : Force :=
  (stressLin d.1 x.1 - x.2.1 + gaugeZ d.2.2 (driver d x),
   divert d.1.1 x.2.1 + divertLin d.1.1 x.1.1 d.2.1)

/-- Update only the top coefficients of gravity. -/
def modOp (d : Data) (j : Tensor) (x : Ctrl) : Force :=
  linOp d x + (gravPrin (d.1.1 + j) x.1.1 - gravPrin d.1.1 x.1.1, 0)

/-- Lower order remainder. -/
def remainder (d : Data) (x : Ctrl) : Force :=
  incOp d x - modOp d x.1.1 x

attribute [irreducible] driver residual incOp linOp modOp remainder

def JointDense (c : Mode) (p : ℕ) (d : Data) : Prop :=
  ∀ (z : Circle) (f : Fin 2 → Force), LoopTwist p z f →
    (∀ i m, (forceC c m).mem (f i)) →
    ∀ ε > (0 : ℝ), ∃ x : Fin 2 → Ctrl, LoopTwist p z x ∧
      (∀ i m, (ctrlC c m).mem (x i)) ∧
      ∀ i, forceC c (200 + baseLevel) (linOp d (x i) - f i) ε

/-! ## Setup and locality -/

/-- How smooth the compact reference family must be when targeting
Sobolev order `k`. Lower requirement in vacuum enables restoration. -/
def baseReg (c : Mode) (k : ℕ) : ℕ :=
  if c.gas then 3000 + k else 3000 + baseLevel

structure Setup (c : Mode) (p k : ℕ) (K : Set Data) : Prop where
  hα : IsCut c.α
  hp : 0 < p
  hk : 100 + densityLevel ≤ k
  compact : (dataC c (baseReg c k)).Compact K
  loops ⦃d⦄ : d ∈ K → Loops p d
  pos ⦃d⦄ : d ∈ K → d.2.2.Pos
  damped ⦃d⦄ : d ∈ K → Damped (k + 5) d.1.1
  gentle ⦃d⦄ : d ∈ K → c.gas = true → Gentle (gasBudget k) d.1.1
  dense ⦃d⦄ : d ∈ K → JointDense c p d

theorem densityLevel_eq' : densityLevel = 1000 + baseLevel :=
  densityLevel_eq.trans (Nat.add_comm _ _)

open Ultra
open scoped Topology

/-- Near the reference family on every window. Convergence here is in
the raw (pointwise product) topology; combined with the bound this controls
derivatives locally below the indicated level. The reference point can
depend on the shift, which is important for pacing. -/
structure Tracks {E : Type*} [AddCommGroup E] [Module ℝ E] [Dilate E]
    [TopologicalSpace E] (p : ℕ) (q : Gauge E) (K : Set E) (d : Hy E) : Prop where
  bound : d ≲g[q] 1
  shadow (i : Hy ℤ) : ∃ a ∈ K, Near (𝓝 a) (scroll (i * p) d)

abbrev NearData (c : Mode) (p k : ℕ) (K : Set Data) (d : Hy Data) : Prop :=
  Tracks p (dataC c (baseReg c k)) K d

/-! ## Station facts -/

variable {α β : ℝ} {p k : ℕ} {g : Tensor} {y : Seed} {c : Mode}

theorem Vac.of_full (h : Vac α g) (ha : 1 < α) : Vac β g :=
  Cap.of_full h ha

theorem Intrinsic.of_full (h : Intrinsic α p g) (ha : 1 < α) : Intrinsic β p g := by
  intro z R ht hm hdiv
  obtain ⟨x, xt, xm, xcap⟩ := h z R ht hm hdiv
  exact ⟨x, xt, xm, fun i => (xcap i).of_full ha⟩

theorem Reg.at_full (h : Reg α p g) (ha : 1 < α) (hb : 1 < β) : Reg β p g :=
  { h with hα := .inr hb, vac := h.vac.of_full ha, witness := .inr hb
           intrinsic := h.intrinsic.of_full ha }

theorem CapTest.of_proper (h : CapTest α g) (ha : α ∈ Ioo 0 1) : Witness α g :=
  Or.resolve_right h (not_lt.mpr ha.2.le)

theorem CapTest.mono (h : CapTest α g) (hb : SameCutKind β α) (hle : β ≤ α) : CapTest β g := by
  rcases hb with hb | hb
  · exact .inl ((h.of_proper hb.2).mono hle)
  · exact .inr hb.1

theorem Vac.mono (h : Vac α g) (hβα : β ≤ α) : Vac β g :=
  Cap.mono h hβα

theorem ExactSeed.mono (h : ExactSeed α y) (hβα : β ≤ α) : ExactSeed β y :=
  Cap.mono h hβα

theorem Intrinsic.mono (h : Intrinsic α p g) (hβα : β ≤ α) : Intrinsic β p g := by
  intro z R ht hm hdiv
  obtain ⟨x, xt, xm, xcap⟩ := h z R ht hm hdiv
  exact ⟨x, xt, xm, fun i => (xcap i).mono hβα⟩

namespace Reg

theorem mono (h : Reg α p g) (hβ : SameCutKind β α) (hβα : β ≤ α) : Reg β p g where
  hα := hβ.left
  hp := h.hp
  echo := h.echo
  cd := h.cd
  damped := h.damped
  vac := h.vac.mono hβα
  witness := h.witness.mono hβ hβα
  intrinsic := h.intrinsic.mono hβα

theorem base (h : Reg α p g) : Base g := h.damped.ma.base
theorem good (h : Reg α p g) : Good g := h.base.good
theorem loops (h : Reg α p g) : Loops p g := (loops_field _).2 h.echo
theorem mem (h : Reg α p g) : (cdGauge coreLevel).mem g := h.echo.cd_mem h.hp h.cd

end Reg

theorem IntrinsicSeed.mono (h : IntrinsicSeed c p y) (hβα : β ≤ c.α) :
    IntrinsicSeed { c with α := β } p y := by
  intro z R ht hm hdiv
  obtain ⟨x, xt, xm, xcap⟩ := h z R ht hm hdiv
  exact ⟨x, xt, xm, fun i => (xcap i).mono hβα⟩

namespace Plot

theorem mono (h : Plot c p y) (hβ : SameCutKind β c.α) (hβα : β ≤ c.α) :
    Plot { c with α := β } p y where
  hα := hβ.left
  hp := h.hp
  loops := h.loops
  mem := h.mem
  damped := h.damped
  gentle := h.gentle
  exactSeed := h.exactSeed.mono hβα
  witness := h.witness.mono hβ hβα
  intrinsic := h.intrinsic.mono hβα

theorem base (h : Plot c p y) : Base y.1 := h.damped.ma.base
theorem good (h : Plot c p y) : Good y.1 := h.base.good
theorem echo (h : Plot c p y) : Echo p y.1 := h.loops.fst.echo

theorem cd (h : Plot c p y) : IsCd coreLevel y.1 := by
  obtain ⟨r, hr⟩ := h.mem
  exact hr.1.1

theorem isPhase (h : Plot c p y) : Gas.IsPhase 1 coreLevel y.2 := by
  obtain ⟨r, hr⟩ := h.mem
  exact hr.2.2.1

theorem launch_zero (h : Plot c p y) (hc : c.gas = false) : y.2 = 0 := by
  obtain ⟨r, hr⟩ := h.mem
  exact hr.2.1 hc

end Plot

theorem IntrinsicSeed.physicalDense (h : IntrinsicSeed c p y) : PhysicalDense c p y := by
  intro z R ht hm hdiv ε hε
  have hk : densityLevel + 20 ≤ 1000000 + baseLevel := by
    rw [densityLevel_eq']
    omega
  obtain ⟨x, xt, xm, xcap⟩ := h z R ht (fun i => (hm i).of_le (Nat.cast_le.mpr hk)) hdiv
  refine ⟨x, 0, xt, fun i => (seedC_drop ?_).mem (xm i), .zero, ?_, ?_⟩
  · rw [densityLevel_eq']
    omega
  · intro i
    exact (cdGauge_valid _).mono (cdGauge_valid _).zero hε.le
  · simpa only [Pi.zero_apply, sub_zero]

/-! ## Empty launch

The intrinsic condition itself is independent of the mode if the
background launch is zero (even if launch variations are allowed). -/

@[simp] theorem stressOp_vac (g : Tensor) : stressOp (g, 0) = grav g := by
  simp [stressOp]

@[simp] theorem stressLin_vac (g : Tensor) (x : Seed) :
    stressLin (g, 0) x = gravLin g x.1 := by
  simp [stressLin]

@[simp] theorem exactSeed_vac : ExactSeed α (g, 0) ↔ Vac α g := by
  rw [ExactSeed, stressOp_vac, Vac]

theorem seedC_vac {r} : seedC c k (g, 0) r ↔ cdGauge k g r :=
  ⟨fun h => h.1, fun h =>
    ⟨h, launchC_valid.mono launchC_valid.zero ((cdGauge_valid _).nonneg h)⟩⟩

theorem mem_seedC_vac : (seedC c k).mem (g, 0) ↔ (cdGauge k).mem g :=
  exists_congr fun _ => seedC_vac

theorem intrinsicSeed_vac (hp : 0 < p) :
    IntrinsicSeed c p (g, 0) ↔ Intrinsic c.α p g := by
  constructor
  · intro h z R ht hm hdiv
    obtain ⟨x, xt, xm, xcap⟩ := h z R ht hm hdiv
    refine ⟨_, xt.fst, fun i => ?_, fun i => ?_⟩
    · obtain ⟨r, hr⟩ := xm i
      exact hr.1.1
    · simpa only [stressLin_vac] using xcap i
  · intro h z R ht hm hdiv
    obtain ⟨x, xt, xm, xcap⟩ := h z R ht hm hdiv
    refine ⟨fun i => (x i, 0), xt.prod .zero, fun i => ?_, fun i => ?_⟩
    · exact mem_seedC_vac.mpr (Twists.cd_mem xt hp xm i)
    · rw [stressLin_vac]
      exact xcap i

theorem Plot.toReg (h : Plot c p y) (hz : y.2 = 0) : Reg c.α p y.1 := by
  obtain ⟨g, F⟩ := y
  change F = 0 at hz
  subst F
  exact ⟨h.hα, h.hp, h.echo, h.cd, h.damped, exactSeed_vac.mp h.exactSeed, h.witness,
         (intrinsicSeed_vac h.hp).mp h.intrinsic⟩

theorem plot_of_reg (h : Reg c.α p g) (hg : c.gas = true → Gentle (gasBudget coreLevel) g) :
    Plot c p (g, 0) where
  hα := h.hα
  hp := h.hp
  loops := h.loops.prod .zero
  mem := mem_seedC_vac.mpr h.mem
  damped := h.damped
  gentle := hg
  exactSeed := exactSeed_vac.mpr h.vac
  witness := h.witness
  intrinsic := (intrinsicSeed_vac h.hp).mpr h.intrinsic

theorem plot_vac : Plot (vacMode α) p (g, 0) ↔ Reg α p g :=
  ⟨fun h => h.toReg rfl,
   fun h => plot_of_reg h (by intro hc; cases hc)⟩

theorem Reg.toSeed (h : Reg α p g) : Plot (vacMode α) p (g, 0) := plot_vac.mpr h

theorem Reg.toGas (h : Reg α p g) (hg : Gentle (gasBudget coreLevel) g) :
    GasReg α p (g, 0) :=
  plot_of_reg h fun _ => hg

/-! ## Basic identities -/

theorem stationed_exactData (y : Seed) : ExactData (stationed y) := rfl

theorem ExactData.exactSeed {d : Data} (h : ExactData d) (hm : (dataC c k).mem d) :
    ExactSeed c.α d.1 := by
  obtain ⟨r, hr⟩ := hm
  rw [ExactSeed, h]
  exact hr.2.1.1

@[simp] theorem modOp_zero_metric (d : Data) (x : Ctrl) : modOp d 0 x = linOp d x := by
  rw [modOp, add_zero, sub_self, Prod.mk_zero_zero, add_zero]

theorem incOp_split (d : Data) (x : Ctrl) :
    incOp d x = modOp d x.1.1 x + remainder d x := by
  rw [remainder, add_sub_cancel]

/-! ## Tracking lemmas -/

open Filter

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {q : Gauge E}
variable {K : Set E} {x : Hy E}

theorem compact_shadow (hK : q.Compact K) (hq : q.Valid)
    (hx : Ev (x ∈ K)) : ∃ a ∈ K, x - a ≺₀g[q] 1 := by
  obtain ⟨a, ha, h⟩ := hK.lim (u := ultra) hx
  exact ⟨a, ha, hq.tendsto_uf_iff.mp h⟩

theorem compact_bound (hK : q.Compact K) (hq : q.Valid)
    (hx : Ev (x ∈ K)) : x ≲g[q] 1 := by
  obtain ⟨C, hC⟩ := hK.bound hq
  exact ⟨C, hx.mono (fun h => hC x h), Budget.base.of_bound (.const _)⟩

variable [Dilate E] [TopologicalSpace E]

theorem Solid.near (hq : Solid q) {a : E} (hx : x - a ≺₀g[q] 1) : Near (𝓝 a) x :=
  hq.tendsto (hq.valid.tendsto_uf_iff.mpr hx)

theorem Solid.near_zero (hq : Solid q) (hx : x ≺₀g[q] 1) : Near (𝓝 0) x :=
  hq.near (by simpa only [sub_zero])

namespace Tracks

theorem here (h : Tracks p q K x) : ∃ a ∈ K, Near (𝓝 a) x := by
  simpa only [zero_mul, scroll_zero] using h.shadow 0

theorem shift (h : Tracks p q K x) (hq : Solid q) (i : Hy ℤ) :
    Tracks p q K (scroll (i * p) x) where
  bound := hq.gbound_scroll h.bound _
  shadow j := by simpa only [add_mul, scroll_add] using h.shadow (j + i)

theorem congr (h : Tracks p q K x) {y : Hy E} (he : Ev (x = y)) : Tracks p q K y where
  bound := h.bound.congr he
  shadow i := by
    obtain ⟨a, ha, ha'⟩ := h.shadow i
    exact ⟨a, ha, ha'.tendsto.congr' (he.mono fun e => congrArg _ e)⟩

theorem drop (h : Tracks p q K x) {r : Gauge E} (hd : Drop q r) : Tracks p r K x :=
  ⟨hd.gbound h.bound, h.shadow⟩

theorem of_subset (h : Tracks p q K x) {L : Set E} (hKL : K ⊆ L) :
    Tracks p q L x where
  bound := h.bound
  shadow i := let ⟨a, ha, ha'⟩ := h.shadow i; ⟨a, hKL ha, ha'⟩

theorem add_tiny [ContinuousAdd E] (h : Tracks p q K x) (hq : Solid q) {y : Hy E}
    (hy : y ≺₀g[q] 1) : Tracks p q K (x + y) where
  bound := hq.valid.evValid.add h.bound hy.bound
  shadow i := by
    obtain ⟨a, ha, ha'⟩ := h.shadow i
    have h' := hq.near_zero (hq.gbound_scroll hy (i * p))
    refine ⟨a, ha, ?_⟩
    simp only [map_add, Near]
    simpa only [add_zero] using ha'.tendsto.add h'.tendsto

theorem perturb [ContinuousAdd E] (h : Tracks p q K x) (hq : Solid q) {y : Hy E}
    (hy : y - x ≺₀g[q] 1) : Tracks p q K y := by
  simpa only [add_sub_cancel] using h.add_tiny hq hy

theorem of_near (hq : Solid q) {a : E} (ha : a ∈ K) (hm : q.mem a)
    (hp : Loops p a) (hx : x - a ≺₀g[q] 1) : Tracks p q K x where
  bound := by
    simpa only [sub_add_cancel] using hq.valid.evValid.add hx.bound (hq.valid.bound_const hm)
  shadow i := by
    refine ⟨a, ha, hq.near ?_⟩
    simpa only [map_sub, hp.scroll_mul] using hq.gbound_scroll hx (i * p)

theorem of_mem (hq : Solid q) (hK : q.Compact K)
    (hp : ∀ a ∈ K, Loops p a) (hx : Ev (x ∈ K)) : Tracks p q K x := by
  obtain ⟨a, ha, ha'⟩ := compact_shadow hK hq.valid hx
  exact of_near hq ha (hK.mem ha) (hp _ ha) ha'

theorem residue (hp : 0 < p) (i : Hy ℤ) :
    ∃ r ∈ Ico (0 : ℤ) p, ∃ j : Hy ℤ, Ev (r + j * p = i) := by
  have hp' : 0 < (p : ℤ) := Int.natCast_pos.mpr hp
  by_contra h
  have he : Ev (∀ r ∈ Ico (0 : ℤ) p, r + i / p * p ≠ i) :=
    (finite_Ico _ _).eventually_all.mpr fun r hr =>
      ev_not.mpr fun he => h ⟨r, hr, i / p, he⟩
  obtain ⟨n, hne⟩ := he.exists
  exact hne _ ⟨Int.emod_nonneg (@i n) hp'.ne', Int.emod_lt_of_pos _ hp'⟩
    (by rw [mul_comm, Int.emod_add_mul_ediv])

theorem shadow_any (h : Tracks p q K x) (hq : Solid q) (hp : 0 < p) (i : Hy ℤ) :
    ∃ r ∈ Ico (0 : ℤ) p, ∃ a ∈ K, Near (𝓝 (scroll r a)) (scroll i x) := by
  obtain ⟨r, hr, j, hj⟩ := residue hp i
  obtain ⟨a, ha, ha'⟩ := h.shadow j
  refine ⟨r, hr, a, ha, ?_⟩
  apply (ha'.map (hq.continuous_scroll r).continuousAt).tendsto.congr'
  filter_upwards [hj] with n hn
  rw [← scroll_add, hn]

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [Dilate F] [TopologicalSpace F] {r : Gauge F}

/-- Transform tracks by matching up all their shadows. -/
theorem transfer (h : Tracks p q K x) (f : E → F) {y : Hy F} (hb : y ≲g[r] 1)
    (hy : ∀ (i : Hy ℤ), ∀ a ∈ K, Near (𝓝 a) (scroll (i * p) x) →
      Near (𝓝 (f a)) (scroll (i * p) y)) :
    Tracks p r (f '' K) y where
  bound := hb
  shadow i := let ⟨a, ha, ha'⟩ := h.shadow i; ⟨f a, ⟨a, ha, rfl⟩, hy i a ha ha'⟩

variable {S : Set (E × F)} {z : Hy (E × F)}

theorem fst (h : Tracks p (q.prod r) S z) :
    Tracks p q (Prod.fst '' S) z.1 :=
  h.transfer _ (h.bound.map (.of_forall fun _ h => h.1)) fun _ _ _ ha =>
    ha.map continuous_fst.continuousAt

theorem snd (h : Tracks p (q.prod r) S z) :
    Tracks p r (Prod.snd '' S) z.2 :=
  h.transfer _ (h.bound.map (.of_forall fun _ h => h.2)) fun _ _ _ ha =>
    ha.map continuous_snd.continuousAt

end Tracks
end

/-! ## Setup lemmas -/

variable {K : Set Data} {d : Data} {s : ℕ}

theorem baseReg_mono (h : s ≤ k) : baseReg c s ≤ baseReg c k := by
  unfold baseReg; split <;> omega

namespace Setup

variable (h : Setup c p k K)
include h

theorem mem (hd : d ∈ K) : (dataC c (baseReg c k)).mem d := h.compact.mem hd

theorem base (hd : d ∈ K) : Base d.1.1 := (h.damped hd).ma.base

theorem good (hd : d ∈ K) : Good d.1.1 := (h.base hd).good

theorem le_baseReg : 3000 + baseLevel ≤ baseReg c k := by
  have hk := h.hk
  rw [densityLevel_eq'] at hk
  unfold baseReg
  split <;> omega

theorem of_le (hs : 100 + densityLevel ≤ s) (hsk : s ≤ k) :
    Setup c p s K where
  hα := h.hα
  hp := h.hp
  hk := hs
  compact := (dataC_drop (baseReg_mono hsk)).compact h.compact
  loops := h.loops
  pos := h.pos
  damped _ hd := (h.damped hd).of_le (by omega)
  gentle _ hd hg := (h.gentle hd hg).of_le (gasBudget_mono hsk)
  dense := h.dense

theorem near {d : Hy Data} (hd : Ev (d ∈ K)) : NearData c p k K d :=
  Tracks.of_mem dataC_solid h.compact (fun _ hm => h.loops hm) hd

end Setup

theorem NearData.of_le {d : Hy Data} (hd : NearData c p k K d) (hs : s ≤ k) :
    NearData c p s K d :=
  hd.drop (dataC_drop (baseReg_mono hs))

theorem NearData.scroll {d : Hy Data} (hd : NearData c p k K d) (i : Hy ℤ) :
    NearData c p k K (scroll (i * p) d) :=
  hd.shift dataC_solid i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
