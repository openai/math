module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Descent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts

/-!
# Contraction for the vacuum solve

V.D12. Work with a pair: the metric/command/etc. input to the wave and
solution construction, and an auxiliary forcing term. The proposal
answers a forcing request with an approximate solution to the current
model operator. Each update:

* Request the current forcing, and adjust the returned answer for
  the splitting of moderate errors.
* Adjust the forcing for the proposal error and the nonlinear defect.

Thus at a fixed point the full vacuum system holds. We check that the
coupled iteration preserves a double ball in gauges of a (strong)
regularity level `i`, and contracts when measured one or more steps down.
The gauge used for distances also allows a larger forcing term; this pays
for the sensitivity of the proposal error to a change of wave or metric.

Though we will use this for waves gotten by interpolation, all arguments
here are local in the macro data: we assume a `Ready` wave construction
there. We work with small general targets for the vacuum system, to show
solvability of the linearization later.

For flexibility we run the iteration in a general `Form` which specifies
which equation operator to use, which proposal inputs, and how to shift
the splitting term. Thus, for instance, if one has a small solution
with no auxiliary force provided, one can hope to accommodate it in
the iteration by using a suitable shift. The estimates required, in
particular that this only leaves a small nonlinear defect, are recorded
in `Page.Good`. See `good_plain` for how they are met for the ordinary
iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl Set Filter
open scoped Render.ModuleShortcut

/-! ## Iteration, selection, and gauges -/

structure Page where
  d : Core
  X : Y → Tensor
  V : Y → Tensor

namespace Page

abbrev Pair := Y × Force

/-- Strong ball radius for the forcing component. -/
def demand (n : ℝ) (t : Tune) := radius n t.δ * n^(-t.beta / 10)

/-- Larger radius used to normalize distances. -/
def weight (n : ℝ) (t : Tune) := radius n t.δ * n^(-t.beta / 20)

/-- Parameters of the contraction solve. The equation operator is `vac`,
possibly normalized; the metric correction seen by the proposal is
`tint y`. The model uses `lin` as its macro part. An offset
allows solving in other gauges or matching a specified solution. -/
structure Form where
  lin : Core → Ctrl → Force
  vac : Core → Tensor → Y → Force
  tint : Y →ₗ[ℝ] Tensor
  offset : Y

namespace Form

def flat (z : Y) : Form where
  lin := linOp
  vac := vacuum
  tint := Y.u
  offset := z

abbrev plain : Form := flat 0

def split (f : Form) (D : Page) (y : Y) : Y :=
  Y.low (D.V y) - f.offset

abbrev matrix (f : Form) (D : Page) (y : Y) : Y → Force :=
  modelWith f.lin D.d (D.X y) (f.tint y)

def defect (f : Form) (D : Page) (y : Y) : Force :=
  f.vac D.d (D.X y) y - f.matrix D y (y + f.split D y)

theorem plain_split (D : Page) (y : Y) :
    plain.split D y = Y.low (D.V y) := sub_zero _

theorem plain_defect (D : Page) (y : Y) :
    plain.defect D y = SmoothBranching.Stat.D.defect D.d D.X D.V y := by
  unfold Form.defect
  rw [plain_split]
  rfl

end Form

/-- Allowed size of the (possibly offset) defect. -/
def stipend (n : ℝ) (t : Tune) := radius n t.δ * n^(-t.beta / 8)

section Finite

variable (n : ℝ) (C : Calendar) (t : Tune) (p : Proposal) (D : Page) (F : Form) (i : ℕ)

def step (q : Force) (a : Pair) : Pair :=
  let y := a.1
  let x := D.X y
  (p D.d x (F.tint y) a.2 - F.split D y,
   q - errorWith F.lin p D.d x (F.tint y) a.2 - F.defect D y)

/-- Left-hand side of the equation with the wave chosen at the same input. -/
def answer (a : Pair) : Force :=
  F.vac D.d (D.X a.1) a.1

def region : Set Pair :=
  {y | yG n C t.beta D.d i y (radius n t.δ)} ×ˢ
  {f | forceG n C.α i f (demand n t)}

def pairG : Gauge Pair :=
  (allow (radius n t.δ) (yG n C t.beta D.d i)).prod
    (allow (weight n t) (forceG n C.α i))

def solve (q : Force) : Pair :=
  Classical.epsilon fun a => a ∈ D.region n C t i ∧ D.step p F q a = a

attribute [irreducible] step solve

variable {n C t p D F i}

theorem fixed_answer {q : Force} {a : Pair} (hf : D.step p F q a = a) :
    D.answer F a = q := by
  unfold step errorWith Form.defect Form.matrix at hf
  have e₁ := sub_eq_iff_eq_add.mp (congrArg Prod.fst hf)
  have e₂ := congrArg Prod.snd hf
  dsimp only at e₁ e₂
  rw [e₁] at e₂
  unfold answer
  exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr e₂.symm]; abel)

theorem region_mono {j : ℕ} (hn : 0 < n) (hj : 1 ≤ j) (h : j ≤ i) :
    D.region n C t i ⊆ D.region n C t j :=
  fun _ ha => ⟨yG_mono hn hj h ha.1, forceG_mono hn hj h ha.2⟩

theorem pairG_valid : (D.pairG n C t i).Valid :=
  (allow_valid yG_valid).prod (allow_valid forceG_valid)

theorem pairG_ball {a : Pair} {r : ℝ} (hn : 0 < n) :
    D.pairG n C t i a r ↔
      yG n C t.beta D.d i a.1 (radius n t.δ * r) ∧
      forceG n C.α i a.2 (weight n t * r) := by
  have hr : 0 < radius n t.δ := Real.rpow_pos_of_pos hn _
  have hw : 0 < weight n t := mul_pos hr (Real.rpow_pos_of_pos hn _)
  exact and_congr (allow_ball yG_valid hr) (allow_ball forceG_valid hw)

end Finite

local notation "N" => Freq.N

/-- Completeness with the strong and weak levels (one-step regularity gap). -/
class CageAPI : Prop where
  cage [Freq] [Later] {C : Hy Calendar} {t : Tune} {D : Hy Page} {i j : ℕ} :
    Calendar.Good C → t.Good → Ev (D.d ∈ C.K) →
    RunLevel t i → RunLevel t j → j+1 = i →
    Ev (Gauge.Cage (D.pairG N C t j) (D.region N C t i))

/-- Compatibility of the model with linear structure and periodicity. -/
class ModelAPI : Prop where
  law [Freq] [Later] {C : Hy Calendar} {t : Tune} {d : Hy Core} {i : ℕ} :
    Calendar.Classic C → t.Good → Ev (d ∈ C.K) → RunLevel t i →
    Ev (∀ x u y, (yG N C t.beta d i).mem y →
      (∀ z, (yG N C t.beta d i).mem z →
        model d x u (y-z) = model d x u y - model d x u z) ∧
      (∀ r : ℝ, model d x u (r • y) = r • model d x u y) ∧
      (∀ k, C.p ∣ k → Loops k x → Loops k u → Loops k y → Loops k (model d x u y)))

abbrev Pipe := VField →ₗ[ℝ] Tensor

section
variable [Freq]

/-- Hypotheses local to a macro datum, through solve level `i`. -/
structure Good (C : Hy Calendar) (t : Tune) (p : Hy Proposal) (pipe : Hy Pipe)
    (D : Hy Page) (f : Hy Form) (i : ℕ) : Prop where
  cal : Calendar.Good C
  tune : t.Good
  prop : GoodProposalWith f.lin C t p pipe
  mem : Ev (D.d ∈ C.K)
  ready : Ready C t D.d D.X D.V
  level : RunLevel t i
  linear {j} : RunLevel t j → j ≤ i →
    Ev (∀ y z w, (yG N C t.beta D.d j).mem z → (yG N C t.beta D.d j).mem w →
      f.matrix D y (z-w) = f.matrix D y z - f.matrix D y w)
  offset : f.offset ≲g[subpow, yG N C t.beta D.d i] stipend N t
  tint {j} {y : Hy Y} : RunLevel t j → j ≤ i → BudgetY C t D.d j y →
    Cushioned t j (f.tint y) 1
  small {j} {y : Hy Y} : RunLevel t j → j ≤ i → BudgetY C t D.d j y →
    f.defect D y ≲g[subpow, forceG N C.α j] stipend N t
  lip {j} {y z : Hy Y} {τ : Hy ℝ} :
    RunLevel t j → j ≤ i → BudgetY C t D.d j y → BudgetY C t D.d j z → Ev (0 < τ) → τ ≲ 1 →
    f.defect D (y + τ • z) - f.defect D y ≲g[subpow, forceG N C.α j] τ * stipend N t

variable {C : Hy Calendar} {t : Tune} {p : Hy Proposal} {pipe : Hy Pipe}
    {D : Hy Page} {F : Hy Form} {i j : ℕ} {a b : Hy Pair} {q : Hy Force}

local notation "YG" => yG N C t.beta D.d
local notation "FG" => forceG N C.α
local notation "R" => radius N t.δ
local notation "S" => demand N t
local notation "W" => weight N t

theorem demand_pos : Ev (0 < S) :=
  (Freq.huge.pos.and (radius_pos t.δ)).mono fun h => mul_pos h.2 (Real.rpow_pos_of_pos h.1 _)

theorem weight_pos : Ev (0 < W) :=
  (Freq.huge.pos.and (radius_pos t.δ)).mono fun h => mul_pos h.2 (Real.rpow_pos_of_pos h.1 _)

theorem gbound_pairG {r : Hy ℝ} {b : Budget} :
    a ≲g[b, D.pairG N C t i] r ↔
      a.1 ≲g[b, YG i] (R * r) ∧ a.2 ≲g[b, FG i] (W * r) :=
  ((allow_evValid yG_evValid).prod_iff (allow_evValid forceG_evValid)).trans
    (and_congr (gbound_allow yG_evValid (radius_pos _)) (gbound_allow forceG_evValid weight_pos))

omit [Freq] in
theorem cash {E : Type*} [AddCommGroup E] [Module ℝ E] {g : Hy (Gauge E)}
    (hv : EvValid g) {x : Hy E} {b : Budget} {r s : Hy ℝ}
    (hx : x ≲g[b, g] r) (h : r ≺₀[b] s) (hs : Ev (0 ≤ s))
    {c : ℝ} (hc : 0 < c) : Ev (g x (s/c)) := by
  filter_upwards [hv.little_iff.mp ((hx.trans_rel h).little_mono (Budget.base_le _))
    _ (inv_pos.mpr hc), hs] with _ h hs
  rwa [div_eq_inv_mul, ← abs_of_nonneg hs]

/-- Room in the budget for the contraction. -/
theorem slack (h : t.Good) :
    splitRate t ≺ₛ S ∧ stipend N t ≺ₛ S ∧ S ≺ₛ W ∧ W ≺ₛ R := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dgrow [h.powers] unfolding [splitRate, stipend, demand, weight]

abbrev In (C : Hy Calendar) (t : Tune) (D : Hy Page) (i : ℕ) (a : Hy Pair) :=
  Ev (a ∈ D.region N C t i)

abbrev Request (C : Hy Calendar) (t : Tune) (i : ℕ) (q : Hy Force) :=
  Ev (forceG N C.α i q (demand N t / 4))

theorem In.weaken (ha : In C t D i a) (hj : 1 ≤ j) (h : j ≤ i) :
    In C t D j a :=
  (ha.and Freq.huge.pos).mono fun e => region_mono e.2 hj h e.1

theorem In.y (ha : In C t D i a) : BudgetY C t D.d i a.1 :=
  .of_ev (ha.mono fun ha => ha.1)

theorem In.f (ha : In C t D i a) : Ev (FG i a.2 S) :=
  ha.mono fun ha => ha.2

theorem Request.weaken (hq : Request C t i q) (hj : 1 ≤ j) (h : j ≤ i) :
    Request C t j q :=
  (hq.and Freq.huge.pos).mono fun e => forceG_mono e.2 hj h e.1

theorem Request.zero : Request C t i 0 :=
  demand_pos.mono fun h => forceG_valid.zero_of_nonneg (by positivity)

theorem cost_low {r : Hy ℝ} {v : Hy Tensor}
    (hi : RunLevel t i) (hv : v ≲g[subpow, vG N t.beta D.d t.k] r) :
    Y.low v ≲g[subpow, YG i] r :=
  gbound_yG_low.mpr (hv.map (Freq.huge.pos.mono fun hp _ => vG_mono hp hi.2))

theorem split_vs_defectRate (h : t.Good) : splitRate t ≺ₛ defectRate t := by
  dgrow [h.powers] unfolding [splitRate, defectRate]

theorem defectRate_vs_stipend (h : t.Good) : defectRate t ≺ₛ stipend N t := by
  dgrow [h.powers] unfolding [defectRate, stipend]

theorem good_plain [Later] [YSpaceAPI] [DefectAPI] [ModelAPI]
    (hc : Calendar.Classic C) (ht : t.Good) (hp : GoodProposal C t p pipe)
    (hd : Ev (D.d ∈ C.K)) (hr : Ready C t D.d D.X D.V) :
    Good C t p pipe D Form.plain t.k where
  cal := hc.toGood
  tune := ht
  prop := hp
  mem := hd
  ready := hr
  level := ht.top_run
  linear hj _ := (ModelAPI.law hc ht hd hj).mono fun hm y z w hz hw => (hm _ _ _ hz).1 w hw
  offset := yG_evValid.zero
  tint hj _ hy := (YSpaceAPI.groomed hc.toGood ht hd hj hy).cushioned ht hj hy
  small hj _ hy := by
    simp only [Form.plain_defect]
    exact (DefectAPI.small hc.toGood ht hd hr hj hy).trans (defectRate_vs_stipend ht).bound
  lip hj _ hy hz hτ hb := by
    simp only [Form.plain_defect]
    exact (DefectAPI.lip hc.toGood ht hd hr hj hy hz hτ hb).trans
      ((Budget.Bound.refl _).mul (defectRate_vs_stipend ht).bound)

theorem Good.weaken (h : Good C t p pipe D F i) (hj : RunLevel t j) (hji : j ≤ i) :
    Good C t p pipe D F j :=
  { h with
    level := hj
    linear := fun hl hlj => h.linear hl (hlj.trans hji)
    tint := fun hl hlj => h.tint hl (hlj.trans hji)
    offset := h.offset.map (Freq.huge.pos.mono fun hn _ => yG_mono hn hj.pos hji)
    small := fun hl hlj => h.small hl (hlj.trans hji)
    lip := fun hl hlj => h.lip hl (hlj.trans hji) }

/-! ## Forward invariance -/

section

variable {y z : Hy Y}

namespace Good

variable (h : Good C t p pipe D F i)
include h

theorem ansatz (hj : RunLevel t j) (hji : j ≤ i) (hy : BudgetY C t D.d j y) :
    Ansatz t j (D.X y) (F.tint y) :=
  ⟨(h.ready.wave (hy.bot hj)).nice, h.ready.fade (hy.bot hj), h.tint hj hji hy⟩

theorem split (hy : BudgetY C t D.d i y) :
    F.split D y ≲g[subpow, YG i] stipend N t :=
  yG_evValid.sub
    ((cost_low h.level (h.ready.paid (hy.bot h.level)).cost).trans
      ((split_vs_defectRate h.tune).bound.trans (defectRate_vs_stipend h.tune).bound)) h.offset

theorem inward (hq : Request C t i q) (ha : In C t D i a) :
    Ev (D.step p F q a ∈ D.region N C t i ∧ YG i (D.step p F q a).1 (R/4)) := by
  obtain ⟨hp, he, -⟩ := h.prop.bound h.mem h.level (h.ansatz h.level le_rfl ha.y) ha.f
  obtain ⟨-, hd, hsw, hwr⟩ := slack h.tune
  have hdef := h.small h.level le_rfl ha.y
  have hy := yG_evValid.sub hp ((h.split ha.y).trans hd.bound)
  have hy' := cash yG_evValid (hy.trans hsw.bound) hwr.little ((radius_pos _).mono fun h => h.le)
    (show (0 : ℝ) < 4 by norm_num)
  have hf := cash forceG_evValid hdef hd.little (demand_pos.mono fun h => h.le)
    (show (0 : ℝ) < 8 by norm_num)
  filter_upwards [hq, hy', hf, he, radius_pos t.δ, demand_pos (t := t)] with _ hq hy hf he hr hs
  unfold step
  exact ⟨⟨yG_valid.mono hy (by linarith only [hr]),
    forceG_valid.mono (forceG_valid.sub (forceG_valid.sub hq he) hf) (by linarith only [hs])⟩, hy⟩

/-! ## Two legs of contractivity -/

variable {f f' : Hy Force} {τ : Hy ℝ}

/-- Changing the forcing, with the input `y` held fixed. -/
theorem force_leg (hj : RunLevel t j) (hji : j ≤ i) (hy : BudgetY C t D.d j y)
    (hf : Ev (FG j f S)) (hf' : Ev (FG j f' S))
    (hτ : Ev (0 < τ)) (hd : Ev (FG j (f-f') (W*τ))) :
    Ev (D.pairG N C t j (D.step p F q (y,f) - D.step p F q (y,f')) (τ/8)) := by
  have ha := h.ansatz hj hji hy
  have hm := (h.prop.bound h.mem hj ha hf).1.mem
  have hm' := (h.prop.bound h.mem hj ha hf').1.mem
  obtain ⟨hp, he, -⟩ := h.prop.bound h.mem hj ha hd
  have hv := cash yG_evValid hp (GRel.mul_left (slack h.tune).2.2.2.little (.refl τ))
    (((radius_pos _).and hτ).mono fun e => (mul_pos e.1 e.2).le)
    (show (0 : ℝ) < 8 by norm_num)
  filter_upwards [hv, he, h.linear hj hji, hm, hm', Freq.huge.pos]
    with _ hv he hs hm hm' hn
  rw [pairG_ball hn, ← mul_div_assoc, ← mul_div_assoc]
  simp only [step, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]
  refine ⟨by rwa [← map_sub], ?_⟩
  have heq : errorWith F.lin p D.d (D.X y) (F.tint y) (f-f') =
      errorWith F.lin p D.d (D.X y) (F.tint y) f -
        errorWith F.lin p D.d (D.X y) (F.tint y) f' := by
    unfold errorWith
    unfold Form.matrix at hs
    rw [map_sub, hs y _ _ hm hm', sub_sub_sub_comm]
  rw [sub_sub_sub_cancel_left, ← neg_sub, ← heq]
  exact forceG_valid.neg he

theorem cushion_diff (hj : RunLevel t j) (hji : j ≤ i) (hz : BudgetY C t D.d j z) :
    Cushioned t j (F.tint (y + τ • z) - F.tint y) τ := by
  obtain ⟨l, hl, hg, hg'⟩ := h.tint hj hji hz
  have hm (r : Hy ℝ) : τ * (r * 1) ≲ₛ r * τ :=
    .of_ev_eq (.of_forall (by intro; rw [mul_one, mul_comm]))
  simp only [map_add, map_smul, add_sub_cancel_left]
  refine ⟨τ • l, (scC_evValid.smul (.refl τ) hl).trans (hm _), ?_, ?_⟩
  · simp only [← smul_sub]
    exact (scC_evValid.smul (.refl τ) hg).trans (hm _)
  · simp only [← smul_sub]
    exact (twoG_evValid.smul (.refl τ) hg').trans
      ((show τ * (N^(-1 - sExp) * (N^(-1 - t.δ/2) * 1)) ≲ₛ _ from
        .of_ev_eq (.of_forall (by intro; rw [mul_one, mul_comm, mul_assoc]))))

/-- Changing `y`, holding the forcing fixed. We measure the change on
a lower level; the direction needs only this lower control. -/
theorem input_leg (hj : RunLevel t j) (hji : j < i)
    (hy : BudgetY C t D.d (j+1) y) (hy' : BudgetY C t D.d (j+1) (y + τ • z))
    (hz : BudgetY C t D.d j z)
    (hf : Ev (FG (j+1) f S)) (hτ : Ev (0 < τ)) (hb : τ ≲ 1) :
    Ev (D.pairG N C t j (D.step p F q (y + τ • z, f) - D.step p F q (y,f)) (τ/8)) := by
  have hjk := hji.trans_le h.level.2
  have hj' : RunLevel t (j+1) := ⟨hj.1.trans (Nat.le_succ _), hjk⟩
  have hnear : D.d - D.d ≺₀g[poly, C.macroG] τ := by
    simp only [sub_self]
    exact (show EvValid C.macroG from .of_forall dataC_solid.valid).zero
  obtain ⟨hp, he⟩ := h.prop.lip h.mem h.mem hj hjk (h.ansatz hj' hji hy') (h.ansatz hj' hji hy)
    hτ hb hnear (h.ready.nice_diff (hy.bot hj') (hz.bot hj) hb) (h.cushion_diff hj hji.le hz) hf
  have hv := cost_low (C := C) hj (h.ready.paid_diff (hy.bot hj') (hz.bot hj) hb)
  have hd := h.lip hj hji.le
    (hy.weaken hj.pos (Nat.le_succ _)) hz hτ hb
  obtain ⟨hsp, hde, hsw, hwr⟩ := slack h.tune
  have hc : (0 : ℝ) < 8 := by norm_num
  have hy₁ := cash yG_evValid
    ((yG_evValid.sub hp (hv.trans ((Budget.Bound.refl _).mul hsp.bound))).trans
      ((Budget.Bound.refl _).mul hsw.bound))
    (GRel.mul_right (.refl _) hwr.little)
    ((hτ.and (radius_pos _)).mono fun e => (mul_pos e.1 e.2).le) hc
  have hf₁ := cash forceG_evValid
    (forceG_evValid.sub (forceG_evValid.neg (he (.of_forall rfl)))
      (hd.trans ((Budget.Bound.refl _).mul hde.bound)))
    (GRel.mul_right (.refl _) hsw.little)
    ((hτ.and weight_pos).mono fun e => (mul_pos e.1 e.2).le) hc
  filter_upwards [Freq.huge.pos, hy₁, hf₁] with _ hn hy hf
  rw [pairG_ball hn, ← mul_div_assoc, ← mul_div_assoc]
  simp only [step, Prod.fst_sub, Prod.snd_sub]
  constructor
  · unfold Form.split
    rwa [sub_sub_sub_comm, sub_sub_sub_cancel_right, ← map_sub, mul_comm]
  · rw [neg_sub] at hf
    rwa [sub_sub_sub_comm, sub_sub_sub_cancel_left, mul_comm]

end Good

/-- Write a small change as a step in a budgeted direction. -/
theorem direction {τ : Hy ℝ} (hτ : Ev (0 < τ)) (hd : Ev (YG j (z-y) (R*τ))) :
    ∃ w : Hy Y, BudgetY C t D.d j w ∧ Ev (z = y + τ • w) :=
  ⟨τ⁻¹ • (z-y), .of_ev (by
    filter_upwards [hτ, hd] with _ hτ hd
    simpa only [abs_of_pos (inv_pos.mpr hτ), mul_comm R τ, inv_mul_cancel_left₀ hτ.ne']
      using yG_valid.smul τ⁻¹ hd),
    hτ.mono fun hτ => by rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, add_sub_cancel]⟩

namespace Good

variable (h : Good C t p pipe D F i) {τ : Hy ℝ}
include h

theorem contract (hj : RunLevel t j) (hji : j < i)
    (ha : In C t D (j+1) a) (hb : In C t D (j+1) b)
    (hτ : Ev (0 < τ)) (ht : τ ≲ 1)
    (hd : Ev (D.pairG N C t j (a-b) τ)) :
    Ev (D.pairG N C t j (D.step p F q a - D.step p F q b) (τ/2)) := by
  have hd' := (hd.and Freq.huge.pos).mono fun e => (pairG_ball e.2).mp e.1
  obtain ⟨z, hz, he⟩ := direction (D := D) hτ (hd'.mono fun e => e.1)
  have ha' := ha.weaken hj.pos (Nat.le_succ _)
  have hf := h.force_leg (q := q) hj hji.le ha'.y ha'.f (hb.weaken hj.pos (Nat.le_succ _)).f
    hτ (hd'.mono fun e => e.2)
  have hy := h.input_leg (q := q) hj hji hb.y (ha.y.congr he) hz hb.f hτ ht
  filter_upwards [he, hf, hy, hτ] with _ he hf hy hτ
  rw [← he] at hy
  exact pairG_valid.mono (by simpa only [sub_add_sub_cancel] using pairG_valid.add hf hy) (by linarith only [hτ])

variable [Later] [CageAPI]

theorem descent (hj : RunLevel t j) (he : j+1 = i)
    (hq : Request C t i q) :
    Ev (Gauge.Descent (D.pairG N C t j) (D.region N C t i) (D.step p F q)) := by
  have hji : j < i := he.le
  have hm : Ev (MapsTo (D.step p F q) (D.region N C t i) (D.region N C t i)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ha => (h.inward hq ha).mono fun e => e.1
  have hl : Ev (∀ a ∈ D.region N C t i, ∀ b ∈ D.region N C t i, ∀ r ∈ Ioc 0 (2*1),
      D.pairG N C t j (a-b) r → D.pairG N C t j (D.step p F q a - D.step p F q b) (r/2)) := by
    simp only [ev_forall, ev_imp]
    intro a ha b hb r hr hd
    exact h.contract hj hji (In.weaken ha (Nat.zero_lt_succ _) hji)
      (In.weaken hb (Nat.zero_lt_succ _) hji) (hr.mono fun e => e.1)
      ((Bound.of_le (hr.mono fun e => e.1.le) (hr.mono fun e => e.2)).trans (.const _)) hd
  filter_upwards [CageAPI.cage h.cal h.tune h.mem h.level hj he, hm, hl,
    (slack h.tune).2.2.1.strict.lt, weight_pos (t := t), Freq.huge.pos]
    with _ hc hm hl hs hw hn
  refine hc.descent hm (fun a ha => ?_) hl
  have haj := region_mono hn hj.pos hji.le ha
  rw [pairG_ball hn, mul_one, mul_one]
  rw [abs_of_pos hw] at hs
  exact ⟨haj.1, forceG_valid.mono haj.2 ((le_abs_self _).trans hs.le)⟩

theorem descent_pred (he : bottomLevel < i)
    (hq : Request C t i q) :
    Ev (Gauge.Descent (D.pairG N C t (i-1)) (D.region N C t i) (D.step p F q)) :=
  h.descent ⟨by omega, (Nat.sub_le ..).trans h.level.2⟩ (by omega) hq

end Good

end

/-! ## Solving and comparing -/

structure Solved (C : Hy Calendar) (t : Tune) (p : Hy Proposal) (pipe : Hy Pipe)
    (D : Hy Page) (F : Hy Form) (i : ℕ) (q : Hy Force) (a : Hy Pair) : Prop
    extends Good C t p pipe D F i where
  req : Request C t i q
  inside : In C t D i a
  fixed : Ev (D.step p F q a = a)

omit [Freq] in
theorem bottom_lt_aux : bottomLevel < auxLevel := by rw [auxLevel_eq]; omega

section
variable [Later] [CageAPI]

theorem Good.solved (h : Good C t p pipe D F i)
    (ht : bottomLevel < i) (hq : Request C t i q) :
    Solved C t p pipe D F i q (D.solve N C t p F i q) := by
  let a : Hy Pair := D.solve N C t p F i q
  have e : Ev (a ∈ D.region N C t i ∧ D.step p F q a = a) := by
    filter_upwards [h.descent_pred ht hq] with _ hd
    obtain ⟨b,hb,hf,-⟩ := hd.reach
    unfold a solve
    exact Classical.epsilon_spec (p := fun c => _ ∧ D.step p F q c = c) ⟨_, hb, hf⟩
  exact ⟨h, hq, e.mono fun x => x.1, e.mono fun x => x.2⟩

/-- Solution of the central request. -/
def central (n : ℝ) (C : Calendar) (t : Tune) (p : Proposal) (D : Page) :=
  D.solve n C t p Form.plain t.k 0

theorem Good.central_solved (h : Good C t p pipe D Form.plain t.k) :
    Solved C t p pipe D Form.plain t.k 0 (D.central N C t p) :=
  h.solved (bottom_lt_aux.trans_le h.tune.aux_le) .zero

end

namespace Solved

variable (ha : Solved C t p pipe D F i q a)
include ha

theorem weaken (hj : RunLevel t j) (hji : j ≤ i) :
    Solved C t p pipe D F j q a :=
  ⟨ha.toGood.weaken hj hji, ha.req.weaken hj.pos hji, ha.inside.weaken hj.pos hji, ha.fixed⟩

theorem equation : Ev (F.vac D.d (D.X a.1) a.1 = q) :=
  ha.fixed.mono fixed_answer

theorem wave : MainWave D.d (D.X a.1) :=
  ha.ready.wave (ha.inside.y.bot ha.level)

/-- The cap component consists of the "pipe" and a small remainder. -/
theorem pipe_err (hc : Ev (F.offset.c = (0 : Tensor))) :
    a.1.c - pipe a.2.2 ≲g[subpow, cdGauge 10] S :=
  (ha.prop.bound ha.mem ha.level (ha.ansatz ha.level le_rfl ha.inside.y) ha.inside.f).2.2.congr (by
    filter_upwards [ha.fixed, hc] with _ h hc
    have e := congrArg (fun b => b.1.c) h
    simp only [step, Form.split, map_sub, hc, sub_zero] at e
    rw [← e, show Y.c (Y.low _) = 0 from rfl, sub_zero])

theorem interior :
    Ev (YG i a.1 (R/4)) :=
  ((ha.inward ha.req ha.inside).and ha.fixed).mono fun ⟨h, e⟩ => e ▸ h.2

variable [Later] [CageAPI]

theorem gap (hj : RunLevel t j) (hji : j < i) (hb : In C t D i b)
    {r : Hy ℝ} (hg : Ev (D.pairG N C t j (b - D.step p F q b) r)) :
    Ev (D.pairG N C t j (b-a) (2*r)) := by
  have hj' : RunLevel t (j+1) :=
    ⟨hj.1.trans (Nat.le_succ _), (show j+1 ≤ i from hji).trans ha.level.2⟩
  have h := ha.weaken hj' hji
  filter_upwards [h.descent hj rfl h.req, h.inside, hb.weaken hj'.pos hji, h.fixed, hg]
    with _ hd ha hb hf hg using hd.gap hb ha hf hg

theorem unique (hb : Solved C t p pipe D F i q b) (hi : bottomLevel < i) : Ev (a = b) := by
  filter_upwards [ha.descent_pred hi ha.req, ha.inside, hb.inside, ha.fixed, hb.fixed]
    with _ hd ha hb hf hg using hd.unique ha hb hf hg

theorem converges (hi : bottomLevel < i) :
    Ev ((D.pairG N C t (i-1)).Tendsto (fun k => (D.step p F q)^[k] 0) atTop a) := by
  filter_upwards [ha.descent_pred hi ha.req, ha.inside, ha.fixed]
    with _ hd ha hf
  obtain ⟨b,hb,hg,ht⟩ := hd.reach
  exact (hd.unique hb ha hg hf) ▸ ht

/-- Lipschitz control when only the request changes. -/
theorem compare {q' : Hy Force} (hb : Solved C t p pipe D F i q' b)
    (hj : RunLevel t j) (hji : j < i)
    {r : Hy ℝ} (hg : Ev (FG j (q'-q) (W*r))) :
    Ev (YG j (b.1 - a.1) (R * (2*r))) := by
  have he : Ev (D.pairG N C t j (b - D.step p F q b) r) := by
    filter_upwards [hb.fixed, hg, Freq.huge.pos, radius_pos t.δ, weight_pos (t := t)]
      with _ hf hg hn hR hW
    have hr := nonneg_of_mul_nonneg_right (forceG_valid.nonneg hg) hW
    nth_rw 1 [← hf]
    rw [pairG_ball hn]
    simp only [step, Prod.fst_sub, Prod.snd_sub, sub_self, sub_sub_sub_cancel_right]
    exact ⟨yG_valid.zero_of_nonneg (mul_nonneg hR.le hr), hg⟩
  exact ((ha.gap hj hji hb.inside he).and Freq.huge.pos).mono fun e =>
    ((pairG_ball e.2).mp e.1).1

end Solved

/-- Re-express the force update gap in terms of the input gap. -/
theorem Good.force_gap (h : Good C t p pipe D F i) (ha : In C t D i a) :
    Ev (a.2 - (D.step p F q a).2 =
      D.answer F a - q - F.matrix D a.1 (a.1 - (D.step p F q a).1)) := by
  have hv := (h.split ha.y).mem
  have hp := (h.prop.bound h.mem h.level (h.ansatz h.level le_rfl ha.y) ha.f).1.mem
  filter_upwards [hv, hp, ha.y.mem, h.linear h.level le_rfl] with _ hv hp hy hl
  simp only [step, errorWith, Form.defect, answer]
  rw [sub_sub_eq_add_sub a.1, hl _ _ _ (yG_valid.add_mem hy hv) hp]
  unfold Form.matrix
  abel

end

/-! ## Loop inheritance -/

section

variable {k : ℕ} {d : Core} {x : Tensor} {y : Y}

theorem impost_scroll (j : ℤ) (d : Core) (x : Tensor) :
    impost (scroll j d) (scroll j x) = scroll j (impost d x) := by
  unfold impost scroll
  funext z
  rw [dilate_apply]
  by_cases hz : z = 0
  · rw [hz, smul_zero, puncture_at_zero, puncture_at_zero]
  · rw [puncture_eq _ hz, puncture_eq _ (smul_ne_zero (by positivity) hz)]
    rfl

theorem pert_loops (hx : Loops k x) (hy : Loops k y) :
    Loops k (pert x y) :=
  (hy.fst.add hy.snd.fst).add hx

theorem cap_loops (hd : Loops k d) (hx : Loops k x) (hy : Loops k y) :
    Loops k (newCap d x y) :=
  (hd.snd.fst.add hy.snd.snd.fst).add (by rw [Loops, ← impost_scroll, hd.eq, hx.eq])

theorem vacuum_loops (hd : Loops k d) (hx : Loops k x) (hy : Loops k y) :
    Loops k (vacuum d x y) := by
  let g := d.g + pert x y
  let σ := newCap d x y
  have hh := pert_loops hx hy
  have hg₀ : Loops k d.g := hd.fst.fst
  have hg : Loops k g := hg₀.add hh
  have hb : Loops k d.block := hd.snd.snd
  have hσ : Loops k σ := cap_loops hd hx hy
  have hp : (0 : ℝ) < 2^(k : ℤ) := by positivity
  have hc : Loops k (gaugeC d.block (pert x y)) := by
    unfold Loops scroll at hb hh ⊢
    rw [← gaugeC_dilate hp, hb, hh]
  have ha : Loops k (gaugeC d.block (pert x y) - y.a) :=
    hc.sub hy.snd.snd.snd.fst
  have hl : Loops k (grav g) := by
    unfold Loops scroll at hg ⊢
    rw [← grav_dilate hp, hg]
  unfold vacuum
  refine ((hl.sub hσ).add ?_).prod ?_
  · unfold Loops scroll at hb ha ⊢
    rw [← gaugeZ_dilate hp, hb, ha]
  · change Loops k (shiftDiv d g σ)
    have hv : Loops k (divert g σ) := by
      unfold Loops scroll at hg hσ ⊢
      rw [← divert_dilate hp, hg, hσ]
    change (fun z => Matrix.mulVec (EAlg.mat (scroll k d.g z))⁻¹
      (Matrix.mulVec (EAlg.mat (scroll k g z)) (scroll k (divert g σ) z))) = _
    rw [hg₀.eq, hg.eq, hv.eq]
    rfl

end

section

variable {n r : ℝ}

theorem hLoc_scroll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} {v : SmoothBranching.V 4 → E} (h : hLoc s v r) (j : ℤ) :
    hLoc s (scroll j v) r :=
  ⟨by rw [scroll, dilate_apply, smul_zero]; exact h.1,
   fun _ => by rw [scroll_field, spot_recenter]; exact h.2 _⟩

theorem twoG_scroll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : ℝ} {v : SmoothBranching.V 4 → E} (h : twoG n s t v r) (j : ℤ) :
    twoG n s t (scroll j v) r :=
  ⟨hLoc_scroll h.1 j, h.2.1, hLoc_scroll h.2.2 j⟩

variable {i : ℕ} {C : Calendar}

theorem yG_scroll {β : ℝ} {d : Core} {y : Y} (h : yG n C β d i y r) (j : ℤ) :
    yG n C β (scroll j d) i (scroll j y) r := by
  obtain ⟨⟨hv, hs, hh⟩, ⟨hw, hw₁, hw₂⟩, ⟨hc,hc'⟩, ha, hh'⟩ := yG_ball.mp h
  refine ⟨⟨scC_scroll hv j, ?_, hh.1, twoG_scroll hh.2 j⟩,
    ⟨scC_scroll hw j, ⟨hw₁.1, twoG_scroll hw₁.2 j⟩, hw₂.1, twoG_scroll hw₂.2 j⟩,
    ⟨hc.scroll j, twoG_scroll hc' j⟩, CdBall.recenter ha j, Gas.PhaseBall.scroll hh' j⟩
  show slotsG _ _ (crop _ (scroll j y)).1 _
  rw [crop_scroll]
  exact slotsG_scroll hs j

theorem forceG_scroll {α : ℝ} {f : Force} (h : forceG n α i f r) (j : ℤ) :
    forceG n α i (scroll j f) r :=
  ⟨twoG_scroll h.1 j, h.2.1.scroll j, twoG_scroll h.2.2 j⟩

theorem limit_loops {t : Tune} {D : Page} {k : ℕ} {a : Pair} {v : ℕ → Pair}
    (hd : Loops k D.d) (hv : ∀ m, Loops k (v m))
    (hs : (D.pairG n C t i).Separated)
    (ht : (D.pairG n C t i).Tendsto v atTop a) :
    Loops k a := by
  refine sub_eq_zero.mp (hs (pairG_valid.tendsto_unique ?_ ht))
  exact fun ε hε => (ht ε hε).mono fun m h => by
    rw [← (hv m).eq, ← map_sub]
    exact ⟨⟨h.1.1, hd.eq ▸ yG_scroll h.1.2 k⟩, h.2.1, forceG_scroll h.2.2 k⟩

end

section

variable [Freq] {C : Hy Calendar} {t : Tune} {p : Hy Proposal} {pipe : Hy Pipe}
    {D : Hy Page} {i : ℕ} {k : Hy ℕ} {a : Hy Pair} {q : Hy Force}

theorem Good.loops_d {F : Hy Form} (h : Good C t p pipe D F i) (hk : Ev (C.p ∣ k)) :
    Ev (Loops k D.d) :=
  ((h.cal.loops h.mem).and hk).mono fun x => x.1.of_dvd x.2

variable [Later] [ModelAPI] {z : Hy Y}

theorem Good.step_loops (h : Good C t p pipe D (.flat z) i)
    (hc : Calendar.Classic C) (hz : Ev (Loops k z))
    (hk : Ev (C.p ∣ k)) (he : ReadyLoops C t D.d k D.X D.V)
    (hq : Request C t i q) (hl : Ev (Loops k q))
    (ha : In C t D i a) (hua : Ev (Loops k a)) :
    Ev (Loops k (D.step p (.flat z) q a)) := by
  have hi := h.level
  have hy := hua.mono fun h => h.fst
  have hu : Ev (Loops k a.1.u) := hy.mono fun h => h.fst.add h.snd.fst
  have hw := he _ (ha.y.bot hi) hy
  have hp := h.prop.loops h.mem hk hi (h.ansatz hi le_rfl ha.y) (ha.f.mono fun h => ⟨_, h⟩)
    (hw.mono fun h => h.1) hu (hua.mono fun h => h.snd)
  filter_upwards [hw, hp, hua, hu, hk, hl, hz, h.loops_d hk, ha.y.mem, h.inward hq ha,
    h.force_gap (q := q) ha, ModelAPI.law hc h.tune h.mem hi]
    with _ hw hp hua hu hk hl hz hd hay hin he hm
  have hvac : Loops k (D.answer (.flat z) a) := vacuum_loops hd hw.1 hua.fst
  have h₁ : Loops k (D.step p (.flat z) q a).1 := by
    unfold step
    exact hp.sub ((hw.2.prod .zero).sub hz)
  have h₂ : Loops k (a.2 - (D.step p (.flat z) q a).2) := by
    rw [he]
    exact (hvac.sub hl).sub ((hm _ _ _ (yG_valid.sub_mem hay ⟨_, hin.2⟩)).2.2
      k hk hw.1 hu (hua.fst.sub h₁))
  exact h₁.prod (by simpa only [sub_sub_cancel] using hua.snd.sub h₂)

theorem Solved.inherit_loops [CageAPI] (ha : Solved C t p pipe D (.flat z) i q a)
    (hc : Calendar.Classic C) (hz : Ev (Loops k z))
    (hi : bottomLevel < i)
    (hk : Ev (C.p ∣ k)) (he : ReadyLoops C t D.d k D.X D.V)
    (hl : Ev (Loops k q)) :
    Ev (Loops k a) := by
  have h : Ev (∀ b ∈ D.region N C t i, Loops k b → Loops k (D.step p (.flat z) q b)) := by
    simp only [ev_forall, ev_imp]
    exact fun _ => ha.step_loops hc hz hk he ha.req hl
  filter_upwards [h, ha.loops_d hk, ha.converges hi, ha.descent_pred hi ha.req]
    with _ h hd ht hc
  refine limit_loops hd (fun m => ?_) hc.sep ht
  induction m with
  | zero => exact .zero
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact h _ (hc.mapsTo.iterate m hc.zero) ih

end

end Page

end
end

/-!
## Completeness for the coupled fixed point

There are two norms, a derivative apart. Both are equivalent, at
their respective orders, to standard norms. For completeness with
these norms the main issue is lower semicontinuity of the highest
terms in the stronger norm, which comes down to local Sobolev
regularity. The other terms are continuous even with a lost derivative.
All statements of equivalence here can use arbitrary costs depending
on every parameter; we argue at finite frequencies, not modulo a
budget, when taking the fixed point.
-/

set_option autoImplicit false
section

open Render Filter
open scoped FastInstances Render.ModuleShortcut

namespace Locker

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {a p q p' q' : Gauge E} {r : ℝ}

structure Track (a p q : Gauge E) : Prop where
  gate : Gate p q
  down : Drop q a
  up : Drop a q

theorem cage [Dilate E] [TopologicalSpace E] [T2Space E]
    (h : Track a p q) (hs : Solid a) (hr : 0 ≤ r) :
    Gauge.Cage q {x | p x r} where
  valid := h.gate.tgt
  sep x hx := by
    obtain ⟨b, _, hb⟩ := h.down.bound
    exact hs.separated (by simpa using hb x 0 hx)
  zero := h.gate.src.zero_of_nonneg hr
  mem _ hx := ⟨_, h.gate.ball hx⟩
  complete u hu hc := by
    obtain ⟨b, hb, d⟩ := h.down.bound
    obtain ⟨x, -, hx⟩ := hs.complete u
      (fun i => h.down.mem ⟨_, h.gate.ball (hu i)⟩)
      (fun ε hε => (hc _ (div_pos hε hb)).imp fun _ hn _ hi _ hj =>
        mul_div_cancel₀ ε hb.ne' ▸ d _ _ (hn _ hi _ hj))
    exact ⟨x, h.gate.closed (h.up.tendsto hx) (.of_forall hu), h.up.tendsto hx⟩

theorem allow_down (hp : p.Valid) {b : ℝ} (hb : 0 < b) : Drop (allow b p) p :=
  ⟨allow_valid hp, hp, b, hb, fun _ _ => (allow_ball hp hb).mp⟩

theorem allow_up (hp : p.Valid) {b : ℝ} (hb : 0 < b) : Drop p (allow b p) :=
  ⟨hp, allow_valid hp, b⁻¹, by positivity, fun _ _ hx =>
    (allow_ball hp hb).mpr (by rwa [mul_inv_cancel_left₀ hb.ne'])⟩

theorem Track.scale (h : Track a p q) {b : ℝ} (hb : 0 < b) :
    Track a (allow b p) (allow b q) := by
  have hd := allow_down h.gate.tgt hb
  refine ⟨⟨allow_valid h.gate.src, hd.src, ?_, ?_⟩,
    hd.trans h.down, h.up.trans (allow_up h.gate.tgt hb)⟩
  · exact fun hx => (allow_ball h.gate.tgt hb).mpr
      (h.gate.ball ((allow_ball h.gate.src hb).mp hx))
  · exact fun ht h₀ => (allow_ball h.gate.src hb).mpr
      (h.gate.closed (hd.tendsto ht) (h₀.mono fun _ => (allow_ball h.gate.src hb).mp))

theorem together (hp : Drop a p) (hq : Drop a q) : Drop a (p.both q) where
  src := hp.src
  tgt := hp.tgt.both hq.tgt
  bound := by
    obtain ⟨B, hB, hb⟩ := hp.bound
    obtain ⟨C, _, hc⟩ := hq.bound
    refine ⟨max B C, lt_max_of_lt_left hB, fun x r hx => ?_⟩
    have hr := hp.src.nonneg hx
    exact ⟨hp.tgt.mono (hb x r hx) (mul_le_mul_of_nonneg_right (le_max_left ..) hr),
      hq.tgt.mono (hc x r hx) (mul_le_mul_of_nonneg_right (le_max_right ..) hr)⟩

theorem Track.extend (h : Track a p q) (hp : Drop a p') (hq : q'.Valid)
    (hl : ∀ x r, p' x r → q' x r) :
    Track a (p'.both p) (q'.both q) := by
  have hd : Drop (q'.both q) q :=
    .of_ball (hq.both h.gate.tgt) h.gate.tgt (fun _ _ hx => hx.2)
  refine ⟨⟨hp.tgt.both h.gate.src, hd.src, fun hx => ⟨hl _ _ hx.1, h.gate.ball hx.2⟩, ?_⟩,
    hd.trans h.down, together (hp.trans (.of_ball hp.tgt hq hl)) h.up⟩
  intro _ _ _ ht hb
  have ht' := hd.tendsto ht
  exact ⟨hp.tgt.ball_of_tendsto ((h.down.trans hp).tendsto ht') (hb.mono fun _ hx => hx.1),
    h.gate.closed ht' (hb.mono fun _ hx => hx.2)⟩

theorem allow_cage {S : Set E} (h : Gauge.Cage p S) {b : ℝ} (hb : 0 < b) :
    Gauge.Cage (allow b p) S :=
  h.refine (allow_valid h.valid) (Set.Subset.refl _) h.zero
    (fun _ hx => (allow_up h.valid hb).mem (h.mem hx)) hb
    (fun _ _ => (allow_ball h.valid hb).mp)
    (fun _ _ _ hx ht => ⟨hx, (allow_up h.valid hb).tendsto ht⟩)

end

section

open Cyl

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a p q : Gauge (V 4 → F)} {N s t u : ℝ}

theorem Track.cap (h : Track a p q) (α : ℝ) :
    Track (capG α a) (capG α p) (capG α q) :=
  ⟨h.gate.capG α, h.down.capG α, h.up.capG α⟩

theorem weaker (hst : s ≤ t) : Drop (E := V 4 → F) (hLoc t) (hLoc s) :=
  .of_ball (loc_valid _) (loc_valid _) fun _ _ hx => LocBall.wmono hx (Micro.sob_mono hst)

theorem two_drop (hn : 0 < N) (hst : s ≤ t) :
    Drop (E := V 4 → F) (hLoc t) (twoG N s t) :=
  together (weaker hst) (allow_up (loc_valid _) (by positivity))

variable [FiniteDimensional ℝ F] [SpaceHAPI]

theorem two (hn : 0 < N) (hst : s ≤ t) (ht : 4 ≤ t) (htu : t ≤ u) :
    Track (E := V 4 → F) (hLoc t) (twoG N s u) (twoG N s t) := by
  have d : Drop (E := V 4 → F) (twoG N s t) (hLoc t) :=
    ⟨twoG_valid, loc_valid _, _, Real.rpow_pos_of_pos hn _,
      fun _ _ hx => ((twoG_ball hn).mp hx).2⟩
  refine ⟨⟨twoG_valid, twoG_valid, twoG_mono hn hst htu, ?_⟩, d, two_drop hn hst⟩
  intro _ _ _ hx hb
  have hdt := d.tendsto hx
  exact (twoG_ball hn).mpr
    ⟨(loc_valid _).ball_of_tendsto ((weaker hst).tendsto hdt) (hb.mono fun _ hx => hx.1),
     (hLoc_gate ht htu).closed hdt (hb.mono fun _ hx => ((twoG_ball hn).mp hx).2)⟩

theorem sup {i : ℕ} (hn : 1 ≤ N) (hi : (i : ℝ)+4 ≤ t) :
    Drop (E := V 4 → F) (hLoc t) (scC N i) :=
  (drop_hLoc_cd hi).trans <|
    .of_ball (cdGauge_valid _) scC_valid fun x r hx =>
      (scC_ball (by positivity)).mpr fun _ hj =>
        (cdGauge_valid _).mono (CdBall.lower hx hj)
          (le_mul_of_one_le_left ((cdGauge_valid _).nonneg hx) (one_le_pow₀ hn))

end

variable [SpaceHAPI] {N β r : ℝ} {d : Core} {j : ℕ}

theorem rough (hn : 1 ≤ N) (hj : 500 ≤ j) (hr : 0 ≤ r) :
    (wG N β j).Cage {x | wG N β (j+1) x r} := by
  have hn' : 0 < N := by positivity
  have h : 4 ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ j + 1)
  have hl : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have h' : (j : ℝ) + 1 = (↑(j+1) : ℝ) := by simp
  refine cage ?_ (hLoc_solid h) hr
  refine Track.extend ?_ (sup hn ?_) scC_valid
    (fun _ _ => scC_mono (by unfold midLevel; omega))
  · refine Track.extend ?_ ?_ (allow_valid twoG_valid) ?_
    · exact (two hn' (by positivity) h (by rw [h']; linarith)).scale (by positivity)
    · rw [h']
      exact (two_drop hn' (by positivity)).trans (allow_up twoG_valid (by positivity))
    · intro x r
      rw [allow_ball twoG_valid (by positivity), allow_ball twoG_valid (by positivity)]
      exact twoG_mono hn' hl (by rw [← h']; linarith)
  · exact_mod_cast (by unfold midLevel; omega : midLevel (j+1) + 4 ≤ j + 1)

def SlotsCovered (N β : ℝ) (d : Core) :=
  ∃ A : ℝ, ∀ v : Tensor, ∀ r, Cyl.cdGauge 100 v r →
    slotsG N d (fun j => clip (cropFreq N β) j v) (A*r)

open Cyl

theorem smooth (hn : 1 ≤ N) (hj : 500 ≤ j) (hr : 0 ≤ r) (hs : SlotsCovered N β d) :
    (vG N β d j).Cage {x | vG N β d (j+1) x r} := by
  have h : 4 ≤ (↑(4 + j : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hs' : Drop (Cyl.cdGauge 100)
      ((slotsG N d).pull (LinearMap.pi (clip (cropFreq N β)))) := by
    obtain ⟨A,hA⟩ := hs
    exact ⟨cdGauge_valid _, slotsG_valid.pull (map_add _) (map_smul _), max 1 A, by positivity,
      fun x r hx => slotsG_valid.mono (hA x r hx) (mul_le_mul_of_nonneg_right (le_max_right ..)
        ((cdGauge_valid _).nonneg hx))⟩
  refine cage ?_ (hLoc_solid h) hr
  refine Track.extend (Track.extend ?_ ((drop_hLoc_cd ?_).trans hs') hs'.tgt (fun _ _ => id))
    (sup hn ?_) scC_valid (fun _ _ => scC_mono (by unfold midLevel; omega))
  · exact (two (by positivity) (add_le_add_left (sExp_le (by omega)) _)
        h (by push_cast; linarith)).scale (by positivity)
  · exact_mod_cast (by omega : 100+4 ≤ 4+j+1)
  · exact_mod_cast (by unfold midLevel; omega : midLevel (j+1)+4 ≤ 4+j+1)

theorem state {C : Calendar} (hn : 1 ≤ N) (hj : 500 ≤ j) (hr : 0 ≤ r)
    (hs : SlotsCovered N β d) :
    (yG N C β d j).Cage {x | yG N C β d (j+1) x r} := by
  have h : 4 ≤ (j : ℝ) := by exact_mod_cast (by omega : 4 ≤ j)
  exact (smooth hn hj hr hs).prod <| (rough hn hj hr).prod <|
    (cage ((two (by positivity) (sExp_le (by omega)) h (by simp)).cap _)
      ((hLoc_solid h).capG _) hr).prod <|
    (Gauge.cage_ball (cdGauge_valid _) cdGauge_solid.separated cdGauge_solid.complete hr).prod
      (Gauge.cage_ball Gas.phaseGauge_valid (Gas.phaseGauge_solid one_ne_zero).separated
        (Gas.phaseGauge_solid one_ne_zero).complete hr)

theorem request {α : ℝ} (hn : 0 < N) (hj : 500 ≤ j) (hr : 0 ≤ r) :
    (forceG N α j).Cage {x | forceG N α (j+1) x r} := by
  have hj5 : 5 ≤ (j : ℝ) := by exact_mod_cast (by omega : 5 ≤ j)
  have h : 4 ≤ (j : ℝ) := by linarith
  have h' : 4 ≤ (j : ℝ) - 1 := by linarith
  have hs : sExp ≤ j := sExp_le (by omega)
  exact (cage (two hn hs h (by simp)) (hLoc_solid h) hr).prod
    (cage ((two hn (sub_le_sub hs le_rfl) h' (by push_cast; linarith)).cap _) ((hLoc_solid h').capG _) hr)

end Locker

open Locker Ultra

public theorem mkCage [SpaceHAPI] [YSpaceAPI] : Page.CageAPI where
  cage := by
    intro _ _ C t D i j h ht hd hi hj hij
    subst i
    have hj : 500 ≤ j := (le_trans (by decide) bottomLevel_lb).trans hj.1
    filter_upwards [Freq.huge.one_lt, YSpaceAPI.control h ht hd, radius_pos t.δ] with _ hn hs hr
    exact (allow_cage (state hn.le hj hr.le hs) hr).prod
      (allow_cage (request (by positivity) hj (by unfold Page.demand; positivity))
        (by unfold Page.weight; positivity))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.mkCage

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
