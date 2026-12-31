module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.RigNPolygonFestivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.RigNPolygonBend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Giant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop

open scoped Names

open_stabilization_methods

/-!
# Timing the polygon scaffold

Choosing scales for the construction of Nb. We adapt the tiny scales
to the standard inputs first; each reservation bar lasts about
A a^-6. Then after repetition and choice of a long profile we get the
bend and pulse scales from the placement challenge.

We use `Stock` to hold all the parameters during the construction
(after timing, including the input prelude).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open Set _root_.Filter Cal Mirror Mirror.Festival SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra SmoothBranching.Code
open SmoothBranching.Hb (Arm Cord Socket)
open scoped Matrix Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Parameters. The score length in ticks per bar will be a
multiple of `block`, the number of steps in a loop. -/
class Stock where
  brief : Brief
  basisF : Forte
  long : Profile.Long
  writeTime : ℝ
  band : ℝ
  β : ℝ
  τ : ℝ
  repeats : Hy ℕ
  budget : Hy ℝ
  window : Hy ℝ
  s : Hy Tune
  block : Hy ℤ
  pre : Hy (Param → Prelude)

export Stock (brief basisF long writeTime band β τ repeats budget window s block pre)

section
variable [Stock]

instance : Console := ⟨basisF.basis, basisF.I, brief.θ.S, Forte.mid⟩

class Deal [SiteCore] : Prop where
  tune : Tune.Style s
  blocks : Ev (2 ≤ block ∧ Even block ∧ block ∣ s.n)
  block_size : s.b * s.a ^ 2 * (block : ℝ) ≐ 1
  period : Ev (s.P = Cyl.shift (basisF.p * repeats))
  write_pos : 0 < writeTime
  band_min : 2 ≤ band
  τ_pos : 0 < τ
  τ_lt : τ < β
  valid : brief.Valid
  hire : basisF.Hire brief
  budget_pos : Ev (0 < budget)
  budget_huge : 1 ≺[Budget.level 1] budget
  window_lo : Ev (budget ≤ window)
  contract : Ev (basisF.Contract brief repeats (long.p s.L) budget budget window s.b s.r)
  offers : Offers basisF writeTime band s pre

export Deal (tune blocks period write_pos band_min τ_pos τ_lt hire budget_pos budget_huge offers)

/-- Target in a deal. -/
def promise [SiteCore] : Prop :=
  ∃ t, Itinerary brief basisF long writeTime band β τ s pre t

end

/-! ## Scales -/

lemma top_near {x : Hy ℝ} (hp : Ev (0 < x)) (hx : 1 ≺ x) : Near atTop x :=
  near_atTop.mpr fun _ => by ugrow [hp, hx]

lemma profile_fit (R : Profile.Long) {L : Hy ℝ} (h : Near atTop L) :
    Ev (Placement.StrongProfile (R.p L)) := by
  refine h.mem (s := {L | Placement.StrongProfile (R.p L)}) ?_
  have : Beam.strong.area ∈ 𝓝 (-axis) := by
    have hz : rad (-axis - -axis) < 0.002 := by simp; norm_num
    filter_upwards [((continuous_rad.comp
      (continuous_id.sub continuous_const)).continuousAt.eventually (gt_mem_nhds hz))]
      with n hn
    exact (min_le_left _ _).trans hn.le
  filter_upwards [R.good, R.quarter, R.support _ this] with _ g q a using ⟨g, a, q⟩

lemma dial_bound {x} (hx : x ∈ cube) (b : ℝ) :
    |Forte.dial b x| ≤ |b| ^ 950000 := by
  rw [Forte.dial, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (hx 0)

namespace Pricing

open SmoothBranching.Ultra.Budget

lemma jump {i j : ℕ} (h : i < j) : 1 ≺[level i] ↑(giant j) := by
  intro e
  obtain ⟨c, hc, -, e⟩ := bound_level_iff.mp e
  simp only [abs_one, mul_one] at e
  obtain ⟨_, le, lt⟩ := (e.and (hc.lt_giant_real h)).exists_point
  exact (lt.trans_le (le_abs_self _)).not_ge le

lemma cold : ∃ a : Hy ℝ, Std 1 a ∧ Ev (0 < a) ∧ a ≺ 1 := by
  have p : Ev (0 < (giant 1 : ℝ)) := .of_forall (by exact_mod_cast giant_pos 1)
  exact ⟨(giant 1 : ℝ)⁻¹, (std_giant (by decide : 0 < 1)).map (fun n => (n : ℝ)⁻¹),
    p.mono inv_pos.mpr, by ugrow [jump (by decide : 0 < 1)]⟩

lemma hot : ∃ B : Hy ℝ, Ev (1 ≤ B) ∧ 1 ≺[level 1] B :=
  ⟨giant 2, .of_forall (by
    intro
    change (1 : ℝ) ≤ giant 2
    exact_mod_cast (show 1 ≤ giant 2 from giant_pos 2)), jump (by decide)⟩

/-- Choose a large even integer at resolution d. -/
def lots (x : ℝ) : ℤ := 2 * ⌈x / 2⌉

lemma many {D : ℝ} (hD : 0 < D) {d : Hy ℝ} (dp : Ev (0 < d)) (dd : d ≺ 1) :
    Ev (4 ≤ lots (D / d) ∧ Even (lots (D / d))) ∧
    lots (D / d) * d ↝ₛ D := by
  have four : Ev ((4 : ℝ) < D / d / 2) := by ugrow [hD, dp, dd]
  refine ⟨four.mono fun h => ⟨?_, even_two.mul_right _⟩, ?_⟩
  · have : 4 ≤ ⌈D / d / 2⌉ := by exact_mod_cast (h.le.trans (Int.le_ceil _))
    unfold lots
    omega
  have e : Ev (0 ≤ lots (D / d) * d - D ∧ lots (D / d) * d - D ≤ 2 * d) := by
    filter_upwards [dp] with _ dp
    unfold lots
    push_cast
    rw [sub_nonneg]
    constructor
    · rw [←div_le_iff₀ dp, mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ)<2)]
      exact Int.le_ceil _
    · have le := (sub_le_iff_le_add.mpr (Int.ceil_lt_add_one (D / d / 2)).le)
      rw [le_div_iff₀ (by norm_num : (0 : ℝ)<2), le_div_iff₀ dp] at le
      linarith only [le]
  simp only [near_nhds_iff, Real.dist_eq]
  ugrow [ev_and.mp e, dd]

lemma stage (k : ℤ) (p : ℕ) (A : ℝ) (hk : 0 < k) (hp : 0 < p) (hA : 0 < A)
    {a : Hy ℝ} (sa : Std 1 a) (ap : Ev (0 < a)) (aa : a ≺ 1) :
    ∃ (P : Hy ℝ) (n : Hy ℕ), Std 1 P ∧
      Ev (0 < P) ∧ Ev (0 < n) ∧ Ev (P = Cyl.shift (p * n)) ∧
      Ev (∃ j : ℤ, P / k = j * Cyl.shift p) ∧ P / k * a ^ 6 - A ≺ 1 := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have cp : 0 < Cyl.shift p := Cyl.shift_pos (by exact_mod_cast hp)
  let j : Hy ℤ := lots (A / (Cyl.shift p * a ^ 6))
  have hj : Ev (0 < j) ∧ j * (Cyl.shift p * a ^ 6) ↝ₛ A := by
    obtain ⟨e, b⟩ := many hA (d := Cyl.shift p * a ^ 6)
      (by ugrow [cp, ap]) (by ugrow [aa])
    exact ⟨e.mono (fun h => lt_of_lt_of_le (by decide) h.1), b⟩
  let P : Hy ℝ := k * (j * Cyl.shift p)
  have eq [UIdx] : P / k = j * Cyl.shift p :=
    mul_div_cancel_left₀ _ kp.ne'
  refine ⟨P, (k * j).toNat, ?_, ?_, ?_, ?_, .of_forall ⟨j, eq⟩, ?_⟩
  · unfold P j; ustd [sa]
  · exact hj.1.mono fun h => mul_pos kp (mul_pos (by exact_mod_cast h) cp)
  · exact hj.1.mono fun h => Int.pos_iff_toNat_pos.mp (mul_pos hk h)
  · filter_upwards [hj.1] with _ h
    rw [Int.toNat_of_nonneg (mul_pos hk h).le, mul_comm (p : ℤ), Cyl.shift_mul, Int.cast_mul, mul_assoc]
  · rw [← near_zero_iff, ← sub_self A]
    -- Take the product in this order.
    apply Near.sub _ (Near.const _)
    exact hj.2.congr (.of_forall (by intro; rw [eq, mul_assoc]))

lemma subdivision (A : ℝ) (hA : 0 < A)
    {a b : Hy ℝ} (ap : Ev (0 < a)) (bp : Ev (0 < b)) (aa : a ≺ 1) (bb : b ≺ 1) :
    ∃ (m n : Hy ℤ), Ev (2 ≤ m ∧ Even m ∧ m ∣ n) ∧ b * a ^ 2 * m ≐ 1 ∧
       Ev (4 ≤ n ∧ Even n) ∧ n * (b / (1 / a ^ 30)) - A ≺ 1 := by
  obtain ⟨mw, h⟩ := many zero_lt_one (d := b * a ^ 2)
    (by ugrow [bp, ap]) (by ugrow [aa, bb])
  obtain ⟨kw, g⟩ := many hA (d := a ^ 28) (by ugrow [ap]) (by ugrow [aa])
  refine ⟨lots (1 / (b * a ^ 2)), lots (1 / (b * a ^ 2)) * lots (A / a ^ 28), ?_, ?_, ?_, ?_⟩
  · exact mw.mono fun w => ⟨(by decide : (2 : ℤ) ≤ 4).trans w.1, w.2, dvd_mul_right _ _⟩
  · ugrow [h.shA one_ne_zero]
  · filter_upwards [mw, kw] with _ u v
    exact ⟨u.1.trans (le_mul_of_one_le_right (by omega) (by omega)), u.2.mul_right _⟩
  · rw [← near_zero_iff, ← sub_self A]
    apply Near.sub _ (Near.const _)
    refine Near.congr (by simpa only [one_mul] using h.mul g) ?_
    exact .of_forall (by intro; rw [Int.cast_mul, one_div (a ^ 30), div_inv_eq_mul]; ring)

lemma pay [SiteCore] {m : Brief} {f : Forte} (hire : f.Hire m)
    {n : Hy ℕ} (np : Ev (0 < n)) {p : Hy Profile} (hp : Ev (Placement.StrongProfile p))
    {B : Hy ℝ} (lo : Ev (1 ≤ B)) (large : 1 ≺[level 1] B) :
    ∃ W b r : Hy ℝ, Ev (B ≤ W) ∧ Ev (0 < b) ∧ Ev (0 < r) ∧
      b ≺[level 1] 1 ∧ r ≺ b ^ 1000000000 ∧
      Ev (f.Contract m n p B B W b r) ∧ Ev (∀ x ∈ cube, Forte.dial b x ∈ f.basis.K) := by
  have h : Ev (∃ W b r : ℝ, B ≤ W ∧ 0 < b ∧ 0 < r ∧ b < B⁻¹ ∧ r ≤ b ^ 1000000001 ∧
      f.Contract m n p B B W b r ∧ |b|^950000 ≤ f.d) := by
    filter_upwards [np, hp, lo] with _ np hp lo
    obtain ⟨W, hw, h⟩ := hire.pay _ np _ hp _ lo _ le_rfl
    obtain ⟨b, ⟨d, r, hr, c⟩, bp, bu⟩ :=
      (h.and_eventually (Ioo_mem_nhdsGT (inv_pos.mpr (zero_lt_one.trans_le lo)))).exists
    exact ⟨W, b, r, hw, bp, hr.1, bu, hr.2, c, d⟩
  simp only [ev_exists, ev_and] at h
  obtain ⟨W, b, r, hw, bp, rp, bu, ru, c, d⟩ := h
  have bb : b ≺[level 1] 1 := by ugrow [large, bp, bu]
  exact ⟨W, b, r, hw, bp, rp, bb, by ugrow [bb, bp, rp, ru], c,
    d.mono (fun h x hx => abs_le.mp ((dial_bound hx _).trans h))⟩

end Pricing

/-- Reduction to the deal. -/
lemma arrange [SiteCore] (k : ∀ [Stock] [Deal], promise) : FestivalAPI where
  arrange {m} {f} R {c} {w M β τ A} valid hire hc wp hM tp lt Ap := by
    obtain ⟨a, sa, ap, aa⟩ := Pricing.cold
    obtain ⟨B, lo, large⟩ := Pricing.hot
    obtain ⟨P, j, sP, Pp, jp, period, bar, tempo⟩ :=
      Pricing.stage c.K f.p A (lt_of_lt_of_le (by decide) hc.size) hire.basis.hall.pos Ap sa ap aa
    have long : Near atTop (1 / a ^ 30) := top_near (by ugrow [ap]) (by ugrow [ap, aa])
    obtain ⟨W, b, r, hw, bp, rp, bb, rw, cost, pin⟩ := Pricing.pay hire jp (profile_fit R long) lo large
    obtain ⟨size, n, size_ok, wave, len, count⟩ := Pricing.subdivision A Ap ap bp aa (by ugrow [bb])
    let s : Hy Tune := ⟨⟨c, n⟩, P, A, a, b, r⟩
    have ts : Tune.Style s := by
      refine ⟨?_, .const _, .const _, sa, sP, aa, bb, rw, tempo, count⟩
      filter_upwards [len, Pp, ap, bp, rp] with _ l x y z t
      exact ⟨⟨hc, l.1, l.2⟩, x, Ap, y, z, t⟩
    refine ⟨s, ⟨ts, .of_forall rfl, .of_forall rfl, bar, pin⟩, fun F h => ?_⟩
    let : Stock := ⟨m, f, R, w, M, β, τ, j, B, W, s, size, F⟩
    have : Deal :=
      ⟨ts, size_ok, wave, period, wp, hM, tp, lt, valid, hire, lo.mono zero_lt_one.trans_le, large, hw, cost, h⟩
    exact k

/-! ## The deal in use -/

section
variable [Stock]

/-- Time from corner to corner on schedule. -/
def stride : Hy ℝ := s.H / s.n

/-- The scale d/m for one step. -/
def unit : Hy ℝ := s.d / block

/-- Budget for charging sites. -/
def quota : Hy ℝ := (s.a ^ 26)⁻¹

/-- Local validity assumptions. -/
structure SetUp [UIdx] : Prop extends good : s.Good where
  block_lo : 2 ≤ block
  even_block : Even block
  div : block ∣ s.n
  clocked : s.P = Cyl.shift (basisF.p * repeats)

namespace SetUp

variable [UIdx] (h : SetUp)
include h

lemma n_pos : 0 < (s.n : ℝ) := Int.cast_pos.mpr (lt_of_lt_of_le (by decide) h.length)
lemma K_pos : 0 < (s.K : ℝ) := Int.cast_pos.mpr (lt_of_lt_of_le (by decide) h.size)

lemma block_pos : 0 < (block : ℝ) := Int.cast_pos.mpr (lt_of_lt_of_le (by decide) h.block_lo)
lemma H_pos : 0 < s.H := div_pos h.P_pos h.K_pos
lemma d_pos : 0 < s.d := pow_pos h.a_pos _
lemma e_pos : 0 < s.e := pow_pos h.a_pos _
lemma ρ_pos : 0 < s.ρ := pow_pos h.a_pos _
lemma ε_pos : 0 < s.ε := div_pos h.b_pos h.L_pos
lemma quota_pos : 0 < quota := inv_pos.mpr (pow_pos h.a_pos _)

lemma stride_pos : 0 < stride := div_pos h.H_pos h.n_pos
lemma unit_pos : 0 < unit := div_pos h.d_pos h.block_pos

end SetUp

variable [SiteCore] [Deal]

instance : Tuned where
  num := le_trans (show 12 ≤ brief.order by unfold Brief.order; omega) hire.order
  keys := hire.basis
  extra := hire.extra
  domain := Icc_mem_nhds (neg_neg_of_pos hire.d) hire.d

lemma score : Ev s.toScore.Good := tune.good.mono (·.score)

lemma ready : Ev SetUp :=
  ((tune.good.and blocks).and period).mono
    fun ⟨⟨g, k, e, d⟩, p⟩ => ⟨g, k, e, d, p⟩

end

/-! ## Numerical sizes -/

open SmoothBranching.Ultra.Budget

lemma size_std {x : Hy ℝ} {n : ℕ} (sx : Std n x) (p : Ev (0 < x)) : x ≐[level n] 1 := by
  ugrow [p, sx.level_bound, (sx.map Inv.inv).level_bound]

lemma size_std0 {x : Hy ℝ} (sx : Std 0 x) (p : Ev (0 < x)) : x ≐ 1 := by
  have w := size_std sx p
  ugrow [w, level_zero.le, level_zero.ge]

section
variable [Stock] [SiteCore] [Deal]

lemma a_pos : Ev (0 < s.a) := ready.mono (·.a_pos)
lemma b_pos : Ev (0 < s.b) := ready.mono (·.b_pos)
lemma r_pos : Ev (0 < s.r) := ready.mono (·.r_pos)

namespace Sizes

lemma a : Ev (0 < s.a) ∧ s.a ≺ 1 ∧ s.a ≐[level 1] 1 :=
  ⟨a_pos, tune.cavity, size_std tune.a a_pos⟩

lemma b : Ev (0 < s.b) ∧ s.b ≺[level 1] 1 := ⟨b_pos, tune.bend⟩
lemma r : Ev (0 < s.r) ∧ s.r ≺ s.b ^ 1000000000 := ⟨r_pos, tune.width⟩
lemma B : Ev (0 < budget) ∧ 1 ≺[level 1] budget := ⟨budget_pos, budget_huge⟩

lemma A : Ev (0 < s.A) ∧ s.A ≐ 1 :=
  let w := ready.mono (·.A_pos)
  ⟨w, size_std0 tune.A w⟩

lemma K : Ev (0 < (s.K : ℝ)) ∧ ↑s.K ≐ 1 :=
  let w := ready.mono (·.K_pos)
  ⟨w, size_std0 (tune.plan.map (fun c => (c.K : ℝ))) w⟩

lemma H : Ev (0 < s.H) ∧ s.H ≐ (s.a ^ 6)⁻¹ :=
  ⟨ready.mono (·.H_pos), by ugrow [tune.tempo, A, a]⟩

lemma P : Ev (0 < s.P) ∧ s.P ≐ (s.a ^ 6)⁻¹ :=
  ⟨ready.mono (·.P_pos), by have h := H; unfold Tune.H at h; ugrow [h, K]⟩

lemma ρ : Ev (0 < s.ρ) ∧ s.ρ ≐ s.a ^ 20 :=
  ⟨ready.mono (·.ρ_pos), by unfold Tune.ρ; ugrow []⟩

lemma e : Ev (0 < s.e) ∧ s.e ≐ s.a ^ 21 :=
  ⟨ready.mono (·.e_pos), by unfold Tune.e; ugrow []⟩

lemma d : Ev (0 < s.d) ∧ s.d ≐ s.a ^ 22 :=
  ⟨ready.mono (·.d_pos), by unfold Tune.d; ugrow []⟩

lemma L : Ev (0 < s.L) ∧ s.L ≐ (s.a ^ 30)⁻¹ :=
  ⟨ready.mono (·.L_pos), by unfold Tune.L; ugrow []⟩

lemma ε : Ev (0 < s.ε) ∧ s.ε ≐ s.b * s.a ^ 30 :=
  ⟨ready.mono (·.ε_pos), by unfold Tune.ε; ugrow [L]⟩

lemma n : Ev (0 < (s.n : ℝ)) ∧ ↑s.n ≐ (s.b * s.a ^ 30)⁻¹ :=
  ⟨ready.mono (·.n_pos), by ugrow [tune.count, A, ε]⟩

lemma m : Ev (0 < (block : ℝ)) ∧ ↑block ≐ (s.b * s.a ^ 2)⁻¹ :=
  ⟨ready.mono (·.block_pos), by ugrow [Deal.block_size]⟩

lemma q : Ev (0 < quota) ∧ quota ≐ (s.a ^ 26)⁻¹ :=
  ⟨ready.mono (·.quota_pos), by unfold quota; ugrow []⟩

lemma st : Ev (0 < stride) ∧ stride ≐ s.b * s.a ^ 24 :=
  ⟨ready.mono (·.stride_pos), by unfold stride; ugrow [H, n, a]⟩

lemma u : Ev (0 < unit) ∧ unit ≐ s.b * s.a ^ 24 :=
  ⟨ready.mono (·.unit_pos), by unfold unit; ugrow [d, m]⟩

end Sizes
end

/-! Auxiliary tactics: growth with the sizes of tuned parameters. -/

meta section

open Lean Meta Elab Tactic

def includeSizes (es : Array Expr) : MetaM (Array Expr) := do
  let mut deps := es.flatMap (·.getUsedConstants)
  let mut out := #[]
  for (trigger, lemmaName) in #[
      (``Tune.H, ``Sizes.H),
      (``Tune.r, ``Sizes.r),
      (``Tune.A, ``Sizes.A),
      (``Tune.P, ``Sizes.P),
      (``Tune.ρ, ``Sizes.ρ),
      (``Tune.d, ``Sizes.d),
      (``Tune.e, ``Sizes.e),
      (``Tune.ε, ``Sizes.ε),
      (``Tune.L, ``Sizes.L),
      (``Score.n, ``Sizes.n),
      (``Stock.block, ``Sizes.m),
      (``ScorePlan.K, ``Sizes.K),
      (``unit, ``Sizes.u),
      (``stride, ``Sizes.st),
      (``quota, ``Sizes.q),
      (``Stock.budget, ``Sizes.B),
      (``Tune.b, ``Sizes.b),
      (``Tune.a, ``Sizes.a)] do
    if deps.contains trigger then
      let h ← mkAppOptM lemmaName #[none, none, none]
      out := out.push h
      deps := deps ++ (← inferType h).getUsedConstants
  return out

def evalDrum (vec : Bool) (hs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `drum fun target _ => do
    let hs ← hs.mapM fun h => elabTerm h none
    let mut target ← instantiateMVars target
    let hs ← hs.mapM fun h => do
      let h ← instantiateMVars h
      let e ← instantiateMVars (← inferType h)
      if e.isAppOf ``Close then mkAppM ``Close.est #[h] else pure h
    if target.isAppOf ``Close then
      target ← unfoldDefinition target
    let sizes ← includeSizes ((← hs.mapM fun h => do instantiateMVars (← inferType h)).push target)
    if vec then Grow.proveVec target (hs ++ sizes) Grow.vecHook
    else Grow.prove target (hs ++ sizes)

scoped elab &"drum" "[" hs:term,* "]" : tactic => evalDrum false hs.getElems
scoped elab &"vdrum" "[" hs:term,* "]" : tactic => evalDrum true hs.getElems

end

section
variable [Stock] [SiteCore] [Deal]

lemma window_big : 1 ≺[level 1] window := by drum [Deal.window_lo]

lemma chop : (block : ℝ)⁻¹ ≺ s.b := by drum []

lemma block_time : block * stride ≐ s.d := by drum []

lemma step_size : stride ≐ unit := by drum []

lemma strum : unit ≺ s.b := by drum []

lemma pitch_tiny : unit * s.ρ ≺ s.ε := by drum []

lemma period_long : Near atTop s.P := top_near (by drum []) (by drum [])

lemma profile_length : Near atTop s.L := top_near (by drum []) (by drum [])

end

/-! ## Players after construction

The remaining part of this file packages what we need to supply at
the end. First, compactness and metric tests to transfer the placement
to chamber form.
-/

open SmoothBranching.Cyl (Fabric gi)

lemma arena_inside : Player.arena ⊆ Cyl.inside :=
  fun _ hz => Cyl.inside_117 ((show _ < (0.116 : ℝ) from hz).le.trans (by norm_num))

lemma safe [ChangeAPI] {g : Fabric} (h : Cyl.Live g) {z} (hz : z ∈ Player.arena) :
    Regular (gi g) z :=
  (Cyl.inside_at h (arena_inside hz)).source

lemma Central.arena {x : Hy (V 4)} (hx : Central x) : Ev (x ∈ Player.arena) :=
  hx.rad_sp.mem (gt_mem_nhds (by norm_num))

lemma soft [Console] [Tuned] [ChangeAPI] {θ : Hy ℝ} (hθ : θ ↝ₛ 0) :
    Play.Soft (M θ) := by
  intro u
  have c : Central (tx u 0) := by simpa only [Central, sp_tx] using Near.const (0 : V 3)
  obtain ⟨t, n, ht⟩ := c.here
  have hu := ht.apply 0
  simp only [post, Pi.add_apply, tx_zero] at hu
  refine ⟨shift t (M 0), ?_, ?_, ?_⟩
  · intro z hz
    apply (regular_shift t).mpr
    apply safe zeroKey.live
    simpa only [Player.arena, mem_ofPred, sp_add, sp_tx, add_zero]
  · intro v
    rw [Bichar.shift, ← tx_add, add_zero]
    exact (round _).vertical
  · have m : TendsCOn 4 uf (fun _ => M θ) (M 0) univ :=
      fun z _ => ((zeroKey.m_tends z).of_le (by decide)).reindex hθ
    let v : Hy ℝ := u + -cycleShift n
    have tnd : TendsCOn 4 uf (fun _ => shift v (M θ)) (shift t (M 0)) Player.arena :=
      fun z _ => tends_shift m hu z trivial
    have he : Ev (shift v (M θ) = shift u (M θ)) := by
      filter_upwards [near_key hθ] with _ h
      dsimp only [v]
      rw [show -cycleShift n = cycleShift (-n) by simp [cycleShift], ←shift_shift, h.shift]
    refine tnd.congr (fun z _ => ?_) (fun _ _ => .rfl)
    filter_upwards [tendsto_fst.eventually he] with _ e
    exact congrFun e _

lemma up_erect (g : Met) (x) : upright g x = erect (g x) := by
  rw [upright, erect, up_tx, ←tx_smul, smul_zero, mul_one]

lemma Plumb.ce {G} (h : Plumb G) : ContinuousAt erect G := by
  have w : Continuous (fun A : Mat 4 4 => Real.sqrt (-A 0 0)) := by fun_prop
  exact (w.continuousAt.inv₀ h.hurdle.ne').smul continuousAt_const

variable [Stock]

/-- Model disk position. -/
def pin [UIdx] : Param → ℝ := Forte.dial s.b

lemma pin_zero [UIdx] : pin 0 = 0 := by simp [pin, Forte.dial]

lemma pin_cont [UIdx] : Continuous pin :=
  continuous_const.mul (continuous_apply _)

/-- Dial in cube. -/
def SetDial (x : Hy Param) := Ev (x ∈ cube)

omit [Stock] in
lemma dial_zero : SetDial 0 := .of_forall zero_mem_cube

section
variable [SiteCore] [Deal]

namespace SetDial

variable {x : Hy Param} (h : SetDial x)
include h

omit [Stock] [SiteCore] [Deal] in
lemma mem : Ev (x ∈ cube) := h

omit [Deal] [SiteCore] in
lemma dial : pin x ≲ s.b ^ 950000 := by
  unfold pin
  ugrow [h.mem.mono fun h => dial_bound h s.b]

lemma small : pin x ↝ₛ 0 := near_zero_iff.mpr (by drum [h.dial])

lemma key : Ev (GoodKey (pin x)) := near_key h.small

lemma style : Prelude.Style (pre x) s writeTime band (M (pin x)) :=
  offers.style h

end SetDial

lemma dial_set : Ev (∀ x ∈ cube, GoodKey (pin x)) := by
  ship (x h); exact SetDial.key h

omit [SiteCore] [Deal] in
lemma SetUp.reprise [UIdx] (h : SetUp) (d : ℤ) :
    d * s.P = cycleShift (d * repeats) := by
  rw [h.clocked, mul_comm (basisF.p : ℤ), Cyl.shift_mul, cycleShift, Int.cast_mul, mul_assoc]; rfl

lemma GoodKey.echo [UIdx] {θ} (k : GoodKey θ) (h : SetUp) (d : ℤ) :
    Bichar.shift (d * s.P) (M θ) = M θ := by rw [h.reprise, k.shift]

lemma model_family [ChangeAPI] :
    Ev (Play.MetricFamily cube s (fun x => basisF.g (pin x))) := by
  filter_upwards [ready, dial_set] with _ h k
  refine ⟨fun hx => (k _ hx).live, fun hx _ => safe (k _ hx).live, ?_, ?_⟩
  · exact fun x hx z _ => ((k x hx).m_tends z).reindex pin_cont.continuousWithinAt
  · intro x hx
    simpa using! (k x hx).echo h 1
end

variable [SiteCore]

abbrev trouble [UIdx] :=
  basisF.Trouble brief repeats budget window s.b s.r

abbrev order [UIdx] :=
  basisF.Order brief repeats (long.p s.L) budget s.b s.r

section
variable [ChangeAPI]

lemma stage_pass [UIdx] (f : SetUp)
    {a : KitFamily Param} {d : Bad Param} (h : trouble a d) :
    ∃ H, Play.PlacementFamily d.T s (a.d ∘ d.σ) window H (fun x => (d.shell x).g) := by
  obtain ⟨J, j, H, hp, ht⟩ := h.payload
  refine ⟨H, ?_, fun hx => ⟨J, by omega, _, _, (hp _ hx).power⟩,
    fun hx => (hp _ hx).phases _, fun hx hi hn => ht _ hx _ hi _ hn⟩
  have v := h.legal.tracks.of_le (show 12 ≤ brief.order by unfold Brief.order; omega)
  have live {x} (hx : x ∈ d.T) : Cyl.Live (d.shell x).g :=
    (h.legal.header _ hx).base.good.live
      (fun _ hz => ((v _ hx _ hz).contDiffAt.of_le (by decide)).contDiffWithinAt)
  refine ⟨live, fun hx _ => safe (live hx), fun x hx z _ => ?_, fun {x} hx => ?_⟩
  · exact Cyl.tendsCOn_back (by decide : (12 : ℕ∞ω) ≤ ∞) (v x hx) .i z trivial
  · rw [f.clocked, ← Int.natCast_mul, ← h.legal.period x hx]
    exact funext ((h.legal.header x hx).echo.back .i)

end

variable [Deal]

lemma stage_close {a : Hy (KitFamily Param)} {d : Hy (Bad Param)}
    (h : Ev (trouble a d)) (x : Hy Param) (z : Hy (V 4))
    (hx : Ev (x ∈ d.T)) (hz : Ev (z ∈ Player.arena)) :
    dist ((d.shell x).i z) (gi (a.d (d.σ x)).g z) ≺ 1 := by
  have e : Ev (dist ((d.shell x).i z) (gi (a.d (d.σ x)).g z) ≤ s.b ^ (0.0001 : ℝ)) := by
    filter_upwards [h, hx, hz] with _ h hx hz
    obtain ⟨_, _, _, p, -⟩ := h.payload
    exact (p x hx).close z (Cyl.inside_14 (arena_inside hz))
  drum [e, Ev.of_forall (dist_nonneg (x:= (d.shell x).i z) (y:= gi (a.d (d.σ x)).g z))]

/-! ## Guarding a played polygon -/

structure ShowAt (x : Hy Param) (p : Hy Player) (m : Hy Wick) (G : Hy Met)
    (slots : Hy Slots) : Prop where
  dial : SetDial x
  valid : Ev (p.Valid s G)
  booth : Booth p.toDrum m s writeTime (pre x) (M (pin x)) slots
  style : Player.Style p s band G
  live : Live p m s (M (pin x)) G
  close {z : Hy (V 4)} : Ev (z ∈ Player.arena) →
    dist (G z) (M (pin x) z) ≺ 1

namespace ShowAt

variable {x : Hy Param} {p : Hy Player} {m : Hy Wick} {G : Hy Met} {slots : Hy Slots}
  (h : ShowAt x p m G slots)
include h

lemma limit {z : Hy (V 4)} {t} (hz : Here z t) : G z ↝ₛ hub t :=
  Close.exact_dist.symm.near (hz.m_look h.dial.small)
    (by simpa only [← dist_eq_norm] using h.close hz.center.arena)

lemma corner {i : Hy Tick} (hi : Ev (s.Corner i)) : Central (p.z i) :=
  near0.mpr (by drum [h.booth.setting.location hi])

lemma round {i : Hy Tick} {v : Hy Vertex}
    (hi : Ev (s.Corner i)) (hx : dist v.x (p.z i) ≺ 1) (he : ‖v.E - (p.v i).E‖ ≺ 1) :
    Ev (IsRound (G v.x) (v.E.col 0) 0.0001) := by
  obtain ⟨t, ht⟩ := (h.corner hi).here
  simp only [dist_eq_norm] at hx
  have hv := ht.echo hx
  have er : IsRound (hub t) (erect (hub t)) 0.0001 := by
    rw [erect, up_tx]
    exact (Shop.round t).smul (inv_pos.mpr (plumb t).hurdle)
  have ee := (ht.m_look h.dial.small).map (plumb t).ce
  have av := h.booth.setting.vertical hi
  simp only [up_erect] at av
  have eu : (p.v i).E.col 0 ↝ₛ erect (hub t) := Close.exact_dist.symm.near ee av
  have ve : v.E.col 0 ↝ₛ erect (hub t) := by
    have c : Continuous (fun A : Mat 4 4 => A.col 0) :=
      continuous_pi (fun j => by change Continuous (fun A : Mat 4 4 => A j 0); fun_prop)
    have l := (near0.mpr he).map (c.tendsto _)
    change v.E.col 0 - (p.v i).E.col 0 ↝ₛ 0 at l
    exact Close.exact_dist.symm.near eu (near0.mp l)
  filter_upwards [Tendsto.eventually ((h.limit hv).prodMk ve) er.eventually,
      h.valid, hv.center.arena] with _ hw hp ha
  exact hw (hp.safe _ ha).sliced.isSymm

lemma guard : Ward p s (M (pin x)) G := by
  intro i u q hi hu hq
  let r : Hy Phase := p.state G i u q
  let r₀ : Hy Phase := m.state p.toDrum (M (pin x)) i u
  let src : Hy Phase := m.src i
  have l := hi.mono (·.leg)
  have co := hi.mono (·.start)
  have sw := h.style.short hi
  have eu : u - p.stamp i ≲ s.b := by
    have g : Ev (0 ≤ u - p.stamp i ∧ u - p.stamp i ≤ p.duration i) :=
      hu.mono (fun hu => ⟨sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 _⟩)
    drum [sw, ev_and.mp g]
  have w : ‖src.2‖ ≐ 1 := by
    have start : Ev (p.stamp i ∈ p.span i) :=
      hu.mono (fun hu => ⟨le_rfl, hu.1.trans hu.2⟩)
    simpa only [Wick.state, ray_self] using h.booth.style.frequency l start
  obtain ⟨a, a₀, ha⟩ := near_app w
  obtain ⟨t, ht⟩ := (h.corner co).here
  have x0 := h.booth.setting.location co
  have src_err : src ≋[s.b] (sp (p.z i), p.U i .future) := by
    refine Close.tighten (a := s.r / s.b ^ 4000) (by drum []) ?_
    filter_upwards [h.booth.wick, l] with _ hw hi
    exact hw.start hi
  have ti : Ticket (pin x) (tx (p.stamp i) src.1) (u - p.stamp i) src.2 := by
    refine ⟨h.dial.small, ?_, near_zero_iff.mpr (by drum [eu]), w⟩
    rw [Central]
    simpa only [sp_tx] using src_err.fst.symm.near ht.center (by drum [])
  have rr : r₀ ≋[s.b] src := by
    simpa only [fly, tx_zero, sp_tx, Prod.mk.eta, add_sub_cancel] using! ti.fly_close.mono eu
  have ac : r ≋[s.ρ] normed r₀ := by
    refine Close.tighten (a := s.b ^ (0.09 : ℝ)) (by drum []) ?_
    filter_upwards [h.live.near, l, hu, hq] with _ g l hu hq
    exact (g i l q hq).state hu
  have gap : r.1 ≋[s.ρ] sp (p.z i) :=
    ac.fst.trans (((rr.trans src_err).mono (by drum [])).fst)
  have atx : tx u r.1 ≋[s.ρ] p.z i := by
    simpa only [Drum.stamp, tx_sp] using (Close.real.mpr (eu.trans (by drum []))).txV gap
  have az := ht.close atx.symm (by drum [])
  constructor
  · exact Close.at_zero.mp (gap.trans (Close.at_zero.mpr x0))
  · have mom : r.2 ↝ₛ dir a := by
      apply ac.snd.symm.near _ (by drum [])
      simp only [normed_snd]
      exact (rr.snd.symm.near a₀ (by drum [])).map
        (contDiffAt_dir (k := 1) ha).continuousAt
    have cur : p.speed G i u q ↝ₛ Bichar.vel (hub t) a := by
      rw [←vel_dir]
      exact ((h.limit az).prodMk mom).map
        (cd_vel (n := 1) (plumb t).sliced (dir_eq_zero.not.mpr ha)).continuousAt
    have old : p.tangent (M (pin x)) i ↝ₛ Bichar.vel (hub t) a :=
      ((ht.m_look h.dial.small).prodMk (src_err.snd.near a₀ (by drum []))).map
        (cd_vel (n := 1) (plumb t).sliced ha).continuousAt
    exact near0.mp (by simpa only [sub_self] using cur.sub old)
  · intro v hv
    have e : v.x ≋[s.ρ] p.z i := by
      refine Close.trans (Close.of_eq ?_) atx
      filter_upwards [hv.time, hv.aligned] with _ t a
      rw [←tx_sp v.x, t, a.pos]
    exact h.round co (by drum [e.distB]) hv.close

theorem equipped : Equipped s writeTime band (pre x) p m (M (pin x)) G slots :=
  ⟨h.booth, h.style, h.live, h.guard, h.round⟩

end ShowAt

section
omit [Stock] [SiteCore] [Deal]

/-- The geometry predicates respect germ equality. -/
lemma booth_congr {p q : Hy Drum} {m s w f g u}
    (e : Ev (p = q)) (h : Booth p m s w f g u) : Booth q m s w f g u := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [e, h.wick] with _ eq hp; rwa [←eq]
  · intro t ht
    apply (h.style.duration ht).congr _ (.of_forall rfl)
    filter_upwards [e] with _ eq; rw [eq]
  · intro t v ht hv
    have hv' : Ev (v ∈ p.span t) := by
      filter_upwards [e, hv] with _ eq hu; rwa [eq]
    have hm : Ev (‖(m.state p g t v).2‖ = ‖(m.state q g t v).2‖) := by
      filter_upwards [e] with _ eq; rw [eq]
    ugrow [h.style.frequency ht hv', hm]
  · intro t y ht hy
    apply (h.style.lens ht hy).congr
    all_goals filter_upwards [e] with _ eq; rw [eq]
  · filter_upwards [e, h.parking] with _ eq hp; rwa [←eq]
  · filter_upwards [e, h.opens] with _ eq hp; rwa [←eq]
  · filter_upwards [e, h.positions] with _ eq hp; rwa [←eq]
  · intro t ht
    apply (h.setting.timing ht).congr _ (.of_forall rfl)
    filter_upwards [e] with _ eq; rw [eq]
  · intro t ht
    apply (h.setting.location ht).congr _ (.of_forall rfl)
    filter_upwards [e] with _ eq; rw [eq]
  · intro t ht
    have hv : Ev (‖(p.v t).E.col 0 - upright g (p.z t)‖ = ‖(q.v t).E.col 0 - upright g (q.z t)‖) := by
      filter_upwards [e] with _ eq; rw [eq]
    ugrow [h.setting.vertical ht, hv]
  · intro t a d ht hr
    apply (h.setting.arm ht hr).congr
    all_goals filter_upwards [e] with _ eq; rw [eq]
  · intro t ht hr
    apply (h.setting.trunk ht hr).congr (.of_forall rfl)
    filter_upwards [e] with _ eq; rw [eq]
  · intro t k l ht hr hk hw hb
    have hp : p.stamp t - p.stamp (k.tip l) ≲ s.ρ := by
      apply hb.congr _ (.of_forall rfl)
      filter_upwards [e] with _ eq; rw [eq]
    apply (h.gapT ht hr hk hw hp).congr (.of_forall rfl)
    filter_upwards [e] with _ eq; rw [eq]
  · intro i j t v a hi hj ne le b k d d'
    refine (e.and (h.clear hi hj ne le b k ?_ ?_)).mono ?_
    · filter_upwards [e, d] with _ eq h; rwa [eq]
    · filter_upwards [e, d'] with _ eq h; rwa [eq]
    · rintro _ ⟨eq, h⟩; simpa only [eq] using h

lemma model_comp {K p m s d i P a v}
    (h : Play.ModelFamily K p m s d i P a v) {K' : Set Param} {f}
    (hc : ContinuousOn f K') (hf : MapsTo f K' K) :
    Play.ModelFamily K' (p ∘ f) (m ∘ f) s (d ∘ f) i P (a ∘ f) (v ∘ f) where
  ready hx := h.ready (hf hx)
  drum :=
    { v := fun ht => (h.drum.v ht).comp hc hf
      T := fun ht => (h.drum.T ht).comp hc hf
      U := fun ht l => (h.drum.U ht l).comp hc hf
      n := fun ht l => (h.drum.n ht l).comp hc hf
      gain := fun ht => (h.drum.gain ht).comp hc hf }
  wick := ⟨fun ht => (h.wick.src ht).comp hc hf⟩
  metric :=
    { phys := fun hx => h.metric.phys (hf hx)
      safe := fun hx => h.metric.safe (hf hx)
      metric := fun _ hx _ hz => (h.metric.metric _ (hf hx) _ hz).reindex
        ((hc _ hx).tendsto_nhdsWithin hf)
      echo := fun hx => h.metric.echo (hf hx) }

end

/-! ## Conditions to be supplied -/

structure Fair (p : Hy (Param → Drum)) (m : Hy (Param → Wick))
    (slots : Hy Slots) (a : Hy (KitFamily Param)) (i : Hy (Tick → Lift)) : Prop where
  order_ok : Ev (order a)
  basis [UIdx] (x) : (a.d x).g = basisF.g (pin x)
  centers : Ev (∀ x ∈ cube, slotSet (a.d x) = (p x).z '' {i | s.Spot i})
  drum : Ev (Drum.Family p cube s)
  wick : Ev (Wick.Family m cube s)
  ready : Ev (∀ x ∈ cube, Play.Ready (p x) (m x) s (a.d x) i
    (long.p s.L) (s.amp β τ x) (delay s x))
  style {x : Hy Param} : SetDial x → Drum.Style (p x) s band
  booth {x : Hy Param} : SetDial x →
    Booth (p x) (m x) s writeTime (pre x) (M (pin x)) slots

namespace Fair

variable [ChangeAPI]
variable {p : Hy (Param → Drum)} {m : Hy (Param → Wick)}
  {slots : Hy Slots} {a : Hy (KitFamily Param)} {i : Hy (Tick → Lift)}
  (h : Fair p m slots a i)
include h

omit [ChangeAPI] [SiteCore] [Deal] in
lemma bg (x : Hy Param) : (gi (a.d x).g : Hy Met) = (M (pin x) : Hy Met) := by
  funext _
  rw [h.basis]; rfl

lemma game : Ev (Play.ModelFamily cube p m s a.d i (long.p s.L) (s.amp β τ) (delay s)) := by
  filter_upwards [h.ready, h.drum, h.wick, model_family] with _ g j k v
  refine ⟨g _, j, k, ?_⟩
  simpa only [h.basis]

lemma game_style (x : Hy Param) (hx : SetDial x) :
    Play.Style (p x) (m x) s band (a.d x) := by
  constructor
  · rw [h.bg]; exact soft hx.small
  · exact h.style hx
  · rw [h.bg]; exact (h.booth hx).style
  · rw [h.bg]; exact (h.booth hx).setting

lemma put_on [Play.API] : promise := by
  obtain ⟨d, t⟩ : ∃ d : Hy (Bad Param), Ev (trouble a d) := by
    apply ev_exists.mp
    filter_upwards [h.order_ok, Deal.contract] with _ o c using c a o
  obtain ⟨H, pf⟩ := ev_exists.mp
    ((Shop.ready.and t).mono (fun z => stage_pass z.1 z.2))
  have model := (h.game.and t).mono (fun ht =>
    model_comp ht.1 ht.2.legal.cont ht.2.legal.maps)
  have wp : Ev (0 < window) := by drum [Deal.window_lo]
  have ok {x : Hy Param} (hx : Ev (x ∈ d.T)) : SetDial (d.σ x) :=
    (t.and hx).mono (fun g => g.1.legal.maps g.2)
  obtain ⟨q, r, u⟩ := Play.API.play tune band_min model
    (fun _ hx => h.game_style _ (ok hx)) wp window_big pf (stage_close t)
  refine ⟨⟨repeats, budget, window, a, d, q, m ∘ d.σ, slots⟩,
    top_near budget_pos (by drum []), budget_huge, ?_, ?_⟩
  · filter_upwards [h.order_ok, period, h.centers, t, r] with _ o g c tr play
    refine ⟨g, o, tr, fun {x} hx => ?_, play.2⟩
    change slotSet (a.d (d.σ x)) = (q x).z '' _
    rw [play.1 x]
    exact c _ (tr.legal.maps hx)
  · rintro x (hx : Ev (x ∈ d.T))
    obtain ⟨ps, l⟩ := u _ hx
    have ex : Ev (p (d.σ x) = (q x).toDrum) := r.mono fun g => (g.1 x).symm
    suffices showAt : ShowAt (d.σ x) (q x) (m (d.σ x)) (d.shell x).i slots from showAt.equipped
    refine ⟨ok hx, (r.and hx).mono (fun g => g.1.2.valid g.2),
      booth_congr ex (h.booth (ok hx)), ps, ?_, ?_⟩
    · rw [← h.bg]; exact l
    · intro z hz
      have eq : ∀ [UIdx], (a.d (d.σ x)).g = basisF.g (pin (d.σ x)) := h.basis _
      simpa only [@eq] using! stage_close t _ _ hx hz

end Fair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shop
