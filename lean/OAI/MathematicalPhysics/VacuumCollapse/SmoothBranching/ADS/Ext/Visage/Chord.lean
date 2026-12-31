module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OVisageWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Tone prescriptions and transaction accounting

For the optical part of ADS “The comparisons before
the tile mean” and “Removing the normal derivative”.

Parts:

* Pricing and horizon budget (`Voucher`) for our three kinds
  of optical transactions. Including width of momentum
  interpolation, ray matching and flux test precision.
* Means and conjugacy (`Paired`, `rebate`).
* API for a chord, including its flux test. We account for
  all three component waves: heat (both charges), and neutral.
  From the chord certificate we get regularity, support, trace,
  and modulation laws; apply with a window on a faster tile.
* Specialization (`Coupled`): the chord for our wing and task.
* Soft metric linearization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Accounting for optical transactions

A transaction will take a certain gross **stake** and raise the price
until we have the necessary precision for matching on the cone. Use
`cycles` rounds, moving one tick forward at each one.

Here is the budget. Parameters for one transaction are called a
`Voucher`. Widths are tracked in the two-dimensional sense of
`Credit.Lease`. We include brightness thresholds to track support.
-/

section

open ZoomCalc Credit

variable [Request] [Design] [Forecast]

abbrev expanse (y : Year) (g : ℚ) : ℝ := y.x * c g

abbrev cycles : ℕ := c 174

/-- Fee per round. -/
abbrev toll (y : Year) : ℝ := y.x / y.menu.v 244.74

/-- Fee for a full transaction. -/
abbrev erosion (y : Year) : ℝ := y.x / y.menu.v 244.62

variable {y : Year}

theorem toll_bounds (y : Year) : 0 ≤ toll y ∧ toll y ≤ erosion y := by yearprice []

theorem erosion_pos (y : Year) : 0 < erosion y := by yearprice []

theorem total_toll {n : ℕ} (hn : n ≤ cycles) : n * toll y ≤ erosion y := by
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (toll_bounds y).1) ?_
  yearprice []

variable [Zoom]

section
omit [Request] [Design] [Forecast]

/-- Bump both width fees. -/
def bump (l : Lease) (u : ℝ) : Lease :=
  { l with u := l.u + u, S := l.S + u }

theorem bump_zero (l : Lease) : bump l 0 = l := by simp [bump]

theorem bump_add (l : Lease) (a b : ℝ) :
    bump l (a + b) = bump (bump l a) b := by simp [bump, add_assoc]

theorem bump_widens (l : Lease) {a b : ℝ} (h : a ≤ b) :
    (bump l a).Widens (bump l b) :=
  ⟨add_le_add_right h _, add_le_add_right h _, le_rfl, fun _ => Set.Subset.refl _⟩

theorem widens_bump (l : Lease) {a : ℝ} (h : 0 ≤ a) : l.Widens (bump l a) :=
  by simpa only [bump_zero] using bump_widens l h

end

theorem good_between {l k : Lease} {j : Year.Rank} {b : ℝ}
    (lo : l.Good y j) (hi : k.Good y j) (hb : 0 ≤ b) (he : (bump l b).Widens k) :
    (bump l b).Good y j :=
  ⟨lo.u_lo.trans (widens_bump _ hb).u, he.u.trans hi.u_hi,
   lo.S_lo.trans (widens_bump _ hb).S, he.S.trans hi.S_hi,
   lo.h, lo.open_compl⟩

variable {e : Venue}

structure Voucher (e : Venue) where
  i : Fin e.y.steps
  task : Task
  /-- Initial lease -/
  start : Lease
  /-- Initial gross price -/
  stake : ℝ
  /-- Guaranteed final spool brightness -/
  keep : ℝ

namespace Voucher

variable (a : Voucher e)

abbrev addr (w : e.Wings) : Addr e.y := ⟨a.i, w.2, a.task⟩

abbrev rate (w : e.Wings) := (a.addr w).rate w.1 false

def finish : Lease := bump a.start (erosion e.y)
def step (n : ℕ) : Lease := bump a.start (n * toll e.y)

/-- Price at which to place the final ink, after deducting leaf cost. -/
abbrev wage := a.stake - 24 * e.y.p e.j
/-- Precision for Hamiltonian matching at queried momenta. -/
abbrev goal := a.stake + expanse e.y 172
/-- Stronger precision for the stencil vanishing. -/
abbrev silence := a.stake + expanse e.y 179
abbrev rank (n : ℕ) : ℝ := a.stake + n * e.y.x

abbrev draw := a.keep + 0.01
abbrev pull := a.keep + 0.02
abbrev ask := a.keep + 0.03

structure Good : Prop where
  solo : a.task.solo = false
  h : a.start.h = a.i.val + 1
  start : a.start.Good e.y e.j
  finish : a.finish.Good e.y e.j
  glow : 0.045 ≤ a.keep

theorem step_zero : a.step 0 = a.start := by simp [step, bump_zero]

theorem step_succ (n : ℕ) : a.step (n + 1) = bump (a.step n) (toll e.y) := by
  rw [step, Nat.cast_add, Nat.cast_one, add_mul, one_mul, bump_add]; rfl

theorem step_widens (n : ℕ) : (a.step n).Widens (a.step (n + 1)) := by
  rw [step_succ]
  exact widens_bump _ (toll_bounds _).1

theorem step_finish {n : ℕ} (hn : n ≤ cycles) : (a.step n).Widens a.finish :=
  bump_widens _ (total_toll hn)

theorem stake_le_rank (n : ℕ) : a.stake ≤ a.rank n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) e.y.pos.le)

theorem rank_zero : a.rank 0 = a.stake := by simp [rank]

theorem rank_succ (n : ℕ) : a.rank (n + 1) = a.rank n + e.y.x := by
  simp only [rank, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

theorem rank_final : a.rank cycles = a.stake + expanse e.y 174 :=
  congrArg (_ + ·) (mul_comm _ _)

variable {a}

theorem Good.step (h : a.Good) {n : ℕ} (hn : n ≤ cycles) : (a.step n).Good e.y e.j :=
  good_between h.start h.finish
    (mul_nonneg (Nat.cast_nonneg _) (toll_bounds _).1) (a.step_finish hn)

end Voucher

variable (e) (i : Fin e.y.steps)

variable (d : ℝ) (air : K → Set K4)

def stage : Lease :=
  ⟨e.y.x / e.y.menu.v 244.65, radial e.y e.j i.val + 0.2 * e.y.step, i.val + 1, air⟩

def heat : Voucher e :=
  ⟨i, .heat, stage e i air, d / 2 - expanse e.y 151, 0.64⟩

def aim : Voucher e :=
  ⟨i, .aim, bump (heat e i d air).finish (toll e.y),
    d - expanse e.y 156, 0.4⟩

def chill : Voucher e :=
  ⟨i, .cool, bump (intake e i) (toll e.y),
    d - expanse e.y 165, 0.08⟩

omit [Request] [Design] [Forecast] in
private theorem omit_first {l k : Lease} {b : ℝ} (hb : 0 ≤ b) (w : (bump l b).Widens k) :
    l.Widens k :=
  ⟨(widens_bump l hb).u.trans w.u, (widens_bump l hb).S.trans w.S, w.h, w.air⟩

theorem finish_aim_widens :
    (aim e i d air).finish.Widens (warm e i air) := by
  refine ⟨?_, ?_, le_rfl, fun _ => Set.Subset.refl _⟩ <;>
    simp only [aim, heat, Voucher.finish, bump, warm, stage] <;> yearprice []

theorem start_aim_widens :
    (aim e i d air).start.Widens (warm e i air) :=
  omit_first (erosion_pos e.y).le (finish_aim_widens e i d air)

theorem finish_heat_widens :
    (heat e i d air).finish.Widens (warm e i air) :=
  omit_first (toll_bounds e.y).1 (start_aim_widens e i d air)

theorem finish_chill_widens :
    (chill e i d).finish.Widens (cool e i) := by
  refine ⟨?_, ?_, le_rfl, fun _ => Set.Subset.refl _⟩ <;>
    simp only [chill, Voucher.finish, bump, cool, intake, radial] <;> yearprice []

theorem start_chill_widens :
    (chill e i d).start.Widens (cool e i) :=
  omit_first (erosion_pos e.y).le (finish_chill_widens e i d)

theorem good_cool : (cool e i).Good e.y e.j := by
  have hc : (i.val : ℝ) ≤ e.y.steps := Nat.cast_le.mpr i.isLt.le
  have hp : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, le_rfl, ?_, ?_, i.isLt, ?_⟩
  · simp only [cool]; yearprice []
  · simp only [cool, radial]; yearprice [hp]
  · simp only [cool, radial]; yearprice [hc]
  · simp only [cool, Set.compl_empty]
    intro _ _ _
    exact .univ

private theorem good_first {k : Lease} (hk : k.Good e.y e.j)
    {t : ℝ} (ht : 0 ≤ t)
    (hn : Lease.Widens
      ⟨e.y.x / e.y.menu.v 244.65, radial e.y e.j i.val + t * e.y.step, k.h, k.air⟩ k) :
    Lease.Good e.y e.j
      ⟨e.y.x / e.y.menu.v 244.65, radial e.y e.j i.val + t * e.y.step, k.h, k.air⟩ := by
  refine ⟨?_, hn.u.trans hk.u_hi, ?_, hn.S.trans hk.S_hi, hk.h, hk.open_compl⟩
  · dsimp only; yearprice []
  · simp only [radial]
    yearprice [ht, Nat.cast_nonneg (α := ℝ) i.val]

theorem good_intake : (intake e i).Good e.y e.j :=
  good_first e i (good_cool e i) (show (0 : ℝ) ≤ 0.75 by norm_num)
    (omit_first (toll_bounds e.y).1 (start_chill_widens e i 0))

theorem wage_heat : wage e.y e.j d .heat ≤ (heat e i d air).wage := by
  simp only [wage, heat, Voucher.wage]
  yearprice []

theorem wage_aim : wage e.y e.j d .aim ≤ (aim e i d air).wage := by
  simp only [wage, aim, Voucher.wage]
  yearprice []

theorem wage_chill : wage e.y e.j d .cool ≤ (chill e i d).wage := by
  simp only [wage, chill, Voucher.wage]
  yearprice []

variable {e i air}

theorem good_heat (h : (warm e i air).Good e.y e.j) :
    (heat e i d air).Good := by
  have f := finish_heat_widens e i d air
  have g : (stage e i air).Good e.y e.j :=
    good_first e i h (show (0 : ℝ) ≤ 0.2 by norm_num)
      (omit_first (erosion_pos e.y).le f)
  exact ⟨rfl, rfl, g, good_between g h (erosion_pos _).le f,
    by simp only [heat]; norm_num⟩

theorem good_aim (h : (warm e i air).Good e.y e.j) :
    (aim e i d air).Good := by
  have g : (aim e i d air).start.Good e.y e.j :=
    good_between (good_heat d h).finish h (toll_bounds _).1 (start_aim_widens e i d air)
  exact ⟨rfl, rfl, g, good_between g h (erosion_pos _).le (finish_aim_widens e i d air),
    by simp only [aim]; norm_num⟩

variable (e i)

theorem good_chill : (chill e i d).Good := by
  have h := good_cool e i
  have g : (chill e i d).start.Good e.y e.j :=
    good_between (good_intake ..) h (toll_bounds _).1 (start_chill_widens e i d)
  exact ⟨rfl, rfl, g, good_between g h (erosion_pos _).le (finish_chill_widens e i d),
    by simp only [chill]; norm_num⟩

/-! ## Price budget for interpolation -/

open Pen Ribbon Cameo

variable {e}

namespace Voucher
variable (a : Voucher e)

/-- Aperture price required for a large extension. The target has to
do better (stake), as we use it to start the iteration. -/
abbrev floor := a.stake - expanse e.y 156

theorem floor_le : a.floor ≤ a.stake := by yearprice []

theorem recover [Press] [KnotTheory] {w : e.Wings} (he : e.OK)
    {p : Pos} (hl : Lamp w p) {θ : Dials} {Y : Ripple}
    (b : Broad w Y θ p a.floor)
    (hy : ∀ d, Price (a.rank cycles) (tape w Y d θ p))
    {m} (mem : m ∈ lamp w p)
    (null : quadForm (e.nom p.1 (actual (e.wing w) p)) m = 0) :
    Price a.goal (wick w Y θ p m) := by
  have e₁ : a.floor + expanse e.y 174 ≤ a.rank cycles := by
    rw [rank_final]
    gcongr
    exact a.floor_le
  exact (hl.recover he b (r := expanse e.y 174) (by yearprice [])
    (fun d => (hy d).mono e₁) mem null).mono (by yearprice [])

/-- Needed price for polynomial coefficients. -/
abbrev heart := a.stake + expanse e.y 150.5

theorem broad_quadratic [Press] {w : e.Wings} (he : e.OK)
    {p : Pos} (hl : Lamp w p) {θ : Dials} {Y : Ripple}
    {M : KM} (eqn : wick w Y θ p = Jet.pol M) (hp : Price a.heart M) :
    Broad w Y θ p a.stake := by
  have h := reach_price w he
  rw [Broad, eqn]
  exact Capsule.Wide.quadratic hl.valid
    (ℓ := expanse e.y 150) (h.price.mono (by yearprice [])) h.ne_zero
    (by yearprice []) hp (by
      change _ ≤ _ - 2 * KnotFrame.fee e.y.charge
      unfold KnotFrame.fee
      yearprice [])

end Voucher

variable (e air)

theorem heart_heat :
    (heat e i d air).heart ≤ -Tone.fee e.y e.j + (d / 2 - Tone.cost e.y e.j) := by
  simp only [Voucher.heart, heat]
  yearprice []

theorem heart_aim :
    (aim e i d air).heart ≤ -Tone.fee e.y e.j + (d - Tone.cost e.y e.j) := by
  simp only [Voucher.heart, aim]
  yearprice []

theorem heart_chill : (chill e i d).heart ≤ softPrice e.y d := by
  simp only [Voucher.heart, chill, softPrice]
  yearprice []

/-! ## Cone thresholds -/

theorem temp_heat :
    d / 2 + e.y.Bwave ≤ (heat e i d air).goal - 6 * Tone.crude e.y := by
  simp only [Voucher.goal, heat]
  yearprice []

theorem temp_aim : d + 2 * e.y.x ≤ (aim e i d air).goal := by
  simp only [Voucher.goal, aim]
  yearprice []

theorem temp_chill : d + 2 * e.y.x ≤ (chill e i d).goal := by
  simp only [Voucher.goal, chill]
  yearprice []

variable {e}

theorem Voucher.goal_le_silence (a : Voucher e) : a.goal ≤ a.silence := by
  yearprice []

end

section

open ZoomCalc Tone Visage.Jet Tone.Jet Rotate
open scoped Matrix ComplexConjugate
variable [Zoom]

/-! ## Means

Read the payout at a queried phase point after averaging the tile and
tone clocks in order.
-/

abbrev Duo (A : Type) := Clock Tuning.Key → Clock Tick → A

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def calm (f : Duo A) : A := integralZ unitZ fun θ => integralZ unitZ (f θ)

theorem calm_add (f g : Duo A) : calm (f + g) = calm f + calm g := by
  change (∫ᶻ θ, (∫ᶻ t, f θ t + g θ t ∂unitZ) ∂unitZ) = _
  simp only [integralZ_add, calm]

theorem calm_sub (f g : Duo A) : calm (f - g) = calm f - calm g := by
  change (∫ᶻ θ, (∫ᶻ t, f θ t - g θ t ∂unitZ) ∂unitZ) = _
  simp only [integralZ_sub, calm]

theorem calm_price [GenericTheory] [IntegrationTheory]
    {B : Type} [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
    {f : Duo A} {w : ℝ}
    (hl : Lifts (Function.uncurry f)) (hp : ∀ θ t, Price w (f θ t)) :
    Price w (calm f) := by
  have h (θ) : Price w (integralZ unitZ (f θ)) := by
    rw [← zero_add w]
    exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
      ((LiftsOn.pair (.const θ) .id).post hl) (fun t _ => hp θ t)
  rw [← zero_add w]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    (LiftsOn.integralZ_finite (hl.mono (Set.subset_univ _))) (fun θ _ => h θ)

end

/-- At the query, both dials still open. Pair of responses. -/
structure Paired (u v : Duo KC) : Prop where
  fst : Lifts (Function.uncurry u)
  snd : Lifts (Function.uncurry v)
  star (θ t) : conj (u θ t) = v θ t

variable {u v x y : Duo KC}

theorem Paired.add (h : Paired u v) (g : Paired x y) : Paired (u + x) (v + y) where
  fst := h.fst.add g.fst
  snd := h.snd.add g.snd
  star _ _ := by simp [h.star, g.star]

theorem Paired.sub (h : Paired u v) (g : Paired x y) : Paired (u - x) (v - y) where
  fst := h.fst.sub g.fst
  snd := h.snd.sub g.snd
  star _ _ := by simp [h.star, g.star]

/-- We include **half** the already-real cost in the target for
one of the two addends. -/
theorem rebate [GenericTheory] [IntegrationTheory]
    (pair : Paired u v) (cost : Paired x x) {w : ℝ}
    (hp : ∀ θ t, Price w (u θ t + 2⁻¹ * x θ t)) :
    Price w (calm u + calm v + calm x) := by
  rw [← calm_add, ← calm_add]
  refine calm_price ((pair.fst.add pair.snd).add cost.fst) ?_
  intro θ t
  have h := hp θ t
  have g := h.conj
  rw [map_add, map_mul, map_inv₀, map_ofNat, pair.star, cost.star] at g
  simp only [Pi.add_apply]
  convert h.add g using 1
  ring

/-- Take the two clock profile at a query. -/
abbrev view (r : Ripple) (v : K) (z : OpticK.Phase 4) : Duo KC :=
  fun θ t => r v θ t z

abbrev MatrixRipple := K → Credit.Dials → Clock Tick → K4 → KM

/-- Hamiltonian given by a contravariant coefficient. -/
abbrev ringlet (m : MatrixRipple) : Ripple := fun v θ t => Jet.wave (m v θ t)

end

section

/-! ## Playing a chord -/

open ZoomCalc Tone Visage.Jet Tone.Jet Tuning
open OpticK (Phase)
open scoped Matrix ComplexConjugate

/-- `none`: neutral part of the chord. `some`: either charged part. -/
abbrev Part := Option Bool

def Part.polarity : Part → ℤ
  | none => 0
  | some σ => Tone.polarity σ

def Part.energy : Part → ℝ → ℝ
  | none, d => d
  | some _, d => d / 2

variable [Zoom]

theorem poly_real (m : Rotate.RM) (p : K4) :
    pol (complexify m) p = quad m p := by
  simp only [pol, castV, complexify, quad, Matrix.mulVec, dotProduct,
    Matrix.map_apply, KC.ofK_sum, KC.ofK_mul]

theorem poly_rotate (r : Rotate.Iso) (m : KM) (p : K4) :
    pol (r.mat m) (r.m *ᵥ p) = pol m p := by
  have e : castV (r.m *ᵥ p) = r.mc *ᵥ castV p := by
    funext i
    simp only [castV, Matrix.mulVec, dotProduct, Rotate.Iso.mc_apply, KC.ofK_sum, KC.ofK_mul]
  rw [pol, pol, Rotate.Iso.mat, e]
  nth_rw 1 [← Matrix.vecMul_transpose]
  rw [← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, mul_assoc, r.orth_mc, mul_one]
  rw [← mul_assoc, r.orth_mc, one_mul]

private theorem song_sum {ι κ : Type} {s : Tuning.Scene} {b : Badge ι} {keys : Set ι}
    {air : Set K4} {v : ι → ℤ} {x : K4}
    (hd : b.Disjoint) {A : Finset κ} {F : κ → Clock Tuning.Key → KC}
    (h : ∀ i, Song s b keys air v x (F i)) :
    Song s b keys air v x (fun X => ∑ i ∈ A, F i X) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Song.zero
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact Song.add hd (h i) ih

theorem song_pol {ι : Type} {s : Tuning.Scene} {b : Badge ι} {keys : Set ι}
    {air : Set K4} {v : ι → ℤ} {x : K4} (hd : b.Disjoint)
    {F : Clock Key → KM} (p : K4)
    (h : ∀ i j, Song s b keys air v x (fun X => F X i j)) :
    Song s b keys air v x (fun X => pol (F X) p) := by
  simp only [pol, Matrix.mulVec, dotProduct]
  refine song_sum hd (F := fun i X => castV p i * _) (fun i => ?_)
  apply Song.smul
  simp_rw [mul_comm _ (castV p _)]
  exact song_sum hd (F := fun j X => castV p j * F X i j) (fun j => (h i j).smul _)

abbrev eye := Pass.spectator

/-- A chord for an optical demand, together with a tile window.
The following methods don't require a venue or spool. -/
structure Tuneup where
  D : Demand Unit
  scale : Scale
  C : Chord Unit
  win : K → Window

namespace Tuneup

variable (g : Tuneup)

def scene (v : K) : Tuning.Scene :=
  g.D.scene g.scale (eye v)

/-- Either of the demodulated charged waves, or the neutral request. -/
def source (s : Part) (X : Clock Key) (z : Base Unit) : KM :=
  match s with
  | none => complexify (g.C.neutral z)
  | some σ => g.C.wave σ (X, z)

/-- Modulate, then apply the window. -/
def raw (s : Part) (v : K) (θ : Clock Key) (t : Clock Tick) (x : K4) : KM :=
  (g.win v (t, x) : KC) • g.source s (θ + (g.scene v).shift x) (eye v, x)

/-- What we'll ask for in Hamiltonian terms. -/
abbrev line (s : Part) : Ripple := ringlet (g.raw s)

/-- Hamiltonian of the neutral request, without window. -/
def dst (v : K) (z : Phase 4) : KC :=
  quad (g.C.neutral (eye v, z.1)) z.2

theorem line_hot (σ v θ t z) :
    g.line (some σ) v θ t z =
      (g.win v (t, z.1) : KC) * g.C.ham g.D g.scale (eye v) σ θ z :=
  pol_smul ..

theorem line_neutral (v θ t z) :
    g.line none v θ t z = (g.win v (t, z.1) : KC) * g.dst v z := by
  rw [line, ringlet, wave, raw, pol_smul, source, poly_real]
  rfl

variable [Request] [Design] [Forecast] {ι : Type}

/-- Chord certificate and conditions on the window and shift. -/
structure Calibrated (y : Year) (j : Year.Rank) (b : Badge ι) (i : ι) : Prop where
  shape : Shaped y j b i g.scale g.D g.C
  accurate : Accurate y j b i g.scale g.D g.C
  w_price (v t x) : Price (-Tone.fee y j) (g.win v (t, x))
  w_mean (v x) : g.D.η (eye v, x) ≠ 0 → Clock.mean (g.win v) x = 1
  w_periodic (v x) : PeriodicZ (fun t => g.win v (t, x))
  w_uniform : UniformZ (Tone.crude y) (fun z : K × Clock Tick × K4 => g.win z.1 z.2)
  shift : UniformZ (Tone.fee y j) (fun z : Base Unit => (g.scene (z.1 ())).shift z.2)
  movement {v x x'} : x' ∈ disc (Tone.crude y) x →
    (g.scene v).shift x' ∈ disc (cost y j) ((g.scene v).shift x)

namespace Calibrated

omit [Request] [Design] [Forecast] in
private theorem arc_smul {w : K → K} {m : K → KM} (a : Arc w) (b : Arc m) :
    Arc (fun t => (w t : KC) • m t) :=
  fun i j => a.ofK.mul ((b.apply i).apply j)

variable {y : Year} {j : Year.Rank} {b : Badge ι} {i : ι} {g}
variable (h : g.Calibrated y j b i)
include h

theorem src_price (s X z) :
    Price (s.energy g.D.d - cost y j) (g.source s X z) := by
  cases s with
  | some σ => exact h.shape.price _ _
  | none => exact fun a c => ((h.shape.price_neutral z).entry a c).ofK

theorem src_per (s z) : PeriodicZ (fun X => g.source s X z) := by
  cases s
  · intro _ _ _; rfl
  exact h.shape.periodic _ _

theorem src_supp (s X) {z} (hx : g.D.η z = 0) :
    g.source s X z = 0 := by
  cases s with
  | some σ => exact h.shape.support _ _ _ hx
  | none =>
    rw [source, h.shape.support_neutral _ hx]
    exact Matrix.ext fun _ _ => KC.ofK_zero

theorem src_rot (s X) (r : Rotate.Iso) {z z' m} (e : g.D.Rotated z z' r.m m) :
    g.source s X z' = r.mat (g.source s X z) := by
  cases s with
  | some σ => exact h.shape.rotated _ _ _ _ e _ _
  | none =>
    rw [source, h.shape.rotated_neutral _ _ _ _ e]
    let M : Rotate.RM →+* KM := (algebraMap K KC).mapMatrix
    change M _ = M _ * M _ * M r.mᵀ
    rw [map_mul, map_mul]

theorem src_hol (s X z) :
    Hol (fun r => g.source s r.1 r.2) (disc (cost y j) X ×ˢ disc g.D.w z) := by
  cases s with
  | some σ => exact h.shape.hol ..
  | none =>
    intro γ a b i j
    exact (((h.shape.width_neutral.hol _ a.snd (fun _ t => (b t).2)).apply i).apply j).ofK

theorem src_lifts (s) : Lifts (fun r : Clock Key × Base Unit => g.source s r.1 r.2) := by
  cases s with
  | some σ => exact h.shape.lifts _
  | none =>
    have a := h.shape.width_neutral.lifts
    exact LiftsOn.matrix fun i j => LiftsOn.id.snd.post ((a.entry i j).ofK)

theorem src_song (s : Part) (v x) {keys : Set ι} {air}
    (hi : i ∈ keys) (hx : x ∈ air) (a c) :
    Song (g.scene v) b keys air (mark i s.polarity) x
      (fun X => g.source s X (eye v, x) a c) := by
  cases s with
  | some σ =>
    refine ⟨fun t => ?_, fun n => (n hx).elim⟩
    rcases h.shape.morph σ t (eye v, x) a c with e | ⟨l, e, f⟩
    · exact .inl e
    refine .inr ⟨l, ?_, f⟩
    rcases e with d|⟨o, ho, d⟩
    · exact .inl d
    exact .inr ⟨o, (show o = i from ho).symm ▸ hi, d⟩
  | none =>
    rw [Part.polarity, mark_zero]
    exact Song.const _

theorem raw_price (s : Part) (v θ t x) :
    Price (-Tone.fee y j + (s.energy g.D.d - cost y j)) (g.raw s v θ t x) :=
  (h.w_price ..).ofK.smul (h.src_price _ _ _)

theorem raw_t (s v θ x) : PeriodicZ (fun t => g.raw s v θ t x) :=
  fun t n hn => by
    have e : g.win v (t + n, x) = _ := h.w_periodic _ _ _ _ hn
    simp only [raw, e]

theorem raw_dials (s v t x) : PeriodicZ (fun θ => g.raw s v θ t x) :=
  fun θ n hn => by
    dsimp only
    rw [raw, raw, add_right_comm θ]
    exact congrArg (_ • ·) (h.src_per _ _ _ _ hn)

theorem clear (σ v θ t) :
    Clear (g.scene v).nom (g.raw (some σ) v θ t) := by
  have sym (x) : (g.raw (some σ) v θ t x).IsSymm :=
    (h.shape.symm _ _).smul _
  refine ⟨sym, fun x => ?_⟩
  have t0 : (complexify (g.D.g (eye v, x)) * g.raw (some σ) v θ t x).trace = 0 := by
    rw [raw, Matrix.mul_smul, Matrix.trace_smul, source, h.shape.trace, smul_zero]
  refine Eq.trans ?_ t0
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) ((sym _).apply i j).symm

theorem support {s v θ t x} (ne : g.raw s v θ t x ≠ 0) :
    g.win v (t, x) ≠ 0 ∧ g.D.η (eye v, x) ≠ 0 := by
  constructor
  · intro a
    exact ne (by rw [raw, a, KC.ofK_zero, zero_smul])
  · intro a
    exact ne (by rw [raw, h.src_supp _ _ a, smul_zero])

theorem rotates (s : Part) (r : Rotate.Iso) {v v' x x' t t'} (θ)
    (shift : CartInt ((g.scene v').shift x' - (g.scene v).shift x))
    (win : g.win v' (t', x') = g.win v (t, x))
    (rot : ∃ m, g.D.Rotated (eye v, x) (eye v', x') r.m m) :
    g.raw s v' θ t' x' = r.mat (g.raw s v θ t x) := by
  rw [raw, raw, r.mat_smul, win]
  congr 1
  obtain ⟨m, e⟩ := rot
  rw [h.src_rot _ _ _ e]
  congr 1
  rw [← add_sub_cancel (θ + (g.scene v).shift x) (θ + (g.scene v').shift x')]
  exact h.src_per _ _ _ _ (by rwa [add_sub_add_left_eq_sub])

theorem lifts (s : Part) {A R : Type} [Reps A R] {S : Set A}
    {v : A → K} {θ : A → Clock Key} {t : A → Clock Tick} {x : A → K4}
    (hv : LiftsOn v S) (hd : LiftsOn θ S) (ht : LiftsOn t S) (hx : LiftsOn x S) :
    LiftsOn (fun a => g.raw s (v a) (θ a) (t a) (x a)) S := by
  have b : LiftsOn (fun a => (eye (v a), x a)) S := .pair (.pi fun _ => hv) hx
  have w : LiftsOn (fun a => (g.win (v a) (t a, x a) : KC)) S :=
    ((hv.pair (ht.pair hx)).post h.w_uniform.lifts).ofK
  exact w.smul (((hd.add (b.post h.shift.lifts)).pair b).post (h.src_lifts s))

theorem conjugate (σ v θ t z) :
    g.line (some (!σ)) v θ t z = conj (g.line (some σ) v θ t z) := by
  rw [line_hot, line_hot, map_mul]
  exact congrArg₂ (· * ·) (by simp)
    (pol_conj (h.shape.reality _ _) _)

theorem song (s : Part) (v t x) {air} {keys}
    (hi : i ∈ keys) (hx : x ∈ air) (a c) :
    Song (g.scene v) b keys air (mark i s.polarity) x
      (fun X => g.raw s v (X - (g.scene v).shift x) t x a c) := by
  simp only [raw, sub_add_cancel]
  exact (h.src_song s v x hi hx a c).smul _

theorem arc (s : Part) {v : K → K} {X : K → Clock Key} {t : K → Clock Tick} {x : K → K4}
    (hv : Arc v) (hX : Arc X) (hx : Arc x)
    (hw : Arc (fun a => g.win (v a) (t a, x a)))
    (dv : Set.MapsTo v delta (disc g.D.w (v 0)))
    (dX : Set.MapsTo X delta (disc (cost y j) (X 0)))
    (dx : Set.MapsTo x delta (disc g.D.w (x 0))) :
    Arc (fun a => g.raw s (v a) (X a - (g.scene (v a)).shift (x a)) (t a) (x a)) := by
  simp only [raw, sub_add_cancel]
  have b : Arc (fun a => eye (v a)) := fun _ => hv
  have src := h.src_hol s (X 0) (eye (v 0), x 0) (hX.pair (b.pair hx)) fun a ha =>
    ⟨dX ha, .pair (show High g.D.w (eye (v a) - eye (v 0)) from by
      apply high_pi_iff.mpr; exact fun _ => dv ha) (dx ha)⟩
  exact arc_smul hw src

theorem hol (hw : g.D.w ≤ Tone.crude y) (hf : Tone.fee y j ≤ Tone.crude y)
    (s v θ t z) : Hol (g.line s v θ t) (disc (Tone.crude y) z) := by
  have hd (x) : Hol (fun x' => θ + (g.scene v).shift x') (disc (Tone.crude y) x) := by
      have u := (h.shift.hol (eye v, x)).comp (U := disc (Tone.crude y) x)
        (.pair (.const (eye v)) .id)
        (fun _ hx => disc_anti hf (by rw [disc_prod]; exact ⟨mem_disc_self, hx⟩))
      exact .add (.const θ) u
  have hr (x) : Hol (g.raw s v θ t) (disc (Tone.crude y) x) := by
    have w : Hol (fun x' => g.win v (t, x')) (disc (Tone.crude y) x) :=
      ((h.w_uniform.hol (v, t, x)).comp (U := disc (Tone.crude y) x)
        (.pair (.const v) (.pair (.const t) .id))
        (fun _ hx => by rw [disc_prod, disc_prod]; exact ⟨mem_disc_self, mem_disc_self, hx⟩))
    refine fun _ a b => arc_smul (w a b) (((h.src_hol s (θ + (g.scene v).shift x) (eye v, x)).comp
      ((hd x).pair (.pair (.const (eye v)) .id)) ?_) a b)
    intro y hy
    refine ⟨?_, disc_anti hw (by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩)⟩
    dsimp only
    rw [mem_disc, add_sub_add_left_eq_sub]
    exact h.movement hy
  exact pol_hol ((hr z.1).comp (.fst .id) (fun _ hx => hx.fst)) (.snd .id)

/-! ## Trace and flux test -/

variable {v : K} {z : OpticK.Phase 4} {T : Tremor}

theorem silent {s θ t} (hz : g.D.η (eye v, z.1) = 0) :
    g.line s v θ t z = 0 := by
  rw [line, ringlet, wave, show g.raw s v θ t z.1 = 0 from
    not_not.mp (fun n => (h.support n).2 hz), pol_zero]

theorem calm_dst : calm (view (g.line none) v z) = g.dst v z := by
  have mean (θ) : integralZ unitZ (fun t => g.line none v θ t z) = g.dst v z := by
    simp only [line_neutral, ← KC.smul_def]
    rw [integralZ_smul_const]
    change Clock.mean (g.win v) z.1 • _ = _
    by_cases hz : g.D.η (eye v, z.1) = 0
    · rw [dst, h.shape.support_neutral _ hz]; simp [quad]
    rw [h.w_mean _ _ hz, one_smul]
  simp only [calm, mean, integralZ_const, unitZ_mass, one_smul]

end Calibrated

/-- At a query point `z`, data needed for the optical flux test. We keep an
explicit high-price threshold `p` to make this more flexible. `ViaTrace`
only asserts that the wave is the result of applying the trace adjustment,
up to high price on the full disc (e.g., due to the metric feedback).
The matching hypothesis itself is only on the cone and not on derivatives. -/
def ViaTrace (G : K4 → Rotate.RM) (S : Set (OpticK.Phase 4)) (p w : ℝ)
    (F : OH) : Prop :=
  ∃ U : OH, ∀ q ∈ S, OpticK.EulerGerm 2 U q ∧ Hol U (disc w q) ∧
    Price p (F q - (U q - Q G q * tr G U q))

structure Test (y : Year) (j : Year.Rank) (b : Badge ι) (i : ι)
    (v : K) (z : OpticK.Phase 4) (T : Tremor) (p : ℝ) : Prop where
  regular : T.Regular (crude y) (g.D.d / 2 - crude y) (disc (room y j) z)
  tone : Live y j g.D (eye v) z.1 →
    ToneOK y j b i g.scale g.D (eye v) z T.toneW T.toneG
  tile : Live y j g.D (eye v) z.1 → TileOK y j g.D (eye v) z T (g.win v)
  viaTrace (σ θ t) :
    ViaTrace (g.scene v).nom (disc (room y j) z) p (crude y) (fun q => T.tileW σ (θ, t, q))
  matched (σ θ t q) : q ∈ nearCone (room y j) (g.D.Q (eye v)) z →
    Price p (T.tileW σ (θ, t, q) - g.line (some σ) v θ t q)

namespace Test

variable {g} {y : Year} {j : Year.Rank} {b : Badge ι} {i : ι}
variable {v : K} {z : OpticK.Phase 4} {T : Tremor} {p : ℝ}

private theorem drum (hd : Drum (g.scene v).nom (room y j) z)
    {q} (hq : q ∈ nearCone (room y j) (g.D.Q (eye v)) z) :
    Drum (g.scene v).nom (room y j) q where
  healthy := hd.healthy
  hol := hd.hol.center hq.1
  inv := hd.inv.center hq.1
  wp := hd.wp
  mom := by
    have a : High (room y j) (q.2 - z.2) := (mem_disc.mp hq.1).snd
    zprice [a, hd.mom, hd.wp]
  null := (KC.ofK_eq_zero _).mp hq.2

variable [ArcTheory] [ElemTheory]

theorem encounter (h : g.Test y j b i v z T p) (hc : g.Calibrated y j b i)
    (hd : Drum (g.scene v).nom (room y j) z)
    (hp : g.D.d / 2 + y.Bwave ≤ p - 6 * crude y)
    (hw : g.D.w ≤ crude y) (hf : fee y j ≤ crude y) (hr : room y j ≤ crude y) :
    Encounter y j b i g.scale g.D g.C (eye v) z T := by
  have jmatch (σ θ t q) (hq : q ∈ nearCone (room y j) (g.D.Q (eye v)) z) :
      Tone.Jet (g.D.d / 2 + y.Bwave) q
        (fun r => T.tileW σ (θ, t, r) - g.line (some σ) v θ t r) := by
    obtain ⟨U, e⟩ := h.viaTrace σ θ t
    have s : disc (crude y) q ⊆ disc (room y j) z :=
      Set.Subset.trans (disc_anti hr) (disc_subset hq.1)
    have hol : Hol (fun r => T.tileW σ (θ, t, r)) (disc (crude y) q) :=
      ((h.regular.tileW σ).well.hol (θ, t, q) ⟨trivial, hq.1⟩).comp
        (.pair (.const θ) (.pair (.const t) .id))
        (fun _ a => by rw [disc_prod, disc_prod]; exact ⟨mem_disc_self, mem_disc_self, a⟩)
    refine jet_mono (match_jet ((drum hd hq).mono hr) hol (e q hq.1).2.1 (e q hq.1).1
      (fun _ a => (e _ (s a)).2.2) (hc.hol hw hf (some σ) v θ t q) rfl (hc.clear σ v θ t)
      (fun _ a n => h.matched _ _ _ _ ⟨s a, (KC.ofK_eq_zero _).mpr n⟩)) hp
  refine ⟨h.regular, fun dead σ θ t => ?_, h.tone, fun live => ⟨_, h.tile live, ?_⟩⟩
  · have jz := jmatch σ θ t z ⟨mem_disc_self, (KC.ofK_eq_zero _).mpr hd.null⟩
    apply jet_congr jz
    refine Filter.eventually_of_mem (disc_mem_nhdsZ (room y j)) fun q hq => ?_
    dsimp only
    rw [hc.silent (not_not.mp (fun e => dead ⟨_, hq.fst, e⟩)), sub_zero]
  · simpa only [g.line_hot] using jmatch

end Test
end Tuneup

namespace Tuneup

variable [Request] [Design] [Forecast] {ι : Type}
variable {d : Year} {j : Year.Rank} {b : Tuning.Badge ι} {i : ι} {g : Tuneup}

theorem Calibrated.paired (h : g.Calibrated d j b i) (v z) :
    Paired (view (g.line none) v z) (view (g.line none) v z) := by
  have a : Lifts (Function.uncurry (view (g.line none) v z)) := by
    change Lifts (fun a : Clock Tuning.Key × Clock Tick => g.line none v a.1 a.2 z)
    simp only [g.line_neutral]
    exact (((LiftsOn.pair (.const v) (.pair (.snd .id) (.const _))).post
      h.w_uniform.lifts).ofK.mul (.const _))
  exact ⟨a, a, fun _ _ => by simp [view, g.line_neutral, dst]⟩

end Tuneup

end

/-! ## Inviting an optical demand -/

section
open ZoomCalc Tone Credit Pass

variable [Request] [Design] [Forecast] [Zoom]
variable {r : Tray} {e : Venue} {i : Fin e.y.steps} {d : ℝ} {w : e.Wings} {s : Spool}

/-- The slot to use with Tone. -/
abbrev tag (i : Fin e.y.steps) (w : e.Wings) : Keys e.y := (w.1, w.2, i)

/-- Chord chosen for the given demand. -/
structure Coupled (r : Tray) (i : Fin e.y.steps) (d : ℝ) (w : e.Wings)
    (s : Spool) (g : Tuneup) : Prop where
  opt : Optical r e i d w s g.D g.win
  scene (v) : g.scene v = e.tone v
  typed : g.Calibrated e.y e.j e.badge (tag i w)

theorem coupled [Tuning.Theory] (he : e.OK)
    (suit : Tuning.Suit ⟨e.y, e.j⟩ (fun v : Unit → K => e.tone (v ())))
    {D win} (ho : Optical r e i d w s D win) :
    ∃ g, Coupled r i d w s g ∧ g.D = D := by
  have eligible : Eligible e.y e.j (e.badge.aperture (tag i w)) D := by
    rw [he.apertures]
    exact ho.eligible
  obtain ⟨C, shape, accurate⟩ := he.badge.invite _ _ D he.scale eligible
  let g : Tuneup := ⟨D, e.scale, C, win⟩
  have scenes (v) : g.scene v = e.tone v := by
    change D.toBackdrop.scene e.scale (eye v) = _
    rw [ho.bg]; rfl
  refine ⟨g, ⟨ho, scenes, shape, accurate,
    ho.price, ho.mean, ho.periodic, ?_, ?_, ?_⟩, rfl⟩
  · refine ⟨ho.uniform.lifts, fun z => (ho.uniform.hol z).mono (disc_anti ?_)⟩
    change 2 * e.y.pen w.1 20000 ≤ _
    yearprice []
  · simp only [scenes]
    exact Tuning.Theory.shift suit
  · intro v x x' h
    rw [scenes]
    refine Tuning.Theory.shift_move suit (z := (eye v, x)) (z' := (eye v, x')) ?_
    exact High.pair (mem_disc_self ..) (High.mono h (show e.y.aim e.j 800000 ≤ _ by yearprice []))

omit [Request] [Design] [Forecast] in
private theorem slice (f : K → K4 → Rotate.RM) {b r : ℝ}
    (h : UniformZ b (fun z : (Unit → K) × K4 => f (z.1 ()) z.2))
    (v : K) (z : K4 × K4) (hr : b ≤ r) :
    Hol (fun q => f v q.1) (disc r z) :=
  (h.hol (eye v, z.1)).comp (.pair (.const (eye v)) (.fst .id))
    (fun _ hz => High.pair (mem_disc_self ..) ((High.fst hz).mono hr))

namespace Coupled
variable {g : Tuneup} (h : Coupled r i d w s g) {v : K}
include h

theorem Q (v) : g.D.Q (eye v) = (backdrop e).Q (eye v) := by rw [h.opt.bg]

theorem drum (he : e.OK) {z : K4 × K4} (hz : Cone r e v z) :
    Jet.Drum (g.scene v).nom (room e.y e.j) z := by
  rw [h.scene]
  change Jet.Drum (e.nom v) _ _
  have l := (he.active w).quality
  have br : (e.gear w.1).b ≤ room e.y e.j := show e.y.charge ≤ _ by yearprice []
  exact ⟨he.nom.healthy v, slice e.nom l.nominal v z br,
    slice (fun v x => (e.nom v x)⁻¹) l.nominal_inv v z br,
    by yearprice [], hz.exactPrice, hz.null⟩

/-- The aiming estimate we will ultimately use, with price accounting.
No jet condition in the test, thanks to the trace argument. -/
theorem meets [ArcTheory] [ElemTheory] (he : e.OK) (hr : r.OK e)
    {x P} (hq : ((v, x), P) ∈ r.query)
    {T air} (t : g.Test e.y e.j e.badge (tag i w) v (x, ray e v x P) T (heat e i d air).goal) :
    Price (d + 2 * e.y.x)
      (calm (view (g.line none) v (x, ray e v x P)) + T.flux (x, ray e v x P)
        - g.D.goal ((eye v, x), P)) := by
  rw [h.typed.calm_dst]
  refine (h.typed.accurate.flux _ (x, ray e v x P) P T (hr.query hq).1
    (by rw [h.opt.bg]) (t.encounter h.typed (h.drum he (Cone.center hr hq))
      (by rw [h.opt.d_eq]; exact temp_heat ..) ?_ (by yearprice []) (by yearprice []))).mono
    (by rw [h.opt.d_eq]; yearprice [])
  rw [h.opt.w_eq]
  have hi : (i.val : ℝ) ≤ e.y.steps := Nat.cast_le.mpr i.isLt.le
  unfold width radial
  yearprice [hi]

theorem rotates (he : e.OK) {v' t z} (hj : e.group.Jump v v' t z) (p θ u x) :
    g.raw p v' θ u ((Rotate.Iso.az t z).pos x) =
      (Rotate.Iso.az t z).mat (g.raw p v θ u x) :=
  h.typed.rotates _ _ _ (by rw [h.scene, h.scene]; exact he.shift hj _)
    (h.opt.jumps hj _ _) (h.opt.rotated hj _)

theorem untiled (ht : (e.gear w.1).tiled = false) (p v θ u u') :
    g.raw p v θ u = g.raw p v θ u' := by
  funext
  rw [Tuneup.raw, Tuneup.raw, (h.opt.untiled ht).1]; rfl

theorem supported {p θ u x} (ne : g.raw p v θ u x ≠ 0) :
    s.Spot e w 0.9 0.85 v (u 0) x := by
  obtain ⟨a, b⟩ := h.typed.support ne
  exact h.opt.support _ _ _ b a

end Coupled

end

/-! ## Soft price and nominal linearization -/

open ZoomCalc Tone Visage.Jet Tone.Jet Rotate
open scoped Matrix ComplexConjugate
variable [Zoom]

theorem form_pol (m : KM) (p : K4) : Score.form m p = pol m p := by
  simp only [Score.form, pol, castV, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm (m i j)]

abbrev cx : RM →+* KM := (algebraMap K KC).mapMatrix

theorem cx_inv {g : RM} (hg : Healthy g) : (cx g)⁻¹ = cx g⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_neg.ne), map_one]

theorem Q_quad {g : K4 → RM} {z} (hg : Healthy (g z.1)) :
    Score.Q (fun x => cx (g x)) z = quadForm (g z.1) z.2 := by
  rw [Score.Q, form_pol, cx_inv hg]
  exact poly_real ..

/-- Linearized polynomial, as a function of the soft-metric variation
`m` and nominal inverse metric `i`. -/
def effect (i m : RM) : KM := cx (-i * m * i)

namespace effect

variable {i j m n : RM}

theorem zero (i) : effect i 0 = 0 := by simp [effect]

theorem rotate (r : Iso)
    (e : j = r.m * i * r.mᵀ) (h : n = r.m * m * r.mᵀ) :
    effect j n = r.mat (effect i m) := by
  subst j n
  have x : ∀ y, cx (r.m * y * r.mᵀ) = r.alg (cx y) := fun y => by
    rw [map_mul, map_mul, Iso.alg_apply]; rfl
  rw [← Iso.alg_apply]
  rw [effect, map_mul, map_mul, map_neg, x, x]
  simp only [effect, map_mul, map_neg]

theorem price {w : ℝ} (h : Price w m) (hi : Price 0 i) :
    Price w (effect i m) := by
  have a : Price w (-i * m * i) := by simpa using (hi.neg.mul h).mul hi
  exact fun j k => (a.entry j k).ofK

theorem lifts {A R : Type} [Reps A R] {I M : A → RM} {S : Set A}
    (hi : LiftsOn I S) (hm : LiftsOn M S) :
    LiftsOn (fun x => effect (I x) (M x)) S :=
  .matrix (fun j k => (((hi.neg.mul hm).mul hi).entry j k).ofK)

theorem arc {I M : K → RM} (hi : Arc I) (hm : Arc M) :
    Arc (fun t => effect (I t) (M t)) :=
  fun j k => ((((hi.neg.mul hm).mul hi).apply j).apply k).ofK

theorem real (i m p) : conj (pol (effect i m) p) = pol (effect i m) p := by
  have e : pol (effect i m) p = _ := poly_real (-i * m * i) p
  simp [e]

theorem quote {g : K4 → RM} (M : K4 → RM) {z} (hg : Healthy (g z.1)) :
    Score.DQ (fun x => cx (g x)) (fun x => cx (M x)) z =
      pol (effect (g z.1)⁻¹ (M z.1)) z.2 := by
  rw [Score.DQ, cx_inv hg, form_pol, effect, map_mul, map_mul, map_neg]

def payment (i : RM) (p : K4) : RM →ₗ[K] KC where
  toFun m := pol (effect i m) p
  map_add' m n := by
    simp only [effect, mul_add, add_mul, map_add, pol, Matrix.add_mulVec, dotProduct_add]
  map_smul' c m := by
    have e : effect i (c • m) = (c : KC) • effect i m := by
      rw [effect, effect, Matrix.mul_smul, Matrix.smul_mul]
      exact Matrix.ext fun _ _ => KC.ofK_mul ..
    rw [e, pol_smul, RingHom.id_apply, KC.smul_def]

end effect

open Credit Pass
variable [Request] [Design] [Forecast]
variable {r : Tray} {e : Venue} {i : Fin e.y.steps} {d : ℝ} {w : e.Wings} {s : Spool}

/-- Contravariant coefficient for a soft input. -/
def spring (e : Venue) (m : Dye) : MatrixRipple :=
  fun v _ t x => effect (e.nom v x)⁻¹ (m v (t 0) x)

abbrev drizzle (e : Venue) (m : Dye) : Ripple := ringlet (spring e m)

theorem drizzle_quote (he : e.OK) (m : Dye) (v z) :
    (e.linear m.mean).2 v z = calm (view (drizzle e m) v z) := by
  let P := effect.payment (e.nom v z.1)⁻¹ z.2
  let f (t : Clock Tick) := m v (t 0) z.1
  calc
    _ = pol (effect (e.nom v z.1)⁻¹ (m.mean v z.1)) z.2 :=
      effect.quote _ (he.nom.healthy _ _)
    _ = integralZ unitZ (fun t => P (f t)) := map_integralZ unitZ f P
    _ = _ := by
      change _ = ∫ᶻ _ : Dials, integralZ unitZ (fun t => P (f t)) ∂unitZ
      rw [integralZ_const, unitZ_mass, one_smul]

namespace Wash
variable {m : Dye} (h : Wash i d w s m)

omit [Request] [Design] [Forecast] in
private theorem slide (r : Iso) (a : RM) :
    (r.m * a * r.mᵀ)⁻¹ = r.m * a⁻¹ * r.mᵀ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv r.orth,
    Matrix.inv_eq_right_inv r.orth', mul_assoc]

include h

theorem rotates (he : e.OK) {v v' t z} (hj : e.group.Jump v v' t z) (θ u x) :
    spring e m v' θ u ((Iso.az t z).pos x) = (Iso.az t z).mat (spring e m v θ u x) := by
  exact effect.rotate _ (by rw [he.nom.turns hj]; exact slide _ _) (h.jumps _ hj x)

theorem pull {A R : Type} [Reps A R]
    {v : A → K} {θ : A → Dials} {u : A → Clock Tick} {x : A → K4} {S : Set A}
    (hi : LiftsOn (fun b => (e.nom (v b) (x b))⁻¹) S)
    (hv : LiftsOn v S) (hu : LiftsOn u S) (hx : LiftsOn x S) :
    LiftsOn (fun b => spring e m (v b) (θ b) (u b) (x b)) S :=
  effect.lifts hi ((hv.pair ((hu.apply 0).pair hx)).post h.lifts)

theorem paired (v z) :
    Paired (view (drizzle e m) v z) (view (drizzle e m) v z) :=
  have l : Lifts (Function.uncurry (view (drizzle e m) v z)) :=
    pol_lifts (h.pull (.const _) (.const _) (.snd .id) (.const _)) (.const _)
  ⟨l, l, fun _ _ => effect.real ..⟩

end Wash

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage
