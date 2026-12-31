module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactConversion
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactElliptic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactEndsEscape
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactGeoExtract
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactJetsResidual
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactRedshift
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactTrapBalance

/-!
# The compact high estimate

Complete the abstract energy argument and apply it to the curvature scene at
one level of the bootstrap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

section
namespace Kerr.C
namespace Scene

variable {s : Scene} {p : Probe s.d.zone} {t : s.d.Time}

/-- Compact energy improvement on an abstract scene. -/
theorem Ready.vanish [CartanAPI] [Model.Solution] (ready : s.Ready t)
    (inner : ∀ [UIdx], s.d.tube.a = 0.50001) (rim : s.Rim t.bulk) : s.Vanish t := by
  have escape := Scene.escape ready rim (ready.timeLaw ready.noAtom) ready.mixedLaw
  exact Scene.vanish inner ready (Scene.exterior ready escape)

/-! ## Interface with the bootstrap detector -/

theorem restrictHigh (h : s.High 1 false t) {a : s.d.Time} (ha : a ≤ t) :
    s.High 1 false a :=
  ⟨Drum.Time.bulk_mono ha h.outer, Drum.Time.bulk_mono ha h.inner,
    Drum.Time.bulk_mono ha h.escape, fun z hz => h.flux z (hz.trans ha)⟩

theorem rad_lower {d : Drum} {p : Probe d.zone} {r : ℝ} (h : Ev (r ≤ x p.x.val)) :
    r ≤ p.rad :=
  (Near.const r).le p.near_rad h

theorem rad_upper {d : Drum} {p : Probe d.zone} {r : ℝ} (h : Ev (x p.x.val ≤ r)) :
    p.rad ≤ r :=
  p.near_rad.le (Near.const r) h

theorem improved (v : ∀ a, a ≤ t → s.Vanish a) :
    s.High 1 true t := by
  constructor <;> simp only [one_mul]
  · filter_upwards [Test.compact_iff.mp (v t le_rfl).off] with p hp hr
    exact hp (lt_of_lt_of_le (by norm_num) (rad_lower (hr.mono And.left)))
      (lt_of_le_of_lt (rad_upper (hr.mono And.right)) (by norm_num)).ne
  · filter_upwards [Test.compact_iff.mp (v t le_rfl).off] with p hp hr
    exact hp (lt_of_lt_of_le (by norm_num) (rad_lower hr))
      (lt_of_lt_of_le (by norm_num) (rad_lower hr)).ne'
  · filter_upwards [Test.compact_iff.mp (v t le_rfl).both] with p hp hr
    have hx := hp (lt_of_lt_of_le (by norm_num) (rad_lower (hr.mono And.left)))
    have he : p.rad < 1/2 := lt_of_le_of_lt (rad_upper (hr.mono And.right)) (by norm_num)
    exact ⟨hx.x he, hx.y he⟩
  · intro a ha
    filter_upwards [Test.compact_iff.mp (v a ha).flux] with p hp hr
    exact hp (lt_of_lt_of_le (by norm_num) (rad_lower hr))

theorem mixedOf (g : s.GeoOK p) {β : Bool} (h : s.Full p β) :
    s.Mixed p β :=
  ⟨fun e => Rel.norm_bilin _ (Rel.mul_unit (g.X_cap e).val h),
   fun e => Rel.norm_bilin _ (Rel.mul_unit (g.Y_cap e).val h)⟩

abbrev Top (s : Scene) (p : Probe s.d.zone) : Prop :=
  s.Full p false ∨ (p.rad < 1/2 ∧ s.Mixed p false)

theorem cut (r : Hy ℝ) (c : ℝ) : Ev (r ≤ c) ∨ Ev (c ≤ r) :=
  ev_or.mp (.of_forall (le_total _ _))

theorem highTop (h : s.High 1 false t) :
    ∀ᶠ p in t.bulk.probes, Ev (1/8 ≤ x p.x.val) → s.Top p := by
  filter_upwards [h.outer, h.inner, h.escape] with p ho hi he hr
  simp only [one_mul] at ho hi he
  rcases cut (x p.x.val) 0.3 with hr₁|hr₁
  · exact Or.inl (ho (hr.and hr₁))
  rcases cut (x p.x.val) 0.4 with hr₂|hr₂
  · exact Or.inr ⟨(rad_upper hr₂).trans_lt (by norm_num),
      ⟨fun _ => (he (hr₁.and hr₂)).1, fun _ => (he (hr₁.and hr₂)).2⟩⟩
  · exact Or.inl (hi hr₂)

end Scene

/-! ## Transfer and initialization -/

namespace Application

open Scene
variable {c : Ctx} {p : Probe c.d.zone} {l : Level} {t : c.d.Time}

abbrev tame (c : Ctx) (l : Level) (p : Probe c.d.zone) : Prop :=
  c.Tame p.x (p.A / l.weight (p.x.val 0))

abbrev tier (c : Ctx) (l : Level) (p : Probe c.d.zone) (β : Bool) : Prop :=
  c.err.Tier p.x (l.order c.N) β (c.ε * p.A / l.weight (p.x.val 0))

section

variable [ConversionAPI]

/- The lower and outer bounds use conversion of the full compact budgets. -/

theorem transfer (h : tame c l p) {m : ℕ} {β : Bool} (hm : m ≤ c.N)
    (g : c.err.PCap p.x m β (c.ε * p.A / l.weight (p.x.val 0))) :
    ∀ j ≤ m, ‖(c.scene l).F j p.x‖ ≲{β} p.A :=
  (ConversionAPI.convertF l h (hm.trans (Nat.le_add_right ..))
    (g.mono (Nat.sub_le _ _)).a).mp g.w

theorem subtop (h : tame c l p) {β : Bool} (g : tier c l p β) :
    (c.scene l).Subtop p β :=
  transfer h ((Nat.sub_le ..).trans (l.order_le _)) g.all

theorem outer (h : tame c l p) (g : tier c l p false) :
    (c.scene l).Full p false ∨ Ev (1/8 ≤ x p.x.val) := by
  refine (cut (x p.x.val) (1/8)).imp_left fun hr => ?_
  exact transfer h (l.order_le _) (g.full (hr.mono fun hr => hr.trans (by norm_num))) _
    (c.scene_n l).le

theorem initial (l : Level) (seed : c.err.Seed c.N c.ε) (low : c.Soft 0) :
    ∀ᶠ p in (0 : c.d.Time).slice.compact, tame c l p ∧
      (c.scene l).Subtop p true ∧ (c.scene l).Full p true := by
  rw [Test.compact_iff]
  filter_upwards [low.slice l, seed.slice l 0 le_rfl] with p h g hp
  replace hp := p.rad_pos.mp hp
  have g := (g hp).mono (l.order_le _)
  exact ⟨h hp, subtop (h hp) g.tier, transfer (h hp) (l.order_le _) g _ (c.scene_n l).le⟩

theorem initialHigh (l : Level) (seed : c.err.Seed c.N c.ε) (low : c.Soft 0) :
    (c.scene l).High 1 true 0 := by
  constructor
  · simp
  · simp
  · simp
  · intro a ha
    have he := Drum.Time.slice_ee ((Ev.and (Drum.Time.le_iff.mp ha) a.nonneg).mono
      fun h => h.1.antisymm h.2)
    rw [he]
    simp only [one_mul]
    filter_upwards [Test.compact_iff.mp (initial l seed low)] with p hp hr
    exact (hp (lt_of_lt_of_le (by norm_num) (rad_lower hr))).2.2

end

variable {m : ℕ}

section

variable (hi : 999 ≤ m) (hm : m < l.order c.N)
include hm

private lemma down_full {β : Bool} (sub : (c.scene l).Subtop p β)
    (full : (c.scene l).Full p β) : (c.trunc l m hi).Full p β := by
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hm) with h | rfl
  · exact sub _ h
  · exact full

private lemma down_top (sub : (c.scene l).Subtop p false)
    (top : (c.scene l).Top p) : (c.trunc l m hi).Top p := by
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hm) with h | rfl
  · exact Or.inl (sub _ h)
  · exact top

end

/-! ## The weight derivative

When the level is positive we can absorb the weight derivative times
the squared top jet using a lower-level bulk bound.
-/

theorem weight_cmp (c : Ctx) {k l : Level} (he : l.expo < k.expo + 1)
    [UIdx] (z : c.d.zone.Loc) (j : ℕ) :
    ‖c.wt l z‖ * ‖c.F l j z‖ ^ 2 ≤
    ‖c.s.frame.e z‖ * ‖c.F k j z‖ ^ 2 := by
  have ht : 0 ≤ z.val 0 := z.property.1.1
  have h1 : 1 ≤ 1 + z.val 0 := by linarith
  have h1' : 0 < 1 + z.val 0 := by positivity
  have hr : 0 ≤ l.expo / 2 := div_nonneg l.expo_nonneg zero_le_two
  have w : l.expo / 2 / (1 + z.val 0) * l.weight (z.val 0)^2 ≤ k.weight (z.val 0)^2 := by
    rw [l.weight_sq ht, k.weight_sq ht, div_mul_eq_mul_div, div_le_iff₀ h1',
      ← Real.rpow_add_one h1'.ne']
    exact (mul_le_of_le_one_left (by positivity) (show l.expo / 2 ≤ 1 by linarith [l.expo_le])).trans
      (Real.rpow_le_rpow_of_exponent_le h1 he.le)
  rw [c.wt_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr h1'.le)]
  simp only [c.F_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  calc
    _ = ‖c.s.frame.e z 0‖ * ((l.expo / 2 / (1 + z.val 0) * l.weight (z.val 0)^2) / c.ε^2 *
      ‖c.errJ j z‖^2) := by ring
    _ ≤ _ := mul_le_mul (norm_le_pi_norm (c.s.frame.e z) 0)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right w (sq_nonneg _)) (sq_nonneg _))
      (by positivity) (norm_nonneg _)

/-! ## Hypotheses of a compact bootstrap rung -/

structure Boot (c : Ctx) (l : Level) (t : c.d.Time) : Prop where
  seed : c.err.Seed c.N c.ε
  low : c.Soft t
  prev : ∀ k : Level, k < l → c.err.Compact c.N c.ε true t k
  cost : c.err.Compact c.N c.ε false t l
  remote : c.err.Remote c.N c.ε t l
  high : (c.scene l).High 1 false t

theorem Boot.restrict (b : Boot c l t) {a : c.d.Time} (ha : a ≤ t) :
    Boot c l a :=
  ⟨b.seed, b.low.mono ha, fun k hk => (b.prev k hk).restrict ha, b.cost.restrict ha,
    b.remote.restrict ha, restrictHigh b.high ha⟩

variable [ConversionAPI]

theorem Boot.top (b : Boot c l t) (hi : 999 ≤ m) (hm : m < l.order c.N) :
    ∀ᶠ p in t.bulk.probes, 1 ≲ x p.x.val →
      (c.trunc l m hi).Top p ∧ (m+1 < l.order c.N → (c.trunc l m hi).Full p false) := by
  filter_upwards [b.low.bulk l, b.cost.bulk, highTop (s := c.scene l) (t := t) b.high] with p h g k hp
  have top := (outer (h hp) (g hp)).elim Or.inl k
  have sub := subtop (h hp) (g hp)
  exact ⟨down_top hi hm sub top, fun hlt => sub _ (Nat.le_sub_one_of_lt hlt)⟩

theorem Boot.flux (b : Boot c l t) (hi : 999 ≤ m) (hm : m < l.order c.N) :
    ∀ᶠ p in t.slice.probes, 1 ≲ x p.x.val →
      (c.trunc l m hi).Full p false := by
  filter_upwards [b.low.slice l, b.cost.slice t le_rfl, b.high.flux t le_rfl]
    with p h g k hp
  simp only [one_mul] at k
  exact down_full hi hm (subtop (h hp) (g hp)) ((outer (h hp) (g hp)).elim id k)

theorem Boot.weight_loss (b : Boot c l t) (hi : 999 ≤ m) (hm : m < l.order c.N) :
    ∀ᶠ p in t.bulk.probes, 1 ≲ x p.x.val → (c.trunc l m hi).Loss p ‖(c.trunc l m hi).wt p.x‖ := by
  by_cases hl : l = 0
  · subst l
    refine .of_forall fun p _ => ?_
    simp only [Loss, Ctx.trunc, c.wt_apply, Level.expo_zero, zero_div, zero_smul,
      norm_zero, zero_mul]
    exact .zero
  obtain ⟨k, hk, he⟩ := l.lower hl
  filter_upwards [b.low.bulk k, (b.prev k hk).bulk] with p h g hp
  have ho : (c.trunc l m hi).n ≤ (c.scene k).m := by
    change m+1 ≤ k.order c.N - 1
    have := Level.add_le_order (le_trans (by decide) c.large) hk
    omega
  have tiny := subtop (h hp) (g hp) _ ho
  have geo := Ctx.Tame.geoOK (p := p) (h hp) k hi
  refine Rel.pre (b := true) (.of_le (.of_forall (mul_nonneg (norm_nonneg _) (sq_nonneg _)))
    (.of_forall (weight_cmp c he p.x (c.trunc l m hi).n))) ?_
  simp only [pow_two]
  exact Rel.mul_unit geo.e_cap.val (Rel.mul_left tiny tiny.bound)

/-! ## Secondary induction: one energy step -/

variable [CartanAPI] [Model.Solution]

section

variable (b : Boot c l t) (hi : 999 ≤ m) (hm : m < l.order c.N)
local notation "S" => c.trunc l m hi
include hm

/-- Pointwise energy hypotheses, using improvement through the
previous order for subtop jets. `Tame` (low-order assumptions for
the difference and higher orders for the second solution) feeds into
the error prices in the vacuum identities, and into geometric control. -/
theorem start (h : tame c l p) (sub : (S).Subtop p true) (top : (S).Top p) :
    (S).Start p where
  valid := c.s.frame_valid
  toGeoOK := Ctx.Tame.geoOK h l hi
  toJetsOK := by
    have j := Price.jets_ok h
    have le : (S).n ≤ (c.scene l).n := (show m+1 ≤ _ from hm).trans_eq (c.scene_n l).symm
    exact ⟨fun hj => j.step (hj.trans le), fun hj => j.jac (hj.trans le),
      fun hj => j.bad (hj.trans le), fun hj => j.D_bad (hj.trans le)⟩
  tiny := sub
  mixed := top.elim (mixedOf (Ctx.Tame.geoOK h l hi)) (·.2)

include b

/-- Prepare for energy improvement on this prefix.

* Transfer improved budgets (inductive hypothesis) up to order m
  and bounded budgets at order m+1.
* Include the loss conditions in bulk, using low budgets and
  improvement from the preceding level (or constant weight on level zero).
* Use ellipticity to obtain full top budgets away from trapping.
-/
theorem ready (prev : c.Recovered l t m) :
    (S).Ready t where
  valid := c.s.frame_valid
  geo p hp ht := Ctx.Tame.geoOK (b.low.tame p.x ht (p.rad_pos.mp hp)) l hi
  init := by
    filter_upwards [initial l b.seed (b.low.mono t.nonneg)] with p hb
    obtain ⟨h, sub, top⟩ := hb
    have full := down_full hi hm sub top
    exact ⟨⟨start hi hm h (fun j hj => sub _ (hj.trans (Nat.le_sub_one_of_lt hm)))
      (Or.inl (Rel.bound full)), Rel.bound full⟩, full⟩
  last := by
    rw [Test.compact_iff]
    filter_upwards [b.low.slice l, prev.slice t le_rfl, b.flux hi hm] with p h g top hp
    replace hp := p.rad_pos.mp hp
    exact ⟨start hi hm (h hp)
      (transfer (h hp) (hm.le.trans (l.order_le _)) (g hp (.inl hm))) (Or.inl (top hp)), top hp⟩
  bulk := by
    let f : ∀ [UIdx], c.d.zone.Loc → ℝ := fun z => ‖(S).F (S).n z‖
    have loss := b.low.loss (f := f) (Jet.continuous _ |>.norm) (fun _ ha => (b.restrict ha).flux hi hm)
    apply prepare
    rw [Test.compact_iff]
    filter_upwards [b.low.bulk l, prev.bulk, b.top hi hm, loss, b.weight_loss hi hm]
      with p h g k hl hw hp
    replace hp := p.rad_pos.mp hp
    obtain ⟨r, hr, hcost⟩ := hl hp
    have top := (k hp).1
    exact ⟨start hi hm (h hp)
      (transfer (h hp) (hm.le.trans (l.order_le _)) (g hp (.inl hm))) top,
      Ctx.Tame.geoLoss hr c.s.frame_valid hcost (hw hp),
      fun ge => top.resolve_right fun e => e.1.not_ge ge⟩

/-- Curvature energy upgrade.

We run this at every sub-prefix to get improved costs on every slice.
The same input `prev` is enough: it restricts to all sub-prefixes.
It also justifies `rim`, which uses improvement only through the previous order
in comparing potentials needed at infinity.

For a non-final step we need slab control even at trapping.
For this use also the next (bounded) mixed budget; this is enough
to pay for one transversal derivative, letting us use `fill`.
-/
theorem step (prev : c.Recovered l t m) :
    c.Slabs l t (m+1) ∧ (S).High 1 true t := by
  have v (u) (hu : u ≤ t) : (S).Vanish u := by
    have b' := b.restrict hu
    have prev' : c.Recovered l u m :=
      ⟨Drum.Time.bulk_mono hu prev.bulk, fun _ h => prev.slice _ (h.trans hu)⟩
    exact (ready b' hi hm prev').vanish c.inner
      (Conversion.rim hi hm b'.low b'.remote prev')
  refine ⟨Scene.slabs (s := S) (t := t) (n := l.order c.N) c.inner v ?_, improved v⟩
  by_cases h : m + 1 < l.order c.N
  · refine (fill (v t le_rfl) ?_).mono fun _ f _ => f
    rw [Test.compact_iff]
    filter_upwards [b.low.bulk l, b.top hi hm, b.top (Nat.le_succ_of_le hi) h]
      with p g k kh hp
    replace hp := p.rad_pos.mp hp
    have geo := Ctx.Tame.geoOK (p := p) (g hp) l (Nat.le_succ_of_le hi)
    have mix := (kh hp).1.elim (mixedOf geo) (·.2)
    exact ⟨(k hp).2 h, mix.x⟩
  · exact (v t le_rfl).off.mono fun _ k r => k (r.resolve_left h)

end

/-!
## Secondary induction and conclusion

Low estimates give recovery through some high order (here 999).
We now interleave curvature improvement and gauge recovery,
inducting on the order. After the last step we have improvement
for the extra compact detector as well as the whole compact budget
on this level.
-/

theorem Boot.recovered (b : Boot c l t) (recover : c.Recover l t)
    (hi : 999 ≤ m) (hm : m < l.order c.N) :
    c.Recovered l t m := by
  induction m, hi using Nat.le_induction with
  | base =>
    have one {p} (h : tame c l p) :
        c.err.PCap p.x 999 true (c.ε * p.A / l.weight (p.x.val 0)) := by
      simp only [mul_div_assoc]
      exact (show c.err.PCap _ _ _ _ from ⟨h.cost.a, h.cost.w⟩).mono (by have := c.large; omega)
    exact ⟨(b.low.bulk l).mono (fun _ h hp _ => one (h hp)),
      fun _ hu => ((b.low.mono hu).slice l).mono (fun _ h hp _ => one (h hp))⟩
  | succ m hi ih =>
    have lt := Nat.lt_of_succ_lt hm
    exact recover _ hm.le (step b hi lt (ih lt)).1

theorem finish : HighAPI where
  start _ := initialHigh
  improve c t l seed low prev cost remote high recover := by
    have b : Boot c l t := ⟨seed, low, prev, cost, remote, high⟩
    have hm : (c.scene l).m < l.order c.N := (c.scene_n l).le
    have lo := b.recovered recover (c.scene l).large hm
    obtain ⟨sl, h⟩ := step b (c.scene l).large hm lo
    have hi := recover _ le_rfl (by rwa [← c.scene_n])
    refine ⟨h, ?_, fun u hu => ?_⟩
    · filter_upwards [lo.bulk, hi.bulk] with p lo hi hp using
        ⟨lo hp (.inl hm), fun h => hi hp (.inr h)⟩
    · filter_upwards [lo.slice u hu, hi.slice u hu] with p lo hi hp using
        ⟨lo hp (.inl hm), fun h => hi hp (.inr h)⟩

end Application

public theorem highAPI [CartanAPI] [Model.Solution] [ConversionAPI] : HighAPI :=
  Application.finish

public theorem conversionAPI [CartanAPI] : ConversionAPI :=
  Conversion.conversionAPI

end Kerr.C
end

namespace Assembly.Main
public section

attribute [scoped instance] BlackHoleFormation.Kerr.C.highAPI BlackHoleFormation.Kerr.C.conversionAPI

end
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
