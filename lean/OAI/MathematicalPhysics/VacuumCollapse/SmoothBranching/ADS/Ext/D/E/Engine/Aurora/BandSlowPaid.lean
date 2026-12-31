module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter.BandSlowMask
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowPurse

/-!
# Satellite exclusion on a canvas

What can sit in a nonzero slot? We sharpen admission into a much
smaller paid spectrum.

* Hard-digit activity in each hue at no more than two pools.
* When there is no E participation, it's a G playing label.
* With a single ray it has a G playing remainder (subtract that
  ray's contribution).

Consistency is tested on all *tags*. One tag suffices in the
no-E case. But for a single ray we will need to choose the tag;
some tag shift is invisible on that ray. With more general E
participation all tag shifts, if probing away from the particular
pool the E job pays into, are invisible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place G.Head
open scoped Classical FastAdd

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {s : Show j}
variable {m : Menu}

namespace Look

/-- Desired scan conclusion at the current label. With tag
and hue fixed, the detector charges obey the corresponding satellite
condition at a common position. We get this when the detector doesn't
slide in E. -/
def Readout (j : Jar b) (l : Ticket b.page) :=
  ∀ h γ, ∃ ψ, ∀ p i,
    let q : Shear b.page := ⟨h,p,i,γ⟩
    (∀ n, (q.slide n l).1 = l.1) →
      Price (j.toll h γ)
        (KC.wave (q.a l * (ψ - j.g.pool p) - q.b l / j.g.mesh h) - 1)

def center : Job m → G.Pool m
  | .cut t => t.pool
  | _ => .solo 0

lemma copy_outside [Wire] {job : Job m} {y : Slate m K} (hy : y.Owned job)
    (h) {p} (hp : p ≠ center job) :
    ((Slate.copy y).hard h).knot p = 0 ∧ ((Slate.copy y).hard h).tick p = 0 := by
  rw [Wire.law.copy_owned hy]
  cases job with
  | cut t =>
    rw [Score.hard, Purse.copy_cut]
    split
    · exact ⟨Purse.embed_ne _ _ hp, Purse.embed_ne _ _ hp⟩
    · exact ⟨rfl,rfl⟩
  | star | loom => exact ⟨rfl,rfl⟩

lemma hidden_outside {q : Shear m} {y : Slate m K} {job : Job m}
    (hy : y.Owned job) (wy : Shear.Young y) (hq : q.pool ≠ center job) :
    q.Hidden y := by
  have hd : q.dir job = 0 := by
    cases job with
    | cut t => rw [Shear.dir, Purse.embed_ne _ _ hq, Pi.zero_apply, ite_self]
    | star | loom => rfl
  refine ⟨wy, fun β => ?_, fun n => ?_⟩
  · rw [Shear.bond_apply]
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro i _
    by_cases hz : y (q.badge t i) = 0
    · rw [hz, Pi.zero_apply, mul_zero]
    rw [show Job.cut t = job from hy _ hz, hd, zero_mul]
  · funext r
    rw [Shear.slip, Slate.shift_apply]
    by_cases hz : y r = 0
    · rw [hz, map_zero]
    funext i
    rw [q.ray_apply, hy r hz, hd, mul_zero, zero_mul, ite_self, add_zero]

lemma hidden_ray [Wire] {q : Shear m} {r : Ray m} {x : Chit m K}
    (hy : Shear.Young (r.put x)) (hq : ¬dims.sees r.part q.tag) :
    q.Hidden (r.put x) := by
  by_cases z : r.put x = 0
  · rw [z]; exact q.hidden_zero
  apply q.hidden_put _ hq
  intro t eq
  by_contra ne
  apply z
  funext v
  by_cases e : v = r
  · rw [e]
    exact hy r t eq ((Fin.zero_le _).lt_of_ne (Ne.symm ne))
  · rw [Ray.put_apply, ite_eq_right e]; rfl

variable {t : Target b.page} {σ : K} {d : SeatPoint} {l : Ticket b.page}

lemma cellar_ratio (hl : Show.Cellared t σ l) (q : Shear b.page) :
    q.b l = σ * q.a l := by
  rw [q.a_apply, q.b_apply, q.bond_apply, q.bond_apply, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · change (l.2 q.hue).hard.tick _ _ = σ * (l.2 q.hue).hard.knot _ _
    by_cases e : q.hue = t.hue
    · obtain ⟨k,hk,ht⟩ := hl.raw
      rw [e,hk,ht,show σ*k=σ • k from rfl, map_smul]; rfl
    rw [hl.other e]
    change 0 = σ * 0
    rw [mul_zero]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Shear.digit, Shear.digit, hl.code, mul_left_comm]

/-- A slate accounting for the E code. For pure G we can always
use zero; otherwise obtained from any entry. -/
structure Record (s : Show j) (d : SeatPoint) (l : Ticket b.page)
    (job : Job b.page) (y : Slate b.page K) : Prop where
  own : y.Owned job
  young : s.Open d.2.2 → Shear.Young y
  bill : RawBudget b.f j.g s.program.level (Slate.copy y)
  code : ∃ k, l.1 = wire k y
  late : ¬s.Open d.2.2 → l.2 = Slate.copy y
  box ⦃t : Target b.page⦄ ⦃σ : K⦄ : s.cellar = some (t,σ) → job = .cut t ∨ y = 0

def Youth (s : Show j) :=
  ∀ ⦃d c job e y⦄, s.Entry d c job e y → s.Open d.2.2 → Shear.Young y

variable {job : Job b.page} {y : Slate b.page K}

lemma zero (hl : s.Admits d l) (e : l.1 = 0) :
    Record s d l (.loom 0) 0 where
  own := fun _ h => (h rfl).elim
  young _ _ _ _ _ := rfl
  bill := by rw [map_zero]; exact fun _ => Raw.zero
  code := ⟨0, by rw [e,map_zero]⟩
  late hx := by rw [map_zero,hl.zero hx e]
  box _ _ _ := .inr rfl

lemma record [Wire] (hs : s.Sound) (u : Youth s)
    (hl : s.Admits d l) {c} (en : s.Entry d c job l.1 y) :
    Record s d l job y :=
  ⟨en.witness.owned, u en, en.witness.copy, ⟨_, en.wire.symm⟩, fun nx => hl.copy nx en,
   fun _ _ e => .inl ((hs.cellar e).2 c job en.slot.booked)⟩

section
variable [Wire] (r : Record s d l job y)
include r

lemma invisible {q : Shear b.page} (hq : q.Hidden y) :
    q.a l = q.knot (l.2 - Slate.copy y) ∧ q.b l = q.tick (l.2 - Slate.copy y) ∧
      ∀ n, (q.slide n l).1 = l.1 := by
  obtain ⟨k,hk⟩ := r.code
  let e := l.2 - Slate.copy y
  change q.a l = q.knot e ∧ q.b l = q.tick e ∧ _
  rw [show l = (wire k y, Slate.copy y + e) from Prod.ext hk (add_sub_cancel ..).symm]
  exact ⟨hq.a .., hq.b .., fun n => by rw [hq.slide]⟩

lemma box_zero (hl : Show.Cellared t σ l) (hs : s.cellar = some (t, σ)) (h) {p}
    (hp : p ≠ t.pool) :
    ((l.2 - Slate.copy y).hard h).knot p = 0 := by
  have h₁ : (l.2 h).hard.knot p = 0 := by
    by_cases e : h = t.hue
    · obtain ⟨_,hk,_⟩ := hl.raw
      rw [e,hk,Purse.embed_ne _ _ hp]
    · rw [hl.other e]; rfl
  change (l.2 h).hard.knot p - ((Slate.copy y).hard h).knot p = 0
  rw [h₁]
  rcases r.box hs with e|e
  · rw [(copy_outside r.own h (e ▸ hp)).1, sub_self]
  · rw [e,map_zero]
    exact sub_self _

lemma trace (hl : s.Admits d l)
    (read : s.Open d.2.2 → s.cellar = none → Readout j l)
    (h) (γ) :
    let a := (l.2 - Slate.copy y).hard h
    ∃ ψ, ∀ p i, (s.Open d.2.2 → (Shear.mk h p i γ).Hidden y) →
      Price (j.toll h γ)
        (KC.wave (a.knot p i * (ψ - j.g.pool p) - a.tick p i / j.g.mesh h) - 1) := by
  by_cases o : s.Open d.2.2
  · cases e : s.cellar with
    | none =>
      obtain ⟨ψ,w⟩ := read o e h γ
      refine ⟨ψ, fun p i hr => ?_⟩
      obtain ⟨ha,hb,quiet⟩ := invisible r (hr o)
      have z := w p i quiet
      rw [ha,hb] at z
      exact z
    | some pair =>
      obtain ⟨t,σ⟩ := pair
      have cell := hl.cellar e
      intro a
      refine ⟨j.g.pool t.pool + σ / j.g.mesh h, fun p i hr => ?_⟩
      obtain ⟨ha,hb,_⟩ := invisible r (hr o)
      rw [cellar_ratio cell, ha] at hb
      have pitch : a.tick p i = σ * a.knot p i := hb.symm
      have align : a.knot p i * (j.g.pool t.pool + σ / j.g.mesh h - j.g.pool p) =
          a.tick p i / j.g.mesh h := by
        rw [pitch]
        by_cases hp : p = t.pool
        · rw [hp, add_sub_cancel_left, ← mul_div_assoc, mul_comm]
        · rw [show a.knot p i = 0 from congrFun (box_zero r cell e h hp) i]
          simp
      rw [align, sub_self, KC.wave_zero, sub_self]
      exact .zero
  · rw [r.late o, sub_self]
    refine ⟨0, fun p i _ => ?_⟩
    change Price _ (KC.wave (0 * _ - 0 / _) - 1)
    rw [zero_mul, zero_div, sub_zero, KC.wave_zero, sub_self]
    exact .zero

end

/-! ## Paying the remainder on a set of pools -/

def select (a : Hard m K) (P : Set (G.Pool m)) : Hard m K :=
  (fun p => if p ∈ P then a.knot p else 0,
   fun p => if p ∈ P then a.tick p else 0)

lemma knot (a : Hard m K) (P) (p) :
    (select a P).knot p = if p ∈ P then a.knot p else 0 := rfl

lemma tick (a : Hard m K) (P) (p) :
    (select a P).tick p = if p ∈ P then a.tick p else 0 := rfl

lemma select_univ (a : Hard m K) : select a Set.univ = a :=
  Prod.ext (funext fun p => ite_eq_left (Set.mem_univ p)) (funext fun p => ite_eq_left (Set.mem_univ p))

lemma tight_select {g : Roll m K} {f h a}
    (reg : g.Register f) (ha : g.Tight h a) (P) : g.Tight h (select a P) where
  int_knot p i := by rw [knot]; split; exact ha.int_knot _ _; exact .zero
  int_tick p i := by rw [tick]; split; exact ha.int_tick _ _; exact .zero
  knot p i := by rw [knot]; split; exact ha.knot _ _; exact .zero reg.limit_pos.le
  tick p i := by rw [tick]; split; exact ha.tick _ _; exact .zero (reg.step_pos h).le
  teeth p u i ne := by
    rw [knot,tick]
    split
    · exact ha.teeth p u i ne
    · exact ⟨rfl,rfl⟩

structure Lit (s : Show j) (d : SeatPoint) (l : Ticket b.page) : Prop where
  reg : j.g.Register b.f
  toll (h γ) : b.f * h.band.grid < j.toll h γ
  showOk : s.Sound
  young : Youth s
  admits : s.Admits d l
  read : s.Open d.2.2 → s.cellar = none → Readout j l

variable [Wire] (z : Lit s d l) (r : Record s d l job y)

section
include z r

omit [Wire] in
lemma tight (h) : j.g.Tight h ((l.2 - Slate.copy y).hard h) := by
  have huge := (khuge_iff z.reg.limit_pos.le).mpr z.reg.growing
  have mt := (mul_pos z.reg.tau_pos (z.reg.mesh_pos h)).le
  rw [sub_eq_add_neg]
  exact ((z.admits.budget h).tight huge mt z.showOk.program.raw).add
    (((r.bill h).tight huge mt z.showOk.program.level).neg)

lemma plays (h) (γ) (P : Set (G.Pool b.page))
    (hidden : s.Open d.2.2 → ∀ p ∈ P, ∀ i, (Shear.mk h p i γ).Hidden y) :
    j.g.Plays h (select ((l.2 - Slate.copy y).hard h) P) := by
  obtain ⟨ψ,w⟩ := trace r z.admits z.read h γ
  refine Roll.Satellite.plays z.reg (z.toll h γ) (ψ := ψ) ⟨tight_select z.reg (tight z r h) _, ?_⟩
  intro p i
  rw [knot,tick]
  split
  · exact w p i fun o => hidden o p (by assumption) i
  · rw [Pi.zero_apply, zero_mul, zero_div, sub_zero, KC.wave_zero, sub_self]
    exact .zero

lemma pays (γ) (hidden : s.Open d.2.2 → ∀ h p i, (Shear.mk h p i γ).Hidden y) :
    j.g.Range b.f (l.2 - Slate.copy y) where
  hard h := by
    simpa only [select_univ] using plays z r h γ Set.univ (fun o p _ => hidden o h p)
  mask h := by
    rw [sub_eq_add_neg]
    exact ((z.admits.budget h).harmonic z.reg.pos z.showOk.program.raw.2).add
      (((r.bill h).harmonic z.reg.pos z.showOk.program.level.2).neg)

lemma thin : Thin l.2 := by
  intro h
  let a := (l.2 - Slate.copy y).hard h
  let P : Set (G.Pool b.page) := {p | p ≠ center job}
  let v := select a P
  have u : v.Unison :=
    (plays z r h dims.stamp P (fun o _ hp _ => hidden_outside r.own (r.young o) hp)).2
  refine ⟨center job, v.pool, fun p hp np => ?_⟩
  have vk := u.single p np
  have vt : v.tick p = 0 := funext fun i => by rw [u.tick, vk, Pi.zero_apply, mul_zero]
  rw [knot, ite_eq_left (show p ∈ P from hp)] at vk
  rw [tick, ite_eq_left (show p ∈ P from hp)] at vt
  obtain ⟨ek,et⟩ := copy_outside r.own h hp
  exact ⟨(sub_eq_zero.mp vk).trans ek, (sub_eq_zero.mp vt).trans et⟩

end

include z in
lemma paid : s.Paid d l where
  toAdmits := z.admits
  thin := by
    by_cases h : l.1 = 0
    · exact thin z (zero z.admits h)
    obtain ⟨_,_,_,en⟩ := z.admits.entry h
    exact thin z (record z.showOk z.young z.admits en)
  range h := by
    simpa only [map_zero, sub_zero] using
      pays z (zero z.admits h) dims.stamp (fun _ _ _ _ => Shear.hidden_zero _)
  fee _ _ ray _ en := by
    obtain ⟨γ,hγ⟩ := dims.not_sees ray.part
    have recd := record z.showOk z.young z.admits en
    exact pays z recd γ (fun o _ _ _ => hidden_ray (recd.young o) hγ)

end Look

/-! ## Reading the mask -/

open scoped ArrayFast
open Look

/-- Assumptions on the calendar needed for satellite exclusion. -/
structure Show.Sunny (s : Show j) : Prop where
  reg : j.g.Register b.f
  toll (h : G.Hue b.page) (γ) : b.f * h.band.grid < j.toll h γ
  showOk : s.Sound
  young : Youth s
  nonzero ⦃d l⦄ : CartInt l → s.Admits d l → j.dyeG d l.2 ≠ 0

namespace Look

/-- Translate along a mask line. -/
def run (h : G.Hue m) (l : Ticket m) (x : K) : Ticket m :=
  (l.1, l.2 + Shear.mask h x)

lemma run_zero (h : G.Hue m) (l : Ticket m) : run h l 0 = l := by
  rw [run,map_zero,add_zero]

lemma int_run (h : G.Hue m) {l : Ticket m} (hl : CartInt l) {x} (hx : CartInt x) :
    CartInt (run h l x) :=
  let ⟨i,g⟩ := cartInt_prod.mp hl
  cartInt_prod.mpr ⟨i, g.add (Shear.int_mask _ (cartInt_k.mp hx))⟩

lemma lifts_run (h : G.Hue m) (l : Ticket m) :
    LiftsOn (run h l) gridZ.set :=
  .pair (.const _) ((LiftsOn.const _).add (LiftsOn.id.linear (Shear.mask h)))

lemma slide_run (q : Shear m) (l : Ticket m) (x)
    (quiet : ∀ n, (q.slide n l).1 = l.1) (g : Roll m K) :
    q.cost g (run q.hue l x) = q.cost g l ∧
      ∀ n, q.slide n (run q.hue l x) = run q.hue l (x+n*q.a l) := by
  have ha : q.a (run q.hue l x) = q.a l := by
    rw [q.a_apply, q.a_apply, run]
    dsimp only; rw [map_add]
    rw [show q.knot (Shear.mask q.hue x) = 0 from q.read_mask .., add_zero]
  have hb : q.b (run q.hue l x) = q.b l := by
    rw [q.b_apply, q.b_apply, run]
    dsimp only; rw [map_add]
    rw [show q.tick (Shear.mask q.hue x) = 0 from q.read_mask .., add_zero]
  constructor
  · rw [q.cost_apply, ha,hb,q.cost_apply]
  · intro n
    rw [q.slide_apply,ha,run,run,map_add,← add_assoc]
    exact Prod.ext (quiet n) rfl

lemma lifts_dye (s : Show j) (d) (h) {l} (hl : CartInt l) :
    LiftsOn (fun x => s.dye d (run h l x)) gridZ.set := by
  let g := j.g
  let X := flight d.1 d.2.2
  let r (x : K) := (run h l x).2
  have hr (x i) : (r x).hard i = l.2.hard i := by
    change l.2.hard i + (Shear.mask h x).hard i = _
    rw [Shear.hard_mask,add_zero]
  refine (LiftsOn.const (s.dyeE d l.1)).mul (LiftsOn.conj ?_)
  change LiftsOn (fun x => (∏ i ∈ Finset.univ.filter (fun i => (r x).hard i ≠ 0),
    g.loop (r x) i X) * g.tone (r x) false X) _
  simp only [Roll.loop, hr]
  refine (LiftsOn.const _).mul ?_
  simp only [Roll.tone, Score.active, Bool.false_eq_true, ↓reduceIte, Score.masks,
    Finset.prod_filter]
  apply Igniter.lifts_prod
  intro i
  have mi : LiftsOn (fun x => (r x).mask i) gridZ.set :=
    ((lifts_run _ l).snd.apply i).snd
  have ci (x) (hx : CartInt x) : CartInt ((r x).mask i) :=
    fun k => int_run h hl hx (.inr ⟨i, .inr k⟩)
  let : DecidableEq K := fun _ _ => Classical.propDecidable _
  refine ((mi.eq_cartInt (.const _) ci (fun _ _ => .zero)).not).if_then_else ?_ (.const (1 : KC))
  simp only [Roll.voice, Roll.sing, Bool.false_eq_true, ↓reduceIte]
  exact .sum fun _ _ => (LiftsOn.const _).mul (mi.mul (.const _)).wave

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [FourierTheory] [ElemTheory]
variable [Size] [Socket]

lemma read (hs : s.Sunny) {f} (hf : s.canvas.Holds f)
    {d l} (hl : CartInt l) (ne : seat f d l ≠ 0)
    (op : s.Open d.2.2) (cell : s.cellar = none) :
    Readout j l := by
  intro h γ
  let F (x : K) := s.dye d (run h l x) * seat f d (run h l x)
  have reg : Tray.Regular j.wide (seat f) := hf.regular.seats
  have h0 : F 0 ≠ 0 := by
    unfold F
    rw [run_zero]
    exact mul_ne_zero
      (mul_ne_zero (KC.phase_ne_zero _) (hs.nonzero hl (hf.carries hl ne))) ne
  have hlift : LiftsOn F gridZ.set :=
    (lifts_dye s d h hl).mul
      (reg.lift.comp ((LiftsOn.const d).pair (lifts_run _ l)) (fun _ hx => int_run h hl hx))
  have grid : GridSupportZ F := by
    refine ⟨-j.wide, fun x hx nz => ?_⟩
    have price : Price (-j.wide) (Shear.mask h x) := by
      have : Price (-j.wide) (l.2 + Shear.mask h x) :=
        (reg.price (int_run h hl hx) (right_ne_zero_of_mul nz)).snd
      simpa using this.sub (reg.price hl ne).snd
    have : Price (-j.wide) ((Shear.mask h x).mask h) := (price.apply h).snd
    rwa [Shear.mask_mask, ite_eq_left rfl] at this
  have : ∃ ψ, synthZ F ψ ≠ 0 := by
    by_contra! off
    apply h0
    rw [← fourierCoeffZ_synthZ hlift grid CartInt.zero, show synthZ F = 0 from funext off]
    exact fourierCoeffZ_zero _
  obtain ⟨ψ,hψ⟩ := this
  refine ⟨ψ, ?_⟩
  intro p i q quiet
  have sh (x) (hx : CartInt x) :
      Slow (j.toll h γ) (fun n => KC.wave (n*q.cost j.g l) * F (x+n*q.a l)) := by
    have t : s.probe q d ∈ s.canvas.scans := .inr ⟨cell,q,d,op,rfl⟩
    have z := hf.tunes t _ (int_run h hl hx)
    change Slow (j.toll h γ) (fun n =>
      KC.wave (n*q.cost j.g (run q.hue l x)) * s.dye d (q.slide n (run q.hue l x)) *
        seat f d (q.slide n (run q.hue l x))) at z
    obtain ⟨hc,hm⟩ := slide_run q l x quiet j.g
    simp only [hc,hm,mul_assoc] at z
    exact z
  have v := (slow_shift_iff ((hs.reg.grid_pos h).trans (hs.toll h γ))
    hlift grid (cartInt_k.mpr (q.int_a hl))).mp sh _ hψ
  rw [pairZ_k,q.cost_apply, ← sub_sub, ← mul_sub] at v
  exact v

end Look

/-- Extra spectrum restrictions on a show with shear scans. -/
theorem Show.Sunny.paid [Size] [Socket] [Wire]
    [ArcTheory] [GenericTheory] [IntegrationTheory] [FourierTheory] [ElemTheory]
    (hs : s.Sunny) {f} (hf : s.canvas.Holds f)
    {d l} (hl : CartInt l) (ne : seat f d l ≠ 0) :
    s.Paid d l :=
  Look.paid ⟨hs.reg, hs.toll, hs.showOk, hs.young, hf.carries hl ne, Look.read hs hf hl ne⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
