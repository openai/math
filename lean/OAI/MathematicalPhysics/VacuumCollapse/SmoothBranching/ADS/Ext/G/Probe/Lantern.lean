module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.EdgeStamp

/-!
# Lighting the lamps; extraction

We construct the remaining lamps by jet factorization of the
equations for:

* the collar gauge field;
* the fabric metric;
* the Einstein residual;
* the optical residual.

This gives the variation rows. Having these for any response
satisfying the rule for lit lamps will let us verify readiness
to split on the basis of diagonal tone hypotheses.

At the wall we also read off data (value and normal derivative
of the gauge field, and normal jet of the fabric to order three).
These give affine conditions on responses *before* splitting,
hence collapse laws for the components.

We can now extract everything for a single wave, its conjugate
interaction, and a triad. This is done here under natural
dictionary and tone hypotheses. The main results for these
are:

* `Leaf.duo` and `Resonance.book`: a doublet book, respectively
  triad book, on the given panel.
* `Leaf.duo_link` and `Resonance.link`: the soft interaction is
  the average (solo panel), or visitor average at zero (guest
  panel), of the full variation.
* `Bank` results: in families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith
section

open ZoomCalc Respond Profile Bell Metre
open scoped FastAdd Metre.Quick

variable [Zoom]

variable {p : Panel}

open Letter

section

variable [Profile.Theory] [Respond.Theory] [ArcTheory]

variable {X Y Z A B C : Type}
  [AddCommGroup X] [Module K X] [Tint A X] [Hue X A]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y] [Tint B Y] [Hue Y B]
  [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z] [Tint C Z] [Hue Z C]
  [AddCommGroup B] [Module KC B] [Tint.Plus B Y] [Tint.Turns B Y]
  [AddCommGroup C] [Module KC C] [Tint.Plus C Z] [Tint.Turns C Z]

variable {f : X → Z} {g : Y → Z} {j : X → Y} {x : X} {V : Set X} {R s}
  {a : Reply KC → A} {θ : Ang}

include B

/-- Test a variation equation by jet factorization. -/
theorem Mounted.chain (h : Mounted p) (k : p.flow.Rule R s)
    (fac : FactorsAt f x V g j) (r : Report K → X) (m : Report K → Z) (o : Report KC → C)
    (read : p.Read (j ∘ r)) (out : p.Read m) (base : j x = j (r p.home))
    (hol : HolAt g (j (r p.home)))
    (eqn : ∀ U, p.Range U → ∀ q, g (j (r (p.move q (p.F U)))) = m (p.move q (p.F U)))
    (adm : ∀ S ∈ p.roll, r S ∈ V)
    (real : ∀ S, Tint.re (a (view S θ)) = r (Tint.re S))
    (imag : ∀ S, Tint.im (a (view S θ)) = r (Tint.im S))
    (bar : ∀ S, a (view (Tint.bar S) θ) = Tint.bar (a (view S θ)))
    (ore : ∀ S, Tint.re (o S) = m (Tint.re S))
    (oim : ∀ S, Tint.im (o S) = m (Tint.im S)) :
    (s.feed (view · θ)).coeff (view R θ) a f x = o R := by
  have adm' {S} (hs : S ∈ p.flow.space) :
      Tint.re (a (view S θ)) ∈ V ∧ Tint.im (a (view S θ)) ∈ V := by
    rw [real, imag]
    exact ⟨adm _ hs.1, adm _ hs.2⟩
  have tj S : tint j (a (view S θ)) = tint (j ∘ r) S := by rw [tint, real, imag]; rfl
  have tm S : o S = tint m S :=
    Tint.ext ((ore S).trans (Tint.re_pack ..).symm) ((oim S).trans (Tint.im_pack ..).symm)
  refine k.coeff _ _ _ bar ((h.light read out hol eqn).congr h.regular ?_ ?_ ?_)
  · intro U u
    dsimp only [testing, Function.comp_apply]
    rw [tm, fac.var1 (adm' u), tj, base]
  · intro U W u w
    dsimp only [testing, Function.comp_apply]
    rw [fac.var2 (adm' u) (adm' w), tj, tj, base]
  · intro T U W t u w
    dsimp only [testing, Function.comp_apply]
    rw [fac.var3 (adm' t) (adm' u) (adm' w), tj, tj, tj, base]

end

/-! ## Base, proximity and regularity -/

namespace Panel

/-- Allowed base of the variation equations (can differ from
the actual base off the apertures). -/
structure Anchor (p : Panel) (θ : Ang) (b : Base) : Prop where
  y : Set.EqOn (p.home.y θ) b.y Yard
  g : Set.EqOn (p.home.g θ) b.g (p.d.booth.Ice p.d.ret)
  a : Set.EqOn (p.home.a θ) b.a (p.d.booth.Reel p.d.ret)
  hi : b.hi = p.hi

theorem anchor (p : Panel) (θ) : p.Anchor θ (p.actual θ) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

abbrev raw (p : Panel) := p.d.seed.loft + p.W.q

end Panel

namespace Mounted
variable (h : Mounted p)
include h

theorem nominal [Respond.Theory] (e : p.W = 0) (θ) : p.Anchor θ (nominal p.d) := by
  have z : Nominal p.d (p.F p.W) := e.symm ▸ h.works.zero
  refine ⟨fun _ => z.y θ _, fun _ => z.g θ _, fun _ => z.a θ _, ?_⟩
  unfold Panel.hi
  rw [e, show Cmd.q (0 : Cmd K) = 0 from rfl, add_zero]
  rfl

theorem slack : 10 * ΛG + 100000 < p.d.tickCost := by
  have : (10:ℝ)^200 ≤ p.d.k := by exact_mod_cast h.big
  norm_num only at this
  unfold Day.tickCost
  rarith [this]

variable {x : KV 4} {z : TS K}

theorem yard_disc (hx : x ∈ Yard) : disc ΛG x ⊆ Yard :=
  disc_inside h.clear.yard hx

theorem ice_disc (hx : x ∈ p.d.booth.Ice p.d.ret) : disc ΛG x ⊆ p.d.booth.Ice p.d.ret :=
  disc_inside h.clear.ice hx

theorem reel_disc (hz : z ∈ p.d.booth.Reel p.d.ret) : disc ΛG z ⊆ p.d.booth.Reel p.d.ret :=
  fun _ hz' => h.clear.reel.cozy.sub hz (h.clear.reel.cozy.disc hz
    ((mem_disc.mp hz').mono (by rarith [h.clear.reel.cost])))

theorem seat (hz : z ∈ p.d.booth.Reel p.d.ret) :
    p.d.booth.seat z ∈ p.d.booth.Ice p.d.ret :=
  h.clear.seat.maps hz

variable [Profile.Theory]

theorem y_hol {S} (k : S ∈ p.roll) (θ) (hx : x ∈ Yard) :
    Hol (S.y θ) (disc ΛG x) :=
  let ⟨_,e⟩ := Skein.of_roll k
  (e.yard.hol h.clear.yard (Set.mem_univ 0) θ hx).fst

theorem g_hol {S} (k : S ∈ p.roll) (θ) (hx : x ∈ p.d.booth.Ice p.d.ret) :
    Hol (S.g θ) (disc ΛG x) :=
  let ⟨_,e⟩ := Skein.of_roll k
  (e.ice.hol h.clear.ice (Set.mem_univ 0) θ hx).fst

theorem a_hol {S} (k : S ∈ p.roll) (θ) (hz : z ∈ p.d.booth.Reel p.d.ret) :
    Hol (S.a θ) (disc ΛG z) :=
  let ⟨_,e⟩ := Skein.of_roll k
  (e.reel.hol h.clear.reel (Set.mem_univ 0) θ hz).fst

variable [Respond.Theory] {U : Cmd K}

theorem f_roll (e : p.Fit U) : p.F U ∈ p.roll := (h.spun e).roll

theorem here : p.home ∈ p.roll := h.f_roll h.fit

variable [ArcTheory]

theorem y_close (e : p.Fit U) (θ) (hx : x ∈ Yard) :
    bundle x ((p.F U).y θ) ∈ disc 1000 (yJet p.d x) := by
  have a := h.y_hol (h.f_roll e) θ hx
  have b : Hol p.d.y (disc ΛG x) :=
    (h.y_hol (h.f_roll Order.zero) θ hx).congr fun _ hx' =>
      h.works.zero.y θ _ (h.yard_disc hx hx')
  rw [mem_disc, yJet, ← bundle_sub ⟨_,a⟩ ⟨_,b⟩]
  exact (bundle_price (by rarith) (a.sub b) fun _ hx' =>
    (h.works.reply e).small.y θ _ (h.yard_disc hx hx')).high (by rarith [h.slack])

theorem g_close (e : p.Fit U) (θ) (hx : x ∈ p.d.booth.Ice p.d.ret) :
    bundle x ((p.F U).g θ) ∈ disc 1000 (gJet p.d x) := by
  have a := h.g_hol (h.f_roll e) θ hx
  have b : Hol p.d.g (disc ΛG x) :=
    (h.g_hol (h.f_roll Order.zero) θ hx).congr fun _ hx' =>
      h.works.zero.g θ _ (h.ice_disc hx hx')
  rw [mem_disc, gJet, ← bundle_sub ⟨_,a⟩ ⟨_,b⟩]
  exact (bundle_price (by rarith) (a.sub b) fun _ hx' =>
    (h.works.reply e).small.g θ _ (h.ice_disc hx hx')).high (by rarith [h.slack])

theorem opt_close (e : p.Fit U) (θ) (hz : z ∈ p.d.booth.Reel p.d.ret) :
    bundleOpt p.d.toStage z ((p.F U).g θ,(p.F U).a θ) ∈ disc 1000 (oJet p.d z) := by
  have a := h.a_hol (h.f_roll e) θ hz
  have b : Hol p.d.seed.a (disc ΛG z) :=
    (h.a_hol (h.f_roll Order.zero) θ hz).congr fun _ hz' =>
      h.works.zero.a θ _ (h.reel_disc hz hz')
  have j := (h.works.reply e).small
  rw [mem_disc, oJet, ← bundleOpt_sub]
  · exact (bundleOpt_price _
      ((j.g θ _ (h.seat hz)).mono (by rarith))
      (a.sub b) fun _ hz' => j.a θ _ (h.reel_disc hz hz')).high (by rarith [h.slack])
  · exact ⟨_,a⟩
  · exact ⟨_,b⟩

end Mounted

/-! ## The four lamp tests -/

open Filter

namespace Mounted
variable (h : Mounted p)
include h
variable [Letter.Theory]

theorem stamps : Stamps p.d :=
  stamp h.day (by
    have : (10:ℝ)^200 ≤ p.d.k := by exact_mod_cast h.big
    exact le_trans (by norm_num) this)

theorem opt_tube :
    Tube (reelM p.d p.concert).pad (oJet p.d) (opt p.d.toStage p.raw) := by
  have a : p.concert.rate = 3 * σG := by
    unfold Panel.concert
    cases p.c <;> rfl
  exact h.stamps.opt ⟨by rarith [a],le_of_eq a⟩
    ((h.fit.q.comp (.pair (.const (Set.mem_univ 0)) .id)).mono (by rarith [h.slack]))

variable [Profile.Theory] [Respond.Theory] [ArcTheory]
variable {θ : Ang} {b : Base} (anchor : p.Anchor θ b) {R s} (k : p.flow.Rule R s)
include anchor k

theorem wave_row (x) (hx : x ∈ Yard) :
    (s.feed (view · θ)).coeff (view R θ) Reply.y
      (fun y => p.d.seed.drum.wave p.d.seed.ink y x) b.y = 0 := by
  have e : p.home.y θ =ᶠ[nhdsZ x] b.y :=
    mem_of_superset (disc_mem_nhdsZ _) fun _ hx' => anchor.y (h.yard_disc hx hx')
  have a : HolAt b.y x := HolAt.congr ⟨_,h.y_hol h.here θ hx⟩ e
  have d := h.y_close h.fit θ hx
  have f := h.stamps.yy_factorsAt hx a (by rw [← bundle_congr e]; exact d)
  refine h.chain k f (fun S => S.y θ) (fun _ => 0) (fun _ => 0)
    ⟨_,mic_y h.clear.yard θ hx⟩ .zero (bundle_congr e.symm)
    ((h.stamps.yy.sleeve hx).shift d).holAt ?_
    (fun _ hs => ⟨_,h.y_hol hs θ hx⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Tint.re_zero) (fun _ => Tint.im_zero)
  intro U hu q
  let v := θ + p.c.shift q
  exact (h.stamps.yy_eq hx ⟨_,h.y_hol (h.f_roll hu.fit) v hx⟩
    (h.y_close hu.fit v hx)).symm.trans ((h.works.reply hu.fit).collar.wave v x hx)

theorem fabric_row (x) (hx : x ∈ Yard) :
    (s.feed (view · θ)).coeff (view R θ) Reply.y
      (fun y => p.d.seed.drum.fabric y x) b.y = R.m θ x := by
  have e : p.home.y θ =ᶠ[nhdsZ x] b.y :=
    mem_of_superset (disc_mem_nhdsZ _) fun _ hx' => anchor.y (h.yard_disc hx hx')
  have a : HolAt b.y x := HolAt.congr ⟨_,h.y_hol h.here θ hx⟩ e
  exact h.chain k (fabric_factorsAt _ a)
    (fun S => S.y θ) (fun S => S.m θ x) (fun S => S.m θ x)
    ⟨_,mic_y h.clear.yard θ hx⟩ ((h.m x).eval θ) (bundle_congr e.symm)
    ((h.stamps.fabric.sleeve hx).shift (h.y_close h.fit θ hx)).holAt
    (fun _ hu q => ((h.works.reply hu.fit).fabric (θ + p.c.shift q) x hx).symm)
    (fun _ hs => ⟨_,h.y_hol hs θ hx⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

theorem ein_row (x) (hx : x ∈ p.d.booth.Ice p.d.ret) :
    (s.feed (view · θ)).coeff (view R θ) Reply.g
      (fun g => WAction.B omega g x) b.g = R.E θ x := by
  have e : p.home.g θ =ᶠ[nhdsZ x] b.g :=
    mem_of_superset (disc_mem_nhdsZ _) fun _ hx' => anchor.g (h.ice_disc hx hx')
  have a : HolAt b.g x := HolAt.congr ⟨_,h.g_hol h.here θ hx⟩ e
  refine h.chain k (ein_factorsAt a)
    (fun S => S.g θ) (fun S => S.E θ x) (fun S => S.E θ x)
    ⟨_,mic_g h.clear.ice θ hx⟩ ((h.E x).eval θ) (bundle_congr e.symm)
    ((h.stamps.ein.sleeve hx).shift (h.g_close h.fit θ hx)).holAt ?_
    (fun _ hs => ⟨_,h.g_hol hs θ hx⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  intro U hu q
  let v := θ + p.c.shift q
  exact (ein_eq ⟨_,h.g_hol (h.f_roll hu.fit) v hx⟩).symm.trans
    ((h.works.reply hu.fit).ein v x hx).symm

theorem opt_row (x) (hx : x ∈ p.d.booth.Reel p.d.ret) :
    (s.feed (view · θ)).coeff (view R θ) Reply.pair
      (fun v => p.d.booth.kl v.1 v.2 b.hi x) (b.g,b.a) = R.O θ x := by
  rw [anchor.hi]
  have e : p.home.a θ =ᶠ[nhdsZ x] b.a :=
    mem_of_superset (disc_mem_nhdsZ _) fun _ hx' => anchor.a (h.reel_disc hx hx')
  have a : HolAt b.a x := HolAt.congr ⟨_,h.a_hol h.here θ hx⟩ e
  refine h.chain k (opt_factorsAt _ _ a)
    (fun S => (S.g θ,S.a θ)) (fun S => S.O θ x) (fun S => S.O θ x)
    ⟨_,mic_opt h.clear.reel θ hx⟩ ((h.O x).eval θ)
    (bundleOpt_congr _ (anchor.g (h.seat hx)).symm e.symm)
    ((h.opt_tube.sleeve hx).shift (h.opt_close h.fit θ hx)).holAt ?_
    (fun _ hs => ⟨_,h.a_hol hs θ hx⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  intro U hu q
  have b := (h.works.reply hu.fit).opt (θ + p.c.shift q) x hx
  rw [show U.q = p.W.q from congrArg (·.2.2) hu.tail] at b
  exact b.symm

/-- All four variation equations, for any component satisfying the
lamp rule. -/
theorem rows : Rows p.d b (view R θ) (s.feed (view · θ)) :=
  ⟨h.wave_row anchor k, h.fabric_row anchor k, h.ein_row anchor k, h.opt_row anchor k⟩

omit anchor k

variable [SurfTheory] [IntegrationTheory] [GenericTheory]

theorem ready_of_diagonal {R l} (e : Diagonal p.c l R)
    (m : ∀ q, orbit p.c R q ∈ p.flow.space)
    {I : Type} [Fintype I] {r : I → Tone} (hr : ∀ s, ∃ i, r i = l s) :
    p.flow.Ready r (orbit p.c R) :=
  h.ready (fun _ k θ => h.rows (p.anchor θ) k) e m hr

end Mounted

/-! ## Reading wall data

The Dirichlet and Neumann traces are affine in the command,
as is the metric's normal jet through order three. We differentiate
this directly by sessions (at angle zero). This avoids comparing
traces of individual legs: we'll get collapse identities for the
sum.
-/

namespace Panel

variable (p : Panel)

abbrev first (u : Cmd KC) : Report KC := var1 p.F p.W u

abbrev pair (u v : Cmd KC) : Report KC := var2 p.F p.W u v

abbrev third (u : Fin 3 → Cmd KC) : Report KC := var3 p.F p.W (u 0) (u 1) (u 2)

end Panel

open Flow

section
variable [Profile.Theory]
variable {X A : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Tint A X] [Hue X A] [AddCommGroup A] [Tint.Plus A X]

/-- Exact observation at first order and silence at second and
third order. -/
structure TraceRule (p : Panel) (J : Report K → X) (M : Cmd K → X) : Prop where
  first {u} : p.flow.valid u → tint J (p.first u) = tint M u
  pair {u v} : p.flow.valid u → p.flow.valid v → tint J (p.pair u v) = 0
  third {u} : (∀ i, p.flow.valid (u i)) → tint J (p.third u) = 0

variable [Respond.Theory] [ArcTheory] {J : Report K → X} {M : Cmd K → X}

theorem Mounted.affine (h : Mounted p) (read : p.Read J)
    (lin : LinOn p.dirs M)
    (e : ∀ u ∈ p.dirs, p.Fit (p.W + u) → J (p.F (p.W + u)) = J p.home + M u) :
    TraceRule p J M := by
  have aux (u : Fin 3 → Cmd KC) (hu : ∀ i, p.flow.valid (u i)) :
      (∀ i, tint J (p.first (u i)) = tint M (u i)) ∧
      tint J (p.pair (u 0) (u 1)) = 0 ∧ tint J (p.third u) = 0 := by
    have mem := sixMap_mem p.dirs hu
    let g : Six K → X := fun t => J p.home + M (sixMap u t)
    have recd : p.flow.Records u 0 (tint J) g := by
      apply h.records read hu
      refine (h.vary hu).mono fun t a => (e _ (mem t) a.fit).symm.trans ?_
      simp [Panel.move, Panel.vary, Report.shift]
    let L : Six K →ₗ[K] X := lin.linear.comp ((sixMap u).codRestrict _ mem)
    have dif x v : difZ g x v = M (sixMap u v) :=
      ((HasDifZ.const (J p.home)).add ((HasDifZ.id (x := x) (v := v)).linear L)).difZ.trans
        (zero_add _)
    rw [← orbit_zero p.c (p.third _), ← orbit_zero p.c (p.pair ..)]
    refine ⟨fun i => ?_, (recd.two 0 1).symm.trans ?_, recd.three.symm.trans ?_⟩
    · rw [← orbit_zero p.c (p.first _)]
      refine (recd.one i).symm.trans ?_
      rw [var1, funext (dif 0), tint_comp _ M, sixMap_axis]
    · apply Tint.ext <;> simp [var2, tint2, dif]
    · apply Tint.ext <;> simp [var3, tint3, dif]
  refine ⟨fun hu => (aux _ (fun _ => hu)).1 0, ?_, fun hu => (aux _ hu).2.2⟩
  intro u v a b
  exact (aux ![u,v,v] (by intro i; fin_cases i; exact a; exact b; exact b)).2.1

end

open AxK

variable {x : KV 4}

def trace (x : KV 4) (S : Report K) := Cache.traceZ (S.y 0) x

abbrev normal {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y]
    (x : KV 4) (n : ℕ) (f : KV 4 → Y) := iterZ n f x (fun _ => -dr x)

def normalJet (x : KV 4) (n : ℕ) (S : Report K) := normal x n (S.m 0)

theorem around (hx : z x = 0) : x ∈ Around := by
  change High 0 (z x)
  rw [hx]
  exact .zero

theorem yard_wall (hx : z x = 0) : x ∈ Yard := by
  refine ⟨0,.zero,?_⟩
  rw [hx,abs_zero]
  exact mul_nonneg (by norm_num) (mon_pos _).le

namespace Mounted
variable (h : Mounted p)
include h

-- Same check as in Respond.Surf.Shore (`stage_framed`).

theorem framed : p.d.seed.drum.Framed := by
  have g := h.day.good
  have a : Low 0 (1 / (1 + 1 : K)) :=
    (ExactPrice.one.low.div (Price.one.add .one) (by norm_num)).mono (by simp)
  have e : ExactPrice 0 p.d.seed.rate :=
    ⟨g.frugal.data 4, a.of_abs_le (le_trans (by norm_num) (g.ticks.rate_mem.1.trans (le_abs_self _)))⟩
  exact ⟨e.ne_zero,e.price,(neg_zero : -(0 : ℝ) = 0) ▸ e.inv.price,g.frugal.data 5⟩

variable [Profile.Theory] [ArcTheory]

theorem trace_read (hx : z x = 0) : p.Read (trace x) := by
  obtain ⟨q,a⟩ := exists_price (-dr x)
  have g {S} (k : S ∈ p.roll) : HolAt (S.y 0) x := ⟨_,h.y_hol k 0 (yard_wall hx)⟩
  refine ((h.y x).eval 0).pair ⟨ΛG - q, {
    add := fun b c => (g b).difZ_add (g c) _
    smul := fun r b => (g b).difZ_const_smul r _
    listens := fun b c => ?_ }⟩
  exact ((h.y_hol b 0 (yard_wall hx)).price_difZ_disc
    (fun y _ => (c.1 0 y).1) mem_disc_self a).mono (by rarith)

theorem normal_read (hx : z x = 0) (n) : p.Read (normalJet x n) :=
  let ⟨_,a⟩ := exists_price (-dr x)
  ⟨_,mic_m h.clear.yard 0 (yard_wall hx) n _ (fun _ => a)⟩

section
variable (Y : Type) {X : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [Tint Y X] [Tint.Plus Y X] [Tint.Via K Y X]

private def reL : Y →ₗ[K] X := (LinearMap.fst ..).comp (Tint.axes K Y).toLinearMap

private def imL : Y →ₗ[K] X := (LinearMap.snd ..).comp (Tint.axes K Y).toLinearMap
end

variable {S : Report KC}

theorem tint_trace (hx : z x = 0) (k : S ∈ p.flow.space) :
    tint (trace x) S = Cache.traceZ (center S).y x := by
  obtain ⟨_,e⟩ := Panel.spun k
  have f : HolAt (center S).y x :=
    ⟨_,(e.yard.hol h.clear.yard (Set.mem_univ 0) 0 (yard_wall hx)).fst⟩
  apply Tint.ext
  · rw [tint, Tint.re_pack]
    exact Prod.ext rfl (f.difZ_linear (reL _) _)
  · rw [tint, Tint.im_pack]
    exact Prod.ext rfl (f.difZ_linear (imL _) _)

theorem tint_normal (hx : z x = 0) (k : S ∈ p.flow.space) (n) :
    tint (normalJet x n) S = normal x n (center S).m := by
  obtain ⟨_,e⟩ := Panel.spun k
  have f : HolAt (center S).m x :=
    ⟨_,(e.yard.hol h.clear.yard (Set.mem_univ 0) 0 (yard_wall hx)).snd⟩
  apply Tint.ext
  · rw [tint, Tint.re_pack]
    exact f.iterZ_linear (reL _) n _
  · rw [tint, Tint.im_pack]
    exact f.iterZ_linear (imL _) n _

end Mounted

/-! ## The actual wall identities -/

private theorem normal_small {Y : Type} [AddCommGroup Y] [Module K Y]
    [Prices Y] [Arcs Y] [Cart Y] [ArcTheory]
    {f g : KV 4 → Y} (a : HolAt f x) (b : HolAt g x)
    (e : bundle x f = bundle x g) (n : ℕ) (hn : n ≤ 2) :
    normal x n f = normal x n g := by
  have q : a.iterZMultilinear n = b.iterZMultilinear n := by
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun K (Fin 4))
    intro v
    simp only [Pi.basisFun_apply]
    interval_cases n
    · exact congrArg Prod.fst e
    · exact congrArg (fun z => z.2.1 (v 0)) e
    · exact congrArg (fun z => z.2.2 (v 0) (v 1)) e
  exact DFunLike.congr_fun q _

def multiplier (n : ℕ) : K := if n = 3 then 6 else 0

private theorem normal_wall [Drums.Theory] [ArcTheory]
    {s : Drums.Kit} {τ : KV 4 → Sq 4 K} (wall : s.WallAt τ x)
    (a : HolAt s.g x) (b : HolAt s.d.blank x)
    (wave : ∀ᶠ y in nhdsZ x, s.wave y = 0)
    (n) (hn : n ≤ 3) :
    normal x n s.g = normal x n s.d.blank + multiplier n • τ x := by
  unfold multiplier
  split
  · subst n
    rw [← wall.cubic_eq wave, Drums.Kit.cubic, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
    exact sub_eq_iff_eq_add'.mp (a.iterZ_sub b _ _).symm
  · rw [zero_smul, add_zero]
    refine normal_small a b ?_ _ (by omega)
    rw [bundle_eq_jet a, bundle_eq_jet b]
    have v := of_eventually_nhdsZ wave
    exact wall.jet v

namespace Panel

abbrev pot (U : Cmd K) := U.μ 0

abbrev field (p : Panel) (U) := p.d.seed.pot + pot U

abbrev initial (p : Panel) (x : KV 4) (c f) := p.d.seed.drum.initial c f x

abbrev stress (p : Panel) (x : KV 4) (c f) := Wall.stress p.d.seed.drum c f x

abbrev charge (p : Panel) := p.d.seed.charge

end Panel

namespace Mounted
variable (h : Mounted p)
include h

variable [Respond.Theory] {U : Cmd K}

theorem trace_actual (hx : z x = 0) (k : p.Fit U) :
    trace x (p.F U) = (0, p.initial x p.charge (p.field U)) :=
  let e := (h.works.reply k).collar.wall 0 x hx
  let e' := (map_zero double) ▸ e
  Prod.ext e'.1 e'.2

theorem normal_actual [Profile.Theory] [SurfTheory] [ArcTheory]
    [Drums.Theory] [Drums.FrameTheory]
    (hx : z x = 0) (k : p.Fit U) (n) (hn : n ≤ 3) :
    normalJet x n (p.F U) = normal x n p.d.seed.drum.blank +
      multiplier n • p.stress x p.charge (p.field U) := by
  have v := yard_wall hx
  have yard : ∀ᶠ y in nhdsZ x, y ∈ Yard :=
    mem_of_superset (disc_mem_nhdsZ _) (h.yard_disc v)
  have r := h.works.reply k
  have wall := (SurfTheory.wake h.day h.big h.valid r.collar
    r.hem.yard.fst r.small.y k.μ).wall 0 x hx
  rw [map_zero] at wall
  have e : (p.F U).m 0 =ᶠ[nhdsZ x] (potKit p.d.toStage ((p.F U).y 0)).g :=
    yard.mono fun y hy => r.fabric 0 y hy
  have a : HolAt ((p.F U).m 0) x :=
    ⟨_,(r.hem.yard.hol h.clear.yard (Set.mem_univ 0) 0 v).snd⟩
  exact (iterZ_congr e n (fun _ => -dr x)).trans
    (normal_wall wall (a.congr e) ⟨_,h.framed.velvet.blank.hol (around hx)⟩
      (yard.mono fun y hy => r.collar.wave 0 y hy) n hn)

end Mounted

/-! ## Differentiation and choice of potential representative -/

/-- Allows Cauchy statements with a wall potential that differs
from that of the command direction off the wall. -/
structure SameWall (u : Cmd KC) (w : KV 4 → Potential KC) : Prop where
  eqn (x : KV 4) : z x = 0 → u.μ 0 x = w x
  hol (x : KV 4) : z x = 0 → HolAt w x

namespace Mounted
variable [Profile.Theory]
variable (h : Mounted p)
include h
variable (hx : z x = 0)
include hx

theorem pot_hol {r U} (k : Allowed p.d p.concert p.j r U) :
    HolAt (Panel.pot U) x :=
  ⟨_,k.μ.hol h.wall (Set.mem_univ 0) 0 (yard_wall hx)⟩

theorem pot_dir {u} (k : u ∈ p.dirs) : HolAt (Panel.pot u) x :=
  let ⟨_,a⟩ := k.1
  h.pot_hol hx a

theorem field_hol : HolAt (p.field p.W) x :=
  HolAt.add ⟨_,h.day.good.ready.pot.hol x⟩ (h.pot_hol hx h.fit)

section
variable [ArcTheory] [Drums.FrameTheory]
variable {Y A R : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Reps Y R]
  {s : Silk.Stencil Y} {op} (g : s.Realizes p.d.seed.drum op)
include g

theorem stencil_lin : LinOn p.dirs (fun u => op 0 (Panel.pot u) x) where
  add a b :=
    (by simpa only [add_zero] using! g.add (around hx) (h.pot_dir hx a) (h.pot_dir hx b) 0 0)
  smul t a :=
    (by simpa only [smul_zero] using! g.smul (around hx) (h.pot_dir hx a) 0 t)

theorem stencil_add {u} (k : u ∈ p.dirs) :
    op p.charge (p.field (p.W + u)) x =
      op p.charge (p.field p.W) x + op 0 (Panel.pot u) x := by
  rw [← g.add (around hx) (h.field_hol hx) (h.pot_dir hx k),
    add_zero, Panel.field, Panel.field, add_assoc]
  rfl

theorem stencil_congr [Cart Y] [Tint A Y] [Hue Y A] {u w}
    (hu : p.flow.valid u) (same : SameWall u w) :
    tint (fun v => op 0 (Panel.pot v) x) u = tint (fun f => op 0 f x) w := by
  refine congrArg₂ Tint.pack
    (g.congr (around hx) (h.pot_dir hx hu.1) ((same.hol x hx).linear (reL _)) ?_ 0)
    (g.congr (around hx) (h.pot_dir hx hu.2) ((same.hol x hx).linear (imL _)) ?_ 0)
  · exact .of_forall fun y hy => congrArg Tint.re (same.eqn y (hy.trans hx))
  · exact .of_forall fun y hy => congrArg Tint.im (same.eqn y (hy.trans hx))

end

variable [Respond.Theory] [ArcTheory] [Drums.FrameTheory] [Silk.Ward]

theorem trace_rule : TraceRule p (trace x) (fun u => (0,p.initial x 0 (Panel.pot u))) := by
  obtain ⟨_,g,-⟩ := Silk.Ward.initial h.framed
  have l := h.stencil_lin hx g
  refine h.affine (h.trace_read hx) {
    add := fun a b => Prod.ext (add_zero _).symm (l.add a b)
    smul := fun r a => Prod.ext (smul_zero _).symm (l.smul r a) } ?_
  intro u k e
  rw [h.trace_actual hx e, Panel.home, h.trace_actual hx h.fit]
  exact Prod.ext (add_zero _).symm (h.stencil_add hx g k)

theorem trace_first {u w} (hu : p.flow.valid u) (same : SameWall u w) :
    tint (trace x) (p.first u) = (0, tint (p.initial x 0) w) := by
  obtain ⟨_,g,-⟩ := Silk.Ward.initial h.framed
  rw [(h.trace_rule hx).first hu]
  refine Prod.ext ?_ (h.stencil_congr hx g hu same)
  show (Tint.pack 0 0 : Paint KC) = 0
  apply Tint.ext <;> simp

variable [SurfTheory] [Drums.Theory]

theorem normal_rule (n) (hn : n ≤ 3) :
    TraceRule p (normalJet x n) (fun u => multiplier n • p.stress x 0 (Panel.pot u)) := by
  obtain ⟨_,g,-⟩ := Silk.Ward.stress h.framed
  have l : LinOn p.dirs (fun u => p.stress x 0 (Panel.pot u)) := h.stencil_lin hx g
  refine h.affine (h.normal_read hx n) {
    add := fun a b => by rw [l.add a b, smul_add]
    smul := fun r a => by rw [l.smul r a, smul_comm (multiplier n)] } ?_
  intro u k e
  rw [h.normal_actual hx e n hn, Panel.home, h.normal_actual hx h.fit n hn, add_assoc,
    ← smul_add]
  congr 2
  exact h.stencil_add hx g k

theorem normal_first {u w} (hu : p.flow.valid u) (same : SameWall u w) (n) (hn : n ≤ 3) :
    tint (normalJet x n) (p.first u) =
      if n = 3 then (6 : K) • tint (p.stress x 0) w else 0 := by
  obtain ⟨_,g,-⟩ := Silk.Ward.stress h.framed
  have e : tint (fun v => p.stress x 0 (Panel.pot v)) u = tint (p.stress x 0) w :=
    h.stencil_congr hx g hu same
  rw [(h.normal_rule hx n hn).first hu, ← e]
  split <;> (rename_i q; apply Tint.ext <;> simp [tint, multiplier, q, Tint.re_smul, Tint.im_smul])

end Mounted

end

/-! ## Extraction -/

section

open ZoomCalc Respond Profile Bell Metre
open scoped FastAdd Metre.Quick

variable [Zoom]

attribute [local irreducible] var1 var2 var3 amp

/-- Admissible wall direction for extracting monochromatic responses.
`r` is the price after first variation. -/
structure Leaf (p : Panel) (r : ℝ) (i : Fin 3) (u : Cmd KC) (t : Bool → Tone)
    (φ : Bool → KV 4 → K) (w : KV 4 → Potential KC) : Prop where
  allowed : Allowed p.d p.concert p.j (r + p.d.tickCost) u
  tiled : u.Tiled p.d
  wall : u.2 = 0
  sings : p.Sings t u
  tuned : Tuned (knock true) t (notes i)
  plain s : Plain (t s) s
  wash s : Wash p.d p.c p.j (t s) (φ s)
  same : SameWall u w

namespace Panel

variable (p : Panel)

/-- Singles. -/
abbrev leg (i : Fin 3) (u : Cmd KC) (s) :=
  component p.c (notes i s) (p.first u)

/-- Quadratic conjugate interaction. -/
abbrev gram (u) := p.pair u (Tint.bar u)

abbrev beat (i) (u) (s) :=
  component p.c (beats (notes i) s) (p.gram u)

def duo (i : Fin 3) (u : Cmd KC) : Doublet where
  leg s := center (p.leg i u s)
  cross := center (p.beat i u (some true))
  soft := Tint.re (center (p.beat i u none))

/-- Pairs, indexed as for the triad by the missing leaf. -/
abbrev coupleField (u : Fin 3 → Cmd KC) (i : Fin 3) :=
  p.pair (u (i+1)) (u (i+2))

abbrev duet (u) (i) (a) := component p.c (Pairs notes i a) (p.coupleField u i)

abbrev triple (u) (a) := component p.c (thirds notes a) (p.third u)

def triad (u : Fin 3 → Cmd KC) : Triad where
  leg i s := center (p.leg i (u i) s)
  pair i s t := center (p.duet u i (s,t))
  mixed i s := center (p.triple u (some (i,s)))
  soft := center (p.triple u none)

end Panel

variable [Profile.Theory]
variable {I : Type} [Fintype I]

open Flow

/-- A successful split: a component at each tone with a source
for its variation equations. -/
structure Extraction (p : Panel) (r : ℝ) (t : I → Tone) (R : Report KC)
    (a : I → Report KC) (s : I → Source (Report KC)) : Prop where
  split : p.flow.Split t (orbit p.c R) a s
  sung i : Sung p.c (t i) (a i)
  hem i : Hemmed p.d p.concert p.j r (a i)

variable {p : Panel} {r : ℝ}

namespace Extraction

variable {t : I → Tone} {R : Report KC} {a : I → Report KC} {s}

theorem get (h : Mounted p) {n} (ht : Tuned (knock true) t n)
    (hr : Hemmed p.d p.concert p.j r R)
    (k : p.flow.Split t (orbit p.c R) (fun i => component p.c (n i) R) s) :
    Extraction p r t R (fun i => component p.c (n i) R) s :=
  ⟨k,k.part.plays.sung ht,fun _ => h.clear.component_hem hr _⟩

variable (e : Extraction p r t R a s)
include e

theorem part : Part p.flow.space t (orbit p.c R) a := e.split.part

theorem collapse : R = ∑ i, a i :=
  (orbit_zero ..).symm.trans e.part.plays.collapse

theorem mem : R ∈ p.flow.space := e.collapse.symm ▸ p.flow.space.sum_mem (fun i _ => e.part.mem i)

variable (h : Mounted p)
include h

theorem collapse_trace [ArcTheory] {x} (hx : z x = 0) :
    tint (trace x) R = ∑ i, Cache.traceZ (center (a i)).y x :=
  (congrArg _ e.collapse).trans (((h.trace_read hx).lin.tinted.sum
    (fun i _ => e.part.mem i)).trans
    (Finset.sum_congr rfl fun i _ => h.tint_trace hx (e.part.mem i)))

theorem link [IntegrationTheory] (i) (soft : t i = 0) (k : a i = component p.c 0 R) :
    faint p.c R = center (a i) := by
  have m := e.sung i
  rw [soft, k] at m
  rw [k]
  exact (h.toroidal e.mem).soft_link m

variable [Respond.Theory] [ArcTheory]

section
variable [Letter.Theory] {b} (hb : p.Anchor 0 b)
include hb

theorem hard (i) {legs φ} (blare : ∀ l ∈ legs, Blare (t i) l)
    (wash : Wash p.d p.c p.j (t i) φ) :
    Hard p.d b p.c.band p.j.slot.chord r legs φ (center (a i)) ((s i).feed center) :=
  let k := e.split.rule i
  (e.sung i).hard h.clear (e.hem i) (h.decent k (e.hem i)) (h.rows hb k) blare wash

theorem soft (i) (f : t i = 0) :
    Soft p.d b p.c.band r (center (a i)) ((s i).feed center) := by
  have k := e.split.rule i
  have m := e.sung i
  rw [f] at m
  exact m.soft h.clear (e.hem i) (h.decent k (e.hem i)) (h.rows hb k)

end

variable [IntegrationTheory] [GenericTheory]

theorem single (i) {l} (j : Plain (t i) l) :
    Single p.d yardCurtain (center (a i)) :=
  h.single (e.split.rule i) (e.sung i) j

theorem calm (c : p.c = .solo) (i) (f : t i = 0) :
    Calm p.d yardCurtain (center (a i)) := by
  have m := e.sung i
  rw [f,c] at m
  exact h.calm (e.split.rule i) m

end Extraction

/-! ## Singles -/

namespace Leaf
variable {i u t φ w} (g : Leaf p r i u t φ w)
include g

theorem valid : p.flow.valid u :=
  Panel.mk_valid (Order.pigment g.allowed) g.tiled g.wall

theorem mem : u ∈ p.palette := Panel.valid_mem g.valid

variable [Respond.Theory] [ArcTheory]
  [Letter.Theory] [SurfTheory] [IntegrationTheory] [GenericTheory]
  (h : Mounted p)
include h

theorem legs :
    Extraction p r t (p.first u) (p.leg i u) (fun _ => .none) := by
  have k : p.flow.Ready t (p.flow.one u) :=
    h.ready_of_diagonal (h.diagonal_one g.sings g.mem) (h.regular.one g.valid)
      (fun s => ⟨s,rfl⟩)
  exact Extraction.get h g.tuned
    ((h.v1 g.allowed).toHemline.mono (by rarith))
    (k.one g.valid g.tuned)

variable [Drums.FrameTheory] [Silk.Ward]

theorem first {b} (hb : p.Anchor 0 b) :
    First p.d b yardCurtain p.c.band p.j.slot.chord r φ w
      (fun s => center (p.leg i u s)) where
  hard s := (g.legs h).hard h hb s
    (fun _ hl => (Set.mem_singleton_iff.mp hl).symm ▸ (g.plain s).blare) (g.wash s)
  single s := (g.legs h).single h s (g.plain s)
  collapse x hx := by
    have k := ((g.legs h).collapse_trace h hx).symm.trans (h.trace_first hx g.valid g.same)
    rwa [Fintype.sum_bool] at k

theorem stress [Drums.Theory] : Triad.Stress p.d w (fun s => center (p.leg i u s)) := by
  intro x hx n hn
  have k := g.legs h
  refine Eq.trans ?_ ((h.tint_normal hx k.mem n).symm.trans
    (h.normal_first hx g.valid g.same n hn))
  rw [k.collapse, Fintype.sum_bool]
  rfl

end Leaf

/-! ## Conjugate effect -/

open Tint (bar re)

omit [Profile.Theory] in
theorem bar_order {J R : Type} [Reps J R] {P : Pad J} {d : Day} {c : Concert} {l}
    {U : J → Cmd KC} (a : Order d c P l r U) :
    Order d c P l r (fun j => bar (U j)) :=
  Order.pack a.re a.im.neg

variable [Respond.Theory] [ArcTheory]

theorem Mounted.gram_real (h : Mounted p) {u} (hu : u ∈ p.palette) :
    bar (p.gram u) = p.gram u := by
  unfold Panel.gram Panel.pair
  have hv := bar_mem_pigment hu
  rw [← h.triadic.var2_bar hu hv, Tint.bar_bar, h.triadic.v2.swap hv hu]

namespace Leaf
variable {i u t φ w} (g : Leaf p r i u t φ w) (h : Mounted p)
include g h

theorem bar_component (n) :
    bar (component p.c n (p.gram u)) = component p.c (-n) (p.gram u) :=
  bar_amp _ _ fun q => congrArg (orbit p.c · q) (h.gram_real g.mem)

theorem cross_bar :
    bar (p.beat i u (some true)) = p.beat i u (some false) := by
  unfold Panel.beat beats
  rw [g.bar_component h, neg_sub]
  rfl

theorem wash_soft :
    Tint.wash (p.duo i u).soft = center (p.beat i u none) := by
  have a := g.bar_component h 0
  rw [neg_zero] at a
  have b := congrArg Tint.im a
  rw [Tint.im_bar, neg_eq_iff_add_eq_zero, ← two_smul K] at b
  have j := (smul_eq_zero.mp b).resolve_left (by norm_num)
  apply Tint.ext
  · exact Tint.re_pack ..
  · rw [Tint.im_wash]
    exact congrArg center j.symm

variable [Letter.Theory] [SurfTheory] [IntegrationTheory] [GenericTheory]

theorem beat :
    Extraction p (2*r) (beats t) (p.gram u) (p.beat i u) (p.flow.pairSource (p.leg i u)) := by
  have hv := Panel.bar_valid g.valid
  have j : p.flow.Ready (beats t) (p.flow.two u (bar u)) := by
    refine h.ready_of_diagonal
      (h.diagonal_two g.sings g.sings.bar g.mem (Panel.valid_mem hv))
      (h.regular.two g.valid hv) (fun s => ⟨none, ?_⟩)
    rw [add_neg_cancel]
    rfl
  exact Extraction.get h g.tuned.beat
    ((h.v2 g.allowed (bar_order g.allowed)).toHemline.mono (by rarith))
    (j.gram rfl g.valid hv
      (fun q => congrArg (orbit p.c · q) (h.triadic.var1_bar g.mem))
      (fun _ => Panel.bar_mem)
      (g.legs h).part g.tuned.beat)

theorem duo_link : faint p.c (p.gram u) = Tint.wash (p.duo i u).soft :=
  ((g.beat h).link h none rfl rfl).trans (g.wash_soft h).symm

theorem duo_calm (c : p.c = .solo) : Calm p.d yardCurtain (Tint.wash (p.duo i u).soft) := by
  rw [g.wash_soft h]
  exact (g.beat h).calm h c none rfl

variable [Drums.FrameTheory] [Silk.Ward]

theorem duo {b} (hb : p.Anchor 0 b) :
    Doublet.Book p.d b yardCurtain p.c.band p.j.slot.chord r φ w (p.duo i u) where
  first := g.first h hb
  cross := (g.beat h).hard h hb (some true)
    (fun s _ => (g.plain true).sub (g.plain false) s) ((g.wash true).sub (g.wash false))
  soft := by
    rw [g.wash_soft h]
    exact (g.beat h).soft h hb none rfl
  collapse x hx := by
    have e : trace x (re (p.gram u)) = 0 := by
      have v := congrArg Tint.re ((h.trace_rule hx).pair g.valid (Panel.bar_valid g.valid))
      rwa [tint, Tint.re_pack, Tint.re_zero] at v
    have k := g.beat h
    have a s := (k.part.mem s).1
    have j := (h.trace_read hx).lin
    rw [k.collapse, Fintype.sum_option, Fintype.sum_bool, Tint.re_add, Tint.re_add,
      j.add (a _) (p.roll.add_mem (a _) (a _)), j.add (a _) (a _),
      ← g.cross_bar h, Tint.re_bar] at e
    have t := congrArg Tint.re (h.tint_trace hx (k.part.mem (some true)))
    rw [tint, Tint.re_pack] at t
    rw [t] at e
    rw [two_smul]
    exact e

end Leaf

/-! ## Cubic response -/

structure Resonance (p : Panel) (r : ℝ) (u : Fin 3 → Cmd KC)
    (t : Fin 3 → Bool → Tone) (φ : Fin 3 → Bool → KV 4 → K) (w : Fin 3 → KV 4 → Potential KC)
    : Prop where
  solo : p.c = .solo
  zero : p.W = 0
  leaf i : Leaf p r i (u i) (t i) (φ i) (w i)
  chord : Chord t

namespace Resonance

variable {u t φ w} (g : Resonance p r u t φ w)
include g

omit [Profile.Theory] [Respond.Theory] [ArcTheory] in
theorem plain (i s) : Plain (Pairs t i (s,s)) s :=
  show Plain (t _ s + t _ s) s from ((g.chord.pair i s).symm ▸ ((g.leaf i).plain s).neg)

variable [Letter.Theory] [SurfTheory] [IntegrationTheory] [GenericTheory] (h : Mounted p)
include h

theorem pairs (i) :
    Extraction p (2*r) (Pairs t i) (p.coupleField u i) (p.duet u i)
      (fun a => .bil (p.leg (i+1) (u (i+1)) a.1) (p.leg (i+2) (u (i+2)) a.2)) := by
  have v := g.leaf (i+1)
  have b := g.leaf (i+2)
  have k : p.flow.Ready (Pairs t i) (p.flow.two _ _) :=
    h.ready_of_diagonal (h.diagonal_two v.sings b.sings v.mem b.mem)
      (h.regular.two v.valid b.valid) (fun s => ⟨(s,s),rfl⟩)
  have a := tune_pair (fun j => (g.leaf j).tuned) i
  exact Extraction.get h a
    ((h.v2 v.allowed b.allowed).toHemline.mono (by rarith))
    (k.two v.valid b.valid (v.legs h).part (b.legs h).part a)

theorem triple :
    Extraction p (3*r) (thirds t) (p.third u) (p.triple u)
      (thirdSource (fun i => p.leg i (u i)) (p.duet u)) := by
  have a := g.leaf 0
  have b := g.leaf 1
  have c := g.leaf 2
  have k : p.flow.Ready (thirds t) (p.flow.three u) := by
    refine h.ready_of_diagonal
      (h.diagonal_three a.sings b.sings c.sings a.mem b.mem c.mem)
      (h.regular.three (fun i => (g.leaf i).valid))
      (fun s => ⟨none, ?_⟩)
    have l := g.chord s
    rw [Fin.sum_univ_three] at l
    exact l.symm
  have f := tune_third (fun i => (g.leaf i).tuned)
  exact Extraction.get h f
    ((h.v3 a.allowed b.allowed c.allowed).toHemline.mono (by rarith))
    (k.three g.chord (fun i => (g.leaf i).valid)
      (fun i => ((g.leaf i).legs h).part) (fun i => (g.pairs h i).part) f)

theorem link : faint p.c (p.third u) = (p.triad u).soft :=
  (g.triple h).link h none rfl rfl

theorem foam {x} (hx : x ∈ p.d.booth.Ice p.d.ret) (a : x ∈ Foam 1) :
    (p.triad u).soft.E x = 0 :=
  h.deep ((g.triple h).split.rule none) g.zero _ hx a

theorem duet (i s l) :
    Hard p.d (nominal p.d) p.c.band p.j.slot.chord (2*r) {s,l}
      (if s=l then -φ i s else φ (i+1) s + φ (i+2) l)
      ((p.triad u).pair i s l)
      (.bil ((p.triad u).leg (i+1) s) ((p.triad u).leg (i+2) l)) := by
  split
  · subst l
    refine (g.pairs h i).hard h (h.nominal g.zero _) (s,s) ?_ ?_
    · simpa using (g.plain i s).blare
    · change Wash _ _ _ (t _ s + t _ s) _
      exact (g.chord.pair i s).symm ▸ ((g.leaf i).wash s).neg
  · rename_i ne
    have e : l = !s := by cases l <;> cases s <;> simp_all
    subst l
    exact (g.pairs h i).hard h (h.nominal g.zero _) (s,!s)
      (fun v _ => ((g.leaf _).plain s).add ((g.leaf _).plain _) v)
      (((g.leaf _).wash s).add ((g.leaf _).wash _))

variable [Drums.FrameTheory] [Silk.Ward] [Drums.Theory]

theorem book : Triad.Book p.d yardCurtain p.j.slot.chord r φ w (p.triad u) := by
  have a := h.nominal g.zero 0
  have band : Band.solo = p.c.band := by rw [g.solo]; rfl
  exact {
    first := fun i => by rw [band]; exact (g.leaf i).first h a
    stress := fun i => (g.leaf i).stress h
    pair := fun i s l => by rw [band]; exact g.duet h i s l
    pure := fun i s => (g.pairs h i).single h (s,s) (g.plain i s)
    collapsePair := fun i x hx => by
      have k := ((g.pairs h i).collapse_trace h hx).symm.trans
        ((h.trace_rule hx).pair (g.leaf _).valid (g.leaf _).valid)
      rw [Fintype.sum_prod_type] at k
      exact k
    mixed := fun i s => by
      rw [band]
      exact (g.triple h).hard h a (some (i,s))
        (fun l _ => ((g.leaf i).plain s).sub ((g.leaf i).plain _) l)
        (((g.leaf i).wash s).sub ((g.leaf i).wash _))
    soft := by rw [band]; exact (g.triple h).soft h a none rfl
    calm := (g.triple h).calm h g.solo none rfl
    collapse := fun x hx => by
      have k := ((g.triple h).collapse_trace h hx).symm.trans
        ((h.trace_rule hx).third (fun i => (g.leaf i).valid))
      rw [Fintype.sum_option, Fintype.sum_prod_type] at k
      exact k }

end Resonance
end

/-! ## Lifts in parameter families -/

open ZoomCalc Respond Profile Bell Metre
open scoped FastAdd Metre.Quick

attribute [local irreducible] var1 var2 var3 amp

variable [Zoom] {I R : Type} [Reps I R] {P : Pad I}

abbrev board (d : Day) (c : Scope) (j : Label K) (w : Cmd K) : Panel := ⟨d,c,j,w⟩

/-- For lifting, we only need joint regularity of the data;
no pointwise results about splitting. -/
structure Bank (d : Day) (c : Scope) (P : Pad I) (j : I → Label K)
    (W : I → Cmd K) : Prop where
  day : d.Sound
  big : 10^200 ≤ d.k
  console : Console d c P j
  visible : d.Visible c.concert P j
  base : Order d c.concert P j d.tickCost W

namespace Bank

variable [Profile.Theory] [Respond.Theory] [ArcTheory] {d : Day} {c : Scope} {j W}
variable (h : Bank d c P j W)
include h

variable {r : ℝ}

theorem duo {i : I → Fin 3} (hi : Bell.Discrete P i) {u} (hu : Order d c.concert P j r u) :
    Doublet.Lift d P.s (fun x => (board d c (j x) (W x)).duo (i x) (u x)) := by
  have a := h.day.skein_v1 h.big h.visible h.base hu
  have b := h.day.skein_v2 h.big h.visible h.base hu (bar_order hu)
  have g (l) := h.console.hem_component b.toHemline
    (broadcast_leaf hi (fun k => beats (notes k) l))
  exact {
    leg := fun s => h.console.lift (h.console.hem_component a.toHemline
      (broadcast_leaf hi (fun k => notes k s)))
    cross := h.console.lift (g (some true))
    soft := h.console.lift (g none).re }

theorem triad {u : I → Fin 3 → Cmd KC}
    (hu : ∀ i, Order d c.concert P j r (fun x => u x i)) :
    Triad.Lift d P.s (fun x => (board d c (j x) (W x)).triad (u x)) := by
  have a i := h.day.skein_v1 h.big h.visible h.base (hu i)
  have b i := h.day.skein_v2 h.big h.visible h.base (hu (i+1)) (hu (i+2))
  have g := h.day.skein_v3 h.big h.visible h.base (hu 0) (hu 1) (hu 2)
  have f v := h.console.lift (h.console.hem_component g.toHemline (.const (thirds notes v)))
  exact {
    leg := fun i s => h.console.lift (h.console.hem_component (a i).toHemline (.const (notes i s)))
    pair := fun i s t => h.console.lift (h.console.hem_component (b i).toHemline
      (.const (Pairs notes i (s,t))))
    mixed := fun i s => f (some (i,s))
    soft := f none }

end Bank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe
