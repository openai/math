module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellInstall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Coupons for tensor and unary
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo T.Glide

open DSL Rotate Lyre Head

namespace Issue.SharedSkin

variable [Zoom] [Request] [Design] [Forecast]

private theorem badge_congr {m : Menu} (k k' : Kit m K)
    (r : k.b = k'.b) (u : k.unit = k'.unit) (t : k.tiny = k'.tiny) :
    k.badge = k'.badge := by
  unfold Kit.badge Kit.token
  rw [r, u, t]

variable [Flute] (i : Issue) (o p : Option EChi)

theorem badge : (i.skin o).kit.badge = (i.skin p).kit.badge :=
  badge_congr _ _
    ((roll i o).trans (roll i p).symm)
    ((unit i o).trans (unit i p).symm)
    ((tiny i o).trans (tiny i p).symm)

private theorem pump_input (h z) :
    Unary.pump (i.skin o) h z = ⟨i.roll, h, i.y.f, z⟩ := rfl

theorem pump (h z) :
    Unary.pump (i.skin o) h z = Unary.pump (i.skin p) h z :=
  (pump_input i o h z).trans (pump_input i p h z).symm

end Issue.SharedSkin

/-!
## Hinge — Coupons: wing fields

Deck plus sector motion supplies wing fields; we also
pay measured mask frequencies by changing frame.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

namespace May

open Shell Wx
open scoped Matrix

variable [Camera] [Flute] [Pen.Press]

abbrev b (s : May) := s.i.roll

namespace Movie

variable {s : May} {a : K → Coord K} (m : s.Movie a)
include m

theorem w : Arc (s.wing.w 0 ∘ a) := by
  obtain ⟨g, h⟩ := m
  rw [s.eq]
  exact (s.route.see h).w

theorem hinge : Drift 0 (s.wing.hinge ∘ a) := by
  obtain ⟨g, h⟩ := m
  rw [s.eq]
  exact (s.route.see h).hinge

theorem shine : Drift 0 (fun t => s.wing.shine (a t).1) := by
  obtain ⟨g, h⟩ := m
  rw [s.eq]
  exact (s.route.see h).shine

theorem canvas : Drift 0 (s.wing.canvas ∘ a) := by
  obtain ⟨g, h⟩ := m
  rw [s.eq]
  exact (s.route.see h).canvas

theorem center [Calendar] {t} (ht : t ∈ delta) :
    (s.b.spindle s.h).center (a t).1 = (s.b.spindle s.h).center (a 0).1 := by
  obtain ⟨g, h⟩ := m
  obtain ⟨z, c, w⟩ := h.sector
  rw [show s.b.spindle s.h = s.chord.spindle from s.cue.fest.stage.spindle s.h,
    (s.tuned.labels c (w _ ht).1).center,
    (s.tuned.labels c (w _ zero_mem_delta).1).center]

theorem pingChart [Calendar] : Arc (s.b.pingChart s.h ∘ a) := by
  refine (Arc.const (s.b.pingChart s.h (a 0))).congr fun t ht => ?_
  simp only [Function.comp_apply, Roll.pingChart, m.center ht]

end Movie

variable (s : May)

theorem deck {a c} (ha : s.screen.sees a) (hc : s.screen.sees c)
    (e : s.chart.pos a = s.chart.pos c) : s.wing.Deck s.gear a c :=
  s.legal.deck ha ⟨ha.pos, hc.pos, e⟩

omit [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] in
private theorem play_lifts : Lifts (fun a : Coord K => ((0 : Unit → K), a)) :=
  .pair (.const _) .id

theorem sp_w : s.screen.Spark (s.wing.w 0) where
  lifts := (((LiftsOn.const 0).pair play_lifts).post (s.quality Unit).w.lifts).restrict _
  deck ha hc e := (s.deck ha hc e).w 0
  on ha _ := ha.1.w

theorem sp_pol : s.screen.Spark (s.wing.pol 0) where
  lifts := (((LiftsOn.const 0).pair play_lifts).post (s.quality Unit).pol.lifts).restrict _
  deck ha hc e := (s.deck ha hc e).pol 0
  on := by
    intro a ha _
    obtain ⟨g, h⟩ := ha.1
    rw [s.eq]
    exact (s.route.see h).pol

theorem sp_hinge : s.screen.Spark s.wing.hinge where
  lifts := (play_lifts.post (s.quality Unit).hinge.lifts).restrict _
  deck ha hc e := (s.deck ha hc e).hinge
  on ha _ := ha.1.hinge.arc

theorem sp_canvas : s.screen.Spark s.wing.canvas where
  lifts := (play_lifts.post (s.quality Unit).canvas.lifts).restrict _
  deck ha hc e := (s.deck ha hc e).canvas
  on ha _ := ha.1.canvas.arc

theorem sp_shine : s.screen.Spark (s.wing.shine ∘ Prod.fst) where
  lifts := (((LiftsOn.const (0 : Unit → K)).pair LiftsOn.id.fst).post
    (s.quality Unit).shine.lifts).restrict _
  deck ha hc e := (s.deck ha hc e).shine
  on ha _ := ha.1.shine.arc

variable [ChartTheory]

theorem sp_cut : s.screen.Spark (s.kit.cut ∘ s.chart.pos) where
  lifts := (s.rich.pos.lifts.post (s.credible.cut_lifts s.o)).restrict _
  deck _ _ e := congrArg s.kit.cut e
  on ha _ := ha.2

omit [ChartTheory] in
theorem ping : s.b.ClearPing s.skin.f s.h := s.receipt.well.radio.ping s.h

theorem sp_ping [Calendar] [TransferTheory] [FilterTheory] [ArcTheory] :
    s.screen.Spark (s.b.pingHz s.h ∘ s.chart.pos) where
  lifts := s.ping.lifts.comp (s.rich.pos.lifts.restrict _) fun _ ha =>
    Screen.seen_x s.legal.chart ha
  deck _ _ e := congrArg (s.b.pingHz s.h) e
  on := by
    intro a ha la
    refine ((s.sp_inv_jac.on ha la).transposeZ.mulVecZ ha.1.pingChart).congr fun t ht => ?_
    have eq : (s.Jacob (a t))ᵀ *ᵥ (s.b.pingHz s.h ∘ s.chart.pos) (a t) = _ :=
      s.ping.chart _ (la t ht)
    simp only [Function.comp_apply] at eq ⊢
    rw [← eq, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ (s.jac_unit (la t ht)), Matrix.transpose_one,
      Matrix.one_mulVec]

end May

end Issue

/-!
## Play — Coupons for the calm gear derivative

The gear phases need not descend, but integer jumps close up after
differentiation. Furthermore their path analyticity in a sector (as
unwrapped functions!) works even after small translation, so we can
differentiate without losing it.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

namespace May

open Shell Wx
open scoped Matrix

variable [Camera] [Flute] [Pen.Press]

open Filter

/-- Like a spark, but allowed integer jumps; ask for full sector
path analyticity and global liftability. -/
private structure Beat (s : May) (f : Coord K → K) : Prop where
  lifts : Lifts f
  on {a} : s.Movie a → Arc (f ∘ a)
  deck {a c} : s.screen.sees a → s.chart.Same a c → IntK (f a - f c)

variable {s : May}

private def still (s : May) : Gauge :=
  ⟨extra s.i.y, 0, max (extra s.i.y) s.chord.fee + extra s.i.y, False⟩

private def cost (s : May) := max s.gear.b (10 * s.still.ang)

private theorem still_lens {a} (ha : s.screen.sees a) :
    Lens s.i.y s.chord s.still (fun _ => a) where
  arc := .const _
  lower := le_rfl
  width := add_le_add_left (le_max_left ..) _
  upper := add_le_add_left (le_max_right ..) _
  sector := by
    have v : 0 < s.chord.wing.chart.light a := by rw [← s.eq]; exact ha.pos
    obtain ⟨z, c, w⟩ := (s.route.light v).1
    exact ⟨z, c, fun _ _ => w⟩
  line := fun _ _ j => by simp
  slide := ⟨.const _, fun _ => by simp⟩

private theorem sees_disc [ArcTheory] [ChartTheory] {a} (ha : s.screen.sees a) :
    disc s.gear.b a ⊆ s.screen.footprint := by
  have price (x) : Price 0 (s.chart.light x) :=
    Price.one.of_abs_le
      (by rw [abs_of_nonneg (s.rich.light x).1, abs_one]; exact (s.rich.light x).2)
  intro c hc
  apply ha.congr
  have m := (s.rich.light_reg.hol a).high_sub_disc (fun _ _ => price _) hc
    (show a ∈ _ from by simp) hc
  rw [add_sub_cancel_right] at m
  exact m

private theorem Beat.hol {f} (h : Beat s f) {a} (ha : s.screen.sees a) :
    Hol f (disc s.cost a) :=
  fun _ p m => h.on ⟨_, (s.route.see (still_lens ha)).nudge p
    (fun _ ht => (m ht).mono (le_max_right ..))⟩

private theorem Beat.holAt {f} (h : Beat s f) {a} (ha : s.screen.sees a) :
    HolAt f a := ⟨_, h.hol ha⟩

section
open scoped KArith

variable [ArcTheory]

omit [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] in
private theorem difZ_int {f : Coord K → K} {a} (h : HolAt f a) {p}
    (i : ∀ x ∈ disc p a, IntK (f x)) (u) : difZ f a u = 0 := by
  obtain ⟨q, m⟩ := h.contAtZ 0
  refine (difZ_congr ?_ u).trans (difZ_const (f a) a u)
  filter_upwards [eventually_high_nhdsZ p, eventually_high_nhdsZ q] with x hx hq
  have e := (m hq).abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at e
  have ia := i a mem_disc_self
  have ix := i x hx
  rcases lt_trichotomy (f x) (f a) with h|h|h
  · karith [ix.add_one_le ia h, e.1]
  · exact h
  · karith [ia.add_one_le ix h, e.2]

variable [ChartTheory]

private theorem Beat.dif_deck {f} (h : Beat s f) {a c} (ha : s.screen.sees a)
    (hc : s.screen.sees c) (e : s.chart.pos a = s.chart.pos c) (u) :
    difZ f a u = difZ f c u := by
  let v := c - a
  let tr := fun x : Coord K => v + x
  have ta : tr a = c := sub_add_cancel _ _
  have g := (HolAt.const (x := a) v).add HolAt.id
  have ht : HolAt f (tr a) := ta.symm ▸ h.holAt hc
  have i (x) (hx : x ∈ disc s.gear.b a) : IntK (f x - f (tr x)) := by
    apply h.deck (sees_disc ha hx)
    simpa [tr, v, add_sub_left_comm, sub_eq_add_neg, add_assoc, add_comm,
      add_left_comm] using (s.deck ha hc e).shift hx
  have z := difZ_int ((h.holAt ha).sub (ht.comp g)) i u
  rw [(h.holAt ha).difZ_sub (ht.comp g), ht.difZ_comp g, (HolAt.const v).difZ_add HolAt.id,
    ta, difZ_const, difZ_id, zero_add] at z
  exact sub_eq_zero.mp z

private theorem Beat.dif [TransferTheory] [FilterTheory] {f} (h : Beat s f) (u) :
    s.screen.Spark (fun a => difZ f a u) where
  lifts :=
    ((h.lifts.restrict s.screen.footprint).difZ_local (r := s.cost)
      (fun _ ha => ⟨(disc_anti (le_max_left ..)).trans (sees_disc (s := s) ha), h.hol ha⟩)).comp
        (f := fun a => (a, u)) (.pair .id (.const u)) (fun _ ha => ⟨ha, trivial⟩)
  deck ha hc e := h.dif_deck ha hc e u
  on ha l :=
    arc_of_hasDifZ (fun t ht => (h.holAt (l t ht)).hasDifZ u)
      ((ha.1.nudge u).mono (fun _ w => h.on w))

end

variable (s)

private theorem beat_zero : Beat s (fun _ => 0) :=
  ⟨.const _, fun _ => .const _, fun _ _ => by simp⟩

private theorem seam {a c} (ha : s.screen.sees a) (d : s.chart.Same a c) :
    s.b.Seam s.h (s.b.packet s.h a) (s.b.packet s.h c) :=
  s.receipt.well.deck.duplicate _ _ _ ha d

variable [Calendar]

private theorem beat_mask : Beat s (s.b.mask s.h ∘ Prod.fst) where
  lifts := LiftsOn.id.fst.post ⟨_, s.receipt.copy.mask s.h⟩
  deck ha d := (s.seam ha d).mask
  on := by
    intro a m
    have l := m.arc.fst
    suffices Arc (fun t => s.b.penMask s.h ((s.b.spindle s.h).center (a 0).1) (a t).1) from
      this.congr fun t ht => by simp only [Function.comp_apply, Roll.mask, m.center ht]
    exact ((Arc.const _).mul ((l.apply _).add ((Arc.const _).mul (l.apply _)))).add
      (((Arc.const _).mul (l.apply _)).add ((Arc.const _).mul (l.apply _)))

private theorem arc_vertex {a} (m : s.Movie a) (p i k n) :
    Arc (s.b.vertex s.h p i k n ∘ a) := by
  let y := (s.b.spindle s.h).center (a 0).1
  suffices Arc (fun t => s.b.pen s.h p i k n (y, (a t).1, s.wing.w 0 (a t))) from
    this.congr fun t ht => by
      simp only [Function.comp_apply, Roll.vertex, Roll.packet, m.center ht]
      rfl
  have l := m.arc.fst
  unfold Roll.pen
  simp only [div_eq_mul_inv]
  apply Arc.add
  · refine (Arc.const _).mul (Arc.add ?_ ((Arc.const _).dotZ (m.w.mulVecZ (.const _))))
    exact ((l.apply _).mul (.const _)).add
      ((((Arc.const _).mul (l.apply _)).add ((Arc.const _).mul (l.apply _))).mul (.const _))
  · exact ((Arc.const _).mul (l.apply _)).add ((Arc.const _).mul (l.apply _))

private theorem beat_vertex (p i) {k n} (hk : IntK k) (hn : IntK n) :
    Beat s (fun a => s.b.vertex s.h p i k n a / (2 * K.pi)) where
  lifts := by
    obtain ⟨_, r⟩ := exists_reads k
    obtain ⟨_, v⟩ := exists_reads n
    simp only [div_eq_mul_inv]
    exact LiftsOn.mul ⟨_, s.receipt.copy.vertex _ _ _ r v⟩ (.const _)
  deck := by
    intro a c ha d
    rw [← sub_div]
    exact (s.seam ha d).vertex p i k n hk hn
  on := by
    intro a m
    simp only [Function.comp_def, div_eq_mul_inv]
    exact (s.arc_vertex m p i k n).mul (.const _)

variable [E.Size]

private theorem beat (j) : Beat s (fun a => Yard.calm s.b s.h a j) := by
  unfold Yard.calm Yard.embed
  rcases (dial s.i.menu).symm j with ⟨⟨h, q⟩⟩|_
  · dsimp only
    by_cases e : h = s.h
    · simp only [ite_eq_left e]
      cases q with
      | mask => exact s.beat_mask
      | knot p i =>
        dsimp only
        by_cases m : i.castSucc ∈ vertexSet p
        · simp only [ite_eq_left m]; exact s.beat_vertex p _ .one .zero
        · simp only [ite_eq_right m]; exact s.beat_zero
      | tick p i =>
        dsimp only
        by_cases m : i.castSucc ∈ vertexSet p
        · simp only [ite_eq_left m]; exact s.beat_vertex p _ .zero .one
        · simp only [ite_eq_right m]; exact s.beat_zero
    · simp only [ite_eq_right e]
      exact s.beat_zero
  · exact s.beat_zero

variable [ArcTheory] [ChartTheory] [TransferTheory] [FilterTheory]

theorem sp_dif_calm (u i) : s.screen.Spark (fun a => difZ (Yard.calm s.b s.h) a u i) := by
  refine ((s.beat i).dif u).congr (fun a ha => ?_)
  have h : HolAt (Yard.calm s.b s.h) a :=
    holAt_pi_iff.mpr fun j => (s.beat j).holAt ha
  exact h.difZ_apply i u

end May

end Issue

/-!
## Mint — Coupons for unary insertion

Fees include the phase from a pool offset, payable since the offset
matrix is tiny even relative to the cost allowed on the primitive.
We also need all the ingredients of a brace. For the emblem we
use the quality from the long-band skin (the badge formula doesn't
depend on the cut or the extra-clock inputs).
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

namespace May

open Shell Wx
open scoped Matrix

variable [Camera] [Flute] [Pen.Press]

variable (s : May)

private theorem p (l) : s.b.P s.h = s.wing.p l := by
  change s.i.concert.roll.P _ = _
  rw [s.eq, s.receipt.well.P, s.receipt.spindle_dur, s.tuned.p,
    show s.chord.scale = 1 from rfl, one_pow, one_smul]
  rfl

private theorem q (l) : s.b.Q s.h = s.wing.q l := by
  change s.i.concert.roll.Q _ = _
  rw [s.eq, s.receipt.well.Q, s.receipt.spindle_dur, s.tuned.q,
    show s.chord.scale = 1 from rfl, one_pow, one_smul]
  rfl

private theorem shift (p) : Price s.gear.b (s.b.shift p) := by
  have r := s.receipt.well.register
  have d : Price s.gear.b s.b.offset := by
    rw [show s.b.offset = _ from r.offset]
    refine (ExactPrice.mon _).price.mono ?_
    change 2.01 * (s.i.y.f * s.h.band.scale) ≤ s.i.y.f * (db s.i.menu * c 8)
    eprice [s.i.y.pos, s.h.band.scale_bounds.2]
  rw [show s.b.shift p = _ from s.receipt.well.ink.printed.shift p]
  cases p with
  | solo => exact Price.zero
  | pole => exact Price.zero
  | stress j =>
    change Price _ (Pen.Print.offset s.b.offset j)
    refine price_matrix_iff.mpr (fun i j => ?_)
    rw [Pen.Print.offset, Matrix.of_apply]
    split_ifs <;> first | exact d | exact Price.zero

private theorem cheap {a} (ha : s.screen.sees a) (p) :
    Price 0 (contract (s.wing.w 0 a) (s.b.shift p)) := by
  have v : 0 ∈ s.gear.portal := by simp [Stave.Gear.portal, s.fits.tiled]
  have w := (s.legal.pose v ha).w
  refine Price.sum fun i _ => Price.sum fun j _ => ?_
  simpa only [neg_add_cancel] using (w.entry i j).mul ((s.shift p).entry i j)

variable [ElemTheory] [ArcTheory]

private theorem sp_toll (p) : s.screen.Spark (Unary.toll s.b s.h p) := by
  have h : s.screen.Spark (fun a => contract (s.wing.w 0 a) (s.b.shift p)) :=
    s.sp_w.poly (fun w => contract w _) <| Hol.sum fun i _ => Hol.sum fun j _ =>
      (Hol.id.entryZ i j).mul (.const _)
  exact h.phase (fun _ _ l _ ht =>
    (s.cheap (l _ ht) p).sub (s.cheap (l _ zero_mem_delta) p))

abbrev yard := Unary.yard s.skin

private theorem sp_pop {f} (hf : s.screen.Spark f)
    (p : ∀ a, f a ∈ Set.Icc 0 1) {n : K} (hn : Price 0 n) :
    s.screen.Spark (fun a => K.smoothTransition (10 * f a - n)) := by
  refine (hf.poly _ (((Hol.const 10).mul Hol.id).sub (.const n))).smoothTransition fun a _ => ?_
  have q := Price.one.of_abs_le (by rw [abs_of_nonneg (p a).1, abs_one]; exact (p a).2)
  zprice [hn, q]

variable [ChartTheory]

private theorem sp_tint : s.screen.Spark (s.yard.tint s.h) :=
  ((s.sp_pop s.sp_shine (fun _ => s.legal.aperture.shine _) (.ofNat 8)).mul
    (s.sp_pop s.sp_canvas s.legal.aperture.canvas (.ofNat 5))).mul s.sp_cut

variable [TransferTheory] [FilterTheory] [Calendar] [E.Size] [Lyre.Theory]

omit [ElemTheory] in
private theorem sp_badge (v j) : s.screen.Spark (s.kit.badge s.h v j) := by
  rw [kit, skin, SharedSkin.badge s.i s.o none]
  have g := (s.cue.piece none trivial).glint s.h v j
  refine ⟨g.lifts.restrict _, ?_, fun ha l =>
    (g.hol l (s.sp_pol.on ha l).hol (s.sp_inv_jac.on ha l).hol).arc Arc.id (fun _ ht => ht)⟩
  intro a c ha hc e
  let r := (s.i.skin none).kit.b
  have j_eq : r.jac s.h a = r.jac s.h c := s.sp_jac.deck ha hc e
  have p_eq : (r.wing s.h).pol 0 a = (r.wing s.h).pol 0 c := s.sp_pol.deck ha hc e
  unfold Kit.badge Kit.token
  dsimp only [r] at j_eq p_eq
  rw [j_eq, p_eq]

private theorem sp_brace (e : Leaf s.i.menu) (r : e.hue = s.h) (i j) :
    s.screen.Spark (fun a => s.yard.brace e a i j) := by
  unfold Yard.brace Yard.emblem
  rw [r]
  exact (s.sp_tint.ofK.pair (s.sp_badge (s.yard.b.vel e.pool e.val) e.pol)).poly
    (fun z => z.1 * z.2 i j) (Hol.id.fst.mul (Hol.id.snd.entryZ i j))

theorem coffers {β ρ : Type} [Finite ρ] {A : Ground β ρ → Prop}
    (h : s.i.Buys s.o.isSome A) : Unary.Coffers s.skin s.h A where
  geom := ⟨_, _, s.legal, s.quality _, s.b_pos.le, s.fits.warp⟩
  P := s.p
  Q := s.q
  installed := ⟨_, s.installed h 0⟩
  cut := s.admits h s.sp_cut.ofK
  hinge := s.admits h s.sp_hinge.ofK
  dif u i := s.admits h (s.sp_dif_calm u i).ofK
  brace e r _ i j := ⟨s.admits h (s.sp_brace e r i j), s.admits h (s.sp_brace e r i j).star⟩
  tolls p _ := ⟨s.admits h (s.sp_toll p), s.admits h (s.sp_toll p).star⟩

end May

end Issue

/-!
## Reed — Coupons on the polarization frame

Use closeness to a flat transverse inverse metric on bright pieces.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

namespace May

open Shell Wx
open scoped Matrix

variable [Camera] [Flute] [Pen.Press]

variable (s : May)

abbrev upper := s.b.gInv s.h
abbrev lower (a) := clipMat s.kit.tiny (s.upper a)
abbrev root1 (a) := K.sqrt (s.lower a).det
abbrev quarter (a) := K.sqrt (s.root1 a)

variable [ArcTheory] {a : Coord K}

private theorem upper_exact (ha : s.screen.sees a) : ExactPrice 0 (s.upper a).det := by
  have w : High 0 (s.upper a - 1) :=
    (s.receipt.well.screen _ _ ha).high (by
      change 0 < Roll.tol s.i.menu s.i.y.f
      eprice [s.i.y.pos])
  have f := (FairZ.id le_rfl (x := (1 : Head.Sym K)) (by rw [neg_zero]; exact Price.one)).det
  rw [mul_zero] at f
  have d : High 0 ((s.upper a).det - 1) := by
    simpa only [mul_zero, sub_zero, Matrix.det_one] using f.high_sub w w
  zprice [d]

private theorem lower_eq (ha : s.screen.sees a) : s.lower a = (s.upper a)⁻¹ :=
  have t : High 0 s.kit.tiny :=
    (ExactPrice.mon (s.i.y.f * 100)).price.high (by eprice [s.i.y.pos])
  clipMat_of_le (t.abs_lt (s.upper_exact ha).low).le

private theorem lower_exact (ha : s.screen.sees a) : ExactPrice 0 (s.lower a).det := by
  rw [s.lower_eq ha, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  simpa only [neg_zero] using (s.upper_exact ha).inv

private theorem root1_exact (ha : s.screen.sees a) : ExactPrice 0 (s.root1 a) := by
  have p : 0 ≤ (s.lower a).det := by
    rw [s.lower_eq ha, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      upper, Roll.gInv, Matrix.det_mul, Matrix.det_transpose]
    exact inv_nonneg.mpr (mul_self_nonneg _)
  simpa only [zero_div] using (s.lower_exact ha).sqrt p

private theorem quarter_exact (ha : s.screen.sees a) : ExactPrice 0 (s.quarter a) := by
  simpa only [zero_div] using (s.root1_exact ha).sqrt (K.sqrt_nonneg _)

private theorem sp_upper : s.screen.Spark s.upper :=
  s.sp_pol.poly _ (Hol.id.matMulZ Hol.id.transposeZ)

theorem sp_lower : s.screen.Spark s.lower :=
  (s.sp_upper.inverse (fun _ ha => (s.upper_exact ha).ne_zero)
    (fun _ _ l => ⟨0, fun _ ht => s.upper_exact (l _ ht)⟩)).congr
      (fun _ ha => (s.lower_eq ha).symm)

variable [ElemTheory]

theorem sp_quarter : s.screen.Spark s.quarter :=
  (s.sp_lower.det.sqrt (fun _ _ l => ⟨0, fun _ ht => s.lower_exact (l _ ht)⟩)).sqrt
    (fun _ _ l => ⟨0, fun _ ht => s.root1_exact (l _ ht)⟩)

theorem sp_inv_quarter : s.screen.Spark (fun a => (s.quarter a)⁻¹) :=
  s.sp_quarter.inv (fun _ ha => (s.quarter_exact ha).ne_zero)
    (fun _ _ l => ⟨0, fun _ ht => s.quarter_exact (l _ ht)⟩)

end May

open Shell Octave

variable [Camera] [Flute] [Pen.Press] [Calendar] [Fares] [Travel] [Heads]
variable {i : Issue} (d : Cue i)

/-- Start a coupon screen for any enjoying color. -/
def Cue.start (o h) (e : (i.skin o).enjoys h) : May where
  i := i
  o := o
  h := h
  enjoys := e
  cue := d
  wing_eq := d.wing h
  lamp := d.lamp h
  route := (d.fest.stage.outfit.fly.traction h.band h.seat).route
  receipt := d.credible.ready.receipt

omit [Camera] [Pen.Press] [Calendar] [Fares] [Travel] [Heads] in
private theorem torque_zero (o h a) :
    (i.skin o).kit.torque h 0 = (i.skin o).kit.torque h a := by
  cases o <;> rfl

variable [E.Size] [Lyre.Theory]
variable [ArcTheory] [ElemTheory] [ChartTheory] [TransferTheory] [FilterTheory]

-- Don't computationally evaluate the score during the hidden argument matches.

attribute [local irreducible] Head.Score.anchor

include d in
theorem Cue.framed {o} (u : i.Usage o) {β ρ : Type} {A : Ground β ρ → Prop}
    (h : i.Buys o.isSome A) (b) (basis : BasisSet A) :
    Console.Framed ⟨i.skin o, A, b⟩ where
  issued := (d.piece o u).issued
  basis := basis
  pos := d.credible.ready.f_pos
  on _ _ hx := (d.piece o u).pad _ hx
  radio := d.credible.ready.receipt.well.radio
  paid k hk := by
    let s := d.start o _ (hk.legal.enjoys _ hk.anchor)
    have pay {f : Coord K → K} (hf : s.screen.Spark f) :
        Console.Coupon ⟨i.skin o, A, b⟩ k f := by
      obtain ⟨y, hy, agree⟩ := s.admits h hf.ofK 0
      refine ⟨y, hy, fun a patch _ _ => (agree _ _ a ?_).symm⟩
      have p : Attached s.wing a := patch.1
      rw [flare_one]
      · exact one_ne_zero
      rw [show s.chart.light a = 1 from s.legal.aperture.light p.canvas, pow_zero, one_mul]
    exact {
      cut := pay s.sp_cut
      jac i j := pay (s.sp_jac.entry i j)
      inv i j := pay (s.sp_inv_jac.entry i j)
      det := pay s.sp_abs_det
      frame i j := pay (s.sp_pol.entry i j)
      lower i j := pay (s.sp_lower.entry i j)
      quarter := pay s.sp_quarter
      quarterInv := pay s.sp_inv_quarter
      ping i := pay (s.sp_ping.apply i)
      torque _ _ _ := pay ((Screen.Spark.const (s.kit.torque s.h 0)⁻¹).congr
        (fun _ _ => congrArg Inv.inv (torque_zero o _ _)))
    }

end Issue

/-!
## AgateProof — Proof of the coupon guarantee

For chirp pairing, a width margin is needed; we have it
for long colors. Also pay the primitive leg.
-/

namespace Issue

variable [Zoom] [Request] [Design] [Forecast]

namespace May

open Shell Wx
open scoped Matrix

variable [Camera] [Flute] [Pen.Press]

variable (s : May) [ChartTheory]

private theorem sp_leg : s.screen.Spark (s.wing.leg ∘ s.warp.bend) where
  lifts := (((LiftsOn.const 0).pair s.lifts_bend).post (s.quality Unit).leg.lifts).restrict _
  deck := by
    intro a c ha hc e
    simp only [Function.comp_apply, Warp.bend, s.sp_slope.deck ha hc e]
    exact (s.deck ha hc e).leg _
  on := by
    intro a ha _
    obtain ⟨g, l⟩ := ha.1
    rw [warp, s.eq]
    exact (s.route.see l).leg_bend.arc

variable [TransferTheory] [FilterTheory] [ElemTheory] [ArcTheory]

theorem ready {β ρ : Type} [Finite ρ] {A : Ground β ρ → Prop}
    (h : s.i.Buys s.o.isSome A) (basis : BasisSet A)
    (e : s.h.band = 0) {U H} (u : 0 ≤ U) (l : U ≤ H) (k : H ≤ extra s.i.y) :
    let p := Unary.pump s.skin s.h U
    (p.palette H).Ready A p.leg s.gear.b s.gear.η 0 (extra s.i.y) p.gap p.gap U where
  shape := u
  out := by rw [add_zero]; exact l
  probe := by rw [add_zero]; exact k
  offset := le_rfl
  width := by
    change 16 * (2.01 * (s.i.y.f * s.h.band.scale)) + 4 * (H + 0) ≤ s.i.y.f * s.h.band.gap
    rw [e, Band.scale_zero, Band.gap_zero]
    eprice [s.i.y.pos, k]
  quality := s.palette_quality _ _ (u.trans l)
  basis := basis
  installed := s.installed h H
  g_price _ _ := s.legal.g_price
  L_price _ _ := s.legal.leg_price
  dif_leg _ _ := s.legal.dif_leg
  L _ := (s.quality ρ).leg
  L_admit := s.admits h s.sp_leg.ofK

end May
end Issue

theorem agateTheory [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press]
    [Calendar] [Fares] [Travel] [Heads] [E.Size] [Lyre.Theory]
    [ArcTheory] [ElemTheory] [ChartTheory] [TransferTheory] [FilterTheory] : Agate where
  vault := by
    intro z i hi o β ρ fin A h
    obtain ⟨d⟩ := hi.cue
    exact {
      quality a _ l := by
        -- quality doesn't need the color to be enjoyed in o;
        -- it is independent of all extra inputs
        let p := some (⟨0, Set.univ, 1, Set.univ⟩ : EChi)
        rw [Issue.SharedSkin.pump i o p]
        exact (d.start p a (.inl rfl)).palette_quality β ρ l
      installed a H e := (d.start o a e).installed h H
      coffers a e := (d.start o a e).coffers h
      framed b u := d.framed u h b
      ready a _ _ z u l k basis := (d.start o a (.inr z)).ready h basis z u l k
    }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.agateTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
