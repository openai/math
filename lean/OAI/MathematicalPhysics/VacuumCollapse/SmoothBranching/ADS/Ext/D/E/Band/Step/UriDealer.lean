module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.UriRegister
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.UriChandelier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.UriLocker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.LabTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnAppraiserLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Pivot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowFlip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat

/-!
# Winning at the auction

ADS `dann`, F.D9. Guild and register (Issuer); assembling offerings
(Crystal); outward steering through the chokes (Dealer).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open ZoomCalc Place Engine Engine.Microwave T.Glide
variable [Request] [Design] [Forecast]

section

/-!
## Honoring the bids

Implementation of the launch guild and register (ADS `dann`, F.D9).

A coupon localized in the pocket is to buy command data **with
spacetime support**. To see the aperture on the latter side,
we extract a speaking stem; it's marked by a request effective
near the cell, hence claims both bounds. Also the beam readings
for the feedback must still have arc, period, support and other
guarantees. We'll use parallelism and locality beyond the lot,
and beyond the relevant aperture even for accumulated changes.
-/

variable [Zoom]
open Engine.Kiln Engine.Aurora

variable [E.Size] [Socket] {b : Book} {z : Slip} {o : Office b} {e : Age}

/-- The credentials needed here. -/
structure Issuer (o : Office b) (z : Slip) : Prop where
  licence : Licence o
  seed_wave {e : Age} : Running b e → ∀ {F}, Auth o e F → (o.hearth e).Wave (o.seed F)
  yard : Yard o z
  shelter : Shelter o.a
  forecast {e : Age} : Running b e → Forecasting o e
  auth : Authentic o.toJar o.vignette o.seed o.ehDock

namespace Issuer
variable (g : Issuer o z)

/-! ### Guild -/

section

omit [Socket] [E.Size] in
theorem tag_fits : 2 * priceTag b ≤ royalty b := by
  eprice [b.yr.pos]

include g

theorem valid (r : Running b e) : (e.showing o.toJar).Valid :=
  (g.forecast r).valid

theorem seed_price (r : Running b e) {F} (ok : Auth o e F) {p} (hp : Price p F) :
    Price (p - royalty b) (o.seed F) :=
  ((g.auth.debut (g.valid r) ok).price hp).mono (sub_le_sub_left tag_fits p)

variable [FourierTheory]

theorem seed_within (r : Running b e) {F t α} (ok : Auth o e F)
    (claim : ∀ k, F k ≠ 0 → claimed o.a t α k) :
    Within (aperture o.a t α) ((0, o.seed F) : Page b) := by
  refine ⟨fun _ _ _ => rfl, fun a x hx => ?_⟩
  have d := g.auth.debut (g.valid r) ok
  have reg := Canvas.HasMatrix.regular (f := Function.uncurry (o.seed F)) d.canvas
  change Function.uncurry (o.seed F) (a, x) = 0
  rw [← reg.print_seat, printFilm_slots]
  refine (congrFun (synthZ_congr fun l int => ?_) _).trans (synthZ_zero _)
  by_contra ne
  obtain ⟨k, spoke, _, kn⟩ := d.voice int ne
  exact hx ((claim k kn).aperture g.shelter g.auth.lens.geometry
    (g.valid r).sound spoke.active spoke.hit)

theorem guild (r : Running b e) : Guild o e where
  running := r
  zero := g.auth.linear.map_zero
  add _ _ := g.auth.linear.map_add ..
  smul _ _ := g.auth.linear.map_smul ..
  price ok := g.seed_price r ok
  tidy := g.yard.clean r
  speaks ok int ne := by
    obtain ⟨k, spoke, rfl, kn⟩ := (g.auth.debut (g.valid r) ok).voice int ne
    have read := (g.auth.admission (g.valid r).sound).grammar.read spoke
    exact ⟨k, kn, read.single, read.point⟩
  within := g.seed_within r
  buy ok pair hp :=
    ⟨⟨(g.yard.zero r).met, fun _ _ => rfl, g.seed_wave r ok,
       .zero, (g.seed_price r ok hp).mono (deposit_fits _)⟩,
     ⟨fun _ _ _ _ => show Rotate.FieldMatch _ _ 0 0 from Rotate.AdditiveMatch.zero,
       (g.auth.debut (g.valid r) ok).moving⟩,
     ⟨fun _ _ _ _ => star_zero _, (g.auth.assembles (g.valid r)).pair ok ok pair⟩⟩

end

/-! ### Purchasing -/

section
variable {s : Flame o.a} (hs : Microwave.Stable o s)
    {d D : Date b.page} {F : AXJet b.page}

include hs

omit [Socket] in
theorem burn (c : Coin o d D F) : Microwave.Burn o s D F (noon d) :=
  hs.burn (noon_valid d) (noon_busy d)
    (by rw [noon_date]; rcases c.date with h|h <;> omega) c.ready

include g

theorem claim (c : Coin o d D F) (k)
    (ne : s.tick D F k ≠ 0) :
    claimed o.a (pegline d) (Age.α b (gate d)) k := by
  have r := burn hs c
  obtain ⟨p, v, f, hit⟩ := r.near ne
  have core := c.coupon.active hit
  refine focus_claimed g.shelter f ?_ (pegline_lt d) core.hi core.ap
  rw [← act_mark s D F] at ne
  obtain ⟨_, h⟩ := (r.night ne).1
  rw [h]; rfl

theorem price (c : Coin o d D F) {q} (p : Price q F) :
    Price (q - toll b D.val - royalty b) (paint o s D F) :=
  g.seed_price ⟨noon_valid d, noon_busy d⟩ (tick_auth (burn hs c)) ((burn hs c).price p)

omit hs in
theorem linear (G : AXJet b.page) (t : K) :
    paint o s D (F+t•G) = paint o s D F + t • paint o s D G := by
  simp only [← algebraMap_smul KC t, paint, map_add, map_smul,
    g.auth.linear.map_add, g.auth.linear.map_smul]

theorem buy [FourierTheory] (c : Coin o d D F) (p : Price (allowance b d.val) F) :
    Purchasing o d (paint o s D F) := by
  have lic := g.guild ⟨noon_valid d, noon_busy d⟩
  have r := burn hs c
  have ok := tick_auth r
  have pair := r.self dims.mark
  rw [act_mark] at pair
  obtain ⟨cmd, mov, real⟩ := lic.buy ok pair ((r.price p).mono (bill_fits b c.date))
  exact ⟨cmd, lic.tidy ok, mov, real, lic.within ok (g.claim hs c)⟩

end

/-! ### Optical readings -/

include g

section
variable {Y : Page b} (h : Fits o e Y)

include h

theorem real : RealWalk b (ray o .full Y) :=
  g.licence.quiver.real
    ((g.yard.finish h.running h.running h.legal h.legal _).real h.real.1 h.real.2).J

variable [Axis.Theory] [AfterTheory]

theorem flight : Flight b (e.widths b) (ray o .full Y) := by
  have moves := (g.yard.finish h.running h.running h.legal h.legal .full).moves
    h.moving.1 h.moving.2
  have nice := ((g.yard.wall h.running).forge.hot h.legal .full).J
  have T := g.licence.thermal (t := .wall) (g.valid h.running) Season.warm_valid
    (by intro; contradiction)
  exact (T.fletch nice).flight (g.licence.quiver.pan moves.J)

theorem sound [IntegrationTheory] [GenericTheory] :
    Sonorous b e (beam o .full Y) :=
  ⟨(g.flight h).feeZ (f_pos b)
      ((blank_pos b).le.trans (h.running.1.width_x (f_pos b)).1),
   (g.real h).feeZ, (g.flight h).paidZ⟩

omit h in
theorem arc [IntegrationTheory] {Z : K → Page b}
    (ok : ∀ t ∈ delta, Fits o e (Z t)) (ha : Arc Z)
    (v p) (hp : Scope o.a (floor b) p) :
    Arc (fun t => beam o .full (Z t) v p) :=
  arc_feeZ (fun t ht => (g.flight (ok t ht)).lift)
    (fun _ _ w => g.licence.quiver.arc w
      (((g.yard.wall (ok _ zero_mem_delta).running).forge.arc_out
        (fun t ht => (ok t ht).legal) ha _).J _))
    (hp.walk g.shelter) v

end

/-! ### Exact localization -/

section
variable {Y Z : Page b} {v : K} {p : KV 4}

theorem support {e' : Age} (h : Fits o e Y) (k : Fits o e' Z) {t α}
    (br : Border b t α) (touch : Within (aperture o.a t α) (Y-Z))
    (s : Scope o.a (floor b) p) (ne : (beam o .full Y - beam o .full Z) v p ≠ 0) :
    b.ann.pocketChart p ∈ aperture o.a t α := by
  by_contra out
  have par := g.yard.beyond (l := .full) h.running k.running h.legal k.legal br touch
  have eqn (q : KV 4) (x : q 2 = p 2) (y : q 3 = p 3) :
      ray o .full Y v q = ray o .full Z v q := by
    have r : Scope o.a (floor b) q := ⟨y.symm ▸ s.ap, x.symm ▸ s.lo, x.symm ▸ s.hi⟩
    refine g.licence.quiver.congr (r.walk g.shelter) (fun a m e => (par _).J a m ?_)
    rw [e, Set.mem_compl_iff, aperture, Set.mem_ofPred_eq]
    rw [aperture, Set.mem_ofPred_eq] at out
    have tp := s.shutter g.shelter
    have tq := r.shutter g.shelter
    rw [g.shelter.shutter_level tq, g.shelter.shutter_admit_iff tq,
      x, y, ← g.shelter.shutter_admit_iff tp, ← g.shelter.shutter_level tp]
    exact out
  apply ne
  rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero, beam, beam, feeZ_eq, feeZ_eq]
  exact congrArg₂ _ (eqn p rfl rfl)
    (integralZ_congr fun _ _ => eqn _ (add_zero _) (add_zero _))

omit g [E.Size] [Socket] [Request] [Design] [Forecast] in
theorem meet {ι : Type} {W : Fuel ι} {A B C}
    (a : Within A W) (s : Within B W) (sub : A ∩ B ⊆ C) : Within C W := by
  constructor
  · intro i x n
    by_cases k : x ∈ A
    · exact s.1 _ _ fun l => n (sub ⟨k, l⟩)
    exact a.1 _ _ k
  · intro i x n
    by_cases k : x.2 ∈ A
    · exact s.2 _ _ fun l => n (sub ⟨k, l⟩)
    exact a.2 _ _ k

theorem angular {e'} (d : Date b.page) (h : Fits o e Y) (k : Fits o e' Z)
    (j : Within (jamb o.a) (Y-Z))
    (a : Within {x | Age.Admit b d.val x} (Y-Z))
    (s : Scope o.a (floor b) p) (ne : (beam o .full Y - beam o .full Z) v p ≠ 0) :
    Age.Ap b d.val (p 3) :=
  let br := alpha_border (b := b) jamb_border.1 (Nat.cast_nonneg _)
    ((gate_day d).trans (gate_last d))
  (g.shelter.shutter_admit_iff (s.shutter g.shelter) _).mp (g.support h k br
    (meet j a fun _ m => ⟨m.1.1, m.1.2.1, m.2⟩) s ne).2.2

end

/-! ### Conclusion -/

variable [FourierTheory] [Axis.Theory] [AfterTheory] [IntegrationTheory] [GenericTheory]

theorem register {s} (hs : Microwave.Stable o s) : Register o s where
  buy := g.buy hs
  price c := g.price hs c
  linear _ _ := g.linear _
  sound h := g.sound h
  due h k m :=
    ⟨(g.sound h).sub (g.sound k), fun sp ne =>
      (lot_iff g.shelter (sp.shutter g.shelter)).mp (g.support h k (lot_border _) m sp ne)⟩
  arc := g.arc
  angular d h k j a _ _ := g.angular d h k j a

end Issuer

end

section

/-!
## A chandelier from the stellar bids

For ADS `dann`, F.D9. Assemble offerings of candles from licensed stellar
launches, establishing the bid laws, coherence of spark seating
in fresh slots, and ongoing freshness.
-/

variable [Zoom]
open Engine.Kiln Engine.Aurora
variable [E.Size] [Socket] {b : Book}

namespace Crystal
open scoped Classical

variable {o : Office b} {s : Flame o.a} {d D : Date b.page}
variable {u : Packet b.page} {F G : AXJet b.page}

/-- Main inputs to the calculation. -/
structure Basis (o : Office b) (s : Flame o.a) (d : Date b.page) (u : Packet b.page) : Prop where
  stable : Microwave.Stable o s
  shelter : Shelter o.a
  sheet : o.a.SheetOK
  guild : Guild o (wage d)
  dawn : Kiln.Dawn o
  appraisal : Appraisal o
  pos : 0 < d.val
  inc : Incumbent o d.val u
  erase : ∃ v, Incumbent o d.val v ∧ keep (.veteran d.val) v = v ∧
    Price (b.pay d.val 0.201) (u-v)

/-! ### Cohorts and bids -/

section

variable (o s d u)

def offer : BidMap b := fun D F => feeZ b (Batch.bid o (s.act D F) u d.val)

def At (D : Date b.page) := D = d ∨ later d = some D

/-- A valid request extended to all remaining cohorts by zero. -/
def Lit (D : Date b.page) (F : AXJet b.page) :=
  HotBid o.a d D F ∧ (¬At d D → F = 0)

end

section
omit [Socket]

theorem unlit : Lit o d D 0 :=
  ⟨⟨.zero, .zero⟩, fun _ => rfl⟩

theorem minus (f : HotBid o.a d D F) (g : HotBid o.a d D G) : HotBid o.a d D (F-G) :=
  ⟨f.1.sub g.1, f.2.sub g.2⟩

theorem at_lit (k : At d D) (f : HotBid o.a d D F) : Lit o d D F :=
  ⟨f, fun n => (n k).elim⟩

omit [E.Size] in
theorem at_span (k : At d D) : d.val ≤ D.val ∧ D.val ≤ d.val+1 := by
  rcases k with rfl|e
  · exact ⟨le_rfl, Nat.le_succ _⟩
  · rw [later_val e]; exact ⟨Nat.le_succ _, le_rfl⟩

end

namespace Basis
variable (z : Basis o s d u)
include z

theorem burn (k : d.val ≤ D.val) (f : HotBid o.a d D F) :
    Microwave.Burn o s D F (wage d) :=
  z.stable.burn z.guild.running.1 z.guild.running.2 k f.1

theorem priced (k : d.val ≤ D.val) (f : Lit o d D F) :
    Price (b.leaf d.val) (s.act D F) := by
  have hD := z.pos.trans_le k
  intro i
  by_cases e : i = dims.mark
  · rw [e, act_mark]
    by_cases v : At d D
    · exact ((z.burn k f.1).price f.1.2).mono (charge_full b (at_span v).2 hD)
    · rw [f.2 v, map_zero]; exact .zero
  · rw [act_rest _ _ _ e]
    refine ((z.stable.blank D).apply i).mono ?_
    rw [Book.flameLeaf, ite_eq_right hD.ne']
    exact (leaf_inc b).monotone k

theorem lunar (k : d.val ≤ D.val) (f : Lit o d D F) :
    Dawn.Lunar o (wage d) D (s.act D F) :=
  let b := z.burn k f.1
  ⟨z.guild.running.1, z.guild.running.2, k, b.good, b.night, _, z.priced k f⟩

variable {p : KV 4}

theorem walk (h : draw o.a d p) : Walk b p :=
  (draw_scope z.shelter h).walk z.shelter

theorem point (k : d.val ≤ D.val) (f : Lit o d D F) (h : draw o.a d p) (v : K) :
    Dawn.Point o (wage d) D (s.act D F) u dims.mark v p :=
  z.dawn.point (z.lunar k f) (.inr ⟨_, z.pos, rfl, z.inc⟩) (z.walk h) _ _

theorem offer_zero (k : d.val ≤ D.val) (h : draw o.a d p) (v : K) :
    offer o s d u D 0 v p = 0 := by
  by_contra n
  obtain ⟨i, t, _⟩ := (z.point k unlit h v).near n
  rw [act_mark, map_zero] at t
  exact t rfl

theorem fair : Fair o.a d (offer o s d u) where
  gains {D F q} m f pay v p h := by
    have k := (at_span m).1
    have r := z.burn k f
    have tick : Price (q - toll b D.val) (s.act D F dims.mark) := by
      rw [act_mark]
      exact r.price pay
    have blank i (e : i ≠ dims.mark) : Price (b.flameLeaf D.val) (s.act D F i) := by
      rw [act_rest _ _ _ e]
      exact (z.stable.blank D).apply i
    have l := (z.point k (at_lit m f) h v).lip tick blank
    rw [toll, sub_add_cancel] at l
    have add := l.add (r.bid pay v p (z.walk h))
    unfold Dawn.fee at add
    rw [sub_add_sub_cancel] at add
    exact add
  focus {D F G p} m f g h same v := by
    have k := (at_span m).1
    have point := z.point k (at_lit m (minus f g)) h v
    by_contra n
    have nz : Dawn.fee o (wage d) (s.act D (F-G)) u v p ≠ 0 := by
      rw [point.sub (z.lunar k (at_lit m f)) (z.lunar k (at_lit m g))]
      · exact sub_ne_zero.mpr n
      · intro i e; rw [act_rest _ _ _ e, act_rest _ _ _ e, act_rest _ _ _ e]; exact ⟨rfl, rfl⟩
      · rw [act_mark, act_mark, act_mark, map_sub]
    obtain ⟨i, e, close⟩ := point.near nz
    rw [act_mark] at e
    obtain ⟨q, w, x, t⟩ := (z.burn k (minus f g)).near e
    apply t
    exact sub_eq_zero.mpr (same _ _ (High.sub_trans close.sub_symm (focus_high x)))

end Basis

/-! ### The two cohorts as a table -/

abbrev future {m : Menu} (d : Date m) := Finset.univ.filter (fun D : Date m => d.val ≤ D.val)

def duo {m : Menu} (d : Date m) {σ : Type} [Zero σ] (f g : σ) (D : Date m) :=
  if D = d then f else if later d = some D then g else 0

section
omit [Socket] [E.Size] [Zoom]
variable {m : Menu} (d : Date m) {σ τ : Type} [Zero σ] [AddCommMonoid τ]

theorem duo_sum (f g : σ) (T : Date m → σ → τ)
    (zero : ∀ D : Date m, d.val ≤ D.val → T D 0 = 0) :
    (∑ D ∈ future d, T D (duo d f g D)) = T d f + withNext d (fun D => T D g) := by
  have fd : d ∈ future d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  unfold withNext
  cases k : later d with
  | none =>
    rw [Finset.sum_eq_single_of_mem _ fd]
    · rw [duo, ite_eq_left rfl, add_zero]
    · intro D mem ne
      rw [duo, ite_eq_right ne, k, ite_eq_right (by simp)]
      exact zero D (Finset.mem_filter.mp mem).2
  | some D =>
    have lt : d.val < D.val := by rw [later_val k]; exact Nat.lt_succ_self _
    have ne : D ≠ d := fun e => lt.ne' (congrArg Fin.val e)
    have fD : D ∈ future d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt.le⟩
    rw [Finset.sum_eq_add d D ne.symm _ (fun n => (n fd).elim) (fun n => (n fD).elim)]
    · rw [duo, ite_eq_left rfl, duo, ite_eq_right ne, ite_eq_left k]
    · rintro i mem ⟨a, r⟩
      rw [duo, ite_eq_right a, k, ite_eq_right (mt Option.some.inj (Ne.symm r))]
      exact zero i (Finset.mem_filter.mp mem).2

end

structure PairOK (a : Atlas b) (d : Date b.page) (F G : AXJet b.page) : Prop where
  today : HotBid a d d F
  tomorrow (D : Date b.page) : later d = some D → HotBid a d D G

omit [Socket] in
theorem PairOK.lit (pair : PairOK o.a d F G) (D : Date b.page) : Lit o d D (duo d F G D) := by
  by_cases k : D = d
  · subst D
    rw [duo, ite_eq_left rfl]
    exact at_lit (.inl rfl) pair.today
  by_cases m : later d = some D
  · rw [duo, ite_eq_right k, ite_eq_left m]
    exact at_lit (.inr m) (pair.tomorrow D m)
  · rw [duo, ite_eq_right k, ite_eq_right m]
    exact unlit

def stars {a : Atlas b} (s : Flame a) (d : Date b.page) (F G : AXJet b.page) :
    Stars a :=
  fun D => s.act D (duo d F G D)

variable {esc : Escrow o.a}

namespace Basis
variable (z : Basis o s d u)
include z

theorem two (v p) (h : draw o.a d p) :
    feeZ b (bids o d.val u (stars s d F G)) v p =
      (offer o s d u d F + withNext d (fun D => offer o s d u D G)) v p := by
  have k := duo_sum d F G (fun D X => offer o s d u D X v p)
    (fun _ k => z.offer_zero k h v)
  simp only [bids, feeZ_sum, Finset.sum_apply]
  refine k.trans ?_
  unfold withNext
  cases later d <;> rfl

variable (pair : PairOK o.a d F G)
include pair

theorem sound : (stars s d F G).Sound o d.val where
  good k := (z.burn k (pair.lit _).1).good
  night k := (z.burn k (pair.lit _).1).night
  self k := (z.burn k (pair.lit _).1).self
  hollow k := (z.burn k (pair.lit _).1).hollow
  price k := (z.priced k (pair.lit _)).mono ((pay_inc b _).monotone (by
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))))

theorem grant (c : Cleared o d.val u esc) :
    Grant o d.val u (stars s d F G) esc :=
  ⟨z.pos, date_le d, z.inc, z.erase, z.sound pair, c⟩

end Basis

/-! ### Synthesizing sparks -/

def blanks (o : Office b) (s : Flame o.a) (D : Date b.page) : Packet b.page :=
  ∑ i, o.seed (s.blank D i)

def held (o : Office b) (s : Flame o.a) (d : Date b.page) : Packet b.page :=
  ∑ D ∈ future d, blanks o s D

namespace Basis
variable (z : Basis o s d u)
include z

theorem paint_zero (D : Date b.page) : paint o s D 0 = 0 := by
  rw [paint, map_zero, z.guild.zero]

theorem paint_add (f : HotBid o.a d d F) (g : HotBid o.a d d G) :
    paint o s d (F+G) = paint o s d F + paint o s d G := by
  rw [paint, map_add]
  exact z.guild.add (tick_auth (z.burn le_rfl f)) (tick_auth (z.burn le_rfl g))

theorem seeded (D : Date b.page) :
    (∑ i, o.seed (s.act D F i)) = blanks o s D + paint o s D F := by
  rw [← sub_eq_iff_eq_add', blanks, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem dims.mark (Finset.mem_univ _)]
  · rw [z.stable.mark, z.guild.zero, sub_zero, act_mark]; rfl
  · intro i _ ne; rw [act_rest _ _ _ ne, sub_self]

theorem spark_total (pair : PairOK o.a d F G) (c : Cleared o d.val u esc) :
    o.seed (spark o d.val (stars s d F G) esc) =
      held o s d + candles o s d F G + o.seed (ignite o d.val esc) := by
  have g := z.grant pair c
  have fire := (z.appraisal.launch g).contract
  have cohort D (k : D ∈ future d) :=
    z.guild.sum Finset.univ (fun i _ => g.stars.good (Finset.mem_filter.mp k).2 i)
  obtain ⟨ok, total⟩ := z.guild.sum (future d) (fun D k => (cohort D k).1)
  refine (z.guild.add ok fire).trans (congrArg (· + _) (total.trans ?_))
  have pay : candles o s d F G = ∑ D ∈ future d, paint o s D (duo d F G D) :=
    (duo_sum _ _ _ _ (fun D _ => z.paint_zero D)).symm
  rw [pay, held, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun D k => (cohort D k).2.trans (z.seeded D)

end Basis

/-! ### Seats

An audit at one fresh label. -/

variable {l : Label b.page} {p : PixelSite}

def atSeat (p : PixelSite) (l : Label b.page) : Packet b.page →+ KM where
  toFun X := Packet.seats X p l
  map_zero' := congrFun (congrFun seat_zero p) l
  map_add' X Y := congrFun (congrFun (seat_add (Function.uncurry X) (Function.uncurry Y)) p) l

structure Audit (d : Date b.page) (l : Label b.page) : Prop where
  int : CartInt l
  single : l.1.Single
  fresh : d.val ≤ l.1.point.node.date.val

section
omit [Socket] [E.Size]
theorem of_ray {r} (e : channel l.1 = .ray r) : l.1.Single ∧ l.1.point = r := by
  unfold channel at e
  split at e
  · cases e
  split at e
  · cases e; exact ⟨‹_›, rfl⟩
  cases e

theorem audit (i : CartInt l) (f : channel l.1 ∈ Kin.fresh d.val) : Audit d l := by
  obtain ⟨_, e, k⟩ := f
  obtain ⟨s, rfl⟩ := of_ray e
  exact ⟨i, s, k⟩

theorem not_weak (late : d.val < l.1.point.node.date.val) :
    channel l.1 ∉ Kin.weak (d.val+1) := by
  rintro ⟨_, e, k⟩
  obtain ⟨_, rfl⟩ := of_ray e
  exact late.ne' (Nat.succ.inj k)

end

namespace Basis
variable (z : Basis o s d u)
include z

theorem sunset {bch : Batch o.a} {i}
    (g : bch.Good o.toJar (wage d)) (n : bch.Night D)
    (int : CartInt l) (late : D.val < l.1.point.node.date.val) :
    atSeat p l (o.seed (bch i)) = 0 := by
  by_contra ne
  obtain ⟨k, f, _, point⟩ := z.guild.speaks (g i) int ne
  obtain ⟨_, r⟩ := (n f).1
  rw [point, r] at late
  exact Nat.lt_irrefl _ late

theorem blanks_now (a : Audit d l) :
    atSeat p l (held o s d) = atSeat p l (reserve o s) := by
  change atSeat p l (∑ D ∈ _, _) = atSeat p l (∑ D, blanks o s D)
  rw [map_sum, map_sum]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro D _ nf
  have k : D.val < d.val :=
    lt_of_not_ge (fun h => nf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [blanks, map_sum]
  exact Finset.sum_eq_zero fun _ _ => z.sunset (z.stable.good _ z.guild.running.1)
    (z.stable.night D) a.int (k.trans_le a.fresh)

theorem spark_now (a : Audit d l) (pair : PairOK o.a d F G)
    (c : Cleared o d.val u esc) :
    atSeat p l (o.seed (spark o d.val (stars s d F G) esc)) =
      atSeat p l (reserve o s + candles o s d F G + o.seed (ignite o d.val esc)) := by
  simp only [z.spark_total pair c, map_add, z.blanks_now a]

theorem roll_only (pair : PairOK o.a d F G) (c : Cleared o d.val u esc)
    (k : later d = some D) (int : CartInt l) (late : d.val < l.1.point.node.date.val) :
    atSeat p l (candles o s d F G + o.seed (ignite o d.val esc)) =
      atSeat p l (paint o s D G) := by
  have r := z.burn le_rfl pair.today
  have f : atSeat p l (paint o s d F) = 0 := by
    rw [paint, ← act_mark]
    exact z.sunset r.good r.night int late
  have i : atSeat p l (o.seed (ignite o d.val esc)) = 0 := by
    have fire := z.appraisal.launch (z.grant pair c)
    by_contra ne
    obtain ⟨m, t, _, point⟩ := z.guild.speaks fire.contract int ne
    rw [point] at late
    exact late.ne' (fire.support t).1.1
  rw [map_add, i, add_zero, candles, map_add, f, zero_add, withNext, k]

end Basis

variable {A : AXJet b.page} {Y : Page b}

theorem audited (f : Fresh o s d Y A) (a : Audit d l) :
    atSeat p l (coat o .wall .full Y) = atSeat p l (reserve o s + paint o s d A) := by
  rw [← sub_eq_zero, ← map_sub]
  exact f _ _ a.int a.single a.fresh

/-! ### Licensing ignition -/

omit [Socket] [E.Size] in
theorem born_active {a : Atlas b} (s : a.SheetOK) {n : Node b.page} {c j}
    (m : n.Active j) (w : a.works c n.job) :
    a.birth c n = j := by
  rw [← m.1]
  cases n using Node.cases with
  | kid => rfl
  | root job =>
    have z := s.on_day c
    rw [s.purpose w] at z
    cases job with
    | loom => exact z.2
    | cut => rcases m.2 with e|e <;> cases e
    | star => rcases m.2 with e|e <;> cases e

namespace Basis
variable (z : Basis o s d u)
include z

theorem token (pair : PairOK o.a d F G) (c : Cleared o d.val u esc) :
    Token o d (0, o.seed (ignite o d.val esc)) := by
  have fire := z.appraisal.launch (z.grant pair c)
  have g := fire.contract
  obtain ⟨cmd, m, r⟩ := z.guild.buy g fire.pair
    (fire.price.mono (pay_floor b _ (le_add_of_nonneg_right (by positivity))))
  refine ⟨cmd, m, r, z.guild.tidy g, z.guild.within g (fun k e => ?_)⟩
  obtain ⟨n, a⟩ := fire.support e
  refine ⟨.of_le (z.shelter.depth_anti.antitone ?_), a.mono (add_le_add le_rfl (by norm_num))⟩
  rw [born_active z.sheet n (g.call.setUp.fit e).works, ← map_natCast K.real]
  exact K.real_strictMono.monotone (sub_le_self _ (by norm_num))

/-! ### Projection -/

variable (hot : HotBid o.a d d A) (f : Fresh o s d Y A)

theorem cleaned (pair : PairOK o.a d F G) (c : Cleared o d.val u esc) :
    Clean o (o.seed (spark o d.val (stars s d F G) esc)) :=
  z.guild.tidy (z.appraisal.launch (z.grant pair c)).spark_contract

theorem candles_old : candles o s d A 0 = paint o s d A := by
  unfold candles withNext
  cases later d with
  | none => exact add_zero _
  | some => simp only [z.paint_zero, add_zero]

theorem candles_add (af : HotBid o.a d d A) (ff : HotBid o.a d d F) :
    paint o s d A + candles o s d F G = candles o s d (A+F) G := by
  rw [candles, candles, z.paint_add af ff, add_assoc]

include hot f

theorem result : Chandelier o s d u Y A (offer o s d u) := by
  have old : PairOK o.a d A 0 := ⟨hot, fun _ _ => unlit.1⟩
  refine
    { fair := z.fair
      token := z.token old
      old := ?_
      update := ?_ }
  · obtain ⟨c, e, -⟩ := z.appraisal.empty z.pos (date_le _) z.inc
    refine ⟨_, z.grant old c, z.cleaned old c, fun p l i k => ?_⟩
    have a := audit i k
    change atSeat p l _ = 0
    rw [map_sub, audited f a, z.spark_now a old c, e, z.guild.zero, add_zero,
      z.candles_old, sub_self]
  · intro esc F G y debit c ff gg weak update
    have next : PairOK o.a d (A+F) G := ⟨⟨hot.1.add ff.1, hot.2.add ff.2⟩, gg⟩
    have sheet (p l) (a : Audit d l) :
        atSeat p l (coat o .wall .full y) =
        atSeat p l (reserve o s + candles o s d (A+F) G + o.seed (ignite o d.val esc) + debit) := by
      rw [update, map_add, audited f a, ← map_add, ← z.candles_add hot ff]
      congr 1
      abel
    refine ⟨fun D k p l i s late => ?_,
      _, z.grant next c, z.cleaned next c, fun p l i k => ?_, z.two⟩
    · rw [later_val k] at late
      have a : Audit d l := ⟨i, s, Nat.le_of_lt late⟩
      have gone : atSeat p l debit = 0 :=
        not_ne_iff.mp fun ne => not_weak late (weak _ _ i ne)
      change atSeat p l _ = 0
      rw [map_sub, sheet p l a, map_add, gone, add_zero, add_assoc, map_add,
        z.roll_only next c k i late, ← map_add, sub_self]
    · have a := audit i k
      change atSeat p l _ = 0
      rw [map_sub, sheet p l a, map_add, map_add _ (o.seed _), z.spark_now a next c, sub_self]

end Basis
end Crystal

end

section

/-!
## Winning each day

Optical jet iteration of F.D9; outward induction.
-/

variable [Zoom]

namespace Dealer

variable {b : Book} {a : Atlas b} {d D : Date b.page}
variable {X A : AXJet b.page} {B : BidMap b} {p : KV 4}
variable (h : Shelter a) (today : 0 < d.val)

/-! ### A day's budget -/

section
variable (a d)

/-- Basic bid. -/
abbrev Basic := Steering.Ready (Coupon a d) (ask b d.val 0.28)

/-- Compare with receipt's forecast treating the bids as one. -/
def forecast (B : BidMap b) (A X : AXJet b.page) : AXJet b.page :=
  B d (A + prize a d X) + withNext d (fun D => B D (roll a d X))

/-- Deal for today's bids.
`A`: yesterday's request already reflected in the field.
`R`: response (remaining fee, crediting yesterday's success). -/
structure Deal (A : AXJet b.page) (B : BidMap b)
    (R : AXJet b.page → AXJet b.page) : Prop where
  fair : Fair a d B
  ready : A.Ready a d (wage d).t
  price : Price (ask b d.val 0.293) A
  short (v : K) (p : KV 4) : A v p ≠ 0 → Fuzzy (short a d.val) (p 2)
  due {X : AXJet b.page} : Basic a d X → Due a d (R X)
  line {X X' : AXJet b.page} : Basic a d X → Basic a d X' →
    ∀ v p, Scope a (base a d) p → Arc (fun t : K => R (X + t • X') v p)
  comparison {X : AXJet b.page} : Basic a d X → ∀ v p, draw a d p →
    Price (ask b d.val 0.318) (R X v p - forecast a d B A X v p)

end

theorem Basic.line {X'} (q : Basic a d X) (q' : Basic a d X') {t : K} (k : t ∈ delta) :
    Basic a d (X + t • X') :=
  ⟨q.shape.add (q'.shape.smul t),
   q.price.add (((show High 0 t from k).price.smul q'.price).mono (by rw [zero_add]))⟩

variable [ElemTheory] [Geo.PostTheory]

include h today

theorem Basic.now (q : Basic a d X) : HotBid a d d (prize a d X) := by
  rw [HotBid, ← noon_eq today]
  exact ⟨q.shape.prize_ready h, prize_price h q.price⟩

theorem Basic.next (q : Basic a d X) (k : later d = some D) :
    HotBid a d D (roll a d X) := by
  rw [HotBid, ← noon_eq today]
  exact ⟨q.shape.roll_ready h (later_val k), roll_price h q.price⟩

namespace Deal

variable {R : AXJet b.page → AXJet b.page}
variable (deal : Deal a d A B R)
include deal

theorem combined (q : Basic a d X) : HotBid a d d (A + prize a d X) :=
  ⟨deal.ready.add (q.now h today).1,
    (deal.price.mono ((ask_inc b _).monotone (by norm_num))).add (q.now h today).2⟩

/-- Accounting at a point of the draw. To clear price z on X minus
the actual response, compare with G (possibly A plus prize itself)
which looks the same locally but pays price r in full; require z
already paid on A and through the comparison. -/
theorem clear (q : Basic a d X) {v : K} (k : draw a d p)
    {r z : ℝ} (s : z ≤ r + b.i 8) (c : z ≤ ask b d.val 0.318)
    (u : Price z (A v p))
    (pay : Price r (roll a d X))
    {G : AXJet b.page} (ok : HotBid a d d G) (pr : Price r G)
    (same : ∀ v y, High (2*b.d) (p 2 - y 2) → (A + prize a d X) v y = G v y) :
    Price z (X v p - R X v p) := by
  have now : Price z (B d (A+prize a d X) v p - prize a d X v p) := by
    have g := (deal.fair.gains (.inl rfl) ok pr v p k).mono s
    rw [deal.fair.focus (.inl rfl) (deal.combined h today q) ok k same v]
    rw [← same v p (by rw [sub_self]; exact .zero), Pi.add_apply, Pi.add_apply, add_comm (A v p),
      ← sub_sub] at g
    simpa only [sub_add_cancel] using g.add u
  have rolled : Price z (withNext d (fun D => B D (roll a d X)) v p - roll a d X v p) := by
    unfold withNext
    cases e : later d
    · change Price _ ((0 : AXJet b.page) v p - _)
      rw [roll_last (dated_last e), sub_self]
      exact .zero
    · exact (deal.fair.gains (.inr e) (q.next h today e) pay v p k).mono s
  have sum := now.add rolled
  rw [sub_add_sub_comm, ← Pi.add_apply, ← Pi.add_apply] at sum
  rw [← Pi.add_apply, ← Pi.add_apply, prize_add_roll] at sum
  change Price z (forecast a d B A X v p - X v p) at sum
  simpa only [sub_add_sub_cancel, neg_sub] using (((deal.comparison q v p k).mono c).add sum).neg

theorem gain (q : Basic a d X) {v : K} (k : draw a d p) :
    Price (ask b d.val 0.28 + b.i 8) (X v p - R X v p) :=
  deal.clear h today q k le_rfl
    ((gain_room b _).trans ((ask_inc b _).monotone (by norm_num)))
    (((deal.price.apply v).apply p).mono (gain_room b _))
    (roll_price h q.price)
    (deal.combined h today q) (deal.combined h today q).2
    (fun _ _ _ => rfl)

theorem far (q : Basic a d X) (rich : Rich a d (ask b d.val 0.305) X)
    {v : K} (k : draw a d p) (l : Far a d (p 2)) :
    Price (ask b d.val 0.305) (X v p - R X v p) := by
  obtain ⟨G, r, g, same⟩ := rich.localize h q.shape deal.short l
  rw [noon_eq today] at r
  apply deal.clear h today q k (le_add_of_nonneg_right (gain_pos b).le)
    ((ask_inc b _).monotone (by norm_num)) _ (rich.roll_price h)
    ⟨r, g.mono ((ask_inc b _).monotone (by norm_num))⟩ g same
  have e : A v p = 0 :=
    not_ne_iff.mp fun n => h.far_short d l (deal.short v p n)
  rw [e]
  exact .zero

theorem low (q : Basic a d X) (v : K) (k : draw a d p) :
    Price (ask b d.val 0.28) (R X v p) := by
  simpa only [sub_sub_cancel] using ((q.price.apply v).apply p).sub
    ((deal.gain h today q (v:=v) k).mono (le_add_of_nonneg_right (gain_pos b).le))

/-- Clear the optical price and leave a rich carry. -/
theorem win [ArcTheory] (H : ℝ) :
    ∃ X, Basic a d X ∧ Price (ask b d.val 0.305) (roll a d X) ∧
      ∀ v p, Scope a (endline a d) p → Price H (R X v p) := by
  let T := fun X => propose a d X (R X)
  have improve : Steering.Gain (Coupon a d) (ask b d.val 0.28) (b.i 8) T := {
    add_sloped t r s := r.add (s.smul t)
    line {X Y} r s := propose_arc h
      (fun v p => (Arc.const (X v p)).add (Arc.id.smul (.const (Y v p))))
      (deal.line r s)
    maps q := ⟨q.shape.propose_coupon h (deal.due q),
      q.shape.propose_price h (deal.due q) (fun _ _ k =>
        deal.gain h today q (core_draw h today k))⟩
  }
  have preserve : ∀ X, Basic a d X → Rich a d (ask b d.val 0.305) X →
      Rich a d (ask b d.val 0.305) (T X) := by
    intro X q rich v p l
    by_cases e : T X v p = 0
    · rw [e]; exact .zero
    · exact propose_here h (deal.far h today q rich
        (core_draw h today ((improve.maps q).shape.active e)) l)
  obtain ⟨X, q, rich, paid⟩ := improve.steer (gain_pos b)
    ⟨0, ⟨Coupon.zero, .zero⟩, fun _ _ _ => .zero⟩ preserve H
  exact ⟨X, q, rich.roll_price h, (deal.due q).award h paid⟩

end Deal
end Dealer

open Engine.Kiln
variable [E.Size] [Socket]

/-! ### Desk

We isolate exactly the resources needed from the regime of edits.
They combine validity and operational rules but not the receipt.
-/

namespace Dealer

section
variable {b : Book} (z : Slip) (o : Office b) (s : Flame o.a) (Y₀ : Page b)

/-- Cancel yesterday's reading (already cleared) on the deep side. -/
def credit (d : Date b.page) (Y : Page b) : AXJet b.page :=
  masked (ramp (bonus o.a d.val) (crest o.a d)) (beam o .full Y - beam o .full Y₀)

/-- Step-ready resources. -/
structure Desk : Prop where
  shelter : Shelter o.a
  registry : Register o s
  daily {e} : Running b e → Forecasting o e
  station {e} : Running b e → Station o z e
  fees : Fees o z
  gantry : Gantry o z Y₀

def bid (d : Date b.page) (W : Page b) (X : AXJet b.page) : Page b :=
  W + (0, candles o s d (prize o.a d X) (roll o.a d X))

def stamp (d : Date b.page) (Y W : Page b) (X : AXJet b.page) :=
  update o .wall Y (bid o s d W X)

def response (d : Date b.page) (Y W : Page b) (X : AXJet b.page) :=
  beam o .full (stamp o s d Y W X) - beam o .full Y₀ - credit o Y₀ d Y

end

namespace Desk

variable {b : Book} {z : Slip} {o : Office b} {s : Flame o.a}
variable {Y₀ : Page b} {d : Date b.page} {Y W : Page b} {A X : AXJet b.page}
variable (h : Desk z o s Y₀) (today : 0 < d.val)

include h

theorem cap (d : Date b.page) : ask b d.val 0.318 ≤ 9.62 * z.year.P 2 :=
  ask_cap h.fees.x h.fees.next (date_le d)

theorem initial : Fits o (.cut 0) Y₀ :=
  let c := Age.cut_valid b (t := 0) ⟨by norm_num, by norm_num⟩
  ⟨⟨c, by nofun⟩, (h.gantry.valid c rfl).toLegal, h.gantry.moves, h.gantry.real⟩

theorem widen {e e'} (r : Running b e) (s : e.stage = .late) (w : e.Widens e') (v : e'.Valid b)
    (y : Valid o z Y₀ e Y) : Valid o z Y₀ e' Y :=
  y.enlarge ((h.daily r).widens w ⟨v, mt w.idle r.2⟩ (.inl s))

include today

omit h [Socket] [E.Size] in
theorem wage_run : Running b (wage d) := ⟨Age.wage_valid today (date_le d) true, by nofun⟩

theorem waging : Station o z (wage d) :=
  h.station (wage_run today)

theorem aperture_today : lot o.a d ⊆ aperture o.a 0.5 640 :=
  fun _ x =>
    ⟨x.1, x.2.1.trans_right (h.shelter.depth_anti.antitone
      (K.real_strictMono.monotone (le_trans (by
        linarith only [show (1:ℝ) ≤ d.val by exact_mod_cast today]) (pegline_range d).1))),
      x.2.2.mono (mon_pos _).le (K.real_strictMono.monotone (gate_alpha d))⟩

theorem add {X' : Packet b.page} (k : Token o d W) (q : Purchasing o d X') :
    Token o d (W + (0, X')) where
  cmd := k.cmd.add ((noon_eq today) ▸ q.cmd) (h.waging today).wall.forge
  clean := k.clean.add q.clean
  moving := k.moving.add q.moving
  real := k.real.add q.real
  within := k.within.add ((lot_eq today) ▸ q.within)

/-! #### Buying and at noon -/

variable [ElemTheory] [Geo.PostTheory]

theorem buy (w : Token o d W) (q : Basic o.a d X) :
    Token o d (bid o s d W X) := by
  have e : allowance b d.val = ask b d.val 0.28 := ite_eq_right today.ne'
  have first := h.add today w (h.registry.buy (q.shape.prize_coin o h.shelter)
    (e.symm ▸ (q.now h.shelter today).2))
  rw [bid, candles, withNext]
  cases k : later d with
  | none =>
    simpa only [add_zero] using first
  | some D =>
    have second := h.registry.buy (q.shape.roll_coin o h.shelter (later_val k))
      (e.symm ▸ (q.next h.shelter today k).2)
    simpa only [add_assoc, Prod.mk_add_mk, add_zero] using h.add today first second

omit today in
theorem bid_curve {X'} (W : Page b) (q : Basic o.a d X) (q' : Basic o.a d X') :
    Arc (fun t : K => bid o s d W (X + t • X')) := by
  -- arc of affine family
  have linear (t : K) :
      candles o s d (prize o.a d (X+t•X')) (roll o.a d (X+t•X')) =
        candles o s d (prize o.a d X) (roll o.a d X) +
          t • candles o s d (prize o.a d X') (roll o.a d X') := by
    rw [prize_add, prize_smul, roll_add, roll_smul]
    unfold candles
    rw [h.registry.linear (q.shape.prize_coin o h.shelter)
      (q'.shape.prize_coin o h.shelter)]
    rw [smul_add, add_add_add_comm (paint _ _ _ (prize o.a d X))
        (withNext _ _) _ _, add_right_inj]
    unfold withNext
    cases k : later d with
    | none => simp only [smul_zero, add_zero]
    | some D =>
      exact h.registry.linear (q.shape.roll_coin o h.shelter (later_val k))
        (q'.shape.roll_coin o h.shelter (later_val k)) _
  simp only [bid, linear]
  constructor
  · exact .const (W.1 + 0)
  intro v p
  exact (Arc.const (W.2 v p)).add
    ((Arc.const _).add (Arc.id.smul (.const _)))

variable (prog : Progress z o s Y₀ d Y A) (w : Token o d W)
include prog

omit [ElemTheory] [Geo.PostTheory] in
theorem enter :
    Fits o (wage d) Y ∧ Valid o z Y₀ (wage d) Y := by
  have kd : Running b (.dawn d.val) :=
    ⟨Age.dawn_valid today ((date_le d).trans (Nat.le_succ _)), by nofun⟩
  have ke := wage_run today
  have v := h.widen kd rfl (Age.dawn_wage ..) ke.1 prog.valid
  exact ⟨⟨ke, v.toLegal, prog.moving, prog.real⟩, v⟩

include w

theorem stamped (q : Basic o.a d X) :
    let Z := stamp o s d Y W X
    Fits o (wage d) Z ∧ Valid o z Y₀ (wage d) Z ∧ Within (lot o.a d) (Z-Y) := by
  obtain ⟨f, j⟩ := h.enter today prog
  have cash := h.buy today w q
  have lot := (lot_eq today).symm ▸ cash.within
  have l := h.waging today
  have t := l.wall.stroke .full .full f.legal cash.cmd
  exact ⟨⟨f.running, t.legal, t.moves f.moving cash.moving, t.real f.real cash.real⟩,
    l.late rfl j cash.cmd (lot.mono (h.aperture_today today)) cash.clean,
    l.wall.support f.legal cash.cmd (lot_border d) lot⟩

theorem curve {X'} (q : Basic o.a d X) (q' : Basic o.a d X')
    (v p) (k : Scope o.a (base o.a d) p) :
    Arc (fun t : K => response o s Y₀ d Y W (X+t•X') v p) :=
  ((h.registry.arc
    (fun _ l => (h.stamped today prog w (Basic.line q q' l)).1)
    ((h.waging today).wall.arc .full .full
      (fun _ _ => (h.enter today prog).1.legal)
      (fun _ l => (h.buy today w (Basic.line q q' l)).cmd) (.const Y) (h.bid_curve W q q'))
    v p (k.down (h.shelter.floor_base d).lt.le)).sub (.const _)).sub (.const _)

omit w

/-! #### What remains after credit -/

omit today [Geo.PostTheory] in
theorem credited (v p) (k : Scope o.a (floor b) p) :
    Price (9.62*z.year.P 2) (credit o Y₀ d Y v p) := by
  have r := rise (h.shelter.bonus_crest d)
  by_cases e : credit o Y₀ d Y v p = 0
  · rw [e]; exact .zero
  exact r.ok.here (prog.saved v p ⟨k.ap, r.above (masked_ne e).1, k.hi⟩)

omit [Geo.PostTheory] in
theorem credit_due :
    Due o.a d (beam o .full Y - beam o .full Y₀ - credit o Y₀ d Y) := by
  have r := rise (h.shelter.bonus_crest d)
  have fits : Fits o (noon d) Y := (noon_eq today).symm ▸ (h.enter today prog).1
  have widen : (Age.cut 0).Widens (noon d) :=
    ⟨(noon_valid d).range.1, Nat.zero_le _, fun k => (noon_busy d k).elim⟩
  have m := (h.registry.sound fits).sub ((h.registry.sound h.initial).widen widen)
  refine ⟨m.sub (m.filter fits.running.1 r.ok), ?_⟩
  intro p v k e
  change (beam o .full Y - beam o .full Y₀) v p -
    ramp _ _ p • (beam o .full Y - beam o .full Y₀) v p ≠ 0 at e
  have ne : (beam o .full Y - beam o .full Y₀) v p ≠ 0 :=
    fun q => e (by rw [q, smul_zero, sub_zero])
  exact ⟨(h.registry.angular d fits h.initial prog.valid.touch prog.within _ _ k ne).mono
    (gate_day d), r.below fun q => e (by rw [← sub_eq_zero.mp q, one_smul, sub_self])⟩

include w in
theorem due (q : Basic o.a d X) : Due o.a d (response o s Y₀ d Y W X) := by
  obtain ⟨f, -, l⟩ := h.stamped today prog w q
  have a := (h.enter today prog).1
  rw [← noon_eq today] at f a
  have k := (h.registry.due f a l).add (h.credit_due today prog)
  rw [← add_sub_assoc, sub_add_sub_cancel] at k
  exact k

/-! #### One day -/

variable [ArcTheory] {bank : Date b.page → Page b → Prop}
variable (vault : Vaulted o s z Y₀ bank)
include vault

theorem advance (billed : bank d Y) :
    ∃ Z C,
      (∀ D, later d = some D → bank D Z ∧ Progress z o s Y₀ D Z C) ∧
      (later d = none → Exit z o Y₀ Z) := by
  obtain ⟨W, B, w, fair, every⟩ := vault.step today prog.valid prog.moving prog.real prog.within
    billed prog.ready prog.price prog.fresh
  have make (X) (q : Basic o.a d X) :=
    every _ _ (q.now h.shelter today) (fun _ => q.next h.shelter today)
      (h.buy today w q)
      (h.stamped today prog w q).2.1 (h.stamped today prog w q).1.moving
      (h.stamped today prog w q).1.real
  have deal : Deal o.a d A B (response o s Y₀ d Y W) := {
    fair
    ready := prog.ready.widens (f_pos b) (Age.dawn_wage ..).time
    price := prog.price
    short := fun _ _ => prog.short
    due := h.due today prog w
    line := h.curve today prog w
    comparison {X} q v p k := by
      rw [response, Pi.sub_apply, Pi.sub_apply, sub_right_comm]
      exact ((make X q).2.2 v p k).sub
        ((h.credited prog v p (draw_scope h.shelter k)).mono (h.cap d))
  }
  obtain ⟨X, q, pay, win⟩ := deal.win h.shelter today (9.62*z.year.P 2)
  let Z := stamp o s d Y W X
  obtain ⟨f, V, L⟩ := h.stamped today prog w q
  have sH : Saved o Y₀ Z (9.62*z.year.P 2) (endline o.a d) := by
    intro v p k
    have paid := win v p k
    rw [response, Pi.sub_apply, Pi.sub_apply] at paid
    simpa only [sub_add_cancel] using paid.add (h.credited prog v p
      (k.down (h.shelter.floor_endline d).lt.le))
  have widened : Valid o z Y₀ (.dawn (d.val+1)) Z :=
    h.widen f.running rfl f.running.1.next
      (Age.dawn_valid (Nat.succ_pos d.val) (Nat.succ_le_succ (date_le d))) V
  refine ⟨Z, roll o.a d X, ?_, ?_⟩
  · intro D k
    obtain ⟨g, a⟩ := (make X q).1 D k
    refine ⟨g, {
      valid := by rw [later_val k]; exact widened
      moving := f.moving
      real := f.real
      within := by
        rw [later_val k, Nat.cast_add, Nat.cast_one]
        let R : Set K4 := {x | Age.Admit b (d.val+1) x}
        have prev : Within R (Y-Y₀) := prog.within.mono fun _ t => Age.Admit.mono t
          (le_add_of_nonneg_right zero_le_one)
        rw [← sub_add_sub_cancel Z Y]
        exact (L.mono (fun _ t => lot_admit d t)).add prev
      saved := (end_next k) ▸ sH
      ready := (q.next h.shelter today k).1.widens (f_pos b)
        (by rw [later_val k]; exact f.running.1.next.time)
      price := by rw [later_val k]; exact pay.mono (carry b _)
      short := by rw [later_val k]; exact q.shape.roll_short h.shelter
      fresh := a
    }⟩
  · intro k
    have last := dated_last k
    exact {
      valid := by rw [← last]; exact widened
      moving := f.moving
      real := f.real
      early := by rw [endline, ite_eq_left last] at sH; exact sH
      late := by
        intro v p l
        have r : 9.62*z.year.P 1 ≤ ask b d.val 0.28 := by
          rw [last]
          exact ask_last h.fees.x h.fees.next
        have c := ((ask_inc b d.val).monotone (by norm_num : (0.28:ℝ) ≤ 0.318)).trans (h.cap d)
        apply Price.mono _ r
        rcases tip_draw h.shelter last l with t|t
        · exact (sH v p t).mono c
        have low := deal.low h.shelter today q v t
        rw [response, Pi.sub_apply, Pi.sub_apply] at low
        simpa only [sub_add_cancel] using low.add
          ((h.credited prog v p (draw_scope h.shelter t)).mono c)
      porch := (make X q).2.1 k
    }

omit today prog

/-- Iterate by number of remaining dates. -/
theorem finish (n : ℕ)
    (k : Rung.steps b.page < d.val + n)
    (today : 0 < d.val) (prog : Progress z o s Y₀ d Y A)
    (billed : bank d Y) :
    ∃ Z, Exit z o Y₀ Z := by
  induction n generalizing d Y A with
  | zero => exact False.elim ((date_le d).not_gt k)
  | succ n ih =>
    obtain ⟨Z, C, r, t⟩ := h.advance today prog vault billed
    cases e : later d with
    | none => exact ⟨_, t e⟩
    | some D =>
      obtain ⟨bill, next⟩ := r D e
      apply ih _ _ next bill
      · rw [later_val e, add_right_comm, add_assoc]
        exact k
      · rw [later_val e]; exact Nat.succ_pos _

theorem through (entry : Entry z o s Y₀ Y A) : ∃ Z, Exit z o Y₀ Z :=
  h.finish vault (Rung.steps b.page) (by rw [peg_val, add_comm]; exact Nat.lt_succ_self _)
    (Nat.zero_lt_one) entry.toProgress
    (vault.init rfl entry.valid entry.moving entry.real entry.extra)

end Desk
end Dealer

end

/-! ## Using a real desk -/

-- Explicit Block inputs here mark the providers as for use
-- at the finite-exponent stage; not used directly.

variable [Size] [Socket] [Charter]

section

open Engine.Kiln Engine.Aurora Elastic Elastic.Symbol G.Head
variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
  [Geo.Camera] [G.Bank] [Calder]
variable [LabTheory]

section
variable [Archery] [World]

theorem issuer [Zoom] {i z o} (h : Badge i z o) : Issuer o z where
  licence := h.honest.licence
  seed_wave r _ ok :=
    h.honest.seed_wave (h.daily r).valid Season.warm_valid ok (fun k => (r.2 k).elim)
  yard := h.yard
  shelter := h.shelter
  forecast := h.daily
  auth := h.honest.package.authentic

public theorem makeRegisterTheory [Block] [FourierTheory] [Axis.Theory] [AfterTheory]
    [IntegrationTheory] [GenericTheory] : RegisterTheory where
  guild h := (issuer h).guild
  register h := (issuer h).register

end

public theorem makeChandelierTheory [Block] [RegisterTheory] [KilnLaw] [Arcadia] :
    ChandelierTheory where
  create {_ i z o s d u Y A} h hs pos inc erase ready pay fresh := by
    obtain ⟨_, _, sprite⟩ := h.honest.package.guide.sprite
    have basis : Crystal.Basis o s d u := {
      stable := hs
      shelter := h.shelter
      sheet := sprite.toSheetOK
      guild := RegisterTheory.guild h (Dealer.Desk.wage_run pos)
      dawn := h.honest.dawn
      appraisal := Arcadia.appraisal h.honest
      pos
      inc
      erase
    }
    exact ⟨_, basis.result
      ⟨ready.widens (f_pos _) (Age.dawn_wage ..).time,
       pay.mono ((ask_inc _ _).monotone (by norm_num))⟩ fresh⟩

end

public theorem makeStepTheory [Block] [LabTheory] [RegisterTheory] [ReceiptTheory]
    [ArcTheory] [ElemTheory] [Geo.PostTheory] : Theory where
  tally i z o s _ k _ _ m entry := by
    obtain ⟨_, w⟩ := ReceiptTheory.supply m
    let b := m.toBadge
    have h : Dealer.Desk z o s (plate o k) :=
      ⟨b.shelter, RegisterTheory.register b m.stable,
       b.daily, b.station, b.yard.fees, m.gantry⟩
    exact h.through w entry

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.E.Band.Step.makeRegisterTheory
  SmoothBranching.ADS.Ext.D.E.Band.Step.makeChandelierTheory
  SmoothBranching.ADS.Ext.D.E.Band.Step.makeStepTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
