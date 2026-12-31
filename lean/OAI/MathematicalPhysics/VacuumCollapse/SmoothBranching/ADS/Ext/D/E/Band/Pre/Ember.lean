module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Stove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Assay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVentLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.UriClaim

/-!
# Tickets through a burn

F.D10. Slots on paper issue claims on hard G digits. Arithmetic gates
regulate whether these claims can be combined into pure G labels.
Here we track tickets through solves. We need the pre-wipe **tiny**
status of the pure hard modes, even after the star issuance.
After the wipe we need the later part of the calendar to show
their **exact absence**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Place Engine Engine.Aurora

/-! ## Calendar -/

section

variable [Zoom] {x y z : K}

/-- No later than, in the day scale. -/
def UpTo (x y : K) := max (x - y) 0 ≺ₖ₀ (1:K)

namespace UpTo

theorem strict : UpTo x y ↔ max (x-y) 0 ≺ₖ (1:K) :=
  ⟨fun h => KLittle.strict h one_ne_zero, KStrict.little⟩

theorem of_le (l : x ≤ y) : UpTo x y := by
  rw [UpTo, max_eq_right (sub_nonpos.mpr l)]
  exact .zero

theorem iff : UpTo x y ↔ ∀ r : ℝ, 0 < r → x-y < K.real r := by
  rw [strict, kstrict_one_iff, abs_of_nonneg (le_max_right _ _)]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  have := K.real_strictMono hr
  rw [map_zero] at this
  rw [max_lt_iff, and_iff_left this]

theorem trans (h : UpTo x y) (g : UpTo y z) : UpTo x z := by
  refine iff.mpr fun r hr => ?_
  rw [← sub_add_sub_cancel x y z]
  simpa only [← map_add, add_halves] using
    add_lt_add (iff.mp h _ (half_pos hr)) (iff.mp g _ (half_pos hr))

theorem high (h : High 0 (x-y)) : UpTo x y := by
  refine iff.mpr fun r hr => ?_
  have hr' := K.real_strictMono hr
  rw [map_zero] at hr'
  rw [← abs_of_pos hr']
  exact lt_of_le_of_lt (le_abs_self _) (h.abs_lt (ExactPrice.real hr.ne').low)

theorem upper (t : ℝ) : UpTo x (K.real t) ↔ ∀ s, t < s → x < K.real s := by
  rw [iff]
  constructor
  · intro h s hs
    simpa only [map_sub, sub_lt_sub_iff_right] using h _ (sub_pos.mpr hs)
  · intro h r hr
    rw [sub_lt_iff_lt_add, ← map_add]
    exact h _ (lt_add_of_pos_left _ hr)

theorem lower (t : ℝ) : UpTo (K.real t) x ↔ ∀ s, s < t → K.real s < x := by
  rw [iff]
  constructor
  · intro h s hs
    simpa only [map_sub, sub_lt_sub_iff_left] using h _ (sub_pos.mpr hs)
  · intro h r hr
    rw [sub_lt_comm, ← map_sub]
    exact h _ (sub_lt_self _ hr)

end UpTo
end

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {j : Jar b}

abbrev scan (j : Jar b) := age.showing j

theorem root {n : Node b.page} (h : (scan j).program.Allows n) :
    n = .root n.job := by
  cases n using Node.cases with
  | root => rfl
  | kid _ _ d _ =>
    rcases h with e | ⟨_, e⟩ | l
    · contradiction
    · contradiction
    exact (Nat.not_lt_zero d.val l).elim

/-! ## A speaking ticket can be hard only at a marked leg. -/

section
variable {k : Stem j.a}

variable [Wire]

private theorem noReceipt (t : Target b.page) (h : k.r.node = .root (.cut t))
    (ne : k.r.part ≠ dims.mark)
    (i : Index b.page) (tag : tagAt 0 i = none) (dt : i.1 = 0) :
    Slate.cut t k.page i = 0 := by
  let n := Node.root (.cut t)
  change (∑ e : Bool, tap k.page (n.ask e)) i = 0
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  let a := n.ask e
  have pay := Wire.law.tap_ok.mark k.page a (.inl rfl)
    (fun r _ late => by
      have hs : r ≠ k.r := by
        rintro rfl
        rw [h] at late
        exact (lt_irrefl _ late).elim
      rw [Stem.page, Ray.put_apply, ite_eq_right hs]) i (show i.1 ≤ 0 from dt.le)
  have hs : a.reader i ≠ k.r := by
    intro e
    apply ne
    rw [← e, Ask.reader]
    rw [show tagAt a.node.date i = none from tag]
    exact dims.part_hit ..
  rw [Stem.page, Ray.put_apply, ite_eq_right hs] at pay
  exact pay

/-- A stem collected on this program can have a hard G word only on a
marked cut part. Here root-only coverage lets us use the wire mark rule. -/
theorem mark_of_hard (h : (scan j).program.Allows k.r.node)
    (ne : k.word.2.hard ≠ 0) :
    (∃ t, k.job = .cut t) ∧ k.r.part = dims.mark := by
  have own : Slate.Owned k.page k.job := by
    intro r n
    rw [Stem.page, Ray.put_apply] at n
    by_cases e : r = k.r
    · subst r; rfl
    exact (n (ite_eq_right e)).elim
  change (Slate.copy k.page).hard ≠ 0 at ne
  rw [Wire.law.copy_owned own] at ne
  cases e : k.job with
  | loom _ | star _ _ =>
    rw [e] at ne
    exact (ne rfl).elim
  | cut t =>
    refine ⟨⟨t, rfl⟩, ?_⟩
    have hn : k.r.node = .root (.cut t) :=
      (root h).trans (congrArg Node.root e)
    by_contra bad
    apply ne
    have nk := noReceipt t hn bad (0, .knot) rfl rfl
    have nt := noReceipt t hn bad (0, .tick) rfl rfl
    rw [e]
    funext l
    change ((Pi.single t.hue (t.copy (Slate.cut t k.page)) : G.Head.Score b.page K) l).hard = 0
    rw [Pi.single_apply]
    split
    · change (t.embed (Slate.cut t k.page (0, .knot)),
        t.embed (Slate.cut t k.page (0, .tick))) = 0
      rw [nk, nt, map_zero]
      rfl
    · rfl

end

/-! ## Late gate -/

/-- We are past the central strip. -/
def Past (a : Atlas b) (X : KV 4) : Prop :=
  ¬ UpTo (a.cartDay X) 0.06

/-- A seat could run on a cut transaction born no later than
the end of the strip. -/
def Early (j : Jar b) (d : PixelSite) (c : j.a.Cell) (t : Target b.page) : Prop :=
  (scan j).Active d c (.cut t) ∧ UpTo (j.a.rho c) 0.06

/-- Either there is such an early booking, in which case the hard
part is *entirely* from it (also the E code),
or there's no early booking and thus no hard part.
We impose this only past the strip. -/
structure Rule (j : Jar b) (d : PixelSite) (l : Engine.Label b.page) : Prop where
  owned {c t} : Early j d c t →
    ∃ y, (scan j).Entry d c (.cut t) l.1 y ∧ l.2.hard = (Slate.copy y).hard
  outside : (∀ c t, ¬ Early j d c t) → l.2.hard = 0

def lateGate (j : Jar b) : Gate b.page where
  ok d l := Past j.a d.2.2 → Rule j d l
  axis _ := False
  weight _ _ _ := 1
  quiet := ∅

variable {d d' : PixelSite}

private theorem Rule.of_zero {g : G.Head.Score b.page K} (h : g.hard = 0) :
    Rule j d (0, g) where
  owned early := ⟨0, .zero early.1, by rw [map_zero]; exact h⟩
  outside _ := h

private theorem Rule.add {l l'} (h : Rule j d l) (h' : Rule j d l') :
    Rule j d (l+l') where
  owned early := by
    obtain ⟨y, w, e⟩ := h.owned early
    obtain ⟨y', w', e'⟩ := h'.owned early
    refine ⟨y+y', w.add w', ?_⟩
    rw [map_add]
    exact congrArg₂ (· + ·) e e'
  outside ht := by
    change l.2.hard + l'.2.hard = 0
    rw [h.outside ht, h'.outside ht, add_zero]

theorem late_valid (j : Jar b) : (lateGate j).Valid (scan j).canvas where
  zero _ _ := Rule.of_zero rfl
  add _ _ _ _ u v p := (u p).add (v p)
  weight_zero _ _ := rfl
  weight_add _ _ _ _ _ _ e := False.elim e

/-! ## Estimates -/

structure Session (j : Jar b) : Prop where
  shed : Shelter j.a
  venue : j.a.Venue
  geo : j.Geometry
  sound : (scan j).Sound
  admission : (scan j).Admission

namespace Session

variable (h : Session j)
include h

variable {c : j.a.Cell} {job : Job b.page}

theorem pad_pos : 0 < (scan j).program.pad :=
  lt_of_lt_of_le (by eprice [b.yr.pos]) h.sound.program.pad.1

theorem pad_small : (scan j).program.pad ≤ 0.2*b.d :=
  le_trans h.sound.program.pad.2 (by eprice [b.yr.pos])

theorem center (g : (scan j).Active d c job) : ∃ q, j.Point c d q :=
  let ⟨q, pt, _⟩ := h.geo.seating.center g.lit g.slot.window
  ⟨q, pt⟩

theorem level {q} (pt : j.Point c d q) :
    b.ann.level d.2.2 = (j.a.lensAt c).port q 2 := by
  rw [←pt.screen]
  exact h.shed.shutter_level pt.stalls.2

theorem wing (g : (scan j).Active d c job) {n} (w : (scan j).Wing d c job n) :
    UpTo (j.a.cartDay d.2.2) (j.a.rho c) := by
  obtain ⟨eq, al, node⟩ := w
  obtain ⟨q, pt⟩ := h.center g
  have p := (h.geo.layout.born_node n (eq.symm ▸ g.slot.works) h.pad_pos h.pad_small
    (((h.geo.seating.seated pt).node _ _).mp node)).2.1
  rw [root al] at p
  rw [Atlas.cartDay, h.level pt]
  exact .high (p.high h.pad_pos)

/-- In an early cell, past the strip, there is no way to clear
the E slot using a nontrivial slate. Full crossings can only
happen at a root on the early portion of the calendar; individual
crossings on the tails are fine by pair separation. -/
theorem collision [Wire] (p : Past j.a d.2.2) {y} (ey : (scan j).Entry d c job 0 y)
    (bound : UpTo (j.a.rho c) 0.06) : y = 0 := by
  by_cases r : ∃ r, (scan j).Hit d c job r
  · rcases h.admission.grammar.crossing ey.toActive r with ⟨n, w⟩|⟨r, s, e⟩
    · exact (p ((h.wing ey.toActive w).trans bound)).elim
    · refine Wire.law.cross_zero (r := r) (s := s) ?_ (wire_eq_zero.mp ey.wire)
      rw [← e]; exact fun _ => ey.witness.hit
  · funext r'
    by_contra ne
    exact r ⟨_, ey.witness.hit ne⟩

/-- Thus past the strip, a pure G slot bearing a hard digit is
barred. In fact for pure G we have an iff; useful for stability. -/
theorem key [Wire] (d : PixelSite) (g : G.Head.Score b.page K) :
    (lateGate j).ok d (0, g) ↔ (Past j.a d.2.2 → g.hard = 0) := by
  refine ⟨fun ok p => ?_, fun l p => Rule.of_zero (l p)⟩
  by_cases hd : ∃ c t, Early j d c t
  · obtain ⟨c, t, a⟩ := hd
    obtain ⟨y, ey, hy⟩ := (ok p).owned a
    rw [h.collision p ey a.2, map_zero] at hy
    exact hy
  exact (ok p).outside fun c t i => hd ⟨c, t, i⟩

variable {X Y : KV 4}

omit h in
theorem six (b : Book) : 0.06 < dayMax b :=
  (show (0.06:ℝ) < 2 by norm_num).trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem past (X : KV 4) :
    Past j.a X ↔ ¬ Fuzzy (j.a.depth (K.real 0.06)) (b.ann.level X) := by
  rw [h.shed.before _ (six b), ←UpTo.upper, real_scientific]
  rfl

theorem past_close (n : Price (101*b.d) (Y-X)) :
    Past j.a X ↔ Past j.a Y := by
  rw [h.past, h.past]
  have r := (h.shed.floor_day (six b)).right.cost.low
  have p : High (Shelter.radius b) (Y-X) :=
    n.high (h.shed.radius_bound.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (d_pos b)))
  exact not_congr ⟨fun u => h.shed.lower_width r u p, fun u => h.shed.lower_width r u p.sub_symm⟩

theorem early_near (n : High (100*b.d) (d'-d)) {c t}
    (e : Early j d c t) : Early j d' c t :=
  ⟨(h.admission.sturdy.small e.1.lit n).active.mp e.1, e.2⟩

theorem rule_near (n : High (100*b.d) (d'-d)) {l}
    (u : Rule j d l) : Rule j d' l where
  owned a' :=
    let a := h.early_near n.sub_symm a'
    let ⟨y, ey, v⟩ := u.owned a
    ⟨y, (h.admission.sturdy.small a.1.lit n).entry.mp ey, v⟩
  outside f := u.outside fun _ _ e => f _ _ (h.early_near n e)

theorem tile [Wire] (l) : (lateGate j).Tile (scan j) l where
  toValid := late_valid j
  axis := Iff.rfl
  halo := False.elim
  closed _ _ := False.elim
  plate _ := id
  still _ := id
  band {x y} n a θ θ' k := by
    refine ⟨?_, False.elim⟩
    rw [h.key, h.key]
    exact imp_congr (h.past_close n) Iff.rfl
  fixed := by
    refine ⟨101*b.d, fun {x y} n a θ k => ⟨?_, False.elim⟩⟩
    have p : High (100*b.d) (((a, θ, y) : PixelSite) - (a, θ, x)) := by
      refine ⟨_, mul_lt_mul_of_pos_right (by norm_num) (d_pos b), ?_, ?_, n⟩
      · change Price _ (a-a); rw [sub_self]; exact .zero
      · change Price _ (θ-θ); rw [sub_self]; exact .zero
    exact imp_congr (h.past_close n) ⟨h.rule_near p, h.rule_near p.sub_symm⟩

/-! ## Rails and launches -/

variable {k : Stem j.a}

theorem not_early_of_rho (act : (scan j).Active d c job)
    (bad : ¬ UpTo (j.a.rho c) 0.06) : ∀ c t, ¬ Early j d c t := by
  intro c' t e
  obtain ⟨rfl, _⟩ := h.geo.seating.unique h.sound h.sound act e.1
  exact bad e.2

/-- A stem is lawful if we have a warranty on **cut marked**
leg births that feed hard G. -/
theorem rule_speaks [Wire] (s : (scan j).Speaks d k)
    (pay : k.word.2.hard ≠ 0 → (∃ t, k.job = .cut t) → k.r.part = dims.mark →
      UpTo (j.a.rho k.c) 0.06) :
    Rule j d k.word where
  owned e := by
    obtain ⟨rfl, he⟩ := h.geo.seating.unique h.sound h.sound s.active e.1
    rw [← he]
    exact ⟨_, s.entry, rfl⟩
  outside off := by
    by_contra ne
    obtain ⟨cut, m⟩ := mark_of_hard s.hit.allows ne
    have u := pay ne cut m
    obtain ⟨t, ht⟩ := cut
    exact off k.c t ⟨ht ▸ s.active, u⟩

/-- Nonlocal check. A ride along the stem can get back into the
early dates, where there is no restriction; but then for a
hard stem it witnesses precisely the early cut we need. -/
theorem carry [Wire] (r : Ride (scan j) .wall d d' k)
    (e : (lateGate j).ok d' k.word) :
    (lateGate j).ok d k.word := by
  refine fun _ => h.rule_speaks r.speaks ?_
  intro ne _ _
  by_contra bad
  have past : Past j.a d'.2.2 := by
    have l := UpTo.strict.mpr r.birth
    rw [root r.speaks.hit.allows] at l
    exact fun u => bad (l.trans u)
  exact ne ((e past).outside (h.not_early_of_rho r.child.active bad))

theorem rail [Wire] : (lateGate j).Rail (scan j) .wall Set.univ where
  ride r _ _ _ _ e := ⟨h.carry r e, False.elim, id⟩
  focus := nofun
  quiet := nofun
  global := nofun

/-! ## Editing support -/

theorem cut_rho {t} (act : (scan j).Active d c (.cut t)) :
    UpTo (-0.20) (j.a.rho c) := by
  have hr := h.venue.on_day c
  rw [h.venue.purpose act.slot.works] at hr
  exact .of_le (abs_le.mp hr).1

end Session

namespace UpTo

variable {a : Atlas b} (s : Shelter a)
include s

theorem day (r : ℝ) (l : r < dayMax b) (X : KV 4) :
    Fuzzy (b.ann.level X) (a.depth (K.real r)) ↔ UpTo (K.real r) (a.cartDay X) := by
  rw [s.after r l, UpTo.lower]
  rfl

theorem depth (r : ℝ) (l : r < dayMax b) {y} (u : UpTo (K.real r) y) :
    Fuzzy (a.depth y) (a.depth (K.real r)) := by
  rw [s.after r l, s.date_depth, ←UpTo.lower]
  exact u

end UpTo

/-! ## The baseline gate -/

def cold (b : Book) : Gate b.page where
  ok _ l := l.2.hard = 0
  axis _ := False
  weight _ _ _ := 1
  quiet := ∅

theorem cold_tile (s : Show j) (l) : (cold b).Tile s l where
  zero _ := rfl
  add {d l l'} _ _ _ _ u v := by
    change l.2.hard + l'.2.hard = 0
    change l.2.hard = 0 at u
    change l'.2.hard = 0 at v
    rw [u, v, add_zero]
  weight_zero _ _ := rfl
  weight_add _ _ _ _ _ _ e := False.elim e
  axis := Iff.rfl
  halo := False.elim
  closed _ _ := False.elim
  plate _ := id
  still _ := id
  band _ _ _ _ _ := ⟨Iff.rfl, False.elim⟩
  fixed := ⟨0, fun _ _ _ _ _ _ => ⟨Iff.rfl, False.elim⟩⟩

theorem cold_rail (s : Show j) (t) : (cold b).Rail s t Set.univ where
  ride _ _ _ _ _ w := ⟨w, False.elim, id⟩
  focus _ := rfl
  quiet _ := rfl
  global _ _ _ _ := id

end

open ZoomCalc Place Engine Engine.Aurora Engine.Kiln
open scoped Engine.ArrayFast

section
variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket] {m : Menu} {b : Book}

/-! ## Ticket tests -/

/-- Every occupied seat satisfies the test. -/
def Bearing (test : PixelSite → Engine.Label m → Prop) (y : Packet m) : Prop :=
  ∀ ⦃d l⦄, CartInt l → seat (Function.uncurry y) d l ≠ 0 → test d l

namespace Bearing

variable {s : PixelSite → Engine.Label m → Prop} {y z : Packet m}

theorem zero : Bearing s 0 := by
  intro d l _ n
  exact absurd (congrFun (congrFun seat_zero d) l) n

theorem add (hy : Bearing s y) (hz : Bearing s z) : Bearing s (y+z) := by
  intro d l h n
  change seat (Function.uncurry y + Function.uncurry z) d l ≠ 0 at n
  rw [seat_add, Pi.add_apply, Pi.add_apply] at n
  by_cases e : seat (Function.uncurry y) d l = 0
  · rw [e, zero_add] at n
    exact hz h n
  exact hy h e

theorem sum {ι : Type} {f : ι → Packet m} {u : Finset ι} (h : ∀ i ∈ u, Bearing s (f i)) :
    Bearing s (∑ i ∈ u, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem of_entry
    (h : ∀ i j d l, CartInt l → seat (fun t => y t.1 t.2 i j) d l ≠ 0 → s d l) :
    Bearing s y := by
  intro d l g n
  by_contra no
  apply n
  ext i j : 1
  rw [seat_entry]
  exact not_not.mp fun p => no (h i j d l g p)

theorem entry (hy : Bearing s y) (i j) {d l} (h : CartInt l)
    (n : seat (fun t => y t.1 t.2 i j) d l ≠ 0) : s d l :=
  hy h fun e => n ((seat_entry (Function.uncurry y) d l i j).symm.trans (by rw [e]; rfl))

end Bearing

end

/-! ## Retention -/

section
variable [Zoom] {i : Type} [Finite i]

private theorem basic_scale {m : Axis.Plan i} {y : MP i} (hy : m.Basic y) (t : K) :
    m.Basic (t • y) where
  lifts := (LiftsOn.const t).smul hy.lifts
  periodic x a b h := congrArg (t • ·) (hy.periodic x a b h)
  spectrum k hk z := by
    rw [←algebraMap_smul KC, Clock.mode_smul, Pi.smul_apply, hy.spectrum k hk z, smul_zero]
  face k hk := by
    rw [←algebraMap_smul KC, Clock.mode_smul, Pi.smul_apply]
    intro x hx
    exact (hy.face k hk x hx).mono fun x hx => by
      change (algebraMap K KC) t • Clock.mode y k x = 0
      rw [show Clock.mode y k x = 0 from hx, smul_zero]

variable {d : Dock i} (hd : d.Safe)
include hd

theorem buzz_arc [ArcTheory] {r cost : ℝ}
    (hprice : ∀ y : MP i, d.plan.Basic y → ∀ p, Price p y → Price (p - cost) ((d.buzz .wall).play y))
    {y : K → MP i}
    (hy : ∀ t ∈ delta, d.plan.Basic (y t))
    (hp : ∀ t ∈ delta, Price r (y t)) (a : Arc y) :
    Arc (fun t => (d.buzz .wall).play (y t)) := by
  let L := ((Axis.Kernel.play_linear (hd.buzz .wall).linear).mk' _).restrictScalars K
  intro z
  refine arc_of_linear a (fun t ht => ⟨r, hp t ht⟩) (fun p => ⟨p+cost, ?_⟩)
  intro n t u c ht hu _ h
  have b : d.plan.Basic (y t - ∑ j, c j • y (u j)) :=
    (hy _ ht).sub (Finset.sum_induction _ _ (fun _ _ => Axis.Plan.Basic.add) .zero
      (fun j _ => basic_scale (hy _ (hu _)) (c j)))
  have l := hprice _ b (p+cost)
    (fun w => by simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] using h w) z
  change Price _ (L _ z) at l
  simpa only [add_sub_cancel_right, map_sub, map_sum, map_smul, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply] using! l

theorem buzz_sliced [GraftTheory] [Axis.Theory] {y : MP i}
    (hy : d.plan.Basic y) (s : d.plan.Sliced y) :
    d.plan.Sliced ((d.buzz .wall).play y) := by
  simpa only [Dock.trim, sub_sub_cancel] using s.sub (hd.sliced_trim .wall hy s)

/-- Cutting a retained wave still gives a retained wave. -/
theorem retain_mask [GraftTheory] [ClockTheory] {y y' : MP i} (hy : d.plan.Basic y)
    (hw : d.trim .wall y = 0) (hy' : d.plan.Basic y') (g : K4 → K)
    (h : ∀ k x, Clock.mode y' k x = g x • Clock.mode y k x) :
    d.trim .wall y' = 0 := by
  rw [Dock.trim, sub_eq_zero] at hw ⊢
  have b := hd.basic_buzz .wall hy'
  apply Clock.ext_mode hy'.lifts hy'.periodic b.lifts b.periodic
  intro k hk
  by_cases hrs : k ∈ d.plan.range
  · rw [hd.mode_buzz .wall hy' hk]
    funext x
    rw [hd.local_eq .wall k ⟨hk, hrs⟩ x _ (g x • Clock.mode y k) (h k x)]
    let L := (((hd.buzz .wall).linear k hk).mk' _).restrictScalars K
    have hh := L.map_smul (g x) (Clock.mode y k)
    change d.buzz .wall k _ = g x • d.buzz .wall k _ at hh
    rw [hh, ← hd.mode_buzz .wall hy hk, ← hw]
    exact h k x
  rw [hy'.spectrum k hk hrs, b.spectrum k hk hrs]

end

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket] {b : Book} {m : Menu}

theorem inert_bears [FourierTheory] {t : PixelSite → Engine.Label m → Prop}
    (ok : ∀ d, t d 0) (g : Air → MF) : Bearing t (fun a => inert (g a)) := by
  classical
  intro d l h active
  change fourierCoeffZ (fun _ => g d.1 d.2.2) l ≠ 0 at active
  by_cases e : l = 0
  · subst l
    exact ok d
  rw [fourierCoeffZ_const _ h, ite_eq_right e] at active
  contradiction

def hum (o : Office b) (y : Packet b.page) : Packet b.page :=
  fun a => (o.rig.dock.buzz .wall).play (y a)

/-! We care particularly about pure hard G modes. -/

def spike (l : Engine.Label m) : Prop :=
  l.1 = 0 ∧ l.2.hard ≠ 0

set_option genInjectivity false
set_option genSizeOf false

abbrev tentOf (o : Office b) (t : Gate b.page) :=
  o.tent (scan o.toJar) .warm t

section

variable (o : Office b) (t : Gate b.page)

/-- Restrict the solve by our ticket arithmetic; it only requires checking
the seed seats. We aren't using the gate options for quiet or axial regions. -/
theorem solve_through [VentTheory] [FourierTheory] [BoilerTheory]
    (guard : o.Guarded) (rig : o.rig.Sound)
    (valid : (scan o.toJar).Valid)
    (tile : t.Tile (scan o.toJar) .full) (axis : ∀ d, ¬ t.axis d) (quiet : t.quiet = ∅)
    (r) (rail : t.Rail (scan o.toJar) r Set.univ)
    (k) (hk : (o.hearth age).Paid (o.rig.furnace r) .full k)
    (seed : Bearing t.ok k.2) :
    Bearing t.ok (o.rig.solve r .full k).y ∧ Bearing t.ok (o.rig.solve r .full k).F := by
  have bridge {y} (h : (o.hearth age).Has y) (a : Bearing t.ok y) :
      (tentOf o t).Has y := by
    intro i j
    refine ⟨h i j, fun l n => a.entry i j l n, fun _ ax => (axis _ ax).elim, ?_⟩
    rw [quiet]
    exact fun x => x.elim
  have lift {y} (h : (tentOf o t).Has y) : Bearing t.ok y :=
    .of_entry fun i j _ _ => (h i j).2.ok
  have lit := rig.lit ((guard.corner valid Season.warm_valid tile).place (fun _ => nofun) rail)
  have paid : (tentOf o t).Paid (o.rig.furnace r) .full k :=
    ⟨⟨bridge hk.metric.1 (inert_bears tile.zero _), hk.metric.2⟩,
     ⟨bridge hk.wave.has seed, hk.wave.mean, hk.wave.sliced⟩, hk.price⟩
  have l := (lit.ticket paid).graded
  exact ⟨lift l.y.has, lift l.F⟩

end

/-- Seats and modes. -/
structure Bedrock (o : Office b) : Prop where
  session : Session o.toJar
  valid : (scan o.toJar).Valid
  hot : o.Hot
  guard : o.Guarded
  tour : o.Tour
  soft {X h} : o.soft X h →
    b.dial.Admit b.ann 810 X ∧ Fuzzy (shutter_floor b) (b.ann.level X)
  held {k} : o.plan.Has k → Assay.Held o.rig.dock .wall k → spike (eh k, gh k)

namespace Bedrock

variable {o : Office b} (h : Bedrock o)
include h

theorem sound : o.rig.Sound := h.hot.sound

theorem safe : o.rig.dock.Safe := h.sound.safe

theorem place (r : Ret) :
    o.rig.Place .full o.ether (o.hearth age).space r :=
  h.hot.place h.valid Season.warm_valid (fun _ => nofun)

theorem lit [VentTheory] (r : Ret) :
    (o.hearth age).Lit (o.rig.furnace r) .full :=
  h.sound.lit (h.place r)

variable {y : Packet b.page}

section
omit h

theorem has_matrix (hy : (o.hearth age).Has y) :
    (scan o.toJar).canvas.HasMatrix (Function.uncurry y) :=
  fun i j => (hy i j).1

variable [FourierTheory]

theorem occupied (hy : (o.hearth age).Has y) {a z}
    (hn : y a z ≠ 0) :
    ∃ l, CartInt l ∧ seat (Function.uncurry y) (a, chi z.1, z.2) l ≠ 0 := by
  by_contra! n
  apply hn
  change Function.uncurry y (a, z) = 0
  rw [← (has_matrix hy).regular.print_seat, printFilm_slots]
  erw [synthZ_congr (g := 0) n]
  exact synthZ_zero _

theorem booked [IntegrationTheory] {t : PixelSite → Engine.Label b.page → Prop}
    (hy : (o.hearth age).Has y) (hs : Bearing t y) {a k x} (hk : CartInt k)
    (n : Clock.mode (y a) k x ≠ 0) :
    ∃ θ, t (a, θ, x) (eh k, gh k) := by
  obtain ⟨i, j, _⟩ := cartInt_decode.mp hk
  obtain ⟨θ, ne⟩ := exists_seat_of_mode (has_matrix hy).regular.width.lifts n
  exact ⟨θ, hs (cartInt_prod.mpr ⟨i, j⟩) ne⟩

end

section
variable [VentTheory]

theorem basic [Axis.Theory] (hy : (o.hearth age).Wave y) (a) : o.plan.Basic (y a) := by
  have b := ((h.lit .wall).fine hy.has a).fineM_basic
  rwa [Clock.osc_of_mean_zero (hy.mean a)] at b

/-! ## Transport through retention -/

open Rotate

section
variable [Axis.Theory]

theorem hum_moving (hy : (o.hearth age).Wave y) (m : b.Moving y) :
    b.Moving (hum o y) := by
  intro a a' φ d θ θ' e
  have r := (h.tour.turns (φ := ⟨φ, false⟩) d.axial).buzz .wall (h := 0)
    (h.basic hy a) (h.basic hy a') (fun _ _ t => m d (t.trans (add_zero _)).symm)
  exact r (e.symm.trans (add_zero _).symm)

theorem hum_real (hy : (o.hearth age).Wave y)
    (m : ∀ a z i j, star (y a z i j) = y a z i j) (a z i j) :
    star (hum o y a z i j) = hum o y a z i j := by
  have b : ProfileMatch .real Set.univ (Shift 0) (y a) (y a) := by
    intro θ θ' t X _
    rw [Map.iso_real, Iso.pos_ident, Map.mat_real, t.trans (add_zero _)]
    exact Matrix.ext fun _ _ => (m ..).symm
  have t := (h.tour.turns (φ := .real) ⟨0, 0, Iso.az_zero.symm⟩).buzz .wall
    (h.basic hy a) (h.basic hy a) b (add_zero z.1).symm (Set.mem_univ z.2)
  rw [Map.iso_real, Iso.pos_ident, Map.mat_real] at t
  exact congrArg (fun t : KM => t i j) t.symm

end

theorem hum_wave [GraftTheory] [Axis.Theory] (hy : (o.hearth age).Wave y) :
    (o.hearth age).Wave (hum o y) where
  has := by
    have hb := h.hot.buzz h.valid Season.warm_valid .wall hy.has
    change (o.space (scan o.toJar) .warm).Matrix
      (fun z => (o.rig.dock.buzz .wall).play (Clock.osc (y z.1)) z.2) at hb
    simp only [Clock.osc_of_mean_zero (hy.mean _)] at hb
    exact hb
  mean a := by
    rw [←Clock.mode_DC]
    exact (h.safe.basic_buzz .wall (h.basic hy a)).spectrum _ .zero h.safe.dc
  sliced a := buzz_sliced h.safe (h.basic hy a) (hy.sliced a)

/-- Wall buzzing has *seat* support, not just full-mode support. -/
theorem hum_bearing [GraftTheory] [Axis.Theory] [FourierTheory] [IntegrationTheory]
    (hy : (o.hearth age).Wave y) :
    Bearing (fun _ => spike) (hum o y) := by
  rintro ⟨a, θ, x⟩ l hl n
  by_contra bad
  apply n
  have reg := (has_matrix (h.hum_wave hy).has).regular
  refine (seat_zero_iff reg.width.lifts reg.loop l).mpr (fun η i => ?_) θ
  let k := enc l.1 l.2 η
  have hk : CartInt k := cartInt_enc.mpr
    ⟨(cartInt_prod.mp hl).1, (cartInt_prod.mp hl).2, i⟩
  by_cases hs : k ∈ o.plan.range
  · refine congrFun (Assay.mode_buzz_zero h.safe (h.basic hy a) hk ?_) _
    intro held
    exact bad (by simpa only [k, eh_enc, gh_enc] using h.held ⟨hk, hs⟩ held)
  exact congrFun ((h.basic (h.hum_wave hy) a).spectrum _ hk hs) _

theorem hum_cold [Axis.Theory] [FourierTheory] [IntegrationTheory] [GraftTheory] [ClockTheory]
    (hy : (o.hearth age).Wave y) (hs : Bearing (cold b).ok y) : hum o y = 0 := by
  funext a
  exact Assay.buzz_zero h.safe (h.basic hy a) fun k hk held =>
    funext fun _ => by
      by_contra n
      obtain ⟨_, z⟩ := booked hy.has hs hk.int n
      exact (h.held hk held).2 z

theorem hum_support [GraftTheory] [Axis.Theory] [FourierTheory] [IntegrationTheory]
    (hy : (o.hearth age).Wave y) {a z} (n : hum o y a z ≠ 0) :
    b.dial.Admit b.ann 810 z.2 ∧ Fuzzy (shutter_floor b) (b.ann.level z.2) := by
  have ha := (h.hum_wave hy).has
  obtain ⟨l, hl, v⟩ := occupied ha n
  have sp := (h.hum_bearing hy hl v).2
  have : ∃ u, l.2 u ≠ 0 := by
    by_contra! bad
    have e : l.2 = 0 := funext bad
    rw [e] at sp
    exact sp rfl
  obtain ⟨u, nu⟩ := this
  exact h.soft (((has_matrix ha).carries hl v).light.soft u nu)

section
variable [Axis.Theory] [GraftTheory]

theorem hum_price (hy : (o.hearth age).Wave y) {p : ℝ} (hp : Price p y) :
    Price (p - o.oracle.w) (hum o y) :=
  fun a => (Assay.price_buzz h.safe h.sound.solid (h.basic hy a) (hp a) .wall).mono
    (sub_le_sub_left h.sound.cost _)

theorem hum_arc [ArcTheory] {p : ℝ} {y : K → Packet b.page}
    (hy : ∀ t ∈ delta, (o.hearth age).Wave (y t))
    (hp : ∀ t ∈ delta, Price p (y t)) (ha : Arc y) :
    Arc (fun t => hum o (y t)) :=
  fun a => buzz_arc h.safe
    (fun _ hb _ u => Assay.price_buzz h.safe h.sound.solid hb u .wall)
    (fun t ht => h.basic (hy t ht) a) (fun t ht => hp t ht a) (ha a)

omit [VentTheory] [Axis.Theory] [GraftTheory] in
theorem hum_sub (y z : Packet b.page) : hum o (y-z) = hum o y - hum o z :=
  funext fun _ => (Axis.Kernel.play_linear (h.safe.buzz _).linear).map_sub _ _

end

section
variable [FourierTheory] [BoilerTheory] [IntegrationTheory]

/-- The cold solve cannot source pure hard modes. -/
theorem cold_solve [Axis.Theory] [GraftTheory] [ClockTheory] {k : Fuel (Fin (G.dim b.page))}
    (hp : (o.hearth age).Paid (o.rig.furnace .full) .full k)
    (bears : Bearing (cold b).ok k.2) :
    let r := o.rig.solve .full .full k
    hum o r.y = 0 ∧ ∀ g, CartInt g → g.hard ≠ 0 → ∀ a, Clock.mode (r.F a) (enc 0 g 0) = 0 := by
  obtain ⟨u, v⟩ := solve_through o (cold b)
    h.guard h.sound h.valid (cold_tile ..) (fun _ => id) rfl .full (cold_rail ..) k hp bears
  have r := ((h.lit _).ticket hp).graded
  refine ⟨h.hum_cold r.y u, fun g i ne a => funext fun _ => ?_⟩
  by_contra n
  obtain ⟨_, z⟩ := booked r.F v (cartInt_enc.mpr ⟨.zero, i, .zero⟩) n
  rw [gh_enc] at z
  exact ne z

/-- After the wipe the ban on pure hard modes holds past the strip. -/
theorem late_solve [Wire] {k : Fuel (Fin (G.dim b.page))}
    (hp : (o.hearth age).Paid (o.rig.furnace .wall) .full k)
    (bears : Bearing (lateGate o.toJar).ok k.2)
    (g) (i : CartInt g) (ne : g.hard ≠ 0) (a) {X} (p : Past o.a X) :
    Clock.mode ((o.rig.solve .wall .full k).F a) (enc 0 g 0) X = 0 := by
  obtain ⟨_, v⟩ := solve_through o (lateGate o.toJar)
    h.guard h.sound h.valid (h.session.tile _) (fun _ => id) rfl .wall h.session.rail k hp bears
  by_contra n
  obtain ⟨_, z⟩ := booked ((h.lit _).ticket hp).graded.F v (cartInt_enc.mpr ⟨.zero, i, .zero⟩) n
  rw [eh_enc, gh_enc] at z
  exact ne ((h.session.key ..).mp z p)

end
end

end Bedrock

/-! ## Feeding it -/

/-- Transactions for the transition. -/
structure Timely (o : Office b) (F : Stove o.a) : Prop extends Fire o F where
  early {k} : F none dims.mark k ≠ 0 → central (o.a.rho k.c)

/-- Credentials for seed placement. -/
structure Tapes (o : Office b) : Prop extends Bedrock o where
  voice {F} : (scan o.toJar).Contract F → ∀ ⦃d l⦄, CartInt l →
    seat (Function.uncurry (o.seed F)) d l ≠ 0 →
      ∃ k, (scan o.toJar).Speaks d k ∧ k.word = l ∧ F k ≠ 0

namespace Tapes

variable {o : Office b} (h : Tapes o)
include h

theorem place {t : PixelSite → Engine.Label b.page → Prop} {F}
    (g : (scan o.toJar).Contract F)
    (pay : ∀ d k, (scan o.toJar).Speaks d k → F k ≠ 0 → t d k.word) :
    Bearing t (o.seed F) := by
  intro d l i n
  obtain ⟨k, s, rfl, v⟩ := h.voice g i n
  exact pay d k s v

variable {F : Stove o.a}

omit h [Socket] in
private theorem issued (f : Fire o F) {d i k} (v : F d i k ≠ 0) :
    k.r.part = i ∧ ((∃ t, k.job = .cut t) → d = none) := by
  cases d with
  | none =>
    obtain ⟨⟨t, u, e⟩, _⟩ := f.cut v
    exact ⟨by rw [e]; exact dims.part_hit .., fun _ => rfl⟩
  | some d =>
    obtain ⟨⟨p, e⟩, _⟩ := f.star d v
    refine ⟨by rw [e]; exact dims.part_hit (moon d p).edge i, ?_⟩
    rintro ⟨_, job⟩
    rw [Stem.job, e] at job
    contradiction

theorem active [Wire] (f : Timely o F) :
    Bearing (lateGate o.toJar).ok (pile o F) := by
  refine .sum fun d _ => .sum fun i _ => h.place (f.good d i) ?_
  intro x k s v _
  refine h.session.rule_speaks s (fun _ cut mark => ?_)
  obtain ⟨rfl, stage⟩ := issued f.toFire v
  obtain rfl := stage cut
  rw [mark] at v
  exact (f.early v).2

theorem cold [Wire] (f : Fire o F) (off : F none dims.mark = 0) :
    Bearing (cold b).ok (pile o F) := by
  refine .sum fun d _ => .sum fun i _ => h.place (f.good d i) ?_
  intro x k s v
  by_contra ne
  obtain ⟨cut, mark⟩ := mark_of_hard s.hit.allows ne
  obtain ⟨rfl, stage⟩ := issued f v
  obtain rfl := stage cut
  rw [mark, off] at v
  exact v rfl

end Tapes

/-! ## Strip apertures -/

abbrev spanLot (a : Atlas b) (r : ℝ) := aperture a r (Age.α b 0.5)
abbrev entryLot (a : Atlas b) := spanLot a (-0.26)
abbrev chopLot (a : Atlas b) := spanLot a (-0.06)

omit [E.Size] [Socket] in
theorem Session.chop_entry {j : Jar b} (h : Session j) :
    chopLot j.a ⊆ entryLot j.a :=
  fun _ u => ⟨u.1,
    u.2.1.trans_right (h.shed.depth_anti.antitone (K.real_strictMono.monotone (by norm_num))),
    u.2.2⟩

omit [E.Size] [Socket] in
private theorem covered {j : Jar b} (h : Session j) {X} {r : ℝ}
    (adm : b.dial.Admit b.ann 790 X)
    (date : UpTo (K.real r) (j.a.cartDay X)) (l : r < 0)
    (pos : 0 < b.ann.level X) : X ∈ spanLot j.a r := by
  refine ⟨.of_le (neg_nonpos.mpr (mul_nonneg (by norm_num)
    b.yr.nextScale.Hdiam_pos.le) |>.trans pos.le), ?_, ?_⟩
  · exact (UpTo.day h.shed _ (l.trans (lt_trans (by norm_num) (Session.six b))) _).mpr date
  · refine Dial.Admit.mono adm (mon_pos _).le ?_
    have hi := (Age.α_strict b).antitone (show (0:ℝ) ≤ 0.5 by norm_num)
    apply le_trans (K.real_strictMono.monotone hi)
    norm_num [Age.α]
    rw [map_ofNat]
    norm_num

theorem Bedrock.hum_chop [VentTheory] [GraftTheory] [Axis.Theory] [FourierTheory] [IntegrationTheory]
    {o : Office b} (h : Bedrock o) {y} (hy : (o.hearth age).Wave y)
    {a z} (n : hum o y a z ≠ 0) (l : UpTo (-0.06) (o.a.cartDay z.2)) : z.2 ∈ chopLot o.a := by
  have supp := h.hum_support hy n
  refine covered h.session (Dial.Admit.mono supp.1 (mon_pos _).le (by norm_num))
    ?_ (by norm_num) (supp.2.pos (shutter_gap b).left.pos)
  simpa only [map_neg, real_scientific] using l

omit [E.Size] [Socket] in
theorem Session.cut_cover {j : Jar b} (h : Session j)
    {d k} (s : (scan j).Speaks d k) {t} (cut : k.job = .cut t) :
    d.2.2 ∈ entryLot j.a ∧ (central (j.a.rho k.c) → d.2.2 ∈ chopLot j.a) := by
  have act := s.active
  rw [cut] at act
  have hr := h.cut_rho act
  have ap : b.dial.Ap b.ann (K.real (Age.α b 0.5)) (j.a.y k.c) :=
    Age.Ap.inner (Dial.Ap.mono act.slot.booked (mon_pos _).le (by norm_num)) (by norm_num)
  refine ⟨hit_aperture h.shed h.geo h.sound s.active s.hit ?_ ap,
    fun u => hit_aperture h.shed h.geo h.sound s.active s.hit ?_ ap⟩ <;>
    rw [root s.hit.allows] <;>
    refine UpTo.depth h.shed _ (lt_trans (by norm_num) (Session.six b)) ?_ <;>
    rw [map_neg, real_scientific]
  · exact (UpTo.of_le (by norm_num)).trans hr
  · exact u.1

/-! ## Freshness of optical cohorts -/

/-- No occupied fresh seats: singles are dated zero. -/
abbrev ClearDay (y : Packet m) :=
  Bearing (fun _ l => l.1.Single → l.1.point.node.date.val = 0) y

theorem Bearing.clear [Wire] {y : Packet m} (h : Bearing (fun _ => spike) y) :
    ClearDay y := by
  intro d l i n s
  rw [(h i n).1] at s
  exact (Wire.law.single_ne s rfl).elim

theorem Tapes.clear [Wire] {o : Office b} (h : Tapes o) {F}
    (g : (scan o.toJar).Contract F) (time : ∀ k, F k ≠ 0 → k.r.node.date.val = 0) :
    ClearDay (o.seed F) := by
  refine h.place g ?_
  intro d k _ n single
  have c : k.page.In {k.r, k.r} := by
    intro r n
    exact Or.inl (of_not_not fun e => n (by rw [Stem.page, Ray.put_apply, ite_eq_right e]))
  have r := (Wire.law.cross_single c rfl single).1
  have e : k.word.1.point = k.r := r.elim id id
  rw [e]
  exact time k n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre
