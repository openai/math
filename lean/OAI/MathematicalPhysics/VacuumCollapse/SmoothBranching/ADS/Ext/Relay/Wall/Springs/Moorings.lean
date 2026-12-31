module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetSlipway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs.Soundings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Tariff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Kettle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Moorings

Paths in and out of wall sleeves. Also, the polar chamber tests.

* `Fleet.pass`: overlapping pens.
* `Fleet.colony`: renewal routes.
* `Sound`: readings in a polar trench.
* `Fleet.sparks`: dawn routes.
* `Fleet.unloads`: path contribution.
* `Sound.hall`: a radial pier.
* `Fleet.hail`: polar and chamber tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Kettle KSolve KArith

section

open ZoomCalc Set

/-! ## Gates

Our plan: one gate per wing, which also serves the entire slot
in that hemisphere. Throughout a ruling it stays wide open.
-/

variable [Zoom]

def gate (e : Bool) (x : K4) := unflip e (x 3)

theorem gate_sep {e i : Bool} {x : K4}
    (h : 1 ≤ gate e x) (k : 0 < gate i x) : e = i := by
  unfold gate unflip at *
  cases e <;> cases i
  · rfl
  · change 1 ≤ x 3 at h
    change 0 < -x 3 at k
    exact (by karith [h, k] : False).elim
  · change 1 ≤ -x 3 at h
    change 0 < x 3 at k
    exact (by karith [h, k] : False).elim
  · rfl

theorem gate_abs (e : Bool) (x : K4) : gate e x ≤ |x 3| := by
  cases e
  · exact le_abs_self _
  · exact neg_le_abs _

open Silo Zinc Roads
open Room (Pin)

variable [Request] [Design] [Forecast] [Block]
variable {b : Brochure}

def echo (b : Brochure) (x y : Pin) :=
  ∃ t, AxK.shiftT t x.2 = y.2 ∧ Wallet.Tick b x.1 y.1 t

omit [Block] in
theorem gate_durable (e) {a : ℝ} (ha : 0 ≤ a) :
    Jetty.Durable (echo b) a (fun x => gate e x.2) where
  lifts := by
    have base : Lifts (fun x : Pin => x.2 3) := LiftsOn.id.snd.apply 3
    cases e
    · exact base
    · exact base.neg
  fixed := by
    rintro x y ⟨t, p, _⟩
    rw [← p]
    rfl
  stable := by
    intro k x y _ d in_
    have c : High 0 (y.2 3 - x.2 3) := ((mem_disc.mp d).mono ha).snd.apply 3
    have g : High 0 (gate e y.2 - gate e x.2) := by
      unfold gate unflip
      split
      · rw [neg_sub_neg]
        exact c.sub_symm
      · exact c
    kettle [g, in_]

variable [Grain] [Factory] {w : Copy} {e : Bool} {z : Param K} {x : K4} {v : K}

/-! ## Sailing along a ruling -/

abbrev shore : Set K := Icc (-1.13) 1.13

omit [Request] [Design] [Forecast] [Block] [Grain] [Factory] in
theorem ends : (-1.13 : K) ∈ shore ∧ (1.13 : K) ∈ shore := by
  have s : (-1.13 : K) ≤ 1.13 := by karith
  exact ⟨⟨le_rfl, s⟩, s, le_rfl⟩

def sail (b : Brochure) (w : Copy) (e : Bool) (v : K) (z : Param K) (t : K) : K4 :=
  Factory.studio.place b w e v (z.1, t)

namespace Post

variable (q : Post b w e z (v, x))
include q

theorem start : sail b w e v z z.2 = x := q.place

theorem along {t} (ht : t ∈ shore) :
    Post b w e (z.1, t) (v, sail b w e v z t) :=
  ⟨⟨q.sight.1, (abs_le.mpr ht).trans (by karith)⟩, rfl⟩

theorem open_gate (i : Locker b) : 1 ≤ gate e x :=
  (q.site i).hemisphere

theorem cruise [ArcTheory] [GenericAPI.SizeTheory] [IntegrationTheory] (i : Locker b) :
    Jetty.Cruise b.hall.h (sail b w e v z) (-1.13) 1.13 :=
  (i.air w e v).cruise i.short fun _ ht =>
    let now := q.along ht
    ⟨now.band, (now.open_gate i).trans (gate_abs ..), (i.speed now.sheet now.place).1⟩

end Post

variable [PiecerAll] {f : Aiming}

theorem Canvas.durable (i : Canvas f b) (t : Thread b) (w) :
    Jetty.Durable (echo b) (b.slip.x * c 100) (score b w) where
  lifts := t.lifts w
  fixed := by
    rintro ⟨v, x⟩ ⟨v', y⟩ ⟨s, p, d⟩
    change AxK.shiftT s x = y at p
    subst y
    exact t.echo d w x
  stable _ m in_ := by
    kettle [i.soft w ((mem_disc.mp m).price.mono i.fee), in_]

structure Watch (f : Aiming) (b : Brochure) (v : K) (U : Set K4) : Prop
    extends Canvas f b where
  late {w : Copy} {e : Bool} {z : Param K} {x : K4} : Post b w e z (v, x) → 1.13 ≤ |z.2| → x ∈ U
  hinge : Hinge f b

namespace Watch

variable {U : Set K4} (i : Watch f b v U)
include i

theorem short_time (q : Post b w e z (v, x)) (live : x ∉ U) :
    |z.2| ≤ 1.13 :=
  le_of_not_gt fun lt => live (i.late q lt.le)

/-! ### Crossing

When traveling along a wall ruling, we have to watch a
score of the other copy. At common levels in the range
`[0, 2]`, we can recognize positions on both charts. We
get rise in the other score; it's crucial that the direction
to get this rise can be picked *in advance*.
-/

private theorem shallow (q : Post b w e z (v, x)) (live : x ∉ U)
    (level : score b w (v, x) ∈ Icc 0 2) :
    |depth w (z.1 1)| ≤ b.hall.d ^ s 239 := by
  rw [i.read q (i.short_time q live)] at level
  have lo := of_le_tape i.pos_width (by karith) level.1
  have hi := of_tape_le i.pos_width (by karith) level.2
  have bd := i.skinny.trans (show b.hall.d ^ s 272 ≤ b.hall.d ^ s 239 by
    ksolve (dial := i.dial) [])
  exact abs_le.mpr ⟨by karith [lo, bd, i.pos_width], by karith [hi, bd, i.pos_width]⟩

private theorem select (g : |depth w (z.1 1)| ≤ b.hall.d ^ s 239) :
    ∃ l, edge (z.1 1) l :=
  edge_of ((abs_le.mp g).2.trans (by ksolve (dial := i.dial) [i.sand]))

section

variable [ArcTheory] {w' : Copy}

private theorem crossing (ne : w ≠ w') (q : Post b w e z (v, x)) (live : x ∉ U)
    {l : Bool} (side : edge (z.1 1) l)
    (g : |depth w (z.1 1)| ≤ b.hall.d ^ s 239) (other : score b w' (v, x) ∈ Icc 0 2) :
    ∃ d, HasDifZ (fun t => score b w' (v, sail b w e v z t)) z.2 1 d ∧
      0 < dir w l * d := by
  obtain ⟨e', z', q'⟩ := i.awake (lt_of_lt_of_le (by karith) other.1)
  have g' := i.shallow q' live other
  obtain ⟨j, jedge⟩ := i.select g'
  rw [← i.gauge q side] at g
  rw [← i.gauge q' jedge] at g'
  have cross := (i.hinge ne q.sight q.place g q'.sight q'.place g').2

  let path (t : K) := (v, sail b w e v z t)
  have at_z : path z.2 = (v, x) := Prod.ext rfl q.start
  have base := (i.air w e v).hol q.band
  have hr : HolAt path z.2 :=
    (HolAt.const v).pair (base.comp (f := fun t => (z.1, t)) ((HolAt.const z.1).pair .id))
  have label := (HasDifZ.const z.1).pair (HasDifZ.id (x := z.2) (v := dir w l))
  have dpos := label.comp (g := Factory.studio.place b w e v) base
  have dp := (HasDifZ.const v).pair dpos
  change HasDifZ path z.2 (dir w l) (0, vec b w e v z (0, dir w l)) at dp
  let read (t : K) := probe f b w' j (path t)
  have probe_h := i.probe_hol w' j (path z.2)
  have hol : HolAt read z.2 := probe_h.comp hr
  have pos : 0 < difZ read z.2 (dir w l) := by
    rw [show difZ read z.2 _ = _ from (dp.comp probe_h).difZ, at_z]
    exact cross
  rw [hol.difZ_eq_smul] at pos

  have clip := i.germ q' (i.short_time q' live) jedge
  rw [← at_z] at clip other
  have germ : (fun t => score b w' (v, sail b w e v z t)) =ᶠ[nhdsZ z.2]
      fun t => tape (width b) (read t) := hr.contAtZ.tendsto.eventually clip
  refine ⟨_, tape_dif germ other hol (hol.hasDifZ 1), ?_⟩
  rw [← mul_div_assoc]
  exact div_pos pos i.pos_width

theorem inclines (ne : w ≠ w') (q : Post b w e z (v, x)) (live : x ∉ U)
    (level : score b w (v, x) ∈ Icc 0 2) :
    let k := score b w (v, x)
    let yes (t) := sail b w e v z t ∉ U
    let g (t) := score b w' (v, sail b w e v z t)
    Jetty.Inclines yes g k z.2 (-1.13) ∨ Jetty.Inclines yes g k z.2 1.13 := by
  intro k yes g
  have xt := abs_le.mp (i.short_time q live)
  have shallow := i.shallow q live level
  obtain ⟨l, side⟩ := i.select shallow
  have turn (t : K) (ht : t ∈ shore) (ok : yes t) (contact : g t = k) :
      ∃ d, HasDifZ g t 1 d ∧ 0 < dir w l * d := by
    have score : g t ∈ Icc 0 2 := by rw [contact]; exact level
    exact i.crossing ne (q.along ht) ok side shallow score
  rcases le_total (dir w l) 0 with sign|sign
  · left
    intro t ht ok eq u hu une
    rw [← eq]
    obtain ⟨d, dif, pos⟩ := turn t (uIcc_subset_Icc xt ends.1 ht) ok eq
    have neg : d < 0 := lt_of_not_ge fun a => by karith [sign*a, pos]
    rw [uIcc_of_ge xt.1] at ht
    rw [uIcc_of_ge ht.1] at hu
    exact Jetty.rises_left dif neg (hu.2.lt_of_ne une)
  · right
    intro t ht ok eq u hu une
    rw [← eq]
    obtain ⟨d, dif, pos⟩ := turn t (uIcc_subset_Icc xt ends.2 ht) ok eq
    rw [uIcc_of_le xt.2] at ht
    rw [uIcc_of_le ht.2] at hu
    exact Jetty.rises_right dif (pos_of_mul_pos_right pos sign) (hu.1.lt_of_ne (Ne.symm une))

end

/-! ### Cover by pens -/

private theorem same {y : K4} {z' : Param K}
    (q : Post b w e z (v, x)) (live : x ∉ U)
    (p : Post b w e z' (v, y)) (still : y ∉ U) (ang : z.1 1 = z'.1 1) :
    score b w (v, x) = score b w (v, y) := by
  rw [i.read q (i.short_time q live), i.read p (i.short_time p still), ang]

/-- On the given ruling every relevant part of the canvas remains deep while live. -/
theorem through (live : x ∉ U) (high : 0 ≤ score b w (v, x)) (ok : 0 < gate e x) :
    Jetty.Span (Factory.studio.half b w e v).wing
      {y | y ∉ U → min 2 (score b w (v, x)) ≤ score b w (v, y)} x := by
  obtain ⟨j, z, q⟩ := i.awake (lt_of_lt_of_le (by karith) high)
  obtain rfl := gate_sep (q.open_gate i.toLocker) ok
  let r := Factory.studio.rig b w j
  let half := Factory.studio.half b w j v
  let a := r.encode z
  have cin := (i.arm w j).cinch v
  have zone : r.Zone 50 1.13 z := by
    have d := i.depth_ge q (by karith) high
    rw [add_zero] at d
    exact Locker.clear_iff.mp ⟨d, i.short_time q live⟩
  have shine : half.shine a.1 = 1 :=
    cin.shine_eq (cin.ok.inside_mono zone.angle (by karith))
  have canvas := cin.canvas_at (cin.ok.zone_mono zone (by karith) (by karith))
  refine ⟨a, (cin.pos q.sheet).trans q.place,
    (le_trans (by karith) shine.ge), (le_trans (by karith) canvas.ge), ?_⟩
  intro t bright still
  have clear := cin.canvas_clear (b := (a.1, t)) (lt_of_lt_of_le (by karith) bright)
  have p := i.decode (v := v) (cin.ok.zone_mono clear le_rfl (by karith)) (by karith)
  exact (min_le_right ..).trans (i.same q live p still rfl).le

end Watch

omit [Zoom] in
theorem pick (act : Factory.studio.cast) {n} (hn : n ∈ (Piecer.piece .wall).slots) :
    ∃ w : Copy, n = w.slot := by
  rw [act.slots] at hn
  exact ⟨_, (Copy.slot_ofSlot hn).symm⟩

omit [Zoom] in
theorem uses (act : Factory.studio.cast) (w : Copy) (e) :
    Jetty.uses .wall w.slot (w.color, e) := by
  refine ⟨?_, ?_⟩
  · unfold Jetty.adm
    rw [act.colors]
    exact w.color_mem
  · change (Piecer.piece .wall).slot w.color e = _
    rw [act.slot, w.ofColor_color]

theorem pen (act : Factory.studio.cast) (b : Brochure) (p) (v) :
    Jetty.pen b .wall p v = (Factory.studio.half b (.ofColor p.1) p.2 v).wing :=
  congrArg Half.wing (half act ..)

namespace Watch

private def apron (b : Brochure) (v : K) (n : ℕ) :=
  ((Piecer.piece .wall).sleeveK b.print (b.ledger v) n).apron

variable {U : Set K4} (i : Watch f b v U)
include i

private theorem apron_eq (w : Copy) :
    apron b v w.slot = fun x => score b w (v, x) :=
  funext fun x => i.hem w (v, x)

private theorem visa [ArcTheory] [GenericAPI.SizeTheory] [IntegrationTheory]
    (act : Factory.studio.cast) :
    Jetty.Visa b.hall.h (Piecer.piece .wall).slots (Jetty.uses .wall) U
      (fun n => ((Piecer.piece .wall).sleeveK b.print (b.ledger v) n).val false)
      (apron b v) (fun p => gate p.2) (fun p => Jetty.Span (Jetty.pen b .wall p v)) := by
  constructor
  · intro n x hn _ _
    obtain ⟨w, rfl⟩ := pick act hn
    exact ⟨_, hn, by rw [i.apron_eq]; exact min_le_right _ (score b w (v, x))⟩
  · intro n x hn _ high
    obtain ⟨w, rfl⟩ := pick act hn
    rw [i.apron_eq] at high
    obtain ⟨_, _, p⟩ := i.awake (lt_of_lt_of_le (by karith) high)
    exact ⟨_, uses act w _, p.open_gate i.toLocker⟩
  · intro n x p _ link live high ok
    have slot := link.2
    rw [act.slot] at slot
    subst n
    rw [i.apron_eq] at high ⊢
    rw [pen act]
    exact i.through live high ok
  · intro n x hn live high
    obtain ⟨w, rfl⟩ := pick act hn
    rw [i.apron_eq] at high ⊢
    obtain ⟨e, z, q⟩ := i.awake (lt_of_lt_of_le (by karith) high)
    refine ⟨_, _, _, _, abs_le.mp (i.short_time q live), q.start, q.cruise i.toLocker,
      i.late (q.along ends.1) ?_, i.late (q.along ends.2) ?_, ?_, ?_⟩
    · exact (le_abs_self _).trans_eq (abs_neg _).symm
    · exact le_abs_self _
    · intro t ht still
      have p := q.along ht
      refine ⟨(min_le_right ..).trans (i.same q live p still rfl).le, ?_⟩
      intro _ _ ok
      rw [← gate_sep (q.open_gate i.toLocker) ok]
      exact (min_le_left ..).trans (p.open_gate i.toLocker)
    · intro max _ k hk gt _
      obtain ⟨u, rfl⟩ := pick act hk
      have ne : w ≠ u := by rintro rfl; exact (lt_irrefl _ gt)
      rw [i.apron_eq]
      exact i.inclines ne q live ⟨high, max⟩

end Watch

variable [Peaks] [Iron] {m : Coupon}

/-- The overlap contribution. -/
theorem Fleet.pass [ArcTheory] [GenericAPI.SizeTheory] [IntegrationTheory] [Loom]
    (r : Fleet f m) (i : Canvas f m.y) (t : Thread m.y)
    (gold : Gold m) : Jetty.pass m.y .wall := by
  have watch (v : K) : Watch f m.y v {x | Gulf.Salvage m.y 7 10 v x} := by
    refine ⟨i, ?_, r.hinge false⟩
    intro w e z x q late
    obtain ⟨X, role, valid, high⟩ := r.landing (d := false) q late false false
    have rank : X.rank ≤ 7 := by rw [Token.rank, role]; exact (by decide : (6:ℤ) ≤ 7)
    have save : 19 ≤ Gulf.score m.y 7 v x :=
      le_trans (b := cost m 7 false false (v, x)) (
        le_through_iff.mpr ⟨by karith, .inr ⟨X, valid, rank, high⟩⟩)
        (gold.through 7 false (v, x)).ge
    left
    kettle [save]
  refine ⟨?_, fun p x => gate p.2 x.2, fun _ _ => gate_durable _ i.cash,
    fun v => (watch v).visa r.cast⟩
  intro n hn
  obtain ⟨w, rfl⟩ := pick r.cast hn
  have formula : (fun x : Pin => (vest m.y w x.1).apron x.2) = score m.y w :=
    funext (i.hem w)
  exact formula.symm ▸ i.durable t w

end

section

open ZoomCalc Silo Zinc Roads Set
open Jetty (thick coat dawnCourse returnCourse jewelZone)

variable [Request] [Design] [Forecast] [Block] [Zoom] [Grain] [Factory]

/-! ## Transferring reach

For waste paths as well we use the cruise along a ruling. At an end
we can transfer to paths secured by the bridge; so we phrase our
contributions assuming the end cases.
-/

structure Ends (b : Brochure) (v : K) (j : Jetty.Course) : Prop where
  h : j.h = b.hall.h
  before {w e z x} : Post b w e z (v, x) → 1.13 ≤ |z.2| → x ∈ j.before 8

variable {w : Copy} {e : Bool} {z : Param K} {v : K} {x y : K4}

section

variable [ArcTheory] [GenericAPI.SizeTheory] [IntegrationTheory]

theorem Ends.transfer {b : Brochure} {j} (h : Ends b v j) (i : Locker b)
    (q : Post b w e z (v, x))
    (move : ∀ t ∈ shore, sail b w e v z t ∈ j.zone 8) :
    x ∈ j.reach 8 := by
  rcases le_total 1.13 |z.2| with late|near
  · exact j.promote (h.before q late)
  have t := abs_le.mp near
  exact j.via (.inr ⟨_, _, _, z.2, 1.13, by rw [h.h]; exact q.cruise i, t, ends.2, q.start,
    h.before (q.along ends.2) (le_abs_self _),
    fun _ h => .inl (move _ (uIcc_subset_Icc t ends.2 h))⟩)

end

/-! ## Renewal routes -/

variable [PiecerAll] [Peaks] [Iron] {f : Aiming} {m : Coupon}

namespace Fleet

variable (r : Fleet f m) {A δ : K}

include r

omit [Factory] r in
private theorem box_nudge (k : coat m v w.token y x) :
    (v, x) ∈ nudge m.y.hall (Jetty.probe v y) :=
  Or.inr (Or.inl ⟨k.1, k.2.2⟩)

private theorem coat_post (k : coat m v w.token y x) :
    ∃ e z, Post m.y w e z (v, x) := by
  obtain ⟨e, z, s, p⟩ := (r.spot k.2.1).chart false (box_nudge k)
  exact ⟨e, z, s, p⟩

/-- Clearance at a test asks directly for aperture depth. -/
private theorem coat_depth (k : coat m v w.token y x) (q : Post m.y w e z (v, x)) :
    δ ≤ (reply m w.token (Jetty.probe v y)).Z false (50+A) (v, x) ↔
      δ + (50+A)*width m.y ≤ depth w (z.1 1) := by
  rw [Reply.Z, r.balance (d := false) k.2.1 (box_nudge k) q, r.picks.E]
  exact le_sub_iff_add_le

variable (i : Canvas f m.y) (a : A ∈ Icc 10 12.5)
  (d : δ ∈ Ioc 0 (m.y.hall.d ^ s 700))
include i a d

private theorem renew_zone (q : Post m.y w e z (v, x)) (t : |z.2| ≤ 1.13)
    (rich : δ + (50+A)*width m.y ≤ depth w (z.1 1)) :
    x ∈ (returnCourse m v A δ).zone 8 := by
  refine ⟨w.token, r.cast.valid _, rfl, ?_, fun y k => (r.coat_depth k q).mpr rich⟩
  change A ≤ score m.y w (v, x)
  rw [i.read q t]
  exact le_tape i.pos_width (a.2.trans (by karith)) (by karith [rich, d.1])

private theorem backed (k : (Iron.get m w.token).solid (Jetty.probe v x)) :
    ∃ e z, Post m.y w e z (v, x) ∧ δ + (50+A)*width m.y ≤ depth w (z.1 1) := by
  rw [r.picks.solid] at k
  obtain ⟨e, z, q⟩ := i.awake (lt_of_lt_of_le (by karith)
    (show 19 ≤ score m.y w (v, x) from k.1))
  refine ⟨e, z, q, ?_⟩
  have reserve : m.y.hall.d ^ s 695 + 68*width m.y ≤ depth w (z.1 1) := by
    rw [← i.angle q]
    exact k.2 ⟨rfl, rfl⟩
  exact le_trans (add_le_add
    (by ksolve (dial := i.dial) [d.2])
    (mul_le_mul_of_nonneg_right (by karith [a.2]) i.pos_width.le)) reserve

variable [ArcTheory] [GenericAPI.SizeTheory] [IntegrationTheory]
  (h : Ends m.y v (returnCourse m v A δ))
include h

private theorem renew (q : Post m.y w e z (v, x))
    (rich : δ + (50+A)*width m.y ≤ depth w (z.1 1)) :
    x ∈ (returnCourse m v A δ).reach 8 :=
  h.transfer i.toLocker q
    (fun _ t => r.renew_zone i a d (q.along t) (abs_le.mpr t) rich)

theorem colony : Jetty.Colony m v A δ .wall where
  landed role valid _ _ solid := by
    obtain ⟨w, rfl⟩ := r.cast.tokens role valid
    obtain ⟨_, _, q, rich⟩ := r.backed i a d solid
    exact r.renew i a d h q rich
  coated role k rich := by
    obtain ⟨w, rfl⟩ := r.cast.tokens role k.2.1.valid
    obtain ⟨_, _, q⟩ := r.coat_post k
    exact r.renew i a d h q ((r.coat_depth k q).mp rich)
  radial _ _ _ due role rad lat x close := by
    obtain ⟨w, rfl⟩ := r.cast.tokens role due.valid
    exact r.bore due ⟨rfl, rfl⟩ rad lat (v, x) ⟨rfl, close⟩ _

end Fleet

end

section

open ZoomCalc Silo Zinc Roads Set AxK
open Room (Pin)
open Jetty (dawnCourse jewelZone)

/-! ## Soundings in the trench

For the polar cap and shield we add the finer information from
the chart estimates. Here's a record `Sound` extending the basic
`Canvas` (again concerning a single year). We use it first for
dawn paths from the polar side.
-/

variable [Request] [Design] [Forecast] [Block] [Zoom] [Grain] [Factory]

/-- In the trench we can measure quite precisely, with the axial
inclination close to the aperture; radial progress (scaled
radial position vs angular time parameter) close to linear.
Also a positive speed test. -/
structure Trend (b : Brochure) (w : Copy) (e : Bool) (z : Param K) (x : Pin) : Prop where
  angle : |z.1 1 - u x.2 * p| ≤ 1e-6 * p
  time : Trench ep z.2
  radial : |b.hall.R x.2 - 0.116 - 0.0001*z.2| ≤ 1e-8 * ep
  speed : 0 < dR b.hall x.2 (vec b w e x.1 z (0, 1))

def water (b : Brochure) (x : K4) :=
  |b.hall.R x - 0.116| ≤ ep ∧ u x ≤ 0.70

variable [PiecerAll]

structure Sound (f : Aiming) (b : Brochure) : Prop extends Canvas f b where
  axial {w e z x} : Post b w e z x → (Factory.studio.chart b w e x.1 z).2.1 2 = ax x.2
  height {w e z x} : Post b w e z x → (Factory.studio.chart b w e x.1 z).2.2 = b.hall.R x.2
  trend {w e z x} : Post b w e z x → water b x.2 → Trend b w e z x
  trench (w) (x : Pin) : water b x.2 → 0.20 ≤ u x.2 → ∃ e z, Post b w e z x
  beats {x i j z y} : Post b .plus i z x → Post b .minus j y x →
    water b x.2 → b.hall.R x.2 ≤ 0.116 + 100*p^10 →
      y.1 1 - low p .minus ≤ z.1 1 - low p .plus
  /-- Nearby score, described by nearly the same angular and time
  coordinates in the trim. -/
  slide {w e z x} : Post b w e z x → ∀ {δ}, δ ≤ p^30 →
    ∀ {y : Pin}, Close b.hall δ x.2 y.2 →
      ∃ z' : Param K, score b w y = tape (width b) (marker w z') ∧
        |z'.1 1 - z.1 1| ≤ δ/p^10 + b.hall.d ^ s 628 ∧
        |z'.2 - z.2| ≤ δ/p^10 + b.hall.d ^ s 628

namespace Sound

variable {f : Aiming} {b : Brochure} {w : Copy} {e : Bool} {z : Param K} {x : Pin}

omit [Request] [Design] [Forecast] [Block] [Factory] [PiecerAll] in
private theorem mark_lip (w : Copy) {y z : Param K} {d : K}
    (angle : |y.1 1 - z.1 1| ≤ d) (time : |y.2 - z.2| ≤ d) :
    |marker w y - marker w z| ≤ d := by
  have lip {x y a b : K} (h : |x-y| ≤ d) (g : |a-b| ≤ d) :
      |min x a - min y b| ≤ d := (abs_min_sub_min_le_max ..).trans (max_le h g)
  refine lip (lip ?_ ?_) ?_
  · rwa [sub_sub_sub_cancel_right]
  · rwa [sub_sub_sub_cancel_left, abs_sub_comm]
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact (abs_abs_sub_abs_le_abs_sub ..).trans time

variable (sane : Sound f b)
include sane

theorem radius (q : Post b w e z x) : 2 ≤ srad x.2 :=
  le_trans (by karith) (q.site sane.toLocker).radius.1

theorem sphere (q : Post b w e z x) : Parallel (ax x.2) (u x.2 * p) :=
  parallel (lt_of_lt_of_le (by karith) (sane.radius q))

theorem nearby (q : Post b w e z x) {δ} (d : δ ≤ p^30)
    {y : Pin} (close : Close b.hall δ x.2 y.2) :
    ∃ a, score b w y = tape (width b) a ∧
      |a - marker w z| ≤ δ/p^10 + b.hall.d ^ s 628 :=
  let ⟨_, h, i, j⟩ := sane.slide q d close
  ⟨_, h, mark_lip _ i j⟩

theorem beacon [GenericAPI.SizeTheory] (q : Post b w e z x)
    {err : K} (high : b.hall.d ^ s 390 ≤ err) :
    Sight p err (ax x.2) (z.1 1) z.2 :=
  ⟨⟨by karith [q.sight.1.1, tiny.pos], by karith [q.sight.1.2, tiny.pos]⟩,
    q.time.trans (by karith),
    (sane.axial q) ▸ (axial_err ((sane.arm w e).ready x.1) q.band).trans high⟩

theorem opening (q : Post b w e z x) (wet : water b x.2) :
    |z.2| ≤ 1.13 :=
  (tiny.trench_p (sane.trend q wet).time).trans (by karith [tiny.one])

theorem rich (q : Post b w e z x) (wet : water b x.2)
    (lo : 0.33 ≤ u x.2) :
    0.07*p ≤ depth w (z.1 1) := by
  obtain ⟨a, r⟩ := abs_le.mp (sane.trend q wet).angle
  exact le_min (by karith [a, lo*tiny.pos, (tiny.low_bd w).2, tiny.pos])
    (by karith [r, wet.2*tiny.pos, (tiny.high_bd w).1, tiny.pos])

/-- Even the wall's own late scopes will cover the trench, away from
its smallest inclinations. -/
theorem deep (w : Copy) (x : Pin) (wet : water b x.2) (lo : 0.33 ≤ u x.2) :
    19 ≤ score b w x :=
  let ⟨_, _, q⟩ := sane.trench w x wet (by karith [lo])
  sane.paint q (sane.opening q wet)
    (le_trans (by ksolve (dial := sane.dial) [sane.sand]) (sane.rich q wet lo))

end Sound

variable [Peaks] [Iron] {f : Aiming} {m : Coupon} {w : Copy} {x y : K4} {v : K}

namespace Fleet

variable [ArcTheory] [GenericAPI.SizeTheory] (r : Fleet f m)
include r

theorem peak_bound (high : 19 ≤ score m.y w (v, x)) :
    m.y.hall.R x ≤ peak x + m.y.hall.d ^ s 271.7 :=
  let located := r.funds.located rfl (r.cast.valid w)
  ((located false false (v, x) (.inl ((by karith : (-60:K) ≤ 19).trans high))).top
    (by change Role.wall ≠ .pole; decide)).le

/-! ## Dawn: reach from a polar exit point -/

variable {z : Param K} {e : Bool}
  (i : Sound f m.y)
include i

omit r [ArcTheory] [GenericAPI.SizeTheory] [Peaks] [Iron] in
private theorem wide (q : Post m.y w e z (v, x))
    (time : |z.2| ≤ 1.13) (depth_ge : 0.07*p ≤ depth w (z.1 1))
    (close : Close m.y.hall (m.y.hall.d ^ s 259) x y) :
    19 ≤ score m.y w (v, y) := by
  have d : m.y.hall.d ^ s 259 ≤ p^30 :=
    le_trans (by ksolve (dial := i.dial) []) (i.ground 30)
  obtain ⟨a, val, cost⟩ := i.nearby q d (y := (v, y)) close
  rw [marker_eq w time] at cost
  rw [val]
  apply le_tape i.pos_width (by karith)
  have cost' := cost.trans (add_le_add (i.slide_cost _) (le_refl _))
  ksolve (dial := i.dial) [cost', depth_ge, i.thin, i.sand]

private theorem peak_gap (q : Post m.y w e z (v, x))
    (time : |z.2| ≤ 1.13) (depth_ge : 0.07*p ≤ depth w (z.1 1)) :
    m.y.hall.R x ≤ Peaks.peakK (sdir x 2) - m.y.hall.d ^ s 260 := by
  have size := i.radius q
  obtain ⟨y, close, plus, same⟩ := i.stretch
    (lt_of_lt_of_le (by karith) size) (i.pow_pos (s 259)).le
  have healthy : 2 ≤ srad y := by
    change 2 ≤ srad x at size
    rw [i.radius_eq] at size ⊢
    rw [plus]
    karith [size, i.spin_pos*i.pow_pos (s 259)]
  have low := r.peak_bound (wide i q time depth_ge close)
  rw [peak, lat_sdir healthy, same, plus] at low
  ksolve (dial := i.dial) [low]

private theorem jewel (age : m.y.slip.age = 0) (q : Post m.y w e z (v, x))
    (time : |z.2| ≤ 1.13) (depth_ge : 0.07*p ≤ depth w (z.1 1))
    (edge : 0.64*p ≤ z.1 1) :
    x ∈ (dawnCourse m v).zone 8 := by
  refine ⟨w.token, r.cast.valid _, rfl, ?_, ?_, r.peak_gap i q time depth_ge, ?_⟩
  · exact le_trans (by ksolve (dial := i.dial) [i.mouth]) (q.site i.toLocker).level
  · have rad : 0 < srad x := lt_of_lt_of_le (by karith) (i.radius q)
    have low : z.1 1 ≤ (u x+1e-6)*p :=
      tiny.beacon_lo i.drift_small (i.beacon q i.err_step) (i.sphere q)
    apply (le_div_iff₀ rad).mp
    change 0.639*p ≤ Room.Polaris.u x
    rw [← u_eq rad]
    karith [edge, low, tiny.pos]
  · exact fun _ hx => wide i q time depth_ge ((i.fresh age).close_jewel i.toHoard hx)

theorem sparks [IntegrationTheory]
    (age : m.y.slip.age = 0) (h : Ends m.y v (dawnCourse m v)) :
    Jetty.Sparks m v .wall where
  taper p _ a := by
    rw [pen r.cast]
    dsimp only
    intro light shine _ dim
    obtain ⟨q, late⟩ := i.taper (a := a) (w := Copy.ofColor p.1) (e := p.2) (v := v)
      light shine dim
    exact h.before q late
  exit _ x rad lo hi := by
    have wetR : |m.y.hall.R x - 0.116| ≤ ep :=
      rad.trans (by karith [tiny.e_pos])
    have healthy := lt_of_lt_of_le (by karith : (0:K) < _) (i.trench_radius wetR).1
    have eq : u x * p = cylrad x / srad x := u_eq healthy
    have bounds : u x ∈ Icc 0.642 0.664 :=
      ⟨(mul_le_mul_iff_left₀ tiny.pos).mp (eq.symm ▸ (le_div_iff₀ healthy).mpr lo),
        (mul_le_mul_iff_left₀ tiny.pos).mp (eq.symm ▸ (div_le_iff₀ healthy).mpr hi)⟩
    have wet : water m.y x := ⟨wetR, bounds.2.trans (by karith)⟩
    obtain ⟨e, z, q⟩ := i.trench .plus (v, x) wet (le_trans (by karith) bounds.1)
    have edge : 0.64*p ≤ z.1 1 := by
      have ang : |z.1 1 - u x * p| ≤ 1e-6*p := (i.trend q wet).angle
      karith [(abs_le.mp ang).1, bounds.1*tiny.pos, tiny.pos]
    have deep := i.rich q wet (le_trans (by karith) bounds.1)
    exact h.transfer i.toLocker q (fun _ t =>
      r.jewel i age (q.along t) (abs_le.mpr t) deep edge)

/-- Together, these give all wall path payments assuming
the indicated claims at the ends. -/
theorem unloads [IntegrationTheory] [Loom] (t : Thread m.y) (gold : Gold m)
    (dawn : m.y.slip.age = 0 → m.dw = 1 → ∀ v, Ends m.y v (dawnCourse m v))
    (returning : ∀ v A δ, A ∈ Icc 10 12.5 → δ ∈ Ioc 0 (m.y.hall.d ^ s 700) →
      Ends m.y v (Jetty.returnCourse m v A δ)) :
    Jetty.Unloads m .wall :=
  ⟨r.pass i.toCanvas t gold, fun _ =>
    ⟨fun v A δ a d => r.colony i.toCanvas a d (returning v A δ a d),
      fun age dw v => r.sparks i age (dawn age dw v)⟩⟩

end Fleet

end

section

open ZoomCalc Silo Zinc Roads Set AxK
open Room (Pin)
open Room.Polaris (Pier LEstd)

variable [Request] [Design] [Forecast] [Block] [Zoom] [Grain] [Factory]
  [PiecerAll] {f : Aiming} {b : Brochure}

namespace Sound

variable (i : Sound f b)
include i

variable {w : Copy}

/-! ## Local stability of scores in a fresh year -/

private theorem faint (age : b.slip.age = 0) {x y : Pin}
    (high : -70 < score b w x)
    (d : Close b.hall (b.hall.d ^ s 288) x.2 y.2) :
    High 0 (score b w y - score b w x) := by
  obtain ⟨_, _, q⟩ := i.awake high
  obtain ⟨a, val, cost⟩ := i.nearby q
    (le_trans (by ksolve (dial := i.dial) []) (i.ground 30)) (y := y) d
  rw [i.formula q, val]
  apply tape_close
  apply (i.fresh age).lost.of_abs_le
  change _ ≤ |_/width b|
  rw [abs_div, abs_div]
  refine div_le_div_of_nonneg_right
    (cost.trans (le_trans ?_ (le_abs_self _))) (abs_nonneg _)
  ksolve (dial := i.dial) [i.slide_cost (s 288)]

variable [GenericAPI.SizeTheory]

theorem wisp (age : b.slip.age = 0) (w) {x y : Pin}
    (d : Close b.hall (b.hall.d ^ s 288) x.2 y.2) :
    High 0 (score b w y - score b w x) := by
  rcases (i.bottom w x).eq_or_lt with hx|h
  · rcases (i.bottom w y).eq_or_lt with hy|h
    · rw [← hx, ← hy, sub_self]
      exact High.zero
    · exact (i.faint age h d.symm).sub_symm
  · exact i.faint age h d

/-! ## The pier -/

variable (act : Factory.studio.cast) [Pole.Survey] {x : K4}

local notation "pontoon" => Wallet.pier b

section
include act

omit [GenericAPI.SizeTheory] in
theorem meter :
    (pontoon).meter = fun x => max (score b .plus (0, x)) (score b .minus (0, x)) := by
  funext x
  have upper (w : Copy) : score b w (0, x) ≤ (pontoon).meter x :=
    Wallet.le_mark_iff.mpr (.inr ⟨w.slot, act.valid w, le_rfl⟩)
  refine le_antisymm ?_ (max_le (upper _) (upper _))
  apply Wallet.mark_le_iff.mpr
  constructor
  · exact le_trans (le_trans (by karith) (i.bottom .plus _)) (le_max_left ..)
  · intro n hn
    obtain ⟨w, rfl⟩ := pick act hn
    change score b w (0, x) ≤ _
    cases w
    · exact le_max_left ..
    · exact le_max_right ..

private theorem haze (t : Thread b) (age : b.slip.age = 0) :
    (pontoon).Haze (s 301) (pontoon).meter := by
  rw [i.meter act]
  have vary {x y} (d : Close b.hall (b.hall.d ^ s 288) x y) :
      LEstd (max (score b .plus (0, y)) (score b .minus (0, y)))
        (max (score b .plus (0, x)) (score b .minus (0, x))) := by
    have w (c) : High 0 (score b c (0, y) - score b c (0, x)) :=
      i.wisp age _ d
    kettle [w .plus, w .minus]
  constructor
  · have up (w) : Lifts (fun x => score b w (0, x)) :=
      (t.lifts w).comp ((LiftsOn.const 0).pair .id) (mapsTo_univ ..)
    exact (up .plus).max (up .minus)
  · exact fun {_} _ _ => vary (.shift _ _ (i.pow_pos _).le)
  · intro x y _ _ d r
    have sub : (s 289 : ℝ) ≤ s 301 := by price []
    exact vary ((i.fresh age).closer (d.mono sub) (r.mono sub))

end

omit [GenericAPI.SizeTheory] in
private theorem pond (hx : x ∈ (pontoon).slab) :
    water b x ∧ u x ≤ 0.41 ∧ u x * p = Room.Polaris.u x := by
  have m : |b.hall.R x - 0.116| ≤ ep := by
    have z : LEstd |b.hall.R x - 0.116| (0.605*ep) := hx.1
    kettle [z, Grain.ep_pos]
  have same := u_eq (lt_of_lt_of_le (by karith) (i.trench_radius m).1)
  have hi : u x * p ≤ 0.41 * p := by
    have z : LEstd (u x * p) (0.4*p) := same.symm ▸ hx.2
    kettle [z, Grain.pos]
  have rad := (mul_le_mul_iff_left₀ tiny.pos).mp hi
  exact ⟨⟨m, rad.trans (by karith)⟩, rad, same⟩

include act

omit [GenericAPI.SizeTheory] in
private theorem quiet (hx : x ∈ (pontoon).slab)
    (lt : Room.Polaris.u x < 0.20*p) :
    (pontoon).meter x ≤ 0 := by
  obtain ⟨wet, _, same⟩ := i.pond hx
  rw [← same] at lt
  rw [i.meter act]
  have hush (w) : score b w (0, x) ≤ 0 := by
    by_contra! high
    obtain ⟨e, z, q⟩ := i.awake (lt_trans (by karith) high)
    have slope : |z.1 1 - u x * p| ≤ 1e-6*p :=
      (i.trend q wet).angle
    have low := (i.depth_ge q (by karith) high.le).trans (min_le_left ..)
    karith [lt, (abs_le.mp slope).2, low, (tiny.low_bd w).1,
      i.pos_width, tiny.pos]
  exact max_le (hush _) (hush _)

private theorem berth (age : b.slip.age = 0)
    (hx : x ∈ (pontoon).slab)
    (lo : 0.20*p ≤ Room.Polaris.u x) :
    ∃ a, Berth (pontoon) (width b) x a := by
  obtain ⟨wet, hi, same⟩ := i.pond hx
  rw [← same] at lo
  choose e z q using fun w =>
    i.trench w (0, x) wet ((mul_le_mul_iff_left₀ tiny.pos).mp lo)
  let a (w) := (z w).1 1
  have angle (w) : |a w - u x * p| ≤ 1e-6*p := (i.trend (q w) wet).angle
  have err : b.hall.d ^ s 390 ≤ (pontoon).δ :=
    ((i.fresh age).rate (s 390) |>.lt (Calendar.Tag.mon (s 301)) (by price [])).le
  have beats := i.beats (q _) (q _) wet
  refine ⟨a, ?_, ?_, ?_, beats⟩
  · have read (w) : score b w (0, x) = gradation p (width b) a w := by
      have brow : a w ≤ 0.49*p := by karith [(abs_le.mp (angle w)).2, hi*tiny.pos, tiny.pos]
      rw [i.read (q w) (i.opening (q w) wet), low_depth w brow]
      rfl
    rw [i.meter act]
    exact congrArg₂ max (read _) (read _)
  · intro w
    refine ⟨_, i.beacon (q w) err, (i.trend (q w) wet).time, ?_⟩
    have pos := (radial_err ((i.arm w (e w)).ready 0) (q w).band).trans err
    rw [i.height (q w)] at pos
    exact pos
  · change _ ≤ _ + 0.01*p
    rw [← same]
    karith [(abs_le.mp (angle .plus)).1, tiny.pos]

theorem hall [Room.Polaris.Book] (t : Thread b) (age : b.slip.age = 0) :
    (pontoon).HallOK (s 301) := by
  apply Harbor.hall (w := width b) _ (i.haze act t age)
  have shade : width b ≤ 1e-6 * p := by
    ksolve (dial := i.dial) [i.thin, i.sand]
  exact ⟨tiny, i.spin_pos, rfl, i.pos_width, shade, (mon_pos _).le,
    (i.fresh age).harbor_lost, fun _ => i.quiet act, fun _ => i.berth act age⟩

end Sound

end

section

open ZoomCalc Silo Zinc Roads Set AxK
open Room (Pin)
open Wallet (long ddep Sleet)

variable [Request] [Design] [Forecast] [Block] [Zoom] [Grain] [Factory]

/-! ## Receding along a ruling -/

open Hoard (drift)

variable {b : Brochure} {w : Copy} {k : Walk} {j : Roads.Track} {t : K}

namespace Locker

variable (i : Locker b)
include i

private theorem options {z : Param K} {r}
    (out : Out w (leanRoom b) z r) :
    0 < r ∧ hoist p w (z.1 1) - drift b.hall ≤ z.2 ∨
    r ≤ 0 ∧ z.2 ≤ hoist p w (z.1 1) + drift b.hall := by
  have loss : leanRoom b ≤ 0.001 * drift b.hall := by
    unfold leanRoom drift
    ksolve (dial := i.dial) []
  have step : 0 < drift b.hall := i.pow_pos _
  rcases le_abs.mp out.1.1 with h|h
  · have pos := lt_of_lt_of_le (by karith : (0:K) < _) h
    exact .inl ⟨pos, (mul_le_mul_iff_right₀ pos).mp (by karith [loss, h*step, out.2])⟩
  · have pos := lt_of_lt_of_le (by karith : (0:K) < _) h
    exact .inr ⟨(neg_pos.mp pos).le, (mul_le_mul_iff_right₀ pos).mp
      (by karith [loss, h*step, out.2])⟩

private theorem outgoing (h : Journey b w k j) (time : t ∈ k.span) :
    Outgoing (hoist p w (j.label 1)) (drift b.hall) (j.z 0).2 (j.z t).2 := by
  rcases i.options (h.out (t := 0) ⟨le_rfl, time.1.trans time.2⟩) with ⟨pos, o⟩ | ⟨neg, o⟩
  · exact .inl ⟨o, add_le_add le_rfl (mul_le_mul_of_nonneg_right time.1 pos.le)⟩
  · exact .inr ⟨o, add_le_add le_rfl (mul_le_mul_of_nonpos_right time.1 neg)⟩

end Locker

variable [PiecerAll] {f : Aiming}
variable [ArcTheory] [GenericAPI.SizeTheory] [IntegrationTheory]
variable [ElemTheory]

theorem Sound.fall (i : Sound f b)
    (h : Journey b w k j) (time : t ∈ k.span)
    (big : 0.599 ≤ u (k.run 0)) (cap : u (k.run t) ≤ 0.64)
    (falls : u (k.run t) < u (k.run 0)) :
    0.20*p ≤ depth w (j.label 1) ∧
      p^2 * (u (k.run 0) - u (k.run t)) ≤ 12 * drift b.hall := by
  have start := i.journey_post h (t := 0) ⟨le_rfl, time.1.trans time.2⟩
  have last := i.journey_post h time
  have sec :
      (ax (k.run t) - (j.label 1).cos * (j.z t).2.cos) -
        (ax (k.run 0) - (j.label 1).cos * (j.z 0).2.cos)
        ≤ 1e-6*p*|(j.z t).2 - (j.z 0).2| := by
    have x : (Factory.studio.chart b w j.south k.v (j.z 0)).2.1 2 = ax (k.run 0) := i.axial start
    have y : (Factory.studio.chart b w j.south k.v (j.z t)).2.1 2 = ax (k.run t) := i.axial last
    rw [← x, ← y]
    apply le_trans ((le_abs_self _).trans
      (axial_sec ((i.arm w j.south).ready k.v)
        (t := (j.z 0).2) (v := (j.z t).2) (l := j.label) start.band last.band))
    exact mul_le_mul_of_nonneg_right (by ksolve (dial := i.dial) [i.sand]) (abs_nonneg _)
  obtain ⟨lo, hi, loss⟩ := tiny.guard (a := j.label 1)
    (i.beacon start le_rfl) (i.beacon last le_rfl) (i.sphere start) (i.sphere last)
    (i.outgoing h time) i.err_step i.drift_small sec big cap falls
  exact ⟨le_min (by karith [lo, (tiny.low_bd w).2, tiny.pos])
    (by karith [hi, (tiny.high_bd w).1, tiny.pos]), loss⟩

variable [Peaks] [Iron]

namespace Fleet

variable {m : Coupon} (r : Fleet f m) (i : ∀ d, Sound f (m.day d))
include r i

/-- Retention even with a late-year scale. -/
theorem caplock (w : Copy) : Wallet.Caplock m w.token := by
  intro k sleet snow a zone t time inside
  have cap : u (k.run t) ≤ 0.64 := by kettle [inside, zone]
  by_contra bad
  have big : 0.599 ≤ u (k.run 0) := by kettle [bad, zone]
  have falls : u (k.run t) < u (k.run 0) := by kettle [inside, bad]
  obtain ⟨j, h⟩ := r.journey k sleet.step
  obtain ⟨deep, loss⟩ := (i k.day).fall h time big cap falls
  rcases snow with age|cover
  · -- Fresh year; the loss is infinitesimal.
    rw [r.hall] at loss
    have high : High 0 (Hoard.drift m.y.hall / p^2) :=
      (((r.first.fresh age).rate (s 220)).div (p_stamp.pow 2)).price.high (by price [])
    have fee : u (k.run 0) - u (k.run t) ≤ 12 * (Hoard.drift m.y.hall / p^2) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀' (pow_pos tiny.pos 2)).mpr loss
    kettle [high, fee, inside, bad]
  · -- Otherwise there is a depth test, precluding such a fall.
    have anchor := cover t time (cap.trans (by karith))
    have n : k.trace t ∈ nudge m.y.hall (long 9 (k.trace t)) := .inl rfl
    have due := r.see_journey h anchor (show (8:ℤ) ≤ 9 by decide) time n
    have q := (i k.day).journey_post h time
    have probe := r.spot due
    have tight := probe.small k.day n
    rw [(probe.range n q.sight q.place).2.2.1] at tight
    have clash : 0.20*p ≤ m.y.hall.d ^ s 239 := deep.trans ((abs_le.mp tight).2)
    ksolve (dial := r.first.dial) [clash, r.first.sand]

end Fleet

end

open ZoomCalc Silo Zinc Roads Set AxK
open Room (Pin)
open Wallet (long ddep Sleet dep)

variable [Zoom]

/-! ## Velocities -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Factory]
variable {w : Copy} {k : Walk} {j : Roads.Track} {t : K}

section
variable [ArcTheory] {b : Brochure} (i : Locker b) (h : Journey b w k j)
include i h

local notation "axis" => vec b w j.south k.v (j.z t) (0, 1)

private theorem Locker.motion (time : t ∈ k.span) :
    k.velocity t = j.rate • axis := by
  have q := i.journey_post h time
  have hol := (i.air w j.south k.v).hol q.band
  rw [h.velocity time, vec, vec, ← hol.difZ_dir_smul]
  congr 1
  exact Prod.ext (smul_zero _).symm (mul_one _).symm

variable [AxK.Theory]

private theorem Locker.speed_eq (time : t ∈ k.span) :
    difZ (fun s => b.hall.R (k.run s)) t 1 =
      j.rate * dR b.hall (k.run t) axis := by
  have q := i.journey_post h time
  have low : Low 0 (srad (k.run t)) :=
    Calendar.Tag.one.low.of_abs_le
      ((le_trans (by rw [abs_one]; karith) (q.site i).radius.1).trans (le_abs_self _))
  have hol : HolAt b.hall.R (k.run t) := by
    change HolAt (fun x => (srad x - 3) / b.hall.s) _
    simp_rw [div_eq_mul_inv]
    exact (((hol_srad low).at_disc mem_disc_self).sub (.const 3)).mul (.const _)
  rw [((h.hol time).hasDifZ 1 |>.comp hol).difZ]
  change difZ _ _ (k.velocity t) = _
  rw [i.motion h time, hol.difZ_dir_smul]
  rfl

private theorem Locker.motion_price [GenericAPI.SizeTheory] (time : t ∈ k.span) :
    Price 0 (k.velocity t) ∧ Price 0 (difZ (fun s => b.hall.R (k.run s)) t 1) := by
  have q := i.journey_post h time
  obtain ⟨space, rad⟩ := i.speed q.sheet q.place
  have cost := (h.out time).1.2
  rw [i.motion h time, i.speed_eq h time]
  constructor
  · apply Cart.price_size.mp
    have cost_max : Price 0 (120 : K) := Price.ofNat _
    apply cost_max.of_abs_le
    rw [abs_of_nonneg (Cart.size_nonneg _), Cart.size_smul]
    exact (mul_le_mul cost space (Cart.size_nonneg _) (by karith)).trans
      (le_trans (by karith) (le_abs_self _))
  · have cost_max : Price 0 (12 : K) := Price.ofNat _
    apply cost_max.of_abs_le
    rw [abs_mul]
    exact (mul_le_mul cost rad (abs_nonneg _) (by karith)).trans
      (le_trans (by karith) (le_abs_self _))

end

variable [PiecerAll] {f : Aiming}

/-! ## Twin cut

At a cut test, the winning wall must use the backward hoist.
Its outgoing motion thus points strictly to increasing radius.
-/

private theorem Sound.cross [ArcTheory] [AxK.Theory] {b : Brochure}
    (i : Sound f b) (h : Journey b .plus k j) (time : t ∈ k.span)
    (lat : u (k.run t) ≤ 0.30)
    (radius : b.hall.R (k.run t) ∈ Icc (0.116-0.33*ep) 0.116) :
    0 < difZ (fun s => b.hall.R (k.run s)) t 1 := by
  have wet : water b (k.run t) :=
    ⟨abs_le.mpr ⟨by karith [radius.1, tiny.e_pos], by karith [radius.2, tiny.e_pos]⟩,
      lat.trans (by karith)⟩
  have g := i.trend (i.journey_post h time) wet
  have bound : (j.z t).1 1 ≤ 0.36*p := by
    have a : |(j.z t).1 1 - u (k.run t) * p| ≤ 1e-6*p := g.angle
    karith [(abs_le.mp a).2, lat*tiny.pos, tiny.pos]
  have r : b.hall.R (k.run t) - 0.116 - 0.0001 * (j.z t).2 ≤ 1e-8*ep :=
    (abs_le.mp g.radial).2
  rw [i.speed_eq h time]
  apply mul_pos _ g.speed
  rcases i.options (h.out time) with ⟨pos, _⟩ | ⟨_, low⟩
  · exact pos
  · rw [tiny.hoist_plus bound] at low
    unfold Hoard.drift at low
    ksolve (dial := i.dial) [low, r, radius.1, i.dune]

variable [Peaks] [Iron] {m : Coupon}

def Trough (m : Coupon) : Prop :=
  ∀ ⦃w : Copy⦄ ⦃q⦄, Due m q w.token → u q.x.2 ≤ 0.39 →
    |m.y.hall.R q.x.2 - 0.116| ≤ ep →
    m.y.hall.R q.x.2 ≤ 0.116 → w = .plus

theorem Fleet.twinward [ArcTheory] [AxK.Theory] (r : Fleet f m)
    (i : ∀ d, Sound f (m.day d)) (bottom : Trough m)
    (w : Copy) : Wallet.Twinward m w.token := by
  intro k sleet t time lat radius due
  obtain ⟨one, two⟩ := abs_le.mp radius
  have rad : m.y.hall.R (k.run t) ∈ Icc (0.116-0.33*ep) 0.116 :=
    ⟨by karith [one, tiny.e_pos], by karith [two, tiny.e_pos]⟩
  have lo : |m.y.hall.R (k.run t) - 0.116| ≤ ep :=
    abs_le.mpr ⟨by karith [one, tiny.e_pos], by karith [two, tiny.e_pos]⟩
  obtain rfl := bottom due (lat.trans (by karith)) lo rad.2
  obtain ⟨_, h⟩ := r.journey k sleet.step
  rw [← r.hall k.day] at rad ⊢
  exact (i k.day).cross h time lat rad

/-! ## High torches -/

namespace Fleet

variable (r : Fleet f m)
include r

theorem torch [ArcTheory] [GenericAPI.SizeTheory] [AxK.Theory]
    (dial : ∀ d, Dial f (m.day d)) (w : Copy) :
    Wallet.Torch m w.token where
  radial x tall y n d := by
    have spot := r.spot tall.due
    obtain ⟨e, z, sight_, pnt⟩ := spot.chart d n
    have late := (spot.range n sight_ pnt).2.2.2 tall.top
    obtain ⟨upper, sign, lower⟩ := (dial d).turn sight_ pnt
    have pos : 0 < z.2 := by karith [late, tiny.e_pos]
    have late' : ep ≤ |z.2| := le_trans (by karith [late, tiny.e_pos]) (le_abs_self z.2)
    have small : (m.day d).hall.d ^ s 305 ≤ ep := by
      ksolve (dial := (r.lock d).dial) [(r.lock d).dune]
    have cost : Calendar.Stamp 0 (p^6) := by
      simpa only [zero_mul] using p_stamp.pow 6
    have cp : Calendar.Stamp 0 (p^6)⁻¹ := by
      simpa only [neg_zero] using cost.inv
    unfold ddep dep
    rw [r.picks.D, (spot.top tall.top).2, ← r.hall d]
    exact ⟨neg_of_mul_neg_right (sign (small.trans late')) pos.le,
      cp.price.of_abs_le (upper.trans (le_abs_self _)),
      cost.low.of_abs_le ((abs_of_pos cost.pos).le.trans (lower late'))⟩
  motion k sleet _ _ := by
    obtain ⟨j, h⟩ := r.journey k sleet.step
    refine ⟨?_, Roads.depth w (j.label 1), ?_⟩
    · rw [← r.hall k.day]
      exact fun _ => (r.lock k.day).motion_price h
    · intro _ tall _ time n
      have q := (r.lock k.day).journey_post h time
      have bal : _ = Roads.depth w (j.label 1) := r.balance tall.due n q
      rw [dep, bal, sub_self]
      exact High.zero

omit r [Factory] in
private theorem glare {X Y : Token}
    (g : ∀ x, Wallet.Tall m X x → Wallet.Tall m Y x → Glint m (long 9 x) X Y) :
    Wallet.Glare m X Y := by
  intro x tall taller k sleet t time n
  have h := g x tall taller sleet.step sleet.swing t time n k.day
  have z (r : Reply) : r.Z k.day 0 = r.D k.day := by
    funext y
    rw [Reply.Z, zero_mul, sub_zero]
  rw [Reply.slope, z] at h
  exact h

theorem pairHail (w : Copy) : Wallet.PairHail m w.token := by
  intro _ _ lo hi ne
  exact ⟨glare fun _ x y => (r.glint rfl x.due y.due ne ⟨lo, hi⟩).1,
    glare fun _ y x => (r.glint rfl x.due y.due ne ⟨lo, hi⟩).2⟩

/-! ## Paying the polar and chamber tests -/

variable (i : Sound f m.y)
include i

theorem salt : Wallet.Salt m := by
  intro x lat radius
  let w := Copy.plus
  have wet : water m.y x.2 :=
    ⟨radius.trans (by karith [tiny.e_pos]), lat.2.trans (by karith)⟩
  exact ⟨w.token, r.cast.valid _, rfl, i.deep w x wet lat.1⟩

variable [GenericAPI.SizeTheory]

omit r in
private theorem ice (w : Copy) : Wallet.Ice m w.token :=
  fun age x _ y _ d rad =>
    i.wisp age w (x := x) (y := y) ((i.fresh age).closer d rad)

variable [ArcTheory]

theorem cliff : Wallet.Promontory := by
  intro x lat rad
  obtain ⟨y, height, ray⟩ := i.promontory (lt_of_lt_of_le (by karith) rad.1)
  have same : AxK.sdir y 2 = AxK.sdir x 2 := by rw [ray]
  rw [← u_same same] at lat
  have wet : water m.y y := by
    refine ⟨?_, lat.2.trans (by karith)⟩
    rw [height, add_sub_cancel_left, abs_of_pos tiny.e_pos]
  have peak_y := r.peak_bound
    (i.deep .plus (0, y) wet (le_trans (by karith) lat.1))
  have healthy : 2 ≤ srad y := le_trans (by karith) (i.trench_radius wet.1).1
  have ok : 2 ≤ srad x := le_trans (by karith) rad.1
  have invariant : peak y = peak x := by
    rw [peak, peak, lat_sdir healthy, lat_sdir ok, same]
  rw [height, invariant] at peak_y
  ksolve (dial := i.dial) [peak_y, i.dune]

omit i in
theorem hail [ElemTheory] [IntegrationTheory] [AxK.Theory]
    (sounds : ∀ d, Sound f (m.day d)) (dial : ∀ d, Dial f (m.day d))
    (bottom : Trough m) :
    Wallet.Hail m .wall := by
  have here : Sound f m.y := sounds false
  refine ⟨r.salt here, r.cliff here, ?_⟩
  intro X role valid
  obtain ⟨w, rfl⟩ := r.cast.tokens role valid
  exact ⟨r.caplock sounds w, r.twinward sounds bottom w, ice here w,
    r.torch dial w, r.pairHail w⟩

end Fleet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs
