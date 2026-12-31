module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island.Lantern

/-!
# Licensing the mixed implicit problem

The crucial persistent checks are bounded-range real tests of the root contraction
conditions (derivative included), of the fence at transitions and of frame
slot containment. The catalog (filtered ingredient certificate) plus these
checks, eventually, yield a `Pilot` in any reader zoom. At birth we show
the checks hold using the station solution at the seed, and its simple-root
condition.

We then use `Pilot` to reconstruct the normalized solution, with controls
on analytic width, and render it.

For navigating station islands (incl. manuscript locators).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Rotor Ultra
open T.Glide (Ann)
open Plate (Pt)

def Catalog.radius {R : Type} [Inv R] (c : Catalog R) := c.L⁻¹

namespace Raw
variable (r : Catalog ℝ) (x : Pt ℝ)

/-- First component of the marker code at destination. -/
def flag (P : Quad ℝ) := r.code (landmark (land r (x.1, P))) 0

/-- At a test point. -/
structure Probe : Prop where
  tall : 1/2 ≤ r.seed x 1
  check : Root.Check (error r x) (jac r x) (r.seed x) r.radius r.L
  fence : r.mark x ≤ 7/8 → ∀ P, ‖P - r.seed x‖ ≤ r.radius → flag r x P ≤ 1/4
end Raw

namespace Catalog

/-- Validate only in the fundamental cell of the periodic coordinates. -/
structure Valid (A D : ℝ) (f : Plate.Frame ℝ) (r : Catalog ℝ) : Prop extends Stored f r where
  probe (x : Pt ℝ) : x.2 0 = 1 → Cell.Zone (Cell.lengths f) x.1 → 1/16 ≤ r.mark x →
    f.Inside (A * (x.1 2-D)) ∧ Raw.Probe r x

variable [Zoom]

section
variable (c : Catalog K) (x : Point)

def flag (P : Actions) := c.code (landmark (c.land (x.1, P))) 0

def root := Root.pick (c.error x) (c.seed x) c.radius

def ticket (d : ℝ) := Root.Ticket (c.error x) (c.seed x) c.radius d

structure Visit : Prop where
  norm : x.2 0 = 1
  active : 1/8 < c.mark x

structure Pass (d : ℝ) : Prop where
  tall : 1/2 ≤ c.seed x 1
  ticket : c.ticket x d
  fence : c.mark x ≤ 3/4 → c.flag x (c.root x) ≤ 1/4

end

structure Pilot (d : ℝ) (a : Ann K) (p : Plate.Frame K) (c : Catalog K)
    (r : Hy (Catalog ℝ)) : Prop extends Ready d p c r where
  m : IntK p.m
  slot {x} : c.Visit x → p.Inside (a.x (x.1 2))
  pass {x} : c.Visit x → c.Pass x d
variable {c : Catalog K} {d : ℝ} {r : Hy (Catalog ℝ)} {x : Point} {P : Actions}
  {p : Plate.Frame K} {a : Ann K}

theorem Visit.ne (hx : c.Visit x) : c.mark x ≠ 0 :=
  ((by norm_num : (0:K) < 1/8).trans hx.active).ne'

theorem Deck.mark_translate (g : Deck p c) {v} (hv : (tempo p).Deck v) (x : Point) :
    c.mark (x.1+v, x.2) = c.mark x := by
  refine g.mark (by rw [Pi.add_apply, hv.pitch, add_zero]) ?_ x.2
  rw [Pi.add_apply, add_sub_cancel_left]
  exact hv.circuit

namespace Basic

variable (h : Basic d c r)
include h

theorem radius : Reads c.radius r.radius := h.readsL.inv h.Lpos.ne'

theorem rad_pos : 0 < c.radius := inv_pos.mpr h.Lpos

theorem rad_le : c.radius ≤ 1/100 := by
  rw [Catalog.radius, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (h.size.trans h.le)

theorem up [GenericTheory] (tall : 1/2 ≤ c.seed x 1)
    (hp : P ∈ Root.tube (c.seed x) c.radius) : P 1 ≠ 0 := by
  have e := Cart.abs_coord_le_size (A:=Actions) (P-c.seed x) (by exact ⟨1, ()⟩)
  have j : |P 1 - c.seed x 1| ≤ c.radius := e.trans hp
  intro e
  linarith only [(abs_le.mp j).1, h.rad_le, e, tall]

theorem reads_seed {y : Hy (Pt ℝ)} (hx : Reads x y) : Reads (c.seed x) (r.seed y) :=
  (h.seed.draws x).reads hx

theorem reads_flag [TransferTheory] (hz : P 1 ≠ 0) {y : Hy (Pt ℝ)} {q : Hy (Quad ℝ)}
    (hx : Reads x y) (hp : Reads P q) : Reads (c.flag x P) (Raw.flag r y q) :=
  ((h.code.draws _).reads
    ((draw_landmark (z:=c.land (x.1, P)) hz).reads
      ((h.draw_land hz).reads (hx.fst.pair hp)))).apply 0

variable [ArcTheory] (g : Deck p c) {v} (hv : (tempo p).Deck v)
include g hv

theorem root_translate (x) : c.root (x.1+v, x.2) = c.root x := by
  rw [root, g.seed_per _ _ _ hv, h.error_translate g hv]
  rfl
end Basic

/-! ## Transfer to the reader -/

variable {w : ℝ} {A D : Hy ℝ} {f : Hy (Plate.Frame ℝ)}

section

variable (e : Pack.Basis w a A D p f) {y : Hy (Pt ℝ)}

include e

private theorem location (hx : Reads x y) :
    Reads (a.x (x.1 2)) (A * (y.1 2-D)) :=
  e.ha.mul ((hx.fst.apply _).sub e.hp)

private theorem locate (hx : Reads x y) (l : Ev (f.Inside (A * (y.1 2-D)))) :
    p.Inside (a.x (x.1 2)) := by
  have q := e.link.q.inv e.qpos.ne'
  exact ⟨(e.link.lo.add q).le (location e hx) l.left, (location e hx).le (e.link.hi.sub q) l.right⟩

private theorem ev_locate (hx : Reads x y)
    (l : p.lo+p.q⁻¹ < a.x (x.1 2) ∧ a.x (x.1 2) < p.hi-p.q⁻¹) :
    Ev (f.Inside (A * (y.1 2-D))) := by
  have q := e.link.q.inv e.qpos.ne'
  exact (((e.link.lo.add q).ev_lt (location e hx) l.1).and
    ((location e hx).ev_lt (e.link.hi.sub q) l.2)).mono fun h => ⟨h.1.le, h.2.le⟩

end
variable [GenericTheory] [IntegrationTheory] [ArcTheory]

namespace ticket
variable (g : c.ticket x d)
include g

theorem mem : c.root x ∈ Root.tube (c.seed x) c.radius := (Root.Ticket.spec g).1

theorem solved : c.trial x.1 (c.root x) = (0, x.2) :=
  Catalog.solved.mp (Root.Ticket.spec g).2

theorem norm (hx : x.2 0 = 1) : c.root x 1 = 1 := by
  have j : OpticK.dx c.paper (x.1, c.root x) 1 = x.2 0 :=
    congr_arg (fun y => y.2 0) g.solved
  rwa [paper, dx_mixed _ _ (.inr rfl), hx] at j

end ticket

section
variable [ElemTheory] [TransferTheory] [RenderIntegrationTheory]

private theorem Ready.decode (h : Ready d p c r) {y : Hy (Pt ℝ)}
    (hx : Reads x y) (l : Ev (Raw.Probe r y)) : c.Pass x d := by
  have s := h.reads_seed hx
  have tall := (Reads.one.div (.ofNat 2) (by norm_num)).le (s.apply 1) (l.mono (·.tall))
  have ticket : c.ticket x d :=
    Root.ticket_of_check s h.radius h.readsL h.rad_pos h.priceL (l.mono (·.check))
      (fun _ hp => h.hol_error x (h.up tall hp))
      (by intro _ hp _ hr; exact h.reads_error (h.up tall hp) hx hr)
      (fun _ hp _ _ _ hr hv => h.reads_dif_error (h.up tall hp) hx hr hv)
  refine ⟨tall, ticket, ?_⟩
  intro b
  obtain ⟨q, hq⟩ := exists_reads (c.root x)
  refine (h.reads_flag (h.up tall ticket.mem) hx hq).le (Reads.one.div (.ofNat 4) (by norm_num)) ?_
  have room := (Root.Ticket.room ticket).trans_lt (half_lt_self h.rad_pos)
  have hi := (h.mark hx).ev_lt ((Reads.ofNat 7).div (.ofNat 8) (by norm_num))
    (b.trans_lt (by norm_num))
  filter_upwards [l, (hq.sub s).size.ev_lt h.radius room, hi] with j l room hi
  exact l.fence hi.le _ room.le

variable (e : Pack.Basis w a A D p f) (k : Ev (Valid A D f r)) (h : Ready d p c r)
include e k h

private theorem central (hx : c.Visit x) (z : Cell.Zone (Cell.steps p) x.1) :
    p.Inside (a.x (x.1 2)) ∧ c.Pass x d := by
  obtain ⟨y, hy⟩ := exists_reads x
  let y' : Hy (Pt ℝ) := (y.1, Function.update y.2 0 1)
  have hr : Reads x y' := by
    refine hy.fst.pair (reads_pi_iff.mpr fun i => ?_)
    by_cases l : i = 0
    · simp only [l, Function.update_self, hx.norm]; exact .one
    · simp only [Function.update_of_ne l]; exact hy.snd.apply i
  have hi := (Reads.one.div (.ofNat 16) (by norm_num)).ev_lt (h.mark hr)
    (lt_trans (by norm_num) hx.active)
  have probe : Ev (f.Inside (A * (y'.1 2-D)) ∧ Raw.Probe r y') := by
    filter_upwards [k, Cell.ev_zone e hy.fst z, hi] with j k z hi
    exact k.probe _ (by simp [y']) z hi.le
  exact ⟨locate e hr probe.left, h.decode hr probe.right⟩

private theorem pass (hx : c.Visit x) : p.Inside (a.x (x.1 2)) ∧ c.Pass x d := by
  obtain ⟨v, hv, z⟩ := Cell.reduce e x.1
  have m := h.mark_translate hv x
  obtain ⟨l, b, t, fence⟩ := central e k h (x:=(x.1+v, x.2))
    ⟨hx.norm, m.symm ▸ hx.active⟩ z
  simp only [Pi.add_apply, hv.pitch, add_zero] at l
  rw [ticket, h.error_translate h.toDeck hv] at t
  rw [h.seed_per _ _ _ hv] at b t
  refine ⟨l, b, t, ?_⟩
  have j : c.ticket x d := t
  rw [m, h.root_translate h.toDeck hv] at fence
  have hz : ax (x.1, c.root x) ≠ 0 := h.up b j.mem
  dsimp [flag] at fence
  change _ → c.code (landmark (c.land (translate v (x.1, c.root x)))) 0 ≤ _ at fence
  rw [h.land_translate hz h.toDeck hv, landmark_translate hv.pitch] at fence
  exact fence

omit h in
theorem pilot [FilterTheory] : Pilot (fee w) a p (read r) r :=
  let b := ready e (k.mono (·.toStored))
  ⟨b, e.int, fun hx => (pass e k b hx).1, fun hx => (pass e k b hx).2⟩

end
end Catalog

/-! ## Birth: pass the tests -/

namespace Catalog.Basic
variable [Zoom] {c : Catalog K} {d : ℝ} {r : Hy (Catalog ℝ)}
  {x : Point} {P : Actions}
  [ArcTheory] (h : Basic d c r)
include h

theorem hol_flag (g : Poise d x P) : Hol (c.flag x) (disc (1000*d) P) := by
  have n := h.nonneg
  intro y hy m
  have land := h.tide_land (g.bob_disc (W:=1000*d) n (by linarith) (by linarith) hy m).toTide
    le_rfl (by linarith)
  have e := land.landmark (by linarith) (by linarith)
  exact ((h.code.val (w:=0) e.toFlutter (by linarith) le_rfl (by linarith)).apply 0).arc

theorem high_flag (g : Poise d x P) {Q} (q : High (1001*d) (Q-P)) :
    High 0 (c.flag x Q - c.flag x P) :=
  have l := h.nonneg
  ((h.hol_flag g).high_sub_disc (fun _ _ => (h.code.price _).apply 0)
    (q.mono (by linarith)) mem_disc_self q).mono (by linarith only)

end Catalog.Basic

namespace Deposit

open Catalog

variable [Zoom] {b : ℝ} {η : K} {a : Ann K} {p : Plate.Frame K} {H : Graph}
  {i : Station} {c : Catalog K} {r : Hy (Catalog ℝ)} {x : Point}
  (k : Deposit b η i c r)
include k

theorem rad : Price (10^12*b) c.radius := by simpa only [neg_neg, radius] using k.exactL.inv.price

variable (h : Star b η a p H i)

theorem active (h : Star b η a p H i) (norm : x.2 0 = 1) (hx : c.mark x ≠ 0) : i.Active x :=
  ⟨norm, (k.mark_eq h norm) ▸ hx⟩

section
variable (s : i.Solves b H x)
include h s

omit h in
theorem axial : c.seed x 1 = 1 := by rw [k.seed_eq s.seed]; exact s.axial

theorem poise : Poise (2*b) x (c.seed x) := by
  have n := h.pos
  have a := s.price.mono (by linarith : -(2*b) ≤ -b)
  have l : Low (2*b) (c.seed x 1) := by
    rw [k.axial s]
    exact ExactPrice.one.low.mono (by linarith)
  exact ⟨⟨a.fst, k.seed.price _, l⟩, a.snd⟩

variable [ArcTheory] [IntegrationTheory]

theorem root : c.error x (c.seed x) = 0 := by
  rw [solved, k.seed_eq s.seed, ← s.equation]
  exact mem_of_mem_nhdsZ (S:={v | c.trial x.1 v = i.equation x v}) (k.trial h s)

variable [ElemTheory] [GenericTheory]

theorem inverse (y) (hy : Price 0 y) :
    ∃ v, Price (-b) v ∧ difZ (c.error x) (c.seed x) v = y := by
  obtain ⟨v, hv, e⟩ := s.inverse (row y) ⟨hy 0, fun i => hy i.succ⟩
  refine ⟨v, hv, ?_⟩
  rw [k.dif_error x (k.poise h s).axial, k.seed_eq s.seed,
    difZ_congr (k.trial h s), e, col_row]

omit [IntegrationTheory] [ElemTheory] in
theorem fence (off : i.test x ≠ 1) {P} (m : P ∈ Root.tube (c.seed x) c.radius) :
    c.flag x P < 1/4 := by
  have n := h.pos
  have q := Cart.price_size.mp (k.rad.of_le (Cart.size_nonneg _) m)
  have high := k.high_flag (k.poise h s) (q.high (by linarith))
  have e : c.flag x (c.seed x) = 0 := by
    rw [flag, k.tag, k.seed_eq s.seed, show (x.1, i.seed x) = i.source x from rfl,
      k.land h s, landmark_eq, s.fence off]
    rfl
  rw [e, sub_zero] at high
  have l := high.abs_lt (ExactPrice.real (by norm_num : (1:ℝ)/4 ≠ 0)).low
  rw [map_div₀, map_one, map_ofNat, abs_of_pos (by norm_num : (0:K)<1/4)] at l
  exact (abs_lt.mp l).2

end

variable [ArcTheory] [ElemTheory] [GenericTheory] [TransferTheory]
  [IntegrationTheory] [RenderIntegrationTheory]
include h

theorem probe (u : i.Active x) {y : Hy (Pt ℝ)} (hx : Reads x y) : Ev (Raw.Probe r y) := by
  have n := h.pos
  have s := h.solves u
  have g := k.poise h s
  have step {P} := g.move (by linarith only [n]) (by linarith only [n] : 2*b ≤ 10^7*b) (y:=P)
  have seed := k.reads_seed hx
  have height : 1/2 < c.seed x 1 := by rw [k.axial s]; norm_num
  have tall := (Reads.one.div (.ofNat 2) (by norm_num)).ev_lt (seed.apply _) height
  have check : Ev (Root.Check (Raw.error r y) (Raw.jac r y) (r.seed y) r.radius r.L) := by
    refine Root.check_birth (p:=10^7*b) seed k.radius k.readsL k.rad_pos k.Lpos
      (by linarith only [n]) (by linarith only [n]) (by linarith only [n]) k.rad k.exactL.low
      (k.hol_error_disc g le_rfl (by linarith only [n]))
      (fun _ m => (k.price_error (step m) le_rfl).mono (by linarith only [n]))
      (k.root h s) ?_ (k.reads_error g.axial hx seed)
      (fun _ m _ _ _ => k.reads_dif_error (step m).axial hx)
    rintro v hv
    obtain ⟨z, hz, e⟩ := k.inverse h s v hv
    exact ⟨z, hz.mono (by linarith only [n]), e⟩
  have fence : Ev (r.mark y ≤ 7/8 → ∀ P, ‖P - r.seed y‖ ≤ r.radius → Raw.flag r y P ≤ 1/4) := by
    refine ev_imp.mpr fun b => ev_forall.mpr fun q => ev_imp.mpr fun l => ?_
    have v := (k.mark hx).le ((Reads.ofNat 7).div (.ofNat 8) (by norm_num)) b
    rw [k.mark_eq h u.1] at v
    obtain ⟨P, m, hp⟩ := Root.read_tube seed k.radius l
    have e := k.fence h s (v.trans_lt (by norm_num)).ne m
    exact ((k.reads_flag (k.up height.le m) hx hp).ev_lt
      (Reads.one.div (.ofNat 4) (by norm_num)) e).mono le_of_lt
  filter_upwards [tall, check, fence] with j t c f using ⟨t.le, c, f⟩

theorem valid {w : ℝ} {A D : Hy ℝ} {f : Hy (Plate.Frame ℝ)}
    (e : Pack.Basis w a A D p f) (g : Ev (Stored f r)) : Ev (Valid A D f r) := by
  suffices l : Ev (∀ y : Pt ℝ, y.2 0 = 1 → Cell.Zone (Cell.lengths f) y.1 → 1/16 ≤ r.mark y →
      f.Inside (A * (y.1 2-D)) ∧ Raw.Probe r y) from
    (g.and l).mono fun i => ⟨i.1, i.2⟩
  refine ev_forall.mpr fun y => ev_imp.mpr fun n => ev_imp.mpr fun z => ev_imp.mpr fun u => ?_
  obtain ⟨x, hx⟩ := k.capture e z (u.mono fun b => (lt_of_lt_of_le (by norm_num) b).ne')
  have v := (Reads.one.div (.ofNat 16) (by norm_num)).le (k.mark hx) u
  have a := k.active h ((hx.snd.apply 0).eq .one n) (lt_of_lt_of_le (by norm_num) v).ne'
  exact (ev_locate e hx (h.inside a)).and (k.probe h a hx)

end Deposit

/-! ## Decoding on the axial slice -/

abbrev Pixel (R : Type) := R × R × R

namespace Raw

def pick (r : Catalog ℝ) (ε : ℝ) (x : Pt ℝ) :=
  Root.render ε (error r x) (r.seed x) r.radius

def pixel (r : Catalog ℝ) (ε : ℝ) (x : Pt ℝ) : Pixel ℝ :=
  let t := Catalog.tint (r.mark x)
  let P := pick r ε x
  (t, t * -(P 0), t * tag r (land r (x.1, P)))

theorem black {r : Catalog ℝ} {ε : ℝ} {x} (hx : r.mark x ≤ 1/4) :
    pixel r ε x = 0 := by
  have t : Catalog.tint (r.mark x) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [pixel, t, zero_mul, zero_mul]; rfl

end Raw

namespace Catalog

variable [Zoom]
section
variable (c : Catalog K) (x : Point)

def coat := tint (c.mark x)
def light := c.tag (c.land (x.1, c.root x))

def pixel : Pixel K := (c.coat x, c.coat x * -(c.root x 0), c.coat x * c.light x)

end

variable {c : Catalog K} {d : ℝ} {r : Hy (Catalog ℝ)} {x : Point}
  {p : Plate.Frame K} {a : Ann K}

theorem black (hx : c.mark x ≤ 1/4) : c.pixel x = 0 := by
  rw [pixel, coat, tint_off hx, zero_mul, zero_mul]
  rfl

theorem black_of_not (norm : x.2 0 = 1) (no : ¬ c.Visit x) : c.pixel x = 0 :=
  black ((not_lt.mp fun b => no ⟨norm, b⟩).trans (by norm_num))

namespace Pilot
variable (h : Pilot d a p c r)
include h

theorem dark (hx : c.Visit x) (f : c.mark x ≤ 3/4) : c.light x = 0 := by
  rw [light, tag, Marker.fence ((h.pass hx).fence f), mul_zero]

theorem full_or_dark (hx : c.Visit x) : c.coat x = 1 ∨ c.light x = 0 := by
  rcases le_total (c.mark x) (3/4) with b|b
  · exact .inr (h.dark hx b)
  · exact .inl (tint_on (by linarith))

theorem glow (hx : c.Visit x) : (c.pixel x).2.2 = c.light x :=
  show c.coat x * c.light x = _ from
    (h.full_or_dark hx).elim (fun e => by rw [e, one_mul]) fun e => by rw [e, mul_zero]

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

theorem axial (hx : c.Visit x) : c.root x 1 = 1 :=
  (h.pass hx).ticket.norm hx.norm

theorem up (hx : c.Visit x) : c.root x 1 ≠ 0 := (h.axial hx).trans_ne one_ne_zero

theorem small (norm : x.2 0 = 1) : |(c.pixel x).2.2| ≤ 1/10000000 := by
  by_cases hx : c.Visit x
  · have ax : ax (c.land (x.1, c.root x)) = 1 := h.axial hx
    rw [h.glow hx, light, tag, ax, one_mul]
    exact (h.marker.bound _).trans h.η₁
  rw [black_of_not norm hx]
  norm_num

theorem root_price (hx : c.Visit x) : Price (-d) (c.root x) := by
  have n := h.nonneg
  have p : Price 0 (c.root x - c.seed x) :=
    Cart.price_size.mp (Price.one.of_le (Cart.size_nonneg _)
      (LE.le.trans (h.pass hx).ticket.mem (h.rad_le.trans (by norm_num))))
  simpa only [sub_add_cancel] using (p.mono (by linarith)).add (h.seed.price x)

theorem poise {y : Point} (hx : c.Visit x) (hy : c.Visit y) :
    Poise d x (c.root y) := by
  obtain ⟨b, n⟩ := h.guard_price hx.ne
  have l : Low d (c.root y 1) := by
    rw [h.axial hy]
    exact ExactPrice.one.low.mono h.nonneg
  exact ⟨⟨b, h.root_price hy, l⟩, n⟩

theorem pixel_price (norm : x.2 0 = 1) : Price (-d) (c.pixel x) := by
  by_cases hx : c.Visit x
  · have n : -d ≤ 0 := neg_nonpos.mpr h.nonneg
    have t : Price 0 (c.coat x) := Price.smoothTransition _
    have y : Price 0 (c.pixel x).2.2 :=
      Price.one.of_abs_le ((h.small norm).trans (by norm_num))
    exact ⟨t.mono n, (t.mul ((h.root_price hx).apply 0).neg).mono (by linarith), y.mono n⟩
  rw [black_of_not norm hx]; exact .zero

theorem translate {v} (hv : (tempo p).Deck v) (norm : x.2 0 = 1) :
    c.pixel (x.1+v, x.2) = c.pixel x := by
  rcases lt_or_ge (1/8) (c.mark x) with b|b
  · have hz : ax (x.1, c.root x) ≠ 0 := h.up ⟨norm, b⟩
    simp only [pixel, coat, light, h.mark_translate hv, h.root_translate h.toDeck hv]
    rw [show (x.1+v, c.root x) = Island.translate v (x.1, c.root x) by rfl,
      h.land_translate hz h.toDeck hv, tag_translate hv.pitch]
  · have m := b.trans (by norm_num : (1:K)/8 ≤ 1/4)
    rw [black m]
    exact black ((h.mark_translate hv x).trans_le m)

variable [TransferTheory]
section
variable [RenderIntegrationTheory]
  {ε : Hy ℝ} (e : Ev (0 < ε)) (flat : Reads (0:K) ε) {y : Hy (Pt ℝ)}
include e flat

theorem root_read (hx : c.Visit x) (hy : Reads x y) :
    Reads (c.root x) (Raw.pick r ε y) :=
  Root.Ticket.render_reads (h.pass hx).ticket (h.reads_seed hy) h.radius e flat
    (by intro _ m _; exact h.reads_error (h.toReady.up (h.pass hx).tall m) hy)

theorem pixel_read (norm : x.2 0 = 1) (hy : Reads x y) :
    Reads (c.pixel x) (Raw.pixel r ε y) := by
  have m := h.mark hy
  rcases lt_or_ge (1/8) (c.mark x) with b|b
  · have hx : c.Visit x := ⟨norm, b⟩
    have s := h.root_read e flat hx hy
    have t := tint_read m
    have l := (h.draw_land (z:=(x.1, c.root x)) (h.up hx)).reads (hy.fst.pair s)
    exact t.pair ((t.mul (s.apply _).neg).pair (t.mul (h.reads_tag (h.up hx) l)))
  · have j := b.trans_lt (by norm_num : (1:K)/8 < 1/4)
    rw [black j.le]
    have u := m.ev_lt (Reads.one.div (.ofNat 4) (by norm_num)) j
    exact Reads.zero.congr (u.mono fun h => (Raw.black h.le).symm)

end

/-! ### Analyticity on the axial slice -/

variable [ElemTheory] {x : K → Point}

theorem root_flutter (hx : Flutter (50000*d) x) (v : ∀ t ∈ delta, c.Visit (x t)) :
    Flutter (20000*d) (fun t => c.root (x t)) := by
  have n := h.nonneg
  have s := h.seed.val (w:=30000*d) hx (by linarith only [n]) le_rfl (by linarith only [n])
  have o := v 0 zero_mem_delta
  refine Root.flutter_pick (fun t ht => (h.pass (v t ht)).ticket)
    ((h.priceL.inv h.Lpos.ne').mono (by linarith only [n]))
    (s.toFlutter.maps (by linarith only [n]))
    (fun t ht => h.hol_error_disc (h.poise (v t ht) o) le_rfl (by linarith only [n])) ?_
  intro y hy
  have g := (h.poise o o).move n (by linarith only [n]) hy
  have bob : Bob (50000*d) d x (fun _ => y) :=
    Poise.bob g (hx.mono (by linarith only [n])) (.const y) (by linarith only [n])
  exact (h.wave_error bob le_rfl (by linarith only [n])).toFlutter.mono (by linarith only [n])

theorem pixel_arc (hx : Flutter (50000*d) x) (norm : ∀ t ∈ delta, (x t).2 0 = 1) :
    Arc (fun t => c.pixel (x t)) := by
  have n := h.nonneg
  have m := h.mark_wave hx (by linarith only [n])
  have close {t} (ht : t ∈ delta) :=
    abs_lt.mp (small_ofNat ((m.high ht).mono (by linarith only [n])) 16)
  rcases le_total (c.mark (x 0)) (3/16) with b|b
  · refine (Arc.const 0).congr fun t ht => (black ?_).symm
    linarith only [b, (close ht).2]
  have v {t} (ht : t ∈ delta) : c.Visit (x t) :=
    ⟨norm t ht, by linarith only [b, (close ht).1]⟩
  have f := h.root_flutter hx fun _ => v
  have o := v zero_mem_delta
  have bob := Poise.bob (W:=20000*d) (h.poise o o) (hx.mono (by linarith only [n]))
    (f.mono (by linarith only [n])) (by linarith only [n])
  have l := h.wave_tag (h.tide_land bob.toTide le_rfl (by linarith only [n]))
    (by linarith only [n]) (by linarith only [n])
  have t := (tint_wave m (by linarith only [n]) (by linarith only [n])).arc
  exact t.pair ((t.mul (f.arc.apply _).neg).pair (t.mul l.arc))

end Pilot

end Catalog

/-! ## Return to the slit -/

open Plate (slit band)

section
variable {R : Type} [Field R]

def normalize (x : Pt R) := Plate.zoom (x.2 0)⁻¹ x

def showAt (u : R) (y : Pixel R) : Pixel R := (y.1, u • y.2)

variable {x : Pt R}

theorem norm (hx : x.2 0 ≠ 0) : (normalize x).2 0 = 1 := inv_mul_cancel₀ hx

theorem unnorm (hx : x.2 0 ≠ 0) : Plate.zoom (x.2 0) (normalize x) = x := by
  rw [normalize, ← Plate.zoom_mul, mul_inv_cancel₀ hx, Plate.zoom_one]

theorem show_zero (u : R) : showAt u 0 = 0 := by simp [showAt]

end

namespace Raw

def display (r : Catalog ℝ) (ε : ℝ) (x : Pt ℝ) :=
  if 0 < x.2 0 then showAt (x.2 0) (pixel r ε (normalize x)) else 0

theorem lit {r : Catalog ℝ} {ε : ℝ} {x : Pt ℝ} (l : display r ε x ≠ 0) :
    0 < x.2 0 ∧ 1/4 < r.mark (normalize x) := by
  rw [display] at l
  split at l
  · refine ⟨by assumption, lt_of_not_ge fun m => l ?_⟩
    rw [black m, show_zero]
  · contradiction

end Raw

namespace Catalog

variable [Zoom]
section
variable (c : Catalog K) (x : Point)

def display :=
  if 0 < x.2 0 then showAt (x.2 0) (c.pixel (normalize x)) else 0

structure Live : Prop where
  pos : 0 < x.2 0
  active : 1/8 < c.mark (normalize x)

def solution := x.2 0 • c.root (normalize x)

end

variable {c : Catalog K} {d : ℝ} {r : Hy (Catalog ℝ)} {x : Point}
  {p : Plate.Frame K} {a : Ann K}

theorem Live.visit (l : c.Live x) : c.Visit (normalize x) := ⟨norm l.pos.ne', l.active⟩

theorem display_on (pos : 0 < x.2 0) :
    c.display x = showAt (x.2 0) (c.pixel (normalize x)) := ite_eq_left pos

theorem display_off (m : c.mark (normalize x) ≤ 1/4) : c.display x = 0 := by
  rw [display, black m, show_zero, ite_self]

theorem live (h : c.display x ≠ 0) : c.Live x :=
  ⟨Decidable.byContradiction fun n => h (ite_eq_right n),
    lt_trans (by norm_num) (lt_of_not_ge fun m => h (display_off m))⟩

theorem display_zoom {u} (h : 0 < u) :
    c.display (Plate.zoom u x) = showAt u (c.display x) := by
  have n : normalize (Plate.zoom u x) = normalize x := by
    rw [normalize, ← Plate.zoom_mul]
    simp only [Plate.zoom, Pi.smul_apply, smul_eq_mul, mul_inv_rev, inv_mul_cancel_right₀ h.ne']
    rfl
  rw [display, display, n]
  simp only [show (Plate.zoom u x).2 0 = u * x.2 0 by rfl, mul_pos_iff_of_pos_left h]
  split
  · simp only [showAt, mul_smul]
  · exact (show_zero _).symm

theorem Basic.low (h : Basic d c r) (l : c.Live x) {q} (n : Low q x.2) :
    Low (q+d) (x.2 0) := by
  intro e
  have a := e.smul_price (h.guard_price l.visit.ne).2
  apply n
  have j : x.2 0 • (normalize x).2 = x.2 := congr_arg Prod.snd (unnorm l.pos.ne')
  rwa [add_neg_cancel_right, j] at a

namespace Pilot

variable [GenericTheory] [ArcTheory] [IntegrationTheory] (h : Pilot d a p c r)
include h

theorem display_price (hx : x ∈ band) : Price (-d) (c.display x) := by
  rw [display]; split
  · rename_i pos
    have s := h.pixel_price (norm pos.ne')
    have n := (show ExactPrice 0 x.2 from hx).price
    exact ⟨s.fst, ((n.apply _).smul s.snd).mono (by rw [zero_add])⟩
  · exact .zero

variable [TransferTheory]

theorem display_read [RenderIntegrationTheory] {ε : Hy ℝ}
    (e : Ev (0 < ε)) (flat : Reads (0:K) ε) :
    ModelsOn c.display (Raw.display r ε) slit := by
  intro x hx y hr
  have a := hr.snd.apply 0
  by_cases pos : 0 < x.2 0
  · rw [display_on pos]
    have s := h.pixel_read e flat (norm pos.ne') (y:=normalize y)
      (hr.fst.pair ((a.inv pos.ne').smul hr.snd))
    exact (s.fst.pair (a.smul s.snd)).congr ((a.ev_pos pos).mono fun p => (ite_eq_left p).symm)
  rw [display, ite_eq_right pos]
  apply Reads.zero.congr
  by_contra z
  have l := (ev_not.mpr z).mono fun p => Raw.lit (Ne.symm p)
  have t := le_antisymm (not_lt.mp pos) (Reads.zero.le a (l.left.mono le_of_lt))
  obtain ⟨n, hn⟩ := readable (Triple K) (x:=(normalize y).2) h.readsM
    (l.mono fun p => (guard_raw ((by norm_num : (0:ℝ) < 1/4).trans p.2).ne').2)
  have j := (a.smul hn).eq hr.snd (l.mono fun p => congr_arg Prod.snd (unnorm p.1.ne'))
  rw [t, zero_smul] at j
  exact hx j.symm

end Pilot

/-! ## Display germs; keeping analytic width on a band

The display is zero wherever the positive-axial slice cannot be used
or it is too expensive to reach that slice. In particular normalization
introduces no singularity on slit fibers. -/

open Set Filter

structure Patch (c : Catalog K) (S : Set Point) : Prop where
  pos {y} : y ∈ S → 0 < y.2 0
  mark : Hol (fun y => c.mark (normalize y)) S
  hol : Hol c.display S
  sol : Hol c.solution (S ∩ {x | c.Live x})

namespace Pilot

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory]
  (h : Pilot d a p c r)
include h

private theorem patch {S : Set Point}
    (pos : ∀ x ∈ S, 0 < x.2 0)
    (fl : ∀ x, Arc x → MapsTo x delta S → Flutter (50000*d) (fun t => normalize (x t))) :
    c.Patch S where
  pos := pos _
  mark x hx m := (h.mark_wave (fl x hx m) (by linarith [h.nonneg])).arc
  hol x hx m := by
    have y := h.pixel_arc (fl x hx m) fun _ ht => norm (pos _ (m ht)).ne'
    exact (y.fst.pair ((hx.snd.apply 0).smul y.snd)).congr fun _ ht =>
      (display_on (pos _ (m ht))).symm
  sol x hx m := (hx.snd.apply _).smul
    (h.root_flutter (fl x hx (fun _ ht => (m ht).1)) (fun _ ht => (m ht).2.visit)).arc

theorem chart {v w} (n : ExactPrice v x.2) (hw : 50002*d + max v 0 ≤ w) :
    c.Patch (disc w x) ∨ ∀ y ∈ disc w x, ¬ c.Live y := by
  by_cases ex : ∃ z ∈ disc w x, c.Live z
  swap; · exact .inr (by simpa using ex)
  have b := h.nonneg
  have u := le_max_left v 0
  have o := le_max_right v 0
  have price {y} (hy : y ∈ disc w x) : ExactPrice v y.2 := by
    simpa only [Prod.snd_sub, sub_sub_cancel] using
      n.sub (((mem_disc.mp hy).snd.sub_symm).mono (by linarith))
  obtain ⟨z, hz, l⟩ := ex
  have low := h.low l (price hz).low
  have high {y} (hy : y ∈ disc w x) : High (v+d) (y.2 0 - z.2 0) := by
    rw [← disc_eq hz] at hy
    exact ((mem_disc.mp hy).snd.apply 0).mono (by linarith)
  left
  apply h.patch
  · intro y hy
    have e := (high hy).abs_lt low
    rw [abs_of_pos l.pos, abs_lt] at e
    linarith only [e.1]
  intro y hy m
  have ly : Low (v+d) ((y 0).2 0) := by
    simpa only [sub_sub_cancel] using low.sub (high (m zero_mem_delta)).sub_symm
  have f := Flutter.of_disc hy m
  have i := (f.snd.apply 0).inv (w:=50001*d) ly (by linarith) le_rfl (by linarith)
  have g := f.snd.wave (a:=-v) (w:=50001*d) (by rw [neg_neg]; exact (price (m zero_mem_delta)).price)
    (by linarith) (by linarith)
  exact (f.fst.mono (by linarith)).pair ((i.smul g).toFlutter.mono (by linarith))

theorem hol_band (hx : x ∈ band) {w} (hw : 50002*d ≤ w) : Hol c.display (disc w x) := by
  rcases h.chart hx (w:=w) (by simpa) with b|b
  · exact b.hol
  exact (Hol.const 0).congr fun _ hy =>
    (not_ne_iff.mp fun e => b _ hy (live e)).symm

private theorem slit_chart (hx : x ∈ slit) :
    (∃ S, c.Patch S ∧ NearZ x S) ∨ (∀ᶠ y in nhdsZ x, ¬ c.Live y) := by
  obtain ⟨_, n⟩ := exists_exact hx
  rcases h.chart n le_rfl with b|b
  · exact .inl ⟨_, b, .disc _ _⟩
  exact .inr ⟨_, fun y => b y⟩

end Pilot

private theorem smaller {u v : K} (l : u < v) : ∀ᶠ z in nhdsZ u, z < v := by
  obtain ⟨p, h⟩ := exists_exact (sub_pos.mpr l).ne'
  refine ⟨p, fun z hz => ?_⟩
  have j := (mem_disc.mp hz).abs_lt h.low
  rw [abs_of_pos (sub_pos.mpr l), abs_lt] at j
  change z < v
  linarith

private theorem larger [ArcTheory] {u v : K} (l : v < u) : ∀ᶠ z in nhdsZ u, v < z :=
  ((HolAt.id (x:=u)).neg.contAtZ.tendsto.eventually
    (smaller (neg_lt_neg l))).mono fun _ j => neg_lt_neg_iff.mp j

structure LitGerm (c : Catalog K) (x : Point) : Prop where
  hol : HolAt c.display x
  sol : HolAt c.solution x
  near : ∀ᶠ y in nhdsZ x, c.Live y
  collar : (∀ᶠ y in nhdsZ x, c.mark (normalize y) ≤ 3/4) ∨
    (∀ᶠ y in nhdsZ x, 1/2 ≤ c.mark (normalize y))

theorem LitGerm.live (g : c.LitGerm x) : c.Live x := mem_of_mem_nhdsZ g.near

theorem Pilot.germ [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory] [TransferTheory]
    (h : Pilot d a p c r) (hx : x ∈ slit) :
    c.LitGerm x ∨ c.display =ᶠ[nhdsZ x] (fun _ => 0) := by
  rcases h.slit_chart hx with ⟨S, b, n⟩|b
  swap; · exact .inr (b.mono fun _ k => not_ne_iff.mp fun e => k (live e))
  have t := (b.mark.atZ n).contAtZ.tendsto
  by_cases m : c.mark (normalize x) < 1/4
  · exact .inr ((t.eventually (smaller m)).mono fun _ f => display_off f.le)
  have l : ∀ᶠ y in nhdsZ x, c.Live y :=
    ((t.eventually (larger (by linarith only [m] : 1/8 < c.mark (normalize x)))).and
      (mem_nhdsZ.mpr n)).mono fun _ j => ⟨b.pos j.2, j.1⟩
  refine .inl ⟨b.hol.atZ n, b.sol.atZ (n.inter l), l, ?_⟩
  by_cases k : c.mark (normalize x) < 3/4
  · exact .inl ((t.eventually (smaller k)).mono fun _ => le_of_lt)
  exact .inr ((t.eventually (larger (by linarith only [k]))).mono fun _ => le_of_lt)

/-! ## Energetics. The mixed shell lemma transports the integral on the lit
region. In a transition region the correction to angular momentum is zero,
so multiplying the shell graph by a coat (longitude-independent) does not
affect conservation. -/

open Plate (Graft Fn drift)
open Plate.Graft (pen slide)

section
variable (c : Catalog K)

def graft : Graft K :=
  ⟨fun x => (c.display x).1, fun x => (c.display x).2.1, fun x => (c.display x).2.2⟩

def graph := Shell.graph c.paper c.solution
def dest := Shell.map c.paper c.solution

end

theorem cover_on (pos : 0 < x.2 0) : c.graft.cover x = c.coat (normalize x) :=
  congr_arg Prod.fst (display_on pos)

theorem H_on (pos : 0 < x.2 0) : c.graft.H x = c.graft.cover x * c.graph x := by
  rw [cover_on pos, graph, Shell.graph, paper, dx_mixed _ _ (.inl rfl)]
  change (c.display x).2.1 = _
  rw [display_on pos]
  simp only [showAt, pixel, Prod.smul_fst, solution, Pi.smul_apply, smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem cover_slide (t) : c.graft.cover (slide 1 t x) = c.graft.cover x := by
  change (c.display _).1 = (c.display _).1
  simp only [display, slide]
  split
  · simp [showAt, pixel, coat, mark, testArg, normalize, Plate.zoom]
  · rfl

private theorem cover_dx : Plate.dx c.graft.cover x 0 = 0 := by
  unfold Plate.dx
  rw [← difZ_const (c.graft.cover x) x (0:Point)]
  refine difZ_congr_line (.of_forall fun t => ?_)
  simp only [Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one]
  convert cover_slide (c:=c) (x:=x) t using 2
  exact Prod.ext rfl (add_zero _)

private theorem drift_congr {F G A B : Fn K} (e : F =ᶠ[nhdsZ x] G)
    (f : A =ᶠ[nhdsZ x] B) : drift F A x = drift G B x := by
  unfold drift Plate.charVec Plate.dx Plate.dp
  simp only [difZ_congr e, difZ_congr f]

private theorem drift_pen [ArcTheory] (F : Fn K) : drift F Graft.pen x = -Plate.dx F x 0 :=
  ((HasDifZ.id (x:=x) (v:=Plate.charVec F x)).snd.apply 0).difZ

namespace Pilot

variable [GenericTheory] [ArcTheory] [IntegrationTheory]
  (h : Pilot d a p c r)
include h

theorem axial_sol (l : c.Live x) : c.solution x 1 = x.2 0 := by
  rw [solution, Pi.smul_apply, h.axial l.visit, smul_eq_mul, mul_one]

theorem dest_pos (l : c.Live x) : 0 < ax (c.dest x) :=
  l.pos.trans_eq (h.axial_sol l).symm

omit [GenericTheory] [ArcTheory] [IntegrationTheory] in
theorem Y_on (l : c.Live x) : c.graft.Y x = x.2 0 * c.light (normalize x) := by
  rw [← h.glow l.visit]
  exact congr_arg (fun y => y.2.2) (display_on l.pos)

theorem integral_on (l : c.Live x) :
    (Graft.pen + c.graft.Y) x = c.integral (c.dest x) := by
  rw [integral, Pi.add_apply, h.Y_on l, light, ← tag_scale l.pos.ne',
    ← h.land_scale (show ax ((normalize x).1, c.root (normalize x)) ≠ 0 from h.up l.visit) l.pos.ne']
  exact congr_arg (· + c.tag (c.dest x)) (h.axial_sol l).symm

theorem solves (l : c.Live x) : c.trial x.1 (c.solution x) = (0, x.2) := by
  have t := (h.pass l.visit).ticket.solved
  change c.trial x.1 _ = _ at t
  rw [solution, h.trial_scale l.pos.ne', t]
  have e := congr_arg Prod.snd (unnorm l.pos.ne')
  exact Prod.ext (smul_zero _) e

variable [ElemTheory]

theorem regular (g : c.LitGerm x) : Shell.Regular c.paper c.lantern c.solution x := by
  have n := (h.dest_pos g.live).ne'
  refine ⟨h.hol_paper (z:=(x.1, c.solution x)) n, h.hol_lantern (z:=c.dest x) n,
    g.sol, g.near.mono (fun _ => h.solves), ?_⟩
  have v := g.live.visit
  change Function.Bijective (difZ (c.trial x.1) _)
  rw [solution, h.dif_trial_scale x.1 _ (h.up v) g.live.pos.ne']
  exact h.simple (x:=normalize x) (h.up v) (Root.Ticket.simple (h.pass v).ticket)

theorem raw_drift (g : c.LitGerm x) : drift c.graph (Graft.pen + c.graft.Y) x = 0 := by
  have e : Graft.pen + c.graft.Y =ᶠ[nhdsZ x] (fun y => c.integral (Shell.map c.paper c.solution y)) :=
    g.near.mono (fun _ => h.integral_on)
  have n : 0 < ax (Shell.map c.paper c.solution x) := h.dest_pos g.live
  rw [drift_congr .rfl e, graph, (h.regular g).drift (h.hol_integral n.ne'),
    h.br h.toDeck h.m n, mul_zero]

theorem lit_drift (g : c.LitGerm x) : drift c.graft.H (Graft.pen + c.graft.Y) x = 0 := by
  have e : c.graft.H =ᶠ[nhdsZ x] (fun y => c.graft.cover y * c.graph y) :=
    g.near.mono fun _ l => H_on l.pos
  have orig := h.raw_drift g
  rcases g.collar with cold|hot
  · have f : Graft.pen + c.graft.Y =ᶠ[nhdsZ x] Graft.pen := by
      filter_upwards [g.near, cold] with y l b
      rw [Pi.add_apply, h.Y_on l, h.dark l.visit b, mul_zero, add_zero]
    rw [drift_congr .rfl f, drift_pen, neg_eq_zero] at orig
    have H : HolAt c.graph x := (h.regular g).hol_graph
    have C : HolAt c.graft.cover x := g.hol.fst
    have d := cover_dx (c:=c) (x:=x)
    unfold Plate.dx at d orig
    rw [drift_congr e f, drift_pen, neg_eq_zero, Plate.dx, C.difZ_mul H, d, orig]
    simp
  · have u : c.graft.H =ᶠ[nhdsZ x] c.graph := by
      filter_upwards [g.near, hot, e] with y l b e
      rw [e, cover_on l.pos, coat, tint_on b, one_mul]
    rwa [drift_congr u .rfl]

theorem integral [TransferTheory] (hx : x ∈ slit) :
    drift c.graft.H (Graft.pen + c.graft.Y) x = 0 := by
  rcases h.germ hx with g|e
  · exact h.lit_drift g
  have H : c.graft.H =ᶠ[nhdsZ x] (fun _ => 0) :=
    e.mono fun _ t => congr_arg (fun y => y.2.1) t
  have Y : Graft.pen + c.graft.Y =ᶠ[nhdsZ x] Graft.pen :=
    e.mono fun _ t => add_eq_left.mpr (congr_arg (fun y => y.2.2) t)
  rw [drift_congr H Y, drift_pen, Plate.dx, difZ_const, neg_zero]

end Pilot

/-! ## The stamped rendering and its specification -/

omit [Zoom] in
def camera (r : Catalog ℝ) (f : Plate.Frame ℝ) : Plate.Stamp :=
  ⟨f, fun s =>
    let F := Raw.display r (RawRender.tiny |s|)
    ⟨fun x => (F x).1, fun x => (F x).2.1, fun x => (F x).2.2⟩⟩

namespace Pilot

variable (h : Pilot d a p c r)
include h

theorem support (hx : ¬ c.graft.ZeroAt x) : p.Inside (a.x (x.1 2)) :=
  have l : c.Live x := live (by
    simpa only [Graft.ZeroAt, graft, ← Prod.mk_eq_zero, Prod.mk.eta] using hx)
  h.slot (x:=normalize x) l.visit

theorem full (ne : c.graft.cover x ≠ 1) : c.graft.Y x = 0 := by
  by_cases e : c.display x = 0
  · exact congr_arg (fun y => y.2.2) e
  have l := live e
  rw [cover_on l.pos] at ne
  rw [h.Y_on l, (h.full_or_dark l.visit).resolve_left ne, mul_zero]

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

theorem smallY : |c.graft.Y x| ≤ 1 / 10000000 * |Graft.pen x| := by
  change |(c.display x).2.2| ≤ _ * |x.2 0|
  rw [display]
  split
  · rename_i pos
    change |x.2 0 * (c.pixel (normalize x)).2.2| ≤ _
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.small (norm pos.ne')) (abs_nonneg _)
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem slide {i : Fin 4} {t} (j : (tempo p).Deck (Pi.single i t)) (x) :
    c.display (Graft.slide i t x) = c.display x := by
  simp only [display, Graft.slide]
  split
  · rename_i pos
    exact congr_arg (showAt _) (h.translate (x:=normalize x) j (norm pos.ne'))
  · rfl

private theorem time {t} (j : Plate.Turn p.freq t) (x) :
    c.display (Plate.shift t x) = c.display x :=
  h.slide (i:=0) (by constructor <;> simp [tempo, T.Glide.Turn, IntK.zero]; exact j) x

private theorem loop {t} (j : Plate.Turn 1 t) (x) : c.display (Graft.slide 3 t x) = c.display x :=
  h.slide (by
    rw [Plate.Turn, one_mul] at j
    constructor <;> simp [T.Glide.Turn, IntK.zero]; exact j) x

private theorem spin {t} (j : Plate.Turn p.m t) (x) : c.display (Graft.slide 1 t x) = c.display x :=
  h.slide (by constructor <;> simp [tempo, T.Glide.Turn, IntK.zero]; exact j) x

private theorem long {t} (j : Plate.Turn 1 t) (x) : c.display (Graft.slide 1 t x) = c.display x :=
  h.spin (by
    rw [Plate.Turn, one_mul] at j
    rw [Plate.Turn, mul_div_assoc]
    exact h.m.mul j) x

variable [TransferTheory] [RenderIntegrationTheory] [FilterTheory]
  {w : ℝ} {f : Hy (Plate.Frame ℝ)}

theorem inscribed (hw : 0 ≤ w) : Plate.Inscribed (camera r f) w c.graft := by
  intro b g t s e m
  obtain ⟨pos, flat⟩ := RawRender.tiny_spec (hw.trans_lt g)
    (m.abs.ev_pos (abs_pos.mpr e.ne_zero)) (m.abs.exactPrice_iff.mp e.abs)
  have F := h.display_read pos (reads_zero_iff.mpr flat)
  exact ⟨fun _ hx _ hr => (F hx hr).fst,
    fun _ hx _ hr => (F hx hr).snd.fst,
    fun _ hx _ hr => (F hx hr).snd.snd⟩

variable [ElemTheory]

theorem good (width : 50002*d ≤ w) : c.graft.Good w p := by
  have n := h.nonneg
  have hw : 0 ≤ w := by linarith
  have l := Pack.repsStandard (h.inscribed (f:=default) hw)
  have hol {x} (hx : x ∈ band) := h.hol_band hx width
  have price {x} (hx : x ∈ band) := (h.display_price hx).mono (by linarith : -w ≤ -d)
  exact {
    regular_cover := ⟨hw,
      fun {z} _ _ u => by
        have e := congr_arg Prod.fst (display_zoom (c:=c) (x:=z) u)
        exact e,
      fun _ hx => (hol hx).fst,
      (l.cover.mono Plate.band_subset_slit).lifts,
      fun _ hx => (price hx).fst⟩
    regular_H := ⟨hw,
      fun {z} _ _ u => congr_arg (fun y => y.2.1) (display_zoom (c:=c) (x:=z) u),
      fun _ hx => (hol hx).snd.fst,
      (l.H.mono Plate.band_subset_slit).lifts,
      fun _ hx => (price hx).snd.fst⟩
    regular_Y := ⟨hw,
      fun {z} _ _ u => congr_arg (fun y => y.2.2) (display_zoom (c:=c) (x:=z) u),
      fun _ hx => (hol hx).snd.snd,
      (l.Y.mono Plate.band_subset_slit).lifts,
      fun _ hx => (price hx).snd.snd⟩
    time_cover := fun _ j x _ => congr_arg Prod.fst (h.time j x)
    time_H := fun _ j x _ => congr_arg (fun y => y.2.1) (h.time j x)
    time_Y := fun _ j x _ => congr_arg (fun y => y.2.2) (h.time j x)
    full := fun _ _ => h.full }

theorem fit (width : 50002*d ≤ w) : c.graft.AnnFit w p a where
  toGood := h.good width
  axial _ _ := cover_slide
  spin_H _ j x _ := congr_arg (fun y => y.2.1) (h.spin j x)
  spin_Y _ j x _ := congr_arg (fun y => y.2.2) (h.spin j x)
  longitude_H _ j x _ := congr_arg (fun y => y.2.1) (h.long j x)
  longitude_Y _ j x _ := congr_arg (fun y => y.2.2) (h.long j x)
  loop_cover _ j x _ := congr_arg Prod.fst (h.loop j x)
  loop_H _ j x _ := congr_arg (fun y => y.2.1) (h.loop j x)
  loop_Y _ j x _ := congr_arg (fun y => y.2.2) (h.loop j x)
  support _ _ := h.support
  integral _ := h.integral
  small _ _ := h.smallY

end Pilot
end Catalog

/-! ## Conclusion -/

open Catalog

/-- License for single stamps. -/
@[instance_reducible] def single : Rule where
  lic A P s := ∃ r, Valid A P s.frame r ∧ camera r s.frame = s

/-- Durable license. -/
@[instance_reducible] def rule : Rule := Pack.extend single

variable [ArcTheory] [GenericTheory] [ElemTheory] [IntegrationTheory]
  [TransferTheory] [FilterTheory] [RenderIntegrationTheory]

theorem single_sound : @IslandTheory single := by
  refine @IslandTheory.mk single ?_
  intro _ w hw A P a ha hp s sane lic p link price freq m int
  obtain ⟨r, k⟩ := ev_exists.mp lic
  have e : Pack.Basis w a A P p s.frame := ⟨hw, ha, hp, sane, link, price, freq, m, int⟩
  have h := pilot e k.left
  have width : 50002 * fee w ≤ w := by norm_num [fee, decades]; linarith
  refine ⟨_, h.fit width, ?_⟩
  intro d hd t u et rt
  have g := h.inscribed (f:=s.frame) hw d hd t u et rt
  exact ⟨fun _ hx _ hr => (g.cover hx hr).congr (k.right.mono fun l => by simp only [l]),
    fun _ hx _ hr => (g.H hx hr).congr (k.right.mono fun l => by simp only [l]),
    fun _ hx _ hr => (g.Y hx hr).congr (k.right.mono fun l => by simp only [l])⟩

theorem sound : @IslandTheory rule := Pack.extend_sound single_sound

theorem parcel [Zoom] {b : ℝ} {η : K} {i : Station}
    {r : Hy (Catalog ℝ)} {a : Ann K} {p : Plate.Frame K} {H : Graph}
    {w : ℝ} {A D : Hy ℝ} {f : Hy (Plate.Frame ℝ)}
    (e : Pack.Basis w a A D p f) (star : Star b η a p H i) (s : Ev (Stored f r))
    (k : Deposit b η i (Catalog.read r) r) :
    Pack.Parcel single w A D f H i.footprint {x | i.Hot x} (camera r f) := by
  let c := Catalog.read r
  have v := k.valid star e s
  have h := pilot e v
  refine ⟨v.mono (fun l => ⟨rfl, _, l, rfl⟩), ?_, c.graft, h.inscribed e.hw, ?_, ?_⟩
  · intro y l
    have b : Ev (0 < y.2 0 ∧ 1/4 < r.mark (normalize y)) := l.mono (by
      rintro _ ⟨u, l⟩
      exact Raw.lit (ε:=RawRender.tiny |u|) l)
    obtain ⟨x, hp, hn, hm⟩ := k.reduce e s (b.right.mono fun l =>
      (lt_trans (by norm_num) l).ne')
    have m := (Reads.one.div (.ofNat 4) (by norm_num)).le hm (b.right.mono le_of_lt)
    have t := k.active star ((hn.apply 0).eq .one (b.left.mono fun p => norm p.ne'))
      (lt_of_lt_of_le (by norm_num) m).ne'
    exact ⟨_, ⟨x, t, rfl⟩, hp⟩
  · intro x hx
    by_cases n : c.display x = 0
    · simp [graft, n]
    have l := live n
    have m := star.solves (k.active star l.visit.norm l.visit.ne)
    have seed : c.root (normalize x) = c.seed (normalize x) :=
      Root.Ticket.eq (h.pass l.visit).ticket (Root.mem_self h.rad_pos) (k.root star m)
    have y : H (normalize x) = (x.2 0)⁻¹ * H x :=
      star.conicH hx (by have := l.pos; positivity)
    replace seed : c.root (normalize x) = i.seed (normalize x) :=
      seed.trans (k.seed_eq m.seed)
    rw [H_on l.pos, graph, Shell.graph, paper, dx_mixed _ _ (.inl rfl)]
    simp only [solution, seed, Pi.smul_apply, smul_eq_mul, m.energy, y, mul_neg, neg_neg,
      mul_inv_cancel_left₀ l.pos.ne']
  · rintro x _ ⟨p, m⟩
    have u : c.mark (normalize x) = 1 := (k.mark_eq star (norm p.ne')).trans m
    rw [cover_on p, coat, u, tint_on (by norm_num)]

theorem birth : @BirthTheory rule :=
  @BirthTheory.mk rule fun _ _ _ _ _ _ _ h =>
    assemble single_sound (fun f r => camera r f) (fun e => parcel e) h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Ray.Island.rule
  SmoothBranching.ADS.Ext.J.Ray.Island.sound SmoothBranching.ADS.Ext.J.Ray.Island.birth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island
