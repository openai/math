module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway.Center
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Launching the Rosen chart

Optical pocket geometry for the annulus. Under a fixed Setup,
we previously chose labels and tilt on a section. Now:

* Complete to null launch momenta by the quadratic formula.
* Use short flight; the first variation gives exact Rosen identities
  across the chart.
* Invert the position chart and also the version recording only Y in
  addition to the labels; we have exact star linearizations and the
  quantitative Pad lemma.
* Translation identities and price estimates.
* Pitch signature (`yaw`) on the short window.
* Signals allow rendering.

All over K; real recipes just for rendering, not claims there. Names
throughout refer to the single short chord sector of `D.Geo.Chord`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped ZoomCalc.FPrice ZoomCalc.KRing KArith
open Ultra ZoomCalc T.Glide Set
open scoped Matrix

open DSL

attribute [local instance] Loom.toArcTheory Loom.toElemTheory Loom.toGenericTheory
  Loom.toTransferTheory Loom.toFilterTheory Loom.toSolveTheory Loom.toMeridianTheory
  Loom.toPocketTheory Loom.toLocate

namespace Kit
variable {R : Type} [Field R] [Roots R] (r : Kit R)

/-! ## Launch data -/

def co (l : Launch R) : Mat R := (r.g (r.vertex l))⁻¹

/-- Trial covector, exact on the section. -/
def trial (l : Launch R) : Vec R :=
  r.P + (r.x l / r.χ) • Pi.single 2 1

/-- The null condition for trial plus t times dY will read
`a t² - 2 b t + c = 0`. -/
def a (l : Launch R) : R := r.co l 3 3
def b (l : Launch R) : R := -(r.co l *ᵥ r.trial l) 3
def c (l : Launch R) : R := r.trial l ⬝ᵥ r.co l *ᵥ r.trial l

def rad (l : Launch R) : R := r.b l ^ 2 - r.a l * r.c l

def denom (l : Launch R) : R := r.b l + root (r.rad l)

def charge (l : Launch R) : Vec R :=
  r.trial l + (r.c l / r.denom l) • Pi.single 3 1

def velo (l : Launch R) : Vec R := -(r.co l *ᵥ r.charge l)

def launch (l : Launch R) : Vec R × Vec R := (r.vertex l, r.velo l)

def trip (p : Coord R) := (r.launch p.1, p.2)
def ride (p : Coord R) := r.f.run (r.trip p)
def pos (p : Coord R) := (r.ride p).1
def vel (p : Coord R) := (r.ride p).2

def Y (p : Coord R) := r.pos p 3
def aim (p : Coord R) := (p.1, r.Y p)

end Kit

namespace Setup
open scoped Shore ZoomCalc.ZRead
variable [Zoom] [Loom] (s : Setup) {l : Launch K} {z : K × K} {a : Coord K}

/-- Outer deck, wider than the broad window. -/
def Ticket (l : Launch K) : Prop := High (4 * s.p.buffer) (l 2 - s.r.y)

def Deck (a : Coord K) : Prop := s.Aisle (4 * s.p.buffer) a

theorem ticket (hl : l ∈ disc (4 * s.p.buffer) (s.r.mark z)) : s.Ticket l :=
  (mem_disc.mp hl).apply 2

theorem ticket_disc (hl : s.Ticket l) :
    l ∈ disc (4 * s.p.buffer) (s.r.mark (s.peg l)) := s.peg_disc hl

theorem deck (ha : a ∈ s.p.window s.y) : s.Deck a :=
  (s.window ha).mono (by karith [s.room])

theorem deck_ticket (hl : s.Ticket l) : s.Deck (l, 0) := ⟨hl, High.zero⟩

theorem deck_star (z) : s.Deck (s.r.star z) := s.star z

theorem deck_disc (ha : s.Deck a) : a ∈ disc (4 * s.p.buffer) (s.r.star (s.peg a.1)) :=
  Aisle.star ha

theorem near (ha : s.Deck a) {b} (hb : b ∈ disc (4 * s.p.buffer) a) : s.Deck b := Aisle.near ha hb

/-! ### Bounds to complete to null -/

theorem x (hl : s.Ticket l) : Price (4 * s.p.buffer) (s.r.x l) := s.dx (High.price hl)

theorem vertex_hall (hl : s.Ticket l) : Hall s.p.cost (s.r.vertex l) :=
  (s.x hl).high (by karith [s.room])

theorem vertex_near (hl : l ∈ disc (4 * s.p.buffer) (s.r.mark z)) :
    s.r.vertex l ∈ disc s.p.cost (s.r.origin z) :=
  disc_anti (by karith [s.room]) (s.vertex_disc (by karith [s.room]) hl)

theorem gi : Price 0 s.r.g₀⁻¹ := g_inv_price s.close

theorem co (hl : s.Ticket l) : Price 0 (s.r.co l) :=
  g_inv_price (s.air.close (s.vertex_hall hl))

theorem co_delta (hl : s.Ticket l) :
    Price (2 * s.p.buffer) (s.r.co l - s.r.g₀⁻¹) := by
  have h := s.ticket_disc hl
  have d := s.air.inv (s.hall (s.peg l))
  rw [← s.origin (s.peg l)]
  exact (d.hol.price_sub_disc d.bound (s.vertex_near h) mem_disc_self
    (mem_disc.mp (s.vertex_disc (by karith [s.room]) h)).price).mono (by karith [s.room])

theorem trial_delta (hl : s.Ticket l) :
    Price (2 * s.p.buffer) (s.r.trial l - s.r.P) := by
  rw [Kit.trial, add_sub_cancel_left]
  fprice [s.x hl, s.χ, price_axis (2 : Fin 4)] with [s.room]

theorem raise_delta (hl : s.Ticket l) {p} (hp : Price (2 * s.p.buffer) (p - s.r.P)) :
    Price (2 * s.p.buffer) (s.r.co l *ᵥ p - -s.r.v) := by
  rw [← s.dual]
  rw [← sub_add_sub_cancel _ (s.r.co l *ᵥ s.r.P), ← Matrix.mulVec_sub, ← Matrix.sub_mulVec]
  fprice [hp, s.co_delta hl, s.co hl, s.P]

theorem b_delta (hl : s.Ticket l) :
    Price (2 * s.p.buffer) (s.r.b l - s.r.v 3) := by
  have h := (s.raise_delta hl (s.trial_delta hl)).apply 3
  rw [Kit.b, show -_ - s.r.v 3 = -((s.r.co l *ᵥ s.r.trial l) 3 - -s.r.v 3) by karith]
  exact h.neg

theorem b_range (hl : s.Ticket l) : s.r.b l ∈ Icc 0.98 1.02 := by
  kshore [s.v3, speck ((s.b_delta hl).high (by karith [s.room]))]

theorem c (hl : s.Ticket l) : Price (2 * s.p.buffer) (s.r.c l) := by
  have p : Price 0 (s.r.trial l) := by
    rw [← sub_add_cancel (s.r.trial l) s.r.P]
    fprice [s.trial_delta hl, s.P] with [s.room]
  have t : s.r.P ⬝ᵥ -s.r.v = 0 := by rw [dotProduct_neg, s.null, neg_zero]
  rw [← sub_zero (s.r.c l), ← t, Kit.c, ← sub_add_sub_cancel _ (s.r.trial l ⬝ᵥ -s.r.v),
    ← dotProduct_sub, ← sub_dotProduct]
  fprice [p, s.raise_delta hl (s.trial_delta hl), s.trial_delta hl, s.v]

theorem rad (hl : s.Ticket l) : s.r.rad l ∈ disc 0 (s.r.v 3 ^ 2) := by
  have a : Price 0 (s.r.a l) := s.co hl 3 3
  rw [mem_disc, Kit.rad, sub_right_comm]
  fprice +diff [s.b_delta hl, s.v, s.c hl, a] with [s.room]

theorem rad_range (hl : s.Ticket l) : s.r.rad l ∈ Icc 0.9 1.1 := by
  kshore [s.v3 * s.v3, speck (mem_disc.mp (s.rad hl))]

theorem root_sq (hl : s.Ticket l) : (Roots.root (s.r.rad l)) ^ 2 = s.r.rad l :=
  K.sq_sqrt (by kshore [s.rad_range hl])

theorem denom (hl : s.Ticket l) : ExactPrice 0 (s.r.denom l) := by
  have t : 0 ≤ Roots.root (s.r.rad l) := K.sqrt_nonneg _
  apply substantial
  unfold Kit.denom
  kshore [s.b_range hl, t, s.root_sq hl, s.rad_range hl, sq_nonneg (Roots.root (s.r.rad l) - 1)]

theorem charge_delta (hl : s.Ticket l) :
    Price (2 * s.p.buffer) (s.r.charge l - s.r.P) := by
  rw [Kit.charge, add_sub_right_comm]
  fprice [s.trial_delta hl, s.c hl, s.denom hl, price_axis (3 : Fin 4)]

theorem velo_delta (hl : s.Ticket l) :
    Price (2 * s.p.buffer) (s.r.velo l - s.r.v) := by
  rw [Kit.velo, show -_ - s.r.v = -((s.r.co l *ᵥ s.r.charge l) - -s.r.v) by abel]
  exact (s.raise_delta hl (s.charge_delta hl)).neg

/-! ### Null completion and tangential identities -/

theorem quadratic (hl : s.Ticket l) :
    s.r.c l - 2 * s.r.b l * (s.r.c l / s.r.denom l) +
      s.r.a l * (s.r.c l / s.r.denom l) ^ 2 = 0 := by
  have e : s.r.denom l ^ 2 - 2 * s.r.b l * s.r.denom l = -(s.r.a l * s.r.c l) := by
    rw [Kit.denom]
    karith [s.root_sq hl, show s.r.rad l = s.r.b l ^2 - s.r.a l * s.r.c l from rfl]
  kring [e, (s.denom hl).ne_zero]

theorem null_charge (hl : s.Ticket l) :
    s.r.charge l ⬝ᵥ s.r.co l *ᵥ s.r.charge l = 0 := by
  have sym : (s.r.co l)ᵀ = s.r.co l := by
    have e : (s.r.g (s.r.vertex l))ᵀ = s.r.g (s.r.vertex l) := (s.air.close (s.vertex_hall hl)).symm
    rw [Kit.co, Matrix.transpose_nonsing_inv, e]
  rw [Kit.charge, add_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, dot_dual sym _ (Pi.single 3 1), dotProduct_single, mul_one,
    smul_dotProduct, dotProduct_add, dotProduct_smul, single_dotProduct, single_dotProduct,
    one_mul, one_mul, Matrix.mulVec_single_one]
  have e : (s.r.co l *ᵥ s.r.trial l) 3 = -s.r.b l := (neg_neg _).symm
  rw [e]
  change s.r.c l + _ * _ + _ * (_ + _ * s.r.a l) = _
  karith [s.quadratic hl]

theorem charge (hl : s.Ticket l) :
    Flyer.momentum s.p.b (s.r.launch l) = -s.r.charge l := by
  have det : (s.r.g (s.r.vertex l)).det ≠ 0 := s.air.det (s.vertex_hall hl)
  change s.r.g (s.r.vertex l) *ᵥ s.r.velo l = _
  rw [Kit.velo, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Kit.co,
    Matrix.mul_nonsing_inv _ det.isUnit, Matrix.one_mulVec]

theorem kinetic (hl : s.Ticket l) : Flyer.kinetic s.p.b (s.r.launch l) = 0 := by
  rw [Flyer.kinetic, s.charge hl]
  simp [Kit.launch, Kit.velo, s.null_charge hl]

theorem charge0 (l) : s.r.charge l 0 = 1 := by simp [Kit.charge, Kit.trial, s.P0]

theorem charge1 (l) : s.r.charge l 1 = s.r.q := by simp [Kit.charge, Kit.trial, Kit.q]

theorem tangent (l) {u : Vec K} (hu : u 3 = 0) :
    s.r.charge l ⬝ᵥ u = s.r.P ⬝ᵥ u + s.r.x l / s.r.χ * u 2 := by
  simp [Kit.charge, Kit.trial, add_dotProduct, smul_dotProduct, hu]

theorem potential (l d) : s.r.charge l ⬝ᵥ s.r.dv (s.r.x l) d = d 0 := by
  rw [s.tangent l (s.dv3 ..), s.P_dv]
  exact sub_add_cancel ..

theorem trial_mark (z) : s.r.trial (s.r.mark z) = s.r.P := by
  simp [Kit.trial, s.x_mark]

theorem co_mark (z) : s.r.co (s.r.mark z) = s.r.g₀⁻¹ := by
  rw [Kit.co, s.vertex_mark, s.origin]

theorem velo_mark (z) : s.r.velo (s.r.mark z) = s.r.v := by
  have t : s.r.c (s.r.mark z) = 0 := by
    rw [Kit.c, s.trial_mark, s.co_mark, s.dual, dotProduct_neg, s.null, neg_zero]
  simp [Kit.velo, Kit.charge, t, s.trial_mark, s.co_mark, s.dual]

theorem velo_slide (hl : s.Ticket l) (t z) :
    s.r.velo (l + s.r.shift t z) = s.r.velo l := by
  have u : s.r.trial (l + s.r.shift t z) = s.r.trial l := by simp [Kit.trial, s.x_slide]
  have g : s.r.g (s.r.vertex (l + s.r.shift t z)) = s.r.g (s.r.vertex l) := by
    rw [s.vertex_slide]; exact s.air.shift (s.vertex_hall hl) t z
  have m : s.r.co (l + s.r.shift t z) = s.r.co l := congrArg Inv.inv g
  simp only [Kit.velo, Kit.charge, Kit.denom, Kit.rad, Kit.a, Kit.b, Kit.c, u, m]

/-! ### Analyticity and reading -/

theorem hol_launch (z) :
    Hol s.r.launch (disc (4 * s.p.buffer) (s.r.mark z)) := by
  let D := disc (4 * s.p.buffer) (s.r.mark z)
  have g : Hol s.r.co D := (s.air.inv (s.hall z)).hol.comp s.hol_vertex (fun _ => s.vertex_near)
  have t : Hol s.r.trial D :=
    (Hol.const _).add ((s.hol_x.div (.const _) (fun _ _ => s.χ)).smul (.const _))
  have a : Hol s.r.a D := (g.apply 3).apply 3
  have b : Hol s.r.b D := ((g.mulVecZ t).apply 3).neg
  have c : Hol s.r.c D := t.dotZ (g.mulVecZ t)
  have p : Low 0 (s.r.v 3 ^ 2) := by zprice [s.vy]
  have d : Hol s.r.denom D := b.add ((hol_sqrt p).comp ((b.pow 2).sub (a.mul c))
    (fun _ h => s.rad (s.ticket h)))
  have u : Hol s.r.charge D := t.add ((c.div d (fun _ h => s.denom (s.ticket h))).smul (.const _))
  exact s.hol_vertex.pair (g.mulVecZ u).neg

theorem Signal.launch {s : Setup} {m} (h : s.Signal m)
    (hl : s.Ticket l) {x : Hy (Launch ℝ)} (p : Reads l x) :
    Reads (s.r.launch l) (m.launch x) := by
  have sing (i : Fin 4) : Reads (Pi.single i 1 : Vec K) (Pi.single i 1) := by
    intro j
    simp only [Pi.single_apply]; split
    · exact .one
    · exact .zero
  have hall := s.vertex_hall hl
  have g : Reads (s.r.co l) (m.co x) := (h.g hall (h.vertex p)).inv_mat (s.air.det hall)
  have t : Reads (s.r.trial l) (m.trial x) :=
    h.P.add (((h.x p).div h.χ s.χ.ne_zero).smul (sing _))
  have a : Reads (s.r.a l) (m.a x) := g 3 3
  have b : Reads (s.r.b l) (m.b x) := (g.mulVec t 3).neg
  have c : Reads (s.r.c l) (m.c x) := by unfold Kit.c; zread [g, t]
  have d : Reads (s.r.denom l) (m.denom x) := b.add (((b.pow 2).sub (a.mul c)).sqrt)
  exact (h.vertex p).pair (g.mulVec (t.add ((c.div d (s.denom hl).ne_zero).smul (sing _)))).neg

/-! ## Flight -/

theorem ready (hl : s.Ticket l) : Flyer.Ready s.p.cost (s.r.launch l) := by
  refine ⟨(s.x hl).high (by karith [s.room]), ?_⟩
  change Price _ (s.r.velo l)
  rw [← sub_add_cancel (s.r.velo l) s.r.v]
  fprice [s.velo_delta hl, s.v] with [s.room]

theorem launch_mark (z) :
    s.r.launch (s.r.mark z) = (s.r.origin z, s.r.v) :=
  Prod.ext (s.vertex_mark _) (s.velo_mark _)

theorem board (ha : s.Deck a) : s.r.trip a ∈ Flyer.routes s.p.cost :=
  ⟨s.ready ha.1, ha.2.mono (by karith [s.room])⟩

theorem board_near (ha : a ∈ disc (4 * s.p.buffer) (s.r.star z)) :
    s.r.trip a ∈ disc (1e6 * s.p.cost) (s.r.trip (s.r.star z)) := by
  have l := (mem_disc.mp ha).fst
  rw [Kit.trip, Kit.star, Kit.trip, s.launch_mark, disc_prod, disc_prod]
  exact ⟨⟨disc_anti (by karith [s.room]) (s.vertex_disc (by karith [s.room]) l),
    (s.velo_delta (s.aisle ha).1).high (by karith [s.room])⟩,
    (mem_disc.mp ha).snd.mono (by karith [s.room])⟩

theorem hol_ride (z) : Hol s.r.ride (disc (4 * s.p.buffer) (s.r.star z)) :=
  (s.fly.regular.hol _ (s.board (s.deck_star z))).comp
    (((s.hol_launch z).comp Hol.id.fst (fun a (ha : a ∈ disc (4 * s.p.buffer) (s.r.star z)) =>
      (mem_disc.mp ha).fst)).pair Hol.id.snd)
    (fun _ => s.board_near)

theorem hol_pos (z) : Hol s.r.pos (disc (4 * s.p.buffer) (s.r.star z)) :=
  (s.hol_ride z).fst

theorem hol_vel (z) : Hol s.r.vel (disc (4 * s.p.buffer) (s.r.star z)) :=
  (s.hol_ride z).snd

theorem at_launch (hl : s.Ticket l) : HolAt s.r.launch l :=
  (s.hol_launch _).at_disc (s.ticket_disc hl)

theorem at_pos (ha : s.Deck a) : HolAt s.r.pos a :=
  (s.hol_pos _).at_disc (s.deck_disc ha)

theorem at_vel (ha : s.Deck a) : HolAt s.r.vel a :=
  (s.hol_vel _).at_disc (s.deck_disc ha)

theorem Signal.ride {s : Setup} {m} (h : s.Signal m)
    (ha : s.Deck a) {x : Hy (Coord ℝ)} (p : Reads a x) :
    Reads (s.r.ride a) (m.ride x) :=
  h.f (s.board ha) ((h.launch ha.1 p.fst).pair p.snd)

theorem Signal.pos {s : Setup} {m} (h : s.Signal m)
    (ha : s.Deck a) {x : Hy (Coord ℝ)} (p : Reads a x) :
    Reads (s.r.pos a) (m.pos x) :=
  (h.ride ha p).fst

theorem cabin (ha : s.Deck a) : Hall s.p.cost (s.r.pos a) :=
  s.air.hall (s.fly.ready (s.board ha))

theorem price_vel (ha : s.Deck a) : Price 0 (s.r.vel a) :=
  (s.fly.ready (s.board ha)).2

theorem pos_near (ha : a ∈ disc (4 * s.p.buffer) (s.r.star z)) :
    s.r.pos a ∈ disc s.p.cost (s.r.origin z) :=
  disc_subset (s.vertex_near (mem_disc.mp ha).fst)
    ((s.fly.change (s.board (s.aisle ha))).fst.mono (by karith [s.room]))

theorem pos_launch (hl : s.Ticket l) : s.r.pos (l, 0) = s.r.vertex l :=
  congrArg Prod.fst (s.fly.launch (s.ready hl))

theorem vel_launch (hl : s.Ticket l) : s.r.vel (l, 0) = s.r.velo l :=
  congrArg Prod.snd (s.fly.launch (s.ready hl))

theorem pos_star (z) : s.r.pos (s.r.star z) = s.r.origin z :=
  (s.pos_launch (s.deck_star z).1).trans (s.vertex_mark _)

theorem vel_star (z) : s.r.vel (s.r.star z) = s.r.v :=
  (s.vel_launch (s.deck_star z).1).trans (s.velo_mark _)

theorem pos_delta (ha : a ∈ disc (4 * s.p.buffer) (s.r.star z)) :
    Price 0 (s.r.pos a - s.r.pos (s.r.star z)) := by
  rw [s.pos_star]
  exact (mem_disc.mp (s.pos_near ha)).price.mono s.h.cost_pos.le

theorem ride_slide (ha : s.Deck a) (t z) :
    s.r.ride (s.r.slide t z a) = Flyer.translate t z (s.r.ride a) := by
  have e : s.r.trip (s.r.slide t z a) =
      (Flyer.translate t z (s.r.trip a).1, (s.r.trip a).2) :=
    Prod.ext (Prod.ext (s.vertex_slide ..) (s.velo_slide ha.1 ..)) rfl
  rw [Kit.ride, e]
  exact s.fly.equiv (s.board ha) t z

theorem pos_slide (ha : s.Deck a) (t z) :
    s.r.pos (s.r.slide t z a) = slide t z (s.r.pos a) :=
  congrArg Prod.fst (s.ride_slide ha t z)

theorem Y_slide (ha : s.Deck a) (t z) :
    s.r.Y (s.r.slide t z a) = s.r.Y a := by
  rw [Kit.Y, s.pos_slide ha]; exact add_zero _

/-! ### Derivatives -/

theorem has_ride (ha : s.Deck a) (d) :
    HasDifZ s.r.ride a d
      (difZ s.f.run (s.r.trip a) (difZ s.r.launch a.1 d.1, d.2)) := by
  have e := HasDifZ.id (x := a) (v := d)
  exact ((e.fst.comp (s.at_launch ha.1)).pair e.snd).comp
    ⟨_, s.fly.regular.hol _ (s.board ha)⟩

theorem ode (ha : s.Deck a) :
    HasDifZ s.r.ride a (0, 1) (s.r.vel a, -connection s.r.g (s.r.pos a) (s.r.vel a)) := by
  have h := s.has_ride ha (0, 1)
  simp only [difZ_dir_zero] at h
  rwa [s.fly.ode (s.board ha)] at h

theorem dif_pos (ha : s.Deck a) : difZ s.r.pos a (0, 1) = s.r.vel a :=
  (s.ode ha).fst.difZ

theorem dif_vel (ha : s.Deck a) :
    difZ s.r.vel a (0, 1) = -connection s.r.g (s.r.pos a) (s.r.vel a) :=
  (s.ode ha).snd.difZ

theorem ticket_near (hl : s.Ticket l) {m} (hm : m ∈ disc (4 * s.p.buffer) l) : s.Ticket m :=
  s.ticket (disc_subset (s.ticket_disc hl) hm)

theorem dif_launch (hl : s.Ticket l) (d) :
    (difZ s.r.launch l d).1 = s.r.dv (s.r.x l) d :=
  ((s.at_launch hl).hasDifZ d).fst.uniq (s.deriv_vertex l d)

theorem dif_pos_launch (hl : s.Ticket l) (d) :
    difZ s.r.pos (l, 0) (d, 0) = s.r.dv (s.r.x l) d := by
  have e := ((HasDifZ.id (x := l) (v := d)).pair (.const (0 : K))).comp
    (s.at_pos (s.deck_ticket hl))
  exact (e.congr (g := s.r.vertex) ⟨_, fun _ h => s.pos_launch (s.ticket_near hl h)⟩).uniq (s.deriv_vertex l d)

theorem dif_pos_star (z d) : difZ s.r.pos (s.r.star z) d = s.r.J d := by
  have ha := s.deck_star z
  have h := s.at_pos ha
  have e := s.dif_pos_launch ha.1 d.1
  change difZ s.r.pos (s.r.star z) _ = s.r.dv (s.r.x (s.r.mark z)) d.1 at e
  nth_rw 1 [show d = (d.1, 0) + d.2 • ((0, 1) : Coord K) by ext <;> simp]
  rw [h.difZ_dir_add, h.difZ_dir_smul, s.dif_pos ha, s.vel_star, e, s.x_mark]
  rfl

theorem var_energy (hl : s.Ticket l) (d) :
    difZ (Flyer.kinetic s.p.b) (s.r.launch l) (difZ s.r.launch l d) = 0 := by
  have e : HolAt (Flyer.kinetic s.p.b) (s.r.launch l) :=
    ⟨_, s.air.hol_kinetic (s.vertex_hall hl)⟩
  exact ((((s.at_launch hl).hasDifZ d).comp e).congr (g := fun _=>0)
    ⟨_, fun _ h => s.kinetic (s.ticket_near hl h)⟩).uniq (.const 0)

/-- Pullback of the endpoint tautological form on this null family. -/
theorem rosen (ha : s.Deck a) (d) :
    (s.r.g (s.r.pos a) *ᵥ s.r.vel a) ⬝ᵥ difZ s.r.pos a d = -d.1 0 := by
  have e : difZ s.r.pos a d =
      (difZ s.f.run (s.r.trip a) (difZ s.r.launch a.1 d.1, d.2)).1 :=
    (s.has_ride ha d).fst.difZ
  change Flyer.momentum s.p.b (s.f.run (s.r.trip a)) ⬝ᵥ _ = _
  rw [e, s.fly.cartan (s.board ha)]
  simp only [Kit.trip, s.kinetic ha.1, s.var_energy ha.1, mul_zero, zero_mul, add_zero]
  rw [s.charge ha.1, s.dif_launch ha.1, neg_dotProduct, s.potential]

theorem time (ha : s.Deck a) :
    (s.r.g (s.r.pos a) *ᵥ s.r.vel a) 0 = -1 := by
  refine (s.fly.time (s.board ha)).trans ?_
  simp [Kit.trip, s.charge ha.1, s.charge0]

theorem axial_charge (ha : s.Deck a) :
    (s.r.g (s.r.pos a) *ᵥ s.r.vel a) 1 = -s.r.q := by
  refine (s.fly.axial (s.board ha)).trans ?_
  simp [Kit.trip, s.charge ha.1, s.charge1]

end Setup

/-! ## Inversion -/

namespace Kit

section
variable {R : Type} [Field R] [Roots R] (r : Kit R)

/-- Seed for inverting the position map is the star with matching time
and axial coordinate. -/
def seed (u : Vec R) : Coord R := r.star (u 0, u 1)

/-- Inverse linearization for aim. -/
def aimM (d : Coord R) : Coord R := (d.1, d.2 / r.v 3)
end

def backReal (m : Kit ℝ) := brakeReal m.pos m.M m.seed

def atYReal (m : Kit ℝ) (a : Coord ℝ) :=
  (brakeReal m.aim m.aimM (fun d => (d.1, 0)) a).2

end Kit

namespace Setup
variable [Zoom] [Loom] (s : Setup) {l : Launch K} {z : K × K} {a : Coord K} {u : Vec K}

/-! ### Full chart -/

def back : Vec K → Coord K := brake s.p.broad s.r.pos s.r.M s.r.seed

theorem pad_wide (z) {r} (hr : 8 * s.p.buffer < r) :
    Pad r (s.r.star z) s.r.pos s.r.M s.r.seed := by
  refine Pad.of_wide (by karith [s.room, hr]) (by karith [hr])
    (s.hol_pos z) (fun _ => s.pos_delta) ?_ ?_ ?_ (fun h => s.M h) ?_
  · intro d; rw [s.dif_pos_star, s.MJ]
  · intro d; rw [s.dif_pos_star, s.JM]
  · intros _ _ hd; rw [s.dif_pos_star]; exact s.J hd
  · rw [s.pos_star]
    exact fun _ => s.star_seed

theorem pad (z) : Pad s.p.broad (s.r.star z) s.r.pos s.r.M s.r.seed :=
  s.pad_wide z (by karith [s.room])

theorem strip (z) : Strip s.p.broad (s.r.star z) s.r.pos := (s.pad z).strip

theorem strip_back (z) : Strip s.p.broad (s.r.origin z) s.back := by
  rw [← s.pos_star]
  exact (s.pad z).strip_inv

theorem maps (ha : a ∈ disc s.p.broad (s.r.star z)) :
    s.r.pos a ∈ disc s.p.broad (s.r.origin z) := by
  rw [← s.pos_star]; exact (s.strip z).maps ha

theorem into (hu : u ∈ disc s.p.broad (s.r.origin z)) :
    s.back u ∈ disc s.p.broad (s.r.star z) :=
  (s.pad z).into (by rwa [s.pos_star])

theorem pos_region (ha : a ∈ s.p.window s.y) : s.r.pos a ∈ s.p.region s.y :=
  s.region (s.maps (s.window ha).star)

theorem back_window (hu : u ∈ s.p.region s.y) : s.back u ∈ s.p.window s.y :=
  s.aisle (s.into (s.region_disc hu))

theorem back_pos (ha : a ∈ s.p.window s.y) : s.back (s.r.pos a) = a :=
  (s.pad _).left_inv (s.window ha).star

theorem pos_back (hu : u ∈ s.p.region s.y) : s.r.pos (s.back u) = u :=
  (s.pad (u 0, u 1)).right_inv (by rw [s.pos_star]; exact s.region_disc hu)

theorem back_origin (z) : s.back (s.r.origin z) = s.r.star z := by
  rw [← s.pos_star]; exact s.back_pos (s.star z)

theorem back_slide (hu : u ∈ s.p.region s.y) (t z) :
    s.back (slide t z u) = s.r.slide t z (s.back u) := by
  have h := s.back_window hu
  refine Eq.trans ?_ (s.back_pos ((s.window h).slide t z))
  rw [s.pos_slide (s.deck h), s.pos_back hu]

theorem launch (hl : l ∈ s.p.labels s.y) : s.r.pos (l, 0) = s.r.vertex l :=
  s.pos_launch (s.deck (s.launch_window hl)).1

theorem label (hu : u ∈ s.p.region s.y) (hy : u 3 = s.y) :
    s.back u = (s.r.label u, 0) := by
  have hl : s.r.label u ∈ s.p.labels s.y := by
    change High _ (s.r.y + s.r.bx * u 2 - s.r.y)
    rw [add_sub_cancel_left]
    zprice [s.bx, hu.1]
  refine Eq.trans ?_ (s.back_pos (s.launch_window hl))
  rw [s.launch hl, s.vertex_label u hy]

theorem Signal.back {s : Setup} {m} (h : s.Signal m) :
    ModelsOn s.back m.backReal (s.p.region s.y) := by
  intro u hu t p
  exact (s.pad (u 0, u 1)).reads (s := m.seed)
    (fun _ ha _ => h.pos (s.deck (s.aisle ha))) h.M
    (by rw [s.pos_star]; exact s.region_disc hu)
    p (h.star ((p 0).pair (p 1)))

/-! ### Y target -/

def hit : Coord K → Coord K :=
  brake s.p.broad s.r.aim s.r.aimM (fun d => (d.1, 0))

def atY (a : Coord K) := (s.hit a).2

theorem aim_star (z) : s.r.aim (s.r.star z) = (s.r.mark z, s.r.y) := by
  rw [Kit.aim, Kit.Y, s.pos_star]; rfl

theorem dif_aim (z d) :
    difZ s.r.aim (s.r.star z) d = (d.1, d.2 * s.r.v 3) := by
  rw [← s.J3, ← s.dif_pos_star z d]
  exact ((HasDifZ.id (x := s.r.star z) (v := d)).fst.pair
    (((s.at_pos (s.deck_star z)).hasDifZ d).apply 3)).difZ

theorem aim_pad (z) :
    Pad s.p.broad (s.r.star z) s.r.aim s.r.aimM (fun d => (d.1, 0)) := by
  refine Pad.of_wide (w := 4 * s.p.buffer) (by karith [s.room]) (by karith [s.room])
    (Hol.id.fst.pair ((s.hol_pos z).apply 3)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ ha => (((mem_disc.mp ha).fst.price.mono (by karith [s.room])).pair
      ((s.pos_delta ha).apply 3))
  · intro d; simp [s.dif_aim, Kit.aimM, s.vy.ne_zero]
  · intro d; simp [s.dif_aim, Kit.aimM, s.vy.ne_zero]
  · intro _ _ hd; rw [s.dif_aim]; fprice [hd, s.v]
  · intro _ _ hd; unfold Kit.aimM; fprice [hd, s.vy]
  · rw [s.aim_star]; exact fun _ ha => s.star_disc (mem_disc.mp ha).fst High.zero

theorem strip_hit (z) : Strip s.p.broad (s.r.mark z, s.r.y) s.hit := by
  rw [← s.aim_star]; exact (s.aim_pad z).strip_inv

private theorem aim_disc (ha : a ∈ s.p.targets s.y) :
    a ∈ disc s.p.broad (s.r.aim (s.r.star (s.peg a.1))) := by
  rw [s.aim_star]; exact s.target_disc ha

theorem aim_hit (ha : a ∈ s.p.targets s.y) : s.r.aim (s.hit a) = a :=
  (s.aim_pad _).right_inv (s.aim_disc ha)

theorem hit_aim (ha : a ∈ s.p.window s.y) : s.hit (s.r.aim a) = a :=
  (s.aim_pad _).left_inv (s.window ha).star

theorem hit_eq (ha : a ∈ s.p.targets s.y) : s.hit a = (a.1, s.atY a) :=
  Prod.ext (by have t := congrArg Prod.fst (s.aim_hit ha); exact t) rfl

theorem atY_pos (ha : a ∈ s.p.window s.y) :
    s.atY (a.1, s.r.Y a) = a.2 :=
  congrArg Prod.snd (s.hit_aim ha)

theorem high_atY (ha : a ∈ s.p.targets s.y) : High s.p.broad (s.atY a) :=
  s.star_time ((s.aim_pad _).into (s.aim_disc ha))

theorem pos_atY (ha : a ∈ s.p.targets s.y) :
    s.r.Y (a.1, s.atY a) = a.2 := by
  rw [← s.hit_eq ha]
  exact congrArg Prod.snd (s.aim_hit ha)

theorem atY_zero (hl : l ∈ s.p.labels s.y) : s.atY (l, s.r.y) = 0 := by
  have t := s.atY_pos (s.launch_window hl)
  rw [Kit.Y, s.launch hl, s.vertex₃] at t
  exact t

theorem atY_slide (ha : a ∈ s.p.targets s.y) (t z) :
    s.atY (s.r.slide t z a) = s.atY a := by
  have h : (a.1, s.atY a) ∈ s.p.window s.y := ⟨ha.1, s.high_atY ha⟩
  have e := s.atY_pos ((s.window h).slide t z)
  rw [s.Y_slide (s.deck h), s.pos_atY ha] at e
  exact e

theorem price_atY (hl : s.p.pure s.y l) {v} (hv : Price s.p.fee (v - s.y)) :
    Price s.p.fee (s.atY (l, v)) := by
  have h := s.h.labels hl
  have t := ((s.strip_hit _).price
    (s.target_disc (a := (l, v)) ⟨h, hv.high s.h.broad_lt_fee⟩)
    (s.target_disc (a := (l, s.y)) ⟨h, by simp⟩)
    (Price.pair (show Price s.p.fee (l - l) by simp) hv)).snd
  change Price _ (s.atY (l, v) - s.atY (l, s.r.y)) at t
  rwa [s.atY_zero h, sub_zero] at t

theorem Signal.atY {s : Setup} {m} (h : s.Signal m) :
    ModelsOn s.atY m.atYReal (s.p.targets s.y) := by
  intro a ha t p
  exact ((s.aim_pad _).reads (m := m.aimM) (s := fun d => (d.1, 0)) (f := m.aim)
    (fun _ hd _ q => q.fst.pair (h.pos (s.deck (s.aisle hd)) q 3))
    (fun _ _ _ q => q.fst.pair (q.snd.div (h.v 3) s.vy.ne_zero))
    (s.aim_disc ha) p (p.fst.pair .zero)).snd

end Setup

/-! ## Chart Jacobians -/

variable [Zoom]

def vec : Coord K →ₗ[K] Vec K where
  toFun := Chord.vec
  map_add' := by intros; ext i; fin_cases i <;> rfl
  map_smul' := by intros; ext i; fin_cases i <;> rfl

theorem price_vec {r a} (ha : Price r a) : Price r (vec a) := by
  intro i; fin_cases i
  · exact ha.fst.apply 0
  · exact ha.fst.apply 1
  · exact ha.fst.apply 2
  · exact ha.snd

theorem unit_price (i) : Price 0 (Wing.unit i) := by
  unfold Wing.unit
  refine Price.pair (fun j => ?_) ?_
  all_goals split <;> first | exact .zero | exact .one

theorem vec_unit (i j) : vec (Wing.unit j) i = if i = j then 1 else 0 := by
  fin_cases i <;> rfl

theorem unit3 : Wing.unit 3 = (0, 1) := Prod.ext (by ext i; fin_cases i <;> rfl) rfl

namespace Setup
variable [Loom] (s : Setup) {a : Coord K} {u : Vec K}

def jac (a : Coord K) : Mat K :=
  Matrix.of fun i j => difZ s.r.pos a (Wing.unit j) i

def readJac : Vec K → Mat K := T.Glide.jac (Chord.vec ∘ s.back)

theorem jac_price (ha : a ∈ s.p.window s.y) : Price 0 (s.jac a) :=
  fun i j => ((s.strip _).dif (s.window ha).star (unit_price j)).apply i

theorem jac_star (z i) : (s.jac (s.r.star z)).col i = s.r.J (Wing.unit i) :=
  s.dif_pos_star z (Wing.unit i)

theorem at_back (hu : u ∈ s.p.region s.y) : HolAt s.back u :=
  (s.strip_back _).hol.at_disc (s.region_disc hu)

theorem readJac_entry (hu : u ∈ s.p.region s.y) (i j) :
    s.readJac u i j = vec (difZ s.back u (Pi.single j 1)) i :=
  ((((s.at_back hu).hasDifZ (Pi.single j 1)).linear vec).apply i).difZ

theorem readJac_mul (hu : u ∈ s.p.region s.y) (w) :
    s.readJac u *ᵥ w = vec (difZ s.back u w) := by
  rw [dif_basis (s.at_back hu) w, map_sum]
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s.readJac_entry hu, mul_comm, map_smul]; rfl

theorem readJac_price (hu : u ∈ s.p.region s.y) : Price 0 (s.readJac u) := by
  intro i j
  rw [s.readJac_entry hu]
  exact (price_vec ((s.strip_back _).dif (s.region_disc hu) (price_axis j))).apply i

theorem hol_readJac (z) : Hol s.readJac (disc s.p.broad (s.r.origin z)) := by
  apply hol_pi_iff.mpr
  intro i
  refine hol_pi_iff.mpr fun j => ?_
  exact (((s.strip_back z).hol.linear vec).apply i).hol_difZ_const (.disc ..) (Pi.single j 1)

theorem dif_inverse (ha : a ∈ s.p.window s.y) (d) :
    difZ s.back (s.r.pos a) (difZ s.r.pos a d) = d :=
  ((((s.at_pos (s.deck ha)).hasDifZ d).comp (s.at_back (s.pos_region ha))).congr (g := id)
    ⟨_, fun _ h => s.back_pos ((s.window ha).near h)⟩).uniq HasDifZ.id

theorem inverse (ha : a ∈ s.p.window s.y) :
    s.readJac (s.r.pos a) * s.jac a = 1 := by
  ext i j
  change (s.readJac _ *ᵥ difZ s.r.pos a (Wing.unit j)) i = _
  rw [s.readJac_mul (s.pos_region ha), s.dif_inverse ha, vec_unit, Matrix.one_apply]

theorem dif_origin (z u) : difZ s.back (s.r.origin z) u = s.r.M u := by
  have t := s.dif_inverse (s.star z) (s.r.M u)
  rwa [s.pos_star, s.dif_pos_star, s.JM] at t

theorem readJac_origin (z u) : s.readJac (s.r.origin z) *ᵥ u = vec (s.r.M u) := by
  rw [s.readJac_mul (s.region mem_disc_self), s.dif_origin]

/-! ## Pitch signature

At a center, read off the signature column by column. The meridian
frame column e₁ (the counter-direction) has been scaled by π²; its
output to leading order is just the unit phase coordinate. Next e₃
and e₂ by the section screen construction, and finally e₀ via the
decomposition of the pitched ray.

Only the center is delicate; extending to the short window can lose
two pitches.
-/

def stretch : Vec K := ![(s.r.π ^ 2)⁻¹, s.r.π⁻¹, s.r.π⁻¹, 1]
def shrink : Vec K := ![1, s.r.π ^ 2, s.r.π, s.r.π]

def yaw (u : Vec K) : Mat K :=
  Matrix.diagonal s.stretch * (s.readJac u * Geo.frame (s.r.g u) false) *
    Matrix.diagonal s.shrink

namespace Pitch
open scoped KArith.Vector

def out (z : K × K) : Mat K :=
  Matrix.diagonal s.stretch * s.readJac (s.r.origin z)

def input (j : Fin 4) : Vec K := s.shrink j • s.r.e j

def axis (j : Fin 4) : Vec K := Pi.single j 1

variable (z : K × K)

/-- Pitch column is output on scaled input, exactly at center. -/
theorem col (j) : (s.yaw (s.r.origin z)).col j = out s z *ᵥ input s j := by
  rw [yaw, s.origin, ← mul_assoc, input, Matrix.mulVec_smul]
  ext i
  rw [Matrix.col_apply, Matrix.mul_diagonal, mul_comm]; rfl

/-- Action on section screen vectors and the pitched ray. -/
theorem mode (j) (w t) (hw : s.r.J (Wing.unit j) = w)
    (ht : t * s.stretch j = 1) :
    out s z *ᵥ (t • w) = axis j := by
  rw [← hw, out, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, s.readJac_origin, s.MJ]
  ext i
  rw [Pi.smul_apply, Matrix.mulVec_diagonal, vec_unit, axis, Pi.single_apply]
  split
  · subst i; rwa [mul_one]
  · simp

theorem ray_mode : out s z *ᵥ s.r.v = axis 3 := by
  simpa only [one_smul] using
    mode s z 3 s.r.v 1 (by rw [unit3, s.Jv]) (one_mul _)

theorem Z_mode : out s z *ᵥ (s.r.π • s.r.Z) = axis 1 :=
  mode s z 1 _ _ s.J_Z (mul_inv_cancel₀ s.π.ne_zero)

theorem X_mode : out s z *ᵥ (s.r.π • s.r.X) = axis 2 :=
  mode s z 2 _ _ s.J_X (mul_inv_cancel₀ s.π.ne_zero)

/-- Scaled counter-direction. -/
theorem counter :
    Price s.p.pitch (out s z *ᵥ input s 1 - axis 0) := by
  rw [out, input, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, s.readJac_origin]
  intro i
  rw [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, ←mul_assoc,
    axis, Pi.single_apply]
  split
  · subst i
    change Price _ (s.r.π ^ 2 * (s.r.π ^ 2)⁻¹ * s.r.α - 1)
    rw [mul_inv_cancel₀ (pow_ne_zero _ s.π.ne_zero), one_mul]
    exact s.alpha
  · have p : Price (-s.p.pitch) (s.stretch i) := by
      have j := s.π.inv.price
      fin_cases i
      · contradiction
      · exact j
      · exact j
      · exact Price.one.mono (by karith [s.room])
    rw [sub_zero, show s.shrink 1 = s.r.π ^ 2 from rfl]
    fprice [s.π, p, price_vec (s.M (s.e 1))]

omit [Loom] in
theorem basis (j) : Price 0 (axis j) := price_axis j

theorem radial :
    Price s.p.pitch (out s z *ᵥ input s 3 - axis 2) := by
  have e : input s 3 = s.r.π • s.r.X +
      (s.r.π * (s.r.e 3 3 / s.r.v 3)) • s.r.v := by
    rw [Kit.X, Kit.sectionProj]
    change s.r.π • s.r.e 3 = _
    kmodule K
  rw [e, Matrix.mulVec_add, X_mode, add_sub_cancel_left, Matrix.mulVec_smul, ray_mode]
  fprice [s.π, s.e, s.vy, basis]

theorem axial_input :
    input s 2 = s.r.π • s.r.Z + (s.r.π * (s.r.U 3 / s.r.v 3)) • s.r.v +
      (s.r.k / s.r.α) • input s 1 := by
  change s.r.π • s.r.e 2 = _ + _ • (s.r.π ^ 2 • s.r.e 1)
  rw [Kit.Z, Kit.sectionProj]
  have e : s.r.e 2 = s.r.U + ((s.r.k * s.r.π) / s.r.α) • s.r.e 1 :=
    (sub_add_cancel ..).symm
  kmodule K [e * s.r.π]

theorem axial :
    Price s.p.pitch (out s z *ᵥ input s 2 - (s.r.k • axis 0 + axis 1)) := by
  rw [axial_input, Matrix.mulVec_add, Matrix.mulVec_add, Z_mode,
    Matrix.mulVec_smul, ray_mode, Matrix.mulVec_smul]
  have u : Price 0 s.r.U := by
    rw [← sub_add_cancel s.r.U (s.r.e 2)]
    fprice [s.e, s.U_pitch] with [s.room]
  have e : s.r.k / s.r.α * s.r.α = s.r.k := div_mul_cancel₀ _ s.α.ne_zero
  have h : Price s.p.pitch (
      (s.r.π * (s.r.U 3 / s.r.v 3)) • axis 3 +
      (s.r.k / s.r.α) • ((out s z *ᵥ input s 1 - axis 0) - (s.r.α - 1) • axis 0)) := by
    fprice [s.π, u, s.vy, s.k_price, s.α, basis, counter s z, s.alpha]
  refine (congrArg (Price _) ?_).mp h
  kmodule K [e * axis 0]

theorem tangent_input :
    s.r.α • input s 0 =
      s.r.v + s.r.k • input s 2 - ((s.r.k ^ 2 / 2) / s.r.α) • input s 1 := by
  rw [s.decomposition, s.beta, Kit.κ]
  rw [show (s.r.k * s.r.π) ^ 2 / (2 * s.r.α) = (s.r.k ^ 2 / 2) / s.r.α * s.r.π ^ 2 by kring]
  change s.r.α • ((1 : K) • s.r.e 0) = _ + s.r.k • (s.r.π • s.r.e 2) -
    _ • (s.r.π ^ 2 • s.r.e 1)
  kmodule K

def ahead : Vec K := (s.r.k ^ 2 / 2) • axis 0 + s.r.k • axis 1 + axis 3

theorem tangent :
    Price s.p.pitch (out s z *ᵥ input s 0 - ahead s) := by
  have e : Price s.p.pitch (s.r.α • (out s z *ᵥ input s 0) - ahead s) := by
    rw [← Matrix.mulVec_smul, tangent_input, Matrix.mulVec_sub, Matrix.mulVec_add, ray_mode,
      Matrix.mulVec_smul, Matrix.mulVec_smul, ahead]
    have h : Price s.p.pitch (s.r.k • (out s z *ᵥ input s 2 - (s.r.k • axis 0 + axis 1))
        - ((s.r.k ^ 2 / 2) / s.r.α) •
          ((out s z *ᵥ input s 1 - axis 0) - (s.r.α - 1) • axis 0)) := by
      fprice [s.k_price, s.α, basis, counter s z, s.alpha, axial s z]
    refine (congrArg (Price _) ?_).mp h
    kmodule K [div_mul_cancel₀ (s.r.k ^ 2 / 2) s.α.ne_zero * axis 0]
  have p : Price 0 (ahead s) := by unfold ahead; fprice [s.k_price, basis]
  rw [← inv_smul_smul₀ s.α.ne_zero (out s z *ᵥ input s 0 - _), smul_sub,
    ← sub_sub_sub_cancel_right _ _ (ahead s), show s.r.α • ahead s - ahead s =
      (s.r.α - 1) • ahead s by kmodule K]
  fprice [s.α, e, p, s.alpha]

theorem model₀ : (Chord.yawModel s.r.k).col 0 = ahead s := by
  ext i; fin_cases i <;> simp [Chord.yawModel, ahead, axis]

theorem model₁ : (Chord.yawModel s.r.k).col 1 = axis 0 := by
  ext i; fin_cases i <;> rfl

theorem model₂ : (Chord.yawModel s.r.k).col 2 = s.r.k • axis 0 + axis 1 := by
  ext i; fin_cases i <;> simp [Chord.yawModel, axis]

theorem model₃ : (Chord.yawModel s.r.k).col 3 = axis 2 := by
  ext i; fin_cases i <;> rfl

theorem center : Price s.p.pitch (s.yaw (s.r.origin z) - Chord.yawModel s.r.k) := by
  intro i j
  suffices Price s.p.pitch ((s.yaw (s.r.origin z)).col j - (Chord.yawModel s.r.k).col j)
    from this.apply i
  rw [col]
  fin_cases j
  · change Price _ (_ - (Chord.yawModel s.r.k).col 0)
    rw [model₀]; exact tangent s z
  · change Price _ (_ - (Chord.yawModel s.r.k).col 1)
    rw [model₁]; exact counter s z
  · change Price _ (_ - (Chord.yawModel s.r.k).col 2)
    rw [model₂]; exact axial s z
  · change Price _ (_ - (Chord.yawModel s.r.k).col 3)
    rw [model₃]; exact radial s z

theorem hol : Hol s.yaw (disc s.p.broad (s.r.origin z)) := by
  let D := disc s.p.broad (s.r.origin z)
  have m : Hol s.r.g D :=
    (s.air.g (s.hall z)).hol.mono (disc_anti (by karith [s.room]))
  have f : Hol (fun u => Geo.frame (s.r.g u) false) D :=
    fun _ h e => MeridianTheory.arc_frame (m h e)
      (fun _ ht => s.air.close (s.region_hall (s.region (e ht)))) false
  exact ((Hol.const _).mul ((s.hol_readJac z).mul f)).mul (.const _)

omit [Loom] in
private theorem diag {d : Vec K} {p} (h : Price p d) :
    Price p (Matrix.diagonal d) := by
  intro i j; rw [Matrix.diagonal_apply]; split
  · exact h.apply i
  · exact .zero

theorem size (hu : u ∈ s.p.region s.y) : Price (-2 * s.p.pitch) (s.yaw u) := by
  have f : Price 0 (Geo.frame (s.r.g u) false) :=
    (MeridianTheory.isFrame (s.air.close (s.region_hall hu)) false).price
  have d : Price (-2 * s.p.pitch) s.stretch := by
    unfold stretch; zprice [s.π, s.h.pitch_pos]
  have e : Price 0 s.shrink := by unfold shrink; zprice [s.π, s.h.pitch_pos]
  unfold yaw
  fprice [diag d, diag e, s.readJac_price hu, f]

end Pitch

theorem yaw_price (hu : s.p.short s.y u) :
    Price s.p.pitch (s.yaw u - Chord.yawModel s.r.k) := by
  have d : Price s.p.fee (u - s.r.origin (u 0, u 1)) :=
    s.origin_price (hu.1.mono (by karith [s.room])) hu.2
  rw [← sub_add_sub_cancel _ (s.yaw (s.r.origin (u 0, u 1)))]
  exact (((Pitch.hol s _).price_sub_disc (fun _ h => Pitch.size s (s.region h))
    (d.high s.h.broad_lt_fee) mem_disc_self d).mono (by karith [s.room])).add
      (Pitch.center s _)

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway
