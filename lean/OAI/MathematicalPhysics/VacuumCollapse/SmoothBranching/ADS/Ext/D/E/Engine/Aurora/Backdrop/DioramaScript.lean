module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.DioramaCesura

/-!
# The EH script

Build responses out of parts, each represented by a path. Split into:

* Stationary parts: slice, virtual and complementary inversions,
  socket-supplied TT, also TT retention.
* Tails with a sampled point: pass to the ruling integral.

The formulas are pasted using our masks. We make sure the actual
sampled point is used when the coefficient is nonzero; the path can
use a softened move elsewhere.

Already here this gives joint liftability of response operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Backdrop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {m : Menu}

open Anchor Axis

set_option linter.unusedSectionVars false -- common setting for construction

inductive Stop
| slice | virt | comp | socket
| buzz (r : Ret)

inductive Part
| home (s : Stop)
| tail (o : Use) (p : Bool)

/-! ## Stationary formulas -/

namespace Stop
variable (s : Stop)

def action (P : Pixel KC) : KM → KM :=
  match s with
  | .slice => P.slice
  | .virt => P.invert
  | .comp => P.comp
  | .socket => fun y => P.emit (P.make y)
  | .buzz _ => fun y => P.emit (P.label y)

def wet (x : KC) : KC := match s with
  | .buzz _ => 1
  | _ => x

theorem linear (P : Pixel KC) : IsLinearMap KC (s.action P) := by
  cases s
  · exact P.linear_slice
  · exact P.linear_invert
  · exact P.linear_compField
  · exact linear_comp P.linear_emit P.linear_make
  · exact linear_comp P.linear_emit P.linear_label

/-- Evaluate given the program-dependent magnitude, taper value, and pixel. -/
def atPixel (gain tap : KC) (P : Pixel KC) (y : KM) : KM :=
  gain • s.wet tap • s.action P y

theorem lin (gain tap : KC) (P : Pixel KC) :
    IsLinearMap KC (s.atPixel gain tap P) :=
  linear_smul (linear_smul (s.linear P) (s.wet tap)) gain

variable {A : Type} {G : (A → KC) → Prop} {x y : A → KC}
  {P : A → Pixel KC} {u : A → KM}

theorem oils (g : Oils G) (hx : G x) (hy : G y)
    (p : Pixelwise P G) (hu : Matwise G u) :
    Matwise G (fun a => s.atPixel (x a) (y a) (P a) (u a)) := by
  refine g.matSMul hx (g.matSMul ?_ ?_)
  · cases s <;> first | exact hy | exact g.one
  cases s
  · exact p.slice g hu
  · exact p.invert g hu
  · exact p.comp g hu
  · exact p.emit g (p.make g hu)
  · exact p.emit g (p.label g hu)

end Stop

variable (a : Backdrop j)

def ink (s : Stop) (c : j.a.Cell) (l : Ticket b.page) : KC :=
  match s with
  | .slice => 1
  | .virt => if l.1.Single then 0 else 1
  | .comp => if l.1.Single then 1 else 0
  | .socket => if l.1.Single ∧ ¬OnRail l then a.sip c l else 0
  | .buzz r => if keep r l then 1 else 0

def tap (c : j.a.Cell) (q : KV 4) : KC :=
  a.box.lid (b.ann.level (j.a.screen c q))

/-- Unmasked formula in a chart for a stop. -/
def now (s : Stop) (l : Ticket b.page) (c : j.a.Cell) (q : KV 4) :=
  s.atPixel (a.ink s c l) (a.tap c q) (a.lens.pixel c l.1 q)

theorem now_linear (s l c q) : IsLinearMap KC (a.now s l c q) :=
  s.lin ..

/-! ## Tails -/

def send (o : Use) (Q : Pixel KC) : KM → SW.Lane KC :=
  match o with
  | .C => Q.label
  | .T => Q.make

theorem send_linear (o Q) : IsLinearMap KC (send o Q) := by
  cases o
  · exact Q.linear_label
  · exact Q.linear_make

def take : Use → Bool
  | .C => false
  | .T => true

def sign : Use → KC
  | .C => -1
  | .T => 1

/-- Tail formula: ratio of carriers x, taper and weight,
and TT transmission from child pixel Q to parent pixel P. -/
def relay (o : Use) (x v w : KC) (P Q : Pixel KC) (y : KM) : KM :=
  x • v • sign o • w • P.emit (send o Q y)

theorem relay_linear (o x v w P Q) : IsLinearMap KC (relay o x v w P Q) :=
  linear_smul (linear_smul (linear_smul (linear_smul
    (linear_comp P.linear_emit (send_linear o Q)) w) (sign o)) v) x

section
variable {A : Type} {G : (A → KC) → Prop} {x v w : A → KC} {P Q : A → Pixel KC} {y : A → KM}

theorem send_oils (g : Oils G) (o) (hq : Pixelwise Q G) (hy : Matwise G y) :
    Vecwise G (fun a => send o (Q a) (y a)) := by
  cases o
  · exact hq.label g hy
  · exact hq.make g hy

theorem relay_oils (g : Oils G) (o) (hx : G x) (hv : G v) (hw : G w)
    (hp : Pixelwise P G) (hq : Pixelwise Q G) (hy : Matwise G y) :
    Matwise G (fun a => relay o (x a) (v a) (w a) (P a) (Q a) (y a)) :=
  have h : G (fun _ => sign o) := by cases o; exact g.neg g.one; exact g.one
  g.matSMul hx (g.matSMul hv (g.matSMul h (g.matSMul hw (hp.emit g (send_oils g o hq hy)))))

end

def carrier (c : j.a.Cell) (e : Code b.page K) (q q' : KV 4) : KC :=
  KC.phase (j.a.tel c (receipt e) q - j.a.tel c (receipt e) q')

def packet (o : Use) (p : Bool) (l : Ticket b.page) (t : K) (c : j.a.Cell) (q : KV 4) :=
  let q' := a.fetch c l.1.point p q t
  relay o (carrier c l.1 q q') (a.tap c q) (a.weight c l.1.point (take o) p q t)
    (a.lens.pixel c l.1 q) (a.lens.pixel c l.1 q')

theorem packet_linear (o p l t c q) : IsLinearMap KC (a.packet o p l t c q) :=
  relay_linear ..

/-! ## Pasting -/

def response (r : Part) (l : Ticket b.page) (t : K) (c : j.a.Cell) (q : KV 4) : KM → KM :=
  match r with
  | .home s => a.now s l c q
  | .tail o p => if OnRail l then a.packet o p l t c q else 0

def step (r : Part) (l : Ticket b.page) (t : K) (c : j.a.Cell) (q : KV 4) : KV 4 :=
  match r with
  | .home _ => 0
  | .tail _ p =>
    if OnRail l then
      j.a.screen c (a.fetch c l.1.point p q t) - j.a.screen c q
    else 0

def coeff (r : Part) (l : Ticket b.page) (X : KV 4) (t : K) (y : KM) : KM :=
  j.patch X l.1 0 (fun c q => (a.f c q : KC) • a.response r l t c q y)

def shift (r : Part) (l : Ticket b.page) (X : KV 4) (t : K) : KV 4 :=
  X + j.patch X l.1 0 (fun c q => a.g c q • a.step r l t c q)

def halt (s : Stop) (l : Ticket b.page) (X : KV 4) : KM → KM :=
  a.coeff (.home s) l X 0

theorem response_linear (r l t c q) : IsLinearMap KC (a.response r l t c q) := by
  cases r
  · exact a.now_linear ..
  · rw [response]
    split
    · exact a.packet_linear ..
    · exact linear_zero

theorem coeff_linear (r l X t) : IsLinearMap KC (a.coeff r l X t) := by
  unfold coeff Jar.patch
  split
  · exact linear_smul (a.response_linear ..) _
  · exact linear_zero

theorem halt_linear (s l X) : IsLinearMap KC (a.halt s l X) :=
  a.coeff_linear ..

theorem coeff_home (s l X t) : a.coeff (.home s) l X t = a.halt s l X := rfl

theorem shift_home (s l X t) : a.shift (.home s) l X t = X := by
  simp [shift, step, Jar.patch]

theorem coeff_ne {r l X t y} (n : a.coeff r l X t y ≠ 0) :
    ∃ c q, j.Clue X l.1 c q ∧ a.f c q ≠ 0 ∧ a.response r l t c q y ≠ 0 := by
  obtain ⟨c, q, u, e⟩ := (Jar.read_patch ..).resolve_left n
  exact ⟨c, q, u, fun z => n (e.trans (by simp [z])), fun z => n (e.trans (by simp [z]))⟩

theorem coeff_rest {l : Ticket b.page} (n : l.1 = 0) (r X t y) : a.coeff r l X t y = 0 := by
  by_contra ne
  obtain ⟨_, _, u, _⟩ := a.coeff_ne ne
  exact u.stamp.ne (n ▸ rfl)

theorem coeff_tail {l : Ticket b.page} (n : ¬OnRail l) (o p X t y) :
    a.coeff (.tail o p) l X t y = 0 := by
  by_contra ne
  obtain ⟨_, _, _, _, nz⟩ := a.coeff_ne ne
  exact nz (by rw [response, ite_eq_right n]; rfl)

theorem muted {r l} (n : ¬keep r l) (X y) :
    a.halt (.buzz r) l X y = 0 := by
  by_contra ne
  obtain ⟨_, _, _, _, nz⟩ := a.coeff_ne ne
  exact nz (by rw [response, now, ink, ite_eq_right n, Stop.atPixel, zero_smul])

theorem wall (l X y) : a.halt (.buzz .wall) l X y = 0 :=
  a.muted (by rintro ⟨_, _, h, _⟩; cases h) X y

/-! ## Exact pasting -/

variable [Wire]

theorem working {c} {l : Ticket b.page} (u : j.Stamp l.1 c) (v : OnRail l) :
    j.a.works c l.1.point.node.job := by rw [← Wire.law.single_job v.1]; exact u.works

variable [Size] [Socket] {a}

namespace Good

open T.Glide

variable (h : a.Good)
include h

theorem carrier_slide (c : j.a.Cell) (e q q' u v) :
    carrier c e (slide u v q) (slide u v q') = carrier c e q q' :=
  congrArg KC.phase (sub_eq_sub_iff_sub_eq_sub.mpr (h.bells.tel_sub_slide ..))

section

variable {l : Ticket b.page} (il : CartInt l) {X c q} (u : j.Clue X l.1 c q)
include il u

private theorem pasted {v} (pv : v ∈ Glass.patch)
    (eq : j.a.screen c q = j.a.screen c v) (r t) :
    a.response r l t c q = a.response r l t c v ∧
    a.step r l t c q = a.step r l t c v := by
  have e := (cartInt_prod.mp il).1
  have d := h.optics.deck e u.patch pv eq
  have tp : a.tap c q = a.tap c v := by rw [tap, tap, eq]
  cases r with
  | home s =>
    exact ⟨by simp only [response, now, tp, d], rfl⟩
  | tail o p =>
    simp only [response, step]
    split
    swap; · exact ⟨rfl, rfl⟩
    have w := working u.stamp (show OnRail l from ‹_›)
    have pf := h.fetch_patch w u.patch p t
    obtain ⟨z, _, rfl, g⟩ := h.geo.atlas.same_screen u.patch pv eq
    unfold Atlas.tram at *
    rw [fetch_slide, ← g _ pf, eq]
    refine ⟨?_, rfl⟩
    simp only [packet, fetch_slide, weight_slide, h.carrier_slide, tp, d]
    rw [h.optics.deck e pf (slide_patch _ _ pf) (g _ pf)]

theorem coeff_eq (r t y) : a.coeff r l X t y = (a.f c q : KC) • a.response r l t c q y :=
  h.locator.patch_eq u fun _ pv eq => by
    rw [(h.pasted il u pv eq r t).1, (h.deck u.patch pv eq).1]

theorem shift_eq (r t) : a.shift r l X t = X + a.g c q • a.step r l t c q :=
  congrArg _ (h.locator.patch_eq u fun _ pv eq => by
    rw [(h.pasted il u pv eq r t).2, (h.deck u.patch pv eq).2])

theorem shift_tail (f : a.f c q ≠ 0) (w : OnRail l) (o p t) :
    a.shift (.tail o p) l X t = j.a.screen c (a.fetch c l.1.point p q t) := by
  rw [h.shift_eq il u, step, ite_eq_left w, h.mask.nest u.patch f, one_smul, u.screen, add_sub_cancel]

end

end Good

/-- Center for an exact evaluation, no mask loss.
Doesn't require appearance of this label in this cell. -/
structure Spot (j : Jar b) (l : Ticket b.page) (X : KV 4)
    (c : j.a.Cell) (q : KV 4) : Prop where
  lattice : CartInt l
  stamp : j.Stamp l.1 c
  seated : q ∈ j.a.Seats c
  scr : j.a.screen c q = X

/-- On face, through a window. -/
structure Here (j : Jar b) (l : Ticket b.page) (X : KV 4)
    (c : j.a.Cell) (q : KV 4) : Prop extends Spot j l X c q where
  anchor : ∃ job, Anchor j c job l.1
  seat : q ∈ seats j c l.1

section

variable {l : Ticket b.page} {X c q}

theorem Spot.clue (u : Spot j l X c q) : j.Clue X l.1 c q :=
  ⟨u.stamp, u.seated.1.1, u.scr⟩

theorem Here.face (u : Here j l X c q) : X ∈ face j l.1 :=
  let ⟨_, z⟩ := u.anchor
  ⟨_, _, z, q, u.seat, u.scr⟩

theorem Here.row (u : Here j l X c q) (w : OnRail l) : q ∈ j.a.rowSeats c l.1.point := by
  have t := u.seat
  rwa [seats, ite_eq_left w.1] at t

end

namespace Good
variable (h : a.Good)

include h
section
variable {l : Ticket b.page} {X c q}

theorem here (i : CartInt l) {job} (z : Anchor j c job l.1)
    (pq : q ∈ seats j c l.1) (eq : j.a.screen c q = X) :
    Here j l X c q := ⟨⟨i, h.stamp z, base pq, eq⟩, ⟨_, z⟩, pq⟩

theorem on_face (i : CartInt l) (z : X ∈ face j l.1) : ∃ c q, Here j l X c q :=
  let ⟨_, _, a, _, p, e⟩ := z
  ⟨_, _, h.here i a p e⟩

theorem here_entry {s : Show j} (hs : s.Sound) {d job y} (z : s.Entry d c job l.1 y)
    (pq : j.Point c d q) (i : CartInt l) (n : l.1 ≠ 0) :
    Here j l d.2.2 c q :=
  h.here i (anchor hs z n) (h.sits hs z n pq) pq.screen

variable (u : Spot j l X c q)
include u

theorem coeff_spot (r t y) : a.coeff r l X t y = a.response r l t c q y := by
  rw [h.coeff_eq u.lattice u.clue, h.mask.one u.seated, KC.ofK_one, one_smul]

theorem halt_spot (s y) : a.halt s l X y = a.now s l c q y :=
  h.coeff_spot u (.home s) 0 y

theorem shift_spot (w : OnRail l) (o p t) :
    a.shift (.tail o p) l X t = j.a.screen c (a.fetch c l.1.point p q t) :=
  h.shift_tail u.lattice u.clue (by rw [h.mask.one u.seated]; exact one_ne_zero) w o p t

end

end Good

/-! ## Joint lifting -/

section
variable {A R : Type} [Reps A R] {U : Set A}

theorem linseed : Oils (fun f => LiftsOn f U) where
  const _ := .const _
  add := LiftsOn.add
  mul := LiftsOn.mul

namespace Good
variable (h : a.Good) {l : A → Ticket b.page}
  (hl : LiftsOn l U) (i : ∀ x ∈ U, CartInt (l x))

include hl i

theorem lift_point : LiftsOn (fun x => (l x).1.point) U :=
  Wire.law.lifts_point.comp hl.fst fun _ hx => (cartInt_prod.mp (i _ hx)).1

theorem lift_keep (r) : LiftsOn (fun x => keep r (l x)) U :=
  (lift_onRail.comp hl fun x => i x).and ((lift_point hl i).standard
    (fun v => ∃ o, r = .mac o ∧ ∀ d, o = some d → v.node.date.val < d))

include h

section

variable {c : A → j.a.Cell} {q : A → KV 4} {t : A → K} {y : A → KM}
    (hc : LiftsOn c U) (hq : LiftsOn q U) (pq : ∀ x ∈ U, q x ∈ Glass.patch)
    (ht : LiftsOn t U) (hy : LiftsOn y U)

include hc

theorem lift_ink (s) : LiftsOn (fun x => a.ink s (c x) (l x)) U := by
  have sn := Wire.law.lifts_single.comp hl.fst fun _ hx => (cartInt_prod.mp (i _ hx)).1
  cases s
  · exact LiftsOn.const 1
  · exact sn.if_then_else (.const 0) (.const 1)
  · exact sn.if_then_else (.const 1) (.const 0)
  · exact (sn.and (lift_onRail.comp hl fun x => i x).not).if_then_else (h.lift_sip hc hl i) (.const 0)
  · exact (lift_keep hl i _).if_then_else (.const 1) (.const 0)

include hq

theorem lift_carrier {q'} (hq' : LiftsOn q' U) :
    LiftsOn (fun x => carrier (c x) (l x).1 (q x) (q' x)) U :=
  have r := lift_receipt.comp hl.fst fun _ hx => (cartInt_prod.mp (i _ hx)).1
  (((hc.pair (r.pair hq)).post h.bells.tel).sub ((hc.pair (r.pair hq')).post h.bells.tel)).phase

include pq hy

theorem lift_now (s) :
    LiftsOn (fun x => a.now s (l x) (c x) (q x) (y x)) U :=
  LiftsOn.matrix (s.oils linseed (h.lift_ink hl i hc s) (h.lift_lid hc hq pq).ofK
    (h.lift_pixel hc hq pq hl.fst fun _ hx => (cartInt_prod.mp (i _ hx)).1) hy.entry)

include ht

private theorem lift_tail (w : ∀ x ∈ U, j.a.works (c x) (l x).1.point.node.job) (o p) :
    LiftsOn (fun x => a.packet o p (l x) (t x) (c x) (q x) (y x)) U ∧
    LiftsOn (fun x =>
      j.a.screen (c x) (a.fetch (c x) (l x).1.point p (q x) (t x)) -
        j.a.screen (c x) (q x)) U :=
  have e : ∀ x ∈ U, CartInt (l x).1 := fun _ hx => (cartInt_prod.mp (i _ hx)).1
  have v := lift_point hl i
  have f := h.lift_fetch p hc v hq ht
  have pf _x (hx:_x∈U) := h.fetch_patch (w _ hx) (pq _ hx) p (t _x)
  ⟨LiftsOn.matrix (relay_oils linseed o (h.lift_carrier hl i hc hq f) (h.lift_lid hc hq pq).ofK
    (h.lift_weight (take o) p hc v hq ht).ofK (h.lift_pixel hc hq pq hl.fst e)
    (h.lift_pixel hc f pf hl.fst e) hy.entry),
   (h.lift_screen hc f pf).sub (h.lift_screen hc hq pq)⟩

theorem lift_cell (st : ∀ x ∈ U, j.Stamp (l x).1 (c x)) (r) :
    LiftsOn (fun x => a.response r (l x) (t x) (c x) (q x) (y x)) U ∧
    LiftsOn (fun x => a.step r (l x) (t x) (c x) (q x)) U := by
  cases r with
  | home s => exact ⟨h.lift_now hl i hc hq pq hy s, LiftsOn.const 0⟩
  | tail o p =>
    have ss : {x | x ∈ U ∧ OnRail (l x)} ⊆ U := fun _ hx => hx.1
    obtain ⟨p₁, p₂⟩ := h.lift_tail (hl.mono ss) (fun _ hx => i _ hx.1) (hc.mono ss) (hq.mono ss)
      (fun _ hx => pq _ hx.1) (ht.mono ss) (hy.mono ss) (fun _ hx => working (st _ hx.1) hx.2) o p
    have z : LiftsOn (fun x => OnRail (l x)) U := lift_onRail.comp hl fun x => i x
    refine ⟨z.split (p₁.congr ?_) ((LiftsOn.const 0).congr ?_),
      z.split (p₂.congr ?_) ((LiftsOn.const 0).congr ?_)⟩
    · intro _ hx; dsimp only; rw [response, ite_eq_left hx.2]
    · intro _ hx; dsimp only; rw [response, ite_eq_right hx.2]; rfl
    · intro _ hx; dsimp only; rw [step, ite_eq_left hx.2]
    · intro _ hx; dsimp only; rw [step, ite_eq_right hx.2]

end

variable {t : A → K} {y : A → KM} {X : A → KV 4}

private theorem lift_both (hX : LiftsOn X U) (ht : LiftsOn t U) (hy : LiftsOn y U) (r) :
    LiftsOn (fun x => a.coeff r (l x) (X x) (t x) (y x)) U ∧
    LiftsOn (fun x => a.shift r (l x) (X x) (t x)) U := by
  have e : ∀ x ∈ U, CartInt (l x).1 := fun _ hx => (cartInt_prod.mp (i _ hx)).1
  have z : LiftsOn id (Domain j U (fun x => (l x).1)) := LiftsOn.id
  obtain ⟨hr, hs⟩ := h.lift_cell (hl.comp z.fst (fun _ hx => hx.1)) (fun _ hx => i _ hx.1)
    z.snd.fst z.snd.snd (fun _ hx => hx.2.2) (ht.comp z.fst (fun _ hx => hx.1))
    (hy.comp z.fst (fun _ hx => hx.1)) (fun _ hx => hx.2.1) r
  constructor
  · have c := h.lift_patch hl.fst e
      (F:=fun x c q => (a.f c q : KC) • a.response r (l x) (t x) c q (y x))
      (fun _ _ _ _ _ pq n => by rw [h.zero_f pq n, KC.ofK_zero, zero_smul])
      (fun _ hx _ _ _ u => h.coeff_eq (i _ hx) u ..)
      ((h.lift_f z.snd.fst z.snd.snd fun _ hx => hx.2.2).ofK.smul hr)
    exact c.comp (LiftsOn.id.pair hX) fun _ hx => ⟨hx, trivial⟩
  · have s := h.lift_patch hl.fst e
      (F:=fun x c q => a.g c q • a.step r (l x) (t x) c q)
      (fun _ _ _ _ _ _ n => by rw [n, zero_smul])
      (fun _ hx _ _ _ u => add_left_cancel (h.shift_eq (i _ hx) u ..))
      ((h.lift_g z.snd.fst z.snd.snd fun _ hx => hx.2.2).smul hs)
    exact hX.add (s.comp (LiftsOn.id.pair hX) fun _ hx => ⟨hx, trivial⟩)

theorem lift_shift (hX : LiftsOn X U) (ht : LiftsOn t U) (r) :
    LiftsOn (fun x => a.shift r (l x) (X x) (t x)) U :=
  (h.lift_both hl i hX ht (.const 0) r).2

theorem lift_coeff (hX : LiftsOn X U) (ht : LiftsOn t U) (hy : LiftsOn y U) (r) :
    LiftsOn (fun x => a.coeff r (l x) (X x) (t x) (y x)) U :=
  (h.lift_both hl i hX ht hy r).1

theorem lift_halt (hX : LiftsOn X U) (hy : LiftsOn y U) (s) :
    LiftsOn (fun x => a.halt s (l x) (X x) (y x)) U :=
  h.lift_coeff hl i hX (.const 0) hy (.home s)

end Good
end

/-! ## The response kernels -/

variable (a)

/-- TT trim on output. -/
def trim (r : Ret) (l : Ticket b.page) (X : KV 4) : KM →ₗ[KC] KM :=
  LinearMap.id - (a.halt_linear (.buzz r) l X).mk' _

theorem trim_apply (r l X y) :
    a.trim r l X y = y - a.halt (.buzz r) l X y := rfl

theorem trim_idle {r l} (n : ¬keep r l) (X y) :
    a.trim r l X y = y := by rw [trim_apply, a.muted n, sub_zero]

def hit (r : Part) (l : Ticket b.page) (y : MF) (X : KV 4) (t : K) : KM :=
  a.coeff r l X t (y (a.shift r l X t))

/-- In the slot. -/
def read (r : Part) (l : Ticket b.page) (y : MF) (X : KV 4) : KM :=
  ∫ᶻ t in 0..1, a.hit r l y X t

/-- Kernel from a part (untrimmed). -/
def part (r : Part) : Kernel (Loft b) :=
  fun k => a.read r (stub k)

/-- Closed under finite nonempty sums of parts. -/
inductive Setlist : Kernel (Loft b) → Prop
| one (r) : Setlist (a.part r)
| add {u v} : Setlist u → Setlist v → Setlist (u + v)

theorem read_home (s l y X) :
    a.read (.home s) l y X = a.halt s l X (y X) := by
  simp only [read, hit, shift_home, coeff_home, integralZ_const, boxZ_mass_k, sub_zero, one_smul]

def tails (o : Use) (l : Ticket b.page) (y : MF) (X : KV 4) : KM :=
  ∑ p, a.read (.tail o p) l y X

def center (o : Use) (l : Ticket b.page) (X : KV 4) (x : KM) : KM :=
  match o with
  | .C => a.halt .slice l X x
  | .T => a.halt .virt l X x + a.halt .comp l X x + a.halt .socket l X x

def play (o : Use) (l : Ticket b.page) (y : MF) (X : KV 4) : KM :=
  a.center o l X (y X) + a.tails o l y X

def kernel (o : Use) : Kernel (Loft b) := fun k => a.play o (stub k)

/-- The EH dock. -/
def dock : Dock (Loft b) where
  plan := a.lens.plan
  horn := ⟨a.kernel .C, a.kernel .T⟩
  buzz r k y X := a.halt (.buzz r) (stub k) X (y X)

theorem no_tails {l} (n : ¬OnRail l) (o y X) : a.tails o l y X = 0 := by
  simp [tails, read, hit, a.coeff_tail n]

theorem buzz_eq (r k y X) :
    a.dock.buzz r k y X = a.halt (.buzz r) (stub k) X (y X) := rfl

theorem buzz_full : a.dock.buzz .full = 0 :=
  funext fun _ => funext fun _ => funext fun _ => a.muted (by rintro ⟨_, _, h, _⟩; cases h) _ _

theorem buzz_wall : a.dock.buzz .wall = 0 :=
  funext fun _ => funext fun _ => funext fun _ => a.wall _ _ _

theorem buzz_local (r k y X) (n : y X = 0) : a.dock.buzz r k y X = 0 := by
  rw [buzz_eq, n, (a.halt_linear ..).map_zero]

theorem ignores {k k'} (e : stub k = stub k') :
    a.dock.horn.C k = a.dock.horn.C k' ∧ a.dock.horn.T k = a.dock.horn.T k' ∧
    ∀ r, a.dock.buzz r k = a.dock.buzz r k' :=
  ⟨congrArg (a.play .C) e, congrArg (a.play .T) e, fun _ => funext fun _ => funext fun _ => by
    rw [buzz_eq, buzz_eq, e]⟩

theorem set_home (s) : a.Setlist (fun k y X => a.halt s (stub k) X (y X)) := by
  have e : a.part (.home s) = fun k y X => a.halt s (stub k) X (y X) :=
    funext fun _ => funext fun _ => funext fun _ => a.read_home ..
  rw [← e]; exact .one _

theorem set_buzz (r) : a.Setlist (a.dock.buzz r) :=
  a.set_home (.buzz r)

theorem set_kernel (o) : a.Setlist (a.kernel o) := by
  have m : a.Setlist (fun k y X => a.center o (stub k) X (y X)) := by
    cases o
    · exact a.set_home .slice
    · exact ((a.set_home .virt).add (a.set_home .comp)).add (a.set_home .socket)
  change a.Setlist (fun k y X => a.play o (stub k) y X)
  simp only [play, tails, Fintype.sum_bool]
  exact m.add ((Setlist.one (.tail o true)).add (.one (.tail o false)))

theorem cut_eq (u r k y X) :
    cutback a.dock u r k y X = a.trim r (stub k) X (u k y X) := rfl

theorem cut_all (u) : cutback a.dock u .wall = u := by
  funext k y
  rw [cutback, a.buzz_wall, Pi.zero_apply, Pi.zero_apply, sub_zero]

theorem cut_add (u v r) :
    cutback a.dock (u+v) r = cutback a.dock u r + cutback a.dock v r := by
  funext k y X
  simp only [cut_eq, Pi.add_apply, map_add]

theorem cut_part (r p k y X) :
    cutback a.dock (a.part p) r k y X =
      ∫ᶻ t in 0..1, a.trim r (stub k) X (a.hit p (stub k) y X t) :=
  map_integralZ _ (a.hit p (stub k) y X) ((a.trim r (stub k) X).restrictScalars K)

variable {a}

theorem stub_enc (e : Code m K) (g η) : stub (enc e g η) = (e, g) :=
  Prod.ext (eh_enc ..) (gh_enc ..)

theorem stub_int {k : Spool m} (i : CartInt k) : CartInt (stub k) :=
  let t := cartInt_decode.mp i
  cartInt_prod.mpr ⟨t.1, t.2.1⟩

theorem lifts_stub : Lifts (stub (m:=m)) := lifts_unpack.fst

/-! ## Path realization

Cutback of any setlist is path-representable. We'll later use this
also to know which paths to check for the actor criterion.
-/

open G.Lyre

variable (a)

/-- Hop of an individual matrix entry. Package all path-frozen data. -/
structure Pin where
  i : Fin 4
  j : Fin 4
  y : KM
  t : K

def issued (r : Ret) (p : Part) (u : Pin) : Hop b.page where
  back d l := (d.1, d.2.1, a.shift p l d.2.2 u.t)
  mul d l := a.trim r l d.2.2 (a.coeff p l d.2.2 u.t u.y) u.i u.j

variable {a}

namespace Good
variable (h : a.Good)
include h

def path (r : Ret) (p : Part) : G.Lyre.Path (Loft b) where
  move k := a.shift p (stub k)
  b k X t y := a.trim r (stub k) X (a.coeff p (stub k) X t y)
  lin _ _ _ _ := linear_comp (a.trim ..).isLinear (a.coeff_linear ..)
  lifts := h.lift_shift (LiftsOn.id.fst.post lifts_stub) (fun _ hx => stub_int hx)
    LiftsOn.id.snd.fst LiftsOn.id.snd.snd p
  field := by
    let U := {z : Spool b.page × KV 4 × K × KM | CartInt z.1}
    have z : LiftsOn id U := LiftsOn.id
    have k := z.fst.post lifts_stub
    have w := h.lift_coeff k (fun _ hx => stub_int hx) z.snd.fst z.snd.snd.fst z.snd.snd.snd p
    exact w.sub (h.lift_halt k (fun _ hx => stub_int hx) z.snd.fst w (.buzz r))

theorem travels (r p) : Travels (h.path r p) where
  level e g η := by simp [path, stub_enc]
  zero g := by
    funext X t y
    simp only [path, stub_enc, Pi.zero_apply]
    rw [a.coeff_rest rfl, map_zero]

theorem path_hop (r p i j i' j' t) :
    hop (h.path r p) i j i' j' t =
      a.issued r p ⟨i, j, Matrix.single i' j' 1, t⟩ := by
  simp only [hop, path, stub_enc, issued, Prod.mk.eta]

theorem path_op (r p) : cutback a.dock (a.part p) r = (h.path r p).op :=
  funext fun _ => funext fun _ => funext fun _ => a.cut_part ..

variable {u : Kernel (Loft b)} (hu : a.Setlist u)
include hu

theorem cut_list (r) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Part),
      cutback a.dock u r = ∑ i, (h.path r (p i)).op := by
  induction hu with
  | one p =>
    exact ⟨Unit, inferInstance, fun _ => p, by simp [h.path_op]⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨ι, f, p, e⟩ := h₁
    obtain ⟨κ, g, q, t⟩ := h₂
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim p q, ?_⟩
    rw [cut_add, e, t, Fintype.sum_sum_type]
    rfl

theorem pathed : Pathed u := by
  obtain ⟨ι, f, p, e⟩ := h.cut_list hu .wall
  rw [cut_all] at e
  exact ⟨ι, f, (fun i => h.path .wall (p i)), fun _ _ _ _ => by rw [e]; simp only [Finset.sum_apply]⟩

theorem nylon [Axis.Theory] [IntegrationTheory] [GenericTheory] : Nylon u := by
  apply (h.pathed hu).nylon
  suffices u.Good from this.linear
  obtain ⟨ι, f, p, e⟩ := h.cut_list hu .wall
  rw [cut_all] at e
  rw [e]
  refine Kernel.good_sum fun i _ => ?_
  let s := h.path .wall (p i)
  exact Axis.Theory.kernel_path s.lifts s.field s.lin

theorem touring {s : Show j} {r}
    (ht : ∀ p z, Actor s r (a.issued r p z)) :
    Touring s r (cutback a.dock u r) := by
  obtain ⟨ι, f, p, e⟩ := h.cut_list hu r
  exact ⟨ι, f, (fun i => h.path r (p i)), fun _ => ⟨h.travels ..,
    fun _ _ _ _ _ => by rw [path_hop]; exact ht ..⟩,
    fun _ _ _ _ => by rw [e]; simp only [Finset.sum_apply]⟩

omit hu in
theorem tour_buzz {s : Show j} (r)
    (ht : ∀ z, Actor s (.mac none) (a.issued .wall (.home (.buzz r)) z)) :
    Touring s (.mac none) (a.dock.buzz r) := by
  refine ⟨Unit, inferInstance, fun _ => h.path .wall (.home (.buzz r)), fun _ =>
    ⟨h.travels .., fun _ _ _ _ _ => by rw [path_hop]; exact ht _⟩, ?_⟩
  intro k _ y _
  rw [Fintype.sum_unique, ← path_op, cut_all]
  exact funext fun X => (a.read_home ..).symm

end Good

/-! ## Behavior through the face -/

variable {l : Ticket b.page} {o : Use} {p : Bool} {X : KV 4} {t : K} {x : KM}
  {c : j.a.Cell} {q : KV 4}

theorem running (n : a.coeff (.tail o p) l X t x ≠ 0) : OnRail l :=
  of_not_not fun v => n (a.coeff_tail v ..)

theorem tolls (n : a.packet o p l t c q x ≠ 0) :
    a.box.lid (b.ann.level (j.a.screen c q)) ≠ 0 ∧ a.weight c l.1.point (take o) p q t ≠ 0 := by
  constructor
  · exact fun z => n (by simp only [packet, relay, tap, z, KC.ofK_zero, zero_smul, smul_zero])
  · exact fun z => n (by simp only [packet, relay, z, KC.ofK_zero, zero_smul, smul_zero])

theorem as_seat (w : OnRail l) (pq : q ∈ j.a.rowSeats c l.1.point) :
    q ∈ seats j c l.1 := by rw [seats, ite_eq_left w.1]; exact pq

namespace Good
variable (h : a.Good)
include h

theorem here_clue (i : CartInt l) (z : X ∈ face j l.1) (u : j.Clue X l.1 c q) :
    Here j l X c q := by
  obtain ⟨_, _, v⟩ := h.on_face i z
  obtain rfl := h.locator.unique u v.clue
  obtain ⟨_, _, rfl, _⟩ := h.geo.atlas.same_screen v.clue.patch u.patch (v.scr.trans u.screen.symm)
  obtain ⟨_, t⟩ := v.anchor
  exact h.here i t (h.seats_mirror ⟨.ident, false⟩ _ _ v.seat) u.screen

/-- We can call up a field value on the face only from the face. -/
theorem returns (i : CartInt l) {r} (n : a.coeff r l X t x ≠ 0)
    (z : a.shift r l X t ∈ face j l.1) :
    X ∈ face j l.1 := by
  cases r with
  | home _ => rwa [shift_home] at z
  | tail o p =>
    obtain ⟨c, q, u, f, y⟩ := a.coeff_ne n
    have w := running n
    rw [response, ite_eq_left w] at y
    have wk := working u.stamp w
    rw [h.shift_tail i u f w] at z
    have v := h.here_clue i z ⟨u.stamp, h.fetch_patch wk u.patch p t, rfl⟩
    obtain ⟨_, a₀⟩ := v.anchor
    have r := h.return_row wk (a.thread ..) (h.taper_stalls u.patch (tolls y).1) (v.row w)
    exact (h.here i a₀ (as_seat w r) u.screen).face

theorem packet_spot (u : Spot j l X c q) (w : OnRail l) (o p t x) :
    a.coeff (.tail o p) l X t x = a.packet o p l t c q x := by
  rw [h.coeff_spot u, response, ite_eq_left w]

theorem hit_spot (u : Spot j l X c q) (w : OnRail l) (o p y t) :
    a.hit (.tail o p) l y X t =
      a.packet o p l t c q (y (j.a.screen c (a.fetch c l.1.point p q t))) := by
  rw [hit, h.packet_spot u w, h.shift_spot u w]

/-- A weight nonzero through a window is an actual sample from that window. -/
theorem sent (u : Here j l X c q) (w : OnRail l) {take}
    (n : a.weight c l.1.point take p q t ≠ 0) :
    let q' := a.fetch c l.1.point p q t
    Here j l (j.a.screen c q') c q' ∧ Errand j c l.1.point X (j.a.screen c q') :=
  let ⟨_, z⟩ := u.anchor
  let r := h.fetch_sits (working u.stamp w) (u.row w) n
  ⟨h.here u.lattice z (as_seat w r.1) rfl, u.scr ▸ r.2⟩

theorem samples (u : Here j l X c q) (n : a.coeff (.tail o p) l X t x ≠ 0) :
    Here j l (a.shift (.tail o p) l X t) c (a.fetch c l.1.point p q t) ∧
    Errand j c l.1.point X (a.shift (.tail o p) l X t) := by
  have w := running n
  rw [h.packet_spot u.toSpot w] at n
  rw [h.shift_spot u.toSpot w]
  exact h.sent u w (tolls n).2

section

variable {k : Clock (Loft b)} (ik : CartInt k)
  {y : MF} (hy : a.dock.plan.OnFace k y)
include ik hy

theorem quiet {r X t} (n : X ∉ face j (eh k)) :
    a.hit r (stub k) y X t = 0 := by
  unfold hit
  by_contra v
  have o := mt (h.returns (stub_int ik) v) n
  rw [hy.eq_zero o, (a.coeff_linear ..).map_zero] at v
  exact v rfl

theorem respects {u} (v : a.Setlist u) : a.dock.plan.OnFace k (u k y) := by
  induction v with
  | add _ _ b c => exact b.add c
  | one r =>
    intro _ n
    refine (h.off_face (eh k) n).mono fun _ n' => ?_
    simp only [Set.mem_ofPred_eq, part, Backdrop.read, h.quiet ik hy n', integralZ_zero]

end
end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Backdrop
