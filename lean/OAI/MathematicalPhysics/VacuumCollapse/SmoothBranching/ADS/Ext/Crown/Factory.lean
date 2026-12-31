module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Porter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain

/-!
# Assembling the full stack

Given service for each individual leaf, build a working stack for all
the packets at once, by backward induction across packets from the
terminal grammar. Along the way:

* The house assignments keep reach to insert the next packet.
* We pass through the tone packet first (if present). From then on
  the prescribed book is held all the way to the fastest.
* Besides the legality certificate and any rider bonuses, we receive a
  bonus for each leaf. This argument needn't know the specific bonus.

Thus any play can be certified against this stack, if it's a fit
(`Use`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Score Pen ZoomCalc Set

variable [Request] [Design] [Forecast] [Zoom] {p : Plan} {σ β ρ : Type}

namespace Agency

/-! ### Starting at the terminal -/

variable {a : Agency p σ β ρ} {g : a.Root}

theorem Terminal.at_last [Finite ρ] [HullTheory] (hg : a.Terminal g)
    (h : a.meter.w ≤ a.meter.ow) : a.board.At univ (a.last g) := by
  refine .last hg.ground.raise (.of_uniform (fun _ _ hn => hg.porch.last hn) h) ?_
  have hx := hg.ground.alg 0
  refine ⟨_, (hx.stable hx.down.zero).smul a.Λ hx.one, ?_⟩
  funext b z
  exact mul_one _

/-! ### Service commitment for all leaves -/

abbrev Plus (a : Agency p σ β ρ) := a.Drapes → Gr p.tune σ β ρ → p.Leaf → a.Bonus

variable [Press] [Chief] [Finite σ]

structure Service (a : Agency p σ β ρ) (plus : a.Plus) : Prop where
  licensed : a.Licensed
  ok : a.board.OK
  order : a.meter.w ≤ a.meter.ow
  last {g : a.Root} : a.Terminal g → a.board.At univ (a.last g)
  room (i) : a.board.RoomOK (a.penRoom i)
  pair {i j : p.Leaf} : i < j →
    (a.penRoom j).Clear (a.penRoom i).entry (a.penRoom i).area
  engine {f book} (i) : a.Allows f → a.Booked book →
    a.board.Engine ((a.rig f i).line (a.setup book i) a.D)
      (a.penRoom i) book (plus f book i)
  bound {f} (i) (g : Pigment p.tune β ρ) : a.Allows f → (∃ r, g.Pays (i.staff a.m) r) →
    ∀ n, ∃ v, ∀ b, Price v ((a.rig f i).emit g b n)

end Agency

/-! ### Certificate for the compiled lines -/

namespace Plan
omit [Forecast] [Zoom]

/-- Cut doesn't yet include the tone packet. -/
abbrev Bare (p : Plan) (s : Set p.tune.Packet) : Prop :=
  ∀ h, (p.toneSeat h).packet ∉ s

theorem bare_lt (p : Plan) (j : p.tune.Packet) : p.Bare (Iio j) :=
  fun h => (p.le_tone h j).not_gt

theorem bare_pen (i : p.Leaf) : p.Bare (Iic i.seat.packet) :=
  fun h => (i.lt_tone h).not_ge

theorem bare_guest (h : p.visits) : p.Bare (Iic (p.guestSeat h).packet) :=
  fun v => (guest_lt_tone h v).not_ge

theorem tone_end (p : Plan) (h : p.rings) :
    Iic (p.toneSeat h).packet = univ :=
  Set.eq_univ_of_forall (p.le_tone h)

end Plan

variable [Finite σ] [Press] [Chief] {a : Agency p σ β ρ}

namespace User

/-- Stack witness with all bonuses, indexed by leaf bonus specification. -/
structure Installed (u : User a) (plus : a.Plus) (f : a.Drapes) (G : a.board.Stack) :
    Prop where
  service : a.Service plus
  booking : u.Booking
  allows : a.Allows f
  stack : a.board.Built (u.lines f) u.room G
  last : G univ = a.last u.root
  holds {s} : IsLowerSet s → p.Bare s → a.board.Holds u.book (G s)
  pen (i : p.Leaf) :
    plus f u.book i (G (Iio i.seat.packet)) (G (Iic i.seat.packet))
  guest (h) : (u.guest h).bonus
    (G (Iio (p.guestSeat h).packet)) (G (Iic (p.guestSeat h).packet))
  tone (h) : (u.tone h).bonus (G (Iio (p.toneSeat h).packet)) (a.last u.root)

/-! ### Insertion -/

namespace Factory
variable {u : User a} {plus : a.Plus} {f : a.Drapes}

private theorem pair (b : u.Booking) (sv : a.Service plus)
    {j l} (hlt : j < l) : (u.room l).Clear (u.room j).entry (u.room j).area := by
  cases j using p.packetCases with
  | pen i =>
    rw [room_pen]
    cases l using p.packetCases with
    | pen j =>
      rw [room_pen]
      exact sv.pair (Plan.Leaf.packet_mono.lt_iff_lt.mp hlt)
    | guest h =>
      rw [room_guest]
      exact (b.guest h).ahead i (Plan.Leaf.lt_guest_iff.mp hlt)
    | tone h =>
      rw [room_tone]
      exact (b.tone h).pen i
  | guest h =>
    rw [room_guest]
    cases l using p.packetCases with
    | pen i =>
      rw [room_pen]
      exact (b.guest h).now i (Plan.Leaf.guest_lt_iff.mp hlt)
    | guest => exact (lt_irrefl _ hlt).elim
    | tone r =>
      rw [room_tone]
      exact b.pair h r
  | tone h => exact (hlt.not_ge (p.le_tone h _)).elim

private theorem houses (b : u.Booking) (sv : a.Service plus) :
    a.board.Houses u.room (a.last u.root) where
  pair := pair b sv
  reach j := by
    cases j using p.packetCases with
    | pen i => rw [room_pen]; exact b.terminal.pen i
    | guest h => rw [room_guest]; exact b.guest_stays h
    | tone h => rw [room_tone]; exact b.tone_stays h
  ok j := by
    have hh (r : Room β ρ) (hr : r.fee ≤ a.meter.w) : a.board.RoomOK r :=
      ⟨hr, .inl (hr.trans sv.order)⟩
    cases j using p.packetCases with
    | pen i => rw [room_pen]; exact sv.room i
    | guest h => rw [room_guest]; exact hh _ (b.guest h).fee
    | tone h => rw [room_tone]; exact hh _ (b.tone h).fee

private def bonus (u : User a) (plus : a.Plus) (f : a.Drapes) : p.tune.Packet → a.Bonus :=
  p.packetCases _ (plus f u.book) (fun h => (u.guest h).bonus) (fun h => (u.tone h).bonus)

private def inv (u : User a) (s : Set p.tune.Packet) (J : a.board.Page) : Prop :=
  (p.Bare s → a.board.Holds u.book J) ∧ (s = univ → J = a.last u.root)

omit [Finite σ] [Press] [Chief] in
private theorem faster (j : p.tune.Packet) {G} (h : a.board.Holds u.book G) :
    inv u (Iio j) G :=
  ⟨fun _ => h, fun e => (lt_irrefl j (show j ∈ Iio j by rw [e]; trivial)).elim⟩

private theorem engine (b : u.Booking) (sv : a.Service plus) (hf : a.Allows f)
    (j : p.tune.Packet) :
    a.board.Inserts ((u.lines f).part j) (u.room j)
      (fun J => a.board.Promise u.room (a.last u.root) (Iic j) J ∧ inv u (Iic j) J)
      (fun G J => inv u (Iio j) G ∧ bonus u plus f j G J) := by
  cases j using p.packetCases with
  | pen i =>
    rw [part_pen, room_pen]
    simp only [bonus, Plan.packetCases_pen]
    exact Board.Inserts.consequence (sv.engine i hf b.booked)
      (fun _ _ h => h.2.1 (Plan.bare_pen i))
      (fun _ _ s h e => ⟨faster _ (s.holds (h.2.1 (Plan.bare_pen i))), e⟩)
  | guest v =>
    rw [part_guest, room_guest]
    simp only [bonus, Plan.packetCases_guest]
    exact Board.Inserts.consequence (b.guest v).engine
      (fun _ _ h => h.2.1 (Plan.bare_guest v))
      (fun _ _ s h e => ⟨faster _ (s.holds (h.2.1 (Plan.bare_guest v))), e⟩)
  | tone v =>
    rw [part_tone, room_tone]
    simp only [bonus, Plan.packetCases_tone]
    exact (b.tone v).inserts.consequence
      (fun _ _ h => h.2.2 (p.tone_end v))
      (fun _ _ _ _ e => ⟨faster _ e.1, e.2⟩)

end Factory

variable {u : User a} {plus : a.Plus} {f : a.Drapes}

open Factory in
theorem Booking.install (b : u.Booking) (sv : a.Service plus) (hf : a.Allows f) :
    ∃ G, u.Installed plus f G := by
  obtain ⟨G, he, hG, hinv, h⟩ := Board.build _ _ _ _ sv.ok (houses b sv)
    (sv.last b.terminal)
    ⟨fun bare => b.holds (fun v => bare v trivial), fun _ => rfl⟩
    (engine b sv hf)
  exact ⟨G, {
    service := sv
    booking := b
    allows := hf
    stack := hG
    last := he
    holds hs := (hinv _ hs).1
    pen i := by
      simpa only [bonus, Plan.packetCases_pen] using h i.seat.packet
    guest v := by
      simpa only [bonus, Plan.packetCases_guest] using h (p.guestSeat v).packet
    tone v := by
      simpa only [bonus, Plan.packetCases_tone, Plan.tone_end, he] using h (p.toneSeat v).packet }⟩

/-! ### Plays -/

variable {k : Plays p σ β ρ}

omit [Finite σ] in
theorem seed_pen_price (u : User a) {b n i} {r : ℝ}
    (h : Price r ((a.rig f i).emit (k.pen i) b n)) (j : Fin 3) :
    Price r ((u.ink f k b).seed (i.seat.note j) n) := by
  rw [seed_pen]
  rcases show j = 0 ∨ j = 1 ∨ j = 2 from by omega with rfl|rfl|rfl
  · exact h
  · exact .zero
  · exact .zero

omit [Finite σ] in
theorem seed_guest_price (u : User a) (f : a.Drapes) (k : Plays p σ β ρ)
    {b n} {v : p.visits} {r : ℝ}
    (h : ∀ j, MI.basis (a.stamps.guest j) = n →
      Price r (((u.guest v).single b).seed j)) :
    Price r ((u.ink f k b).seed (p.guestNote v) n) := by
  rw [seed_guest]
  have he : Price r (((u.guest v).single b).emit a.stamps.guest n) := by
    refine Price.sum fun _ _ => ?_
    split
    · exact h _ ‹_›
    · exact .zero
  exact fun _ => he _

theorem Use.bound_note (hk : u.Use k) (b : u.Booking)
    (sv : a.Service plus) (hf : a.Allows f) (j : p.tune.Note)
    {n} (hn : n ∈ a.D) : ∃ r, ∀ x, Price r ((u.ink f k x).seed j n) := by
  cases j using p.noteCases with
  | pen i j =>
    obtain ⟨r, hr⟩ := sv.bound i _ hf (hk.pen i).bound n
    exact ⟨r, fun x => u.seed_pen_price (hr x) j⟩
  | guest v =>
    obtain ⟨r, hr⟩ := (b.guest v).bound
    exact ⟨r, fun x => u.seed_guest_price f k (fun j _ => hr x j)⟩
  | tone v j =>
    simpa only [seed_tone] using hk.bound v j hn

theorem Use.allowed (hk : u.Use k) (b : u.Booking)
    (sv : a.Service plus) (hf : a.Allows f) :
    a.hall.Allowed (u.lines f) (a.board.read (a.last u.root)) (u.ink f k) where
  head := hk.bed.header.head
  bed hn := hk.bed.bed hn
  bound hn := hk.bed.bound hn
  accepts := hk.accepts.lines f
  takes := hk.takes f b
  seed_bound hn := by
    choose r hr using fun j => hk.bound_note b sv hf j hn
    obtain ⟨v,hv⟩ := (Set.finite_range r).bddBelow
    exact ⟨v, fun x j => (hr j x).mono (hv (mem_range_self j))⟩

theorem Installed.played {G} (h : u.Installed plus f G) (hk : u.Use k) :
    a.hall.Played (u.lines f) (a.board.cuts G) (u.ink f k) where
  chain := h.stack.chain
  allowed := by
    rw [Board.cuts, h.last]
    exact hk.allowed h.booking h.service h.allows

namespace Installed

variable {G : a.board.Stack}

theorem licensed (h : u.Installed plus f G) : a.Licensed :=
  h.service.licensed

theorem score (h : u.Installed plus f G) (b) :
    a.hall.score (u.lines f) b = u.score b :=
  h.booking.score f b

theorem entry (h : u.Installed plus f G) (j) :
    Reach a.D (u.room j).entry (u.room j).area (G (Iic j) ⊤) :=
  (h.stack.promise (isLowerSet_Iic j)).entry h.stack.houses

theorem entry_pen (h : u.Installed plus f G) (i : p.Leaf) :
    Reach a.D (a.penRoom i).entry (a.penRoom i).area (G (Iic i.seat.packet) ⊤) := by
  rw [← u.room_pen]
  exact h.entry _

theorem entry_guest (h : u.Installed plus f G) (v : p.visits) :
    Reach a.D (u.guest v).room.entry (u.guest v).room.area (G (Iic (p.guestSeat v).packet) ⊤) := by
  rw [← u.room_guest]
  exact h.entry _

theorem book_pen (h : u.Installed plus f G) (i : p.Leaf) :
    a.board.Holds u.book (G (Iic i.seat.packet)) :=
  h.holds (isLowerSet_Iic _) (Plan.bare_pen i)

theorem book_guest (h : u.Installed plus f G) (v : p.visits) :
    a.board.Holds u.book (G (Iic (p.guestSeat v).packet)) :=
  h.holds (isLowerSet_Iic _) (Plan.bare_guest v)

end Installed
end User

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
