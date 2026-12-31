module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLogicDual

/-!
# Pricing performances

Proof of the pricing contract in `Raid`. For the pocket variant:

* We assemble two-width input charges from stage pricing.
* We check that after evaluation, pilots see safe metrics even on
  the updated bed.
* We pay for the pilots by the local reserve.
* Thus the split-budget lemma for the vacuum calculus applies,
  giving full prices for wave responses.

From here and for ordinary pricing we use the evaluation and
pricing results for scores.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-! ## Widths for localized budgeting -/

section

open Set ZoomCalc
variable [Request] [Design] [Forecast]

namespace Counter.Meter

variable (q : Meter)

theorem fine_pos : 0 < q.fine := by
  rw [fine]
  eprice [q.m.y.pos]

theorem buffer_budget : 10^30 * q.fine ≤ q.buffer := by
  rw [fine, buffer]
  eprice [q.m.y.pos]

theorem shelf_fine (a : Year.Page) (j : ℕ) : q.m.y.width a j ≤ q.fine :=
  (q.m.y.width_bounds ..).2.le.trans (by rw [fine]; eprice [q.m.y.pos])

theorem OK.fine_le {q : Meter} (h : q.OK) : q.fine ≤ q.w := by
  apply le_trans _ q.w_min
  rw [fine]
  eprice [q.m.y.pos, h.mileage.x_mono]

variable [Zoom]

open Classical in
/-- Local width bill: full fee in the pocket; a cheaper fee
elsewhere. -/
def localWidth (U : Set K4) (x : K4) : ℝ :=
  if x ∈ U then q.w else q.fine

variable {U : Set K4} {x y : K4}

theorem local_in (hx : x ∈ U) : q.localWidth U x = q.w := ite_eq_left hx

theorem local_out (hx : x ∉ U) : q.localWidth U x = q.fine := ite_eq_right hx

variable {q}

theorem OK.fine_local (h : q.OK) (U x) : q.fine ≤ q.localWidth U x := by
  unfold localWidth
  split
  · exact h.fine_le
  · exact le_rfl

theorem OK.local_pos (h : q.OK) (U x) : 0 < q.localWidth U x :=
  q.fine_pos.trans_le (h.fine_local _ _)

theorem OK.local_le (h : q.OK) (U x) : q.localWidth U x ≤ q.w := by
  unfold localWidth
  split
  · exact le_rfl
  · exact h.fine_le

/-- On each disc we're on one fee. -/
theorem OK.local_mem (h : q.OK) (hw : Avg.Wide q.fine U)
    (hy : y ∈ disc (q.localWidth U x) x) :
    y ∈ U ↔ x ∈ U :=
  have hxy := disc_anti (h.fine_local _ _) hy
  ⟨fun h => hw y h (mem_disc.mp hxy).sub_symm, fun h => hw x h hxy⟩

end Counter.Meter

namespace Crown

open Score (Cases)

variable [Zoom] {p : Plan} {σ β ρ : Type} {a : Agency p σ β ρ}

namespace User

variable {u : User a} {b : Cases β ρ} {U : Set K4}

theorem Pocket.width (h : u.Pocket b U) (i : p.Leaf) (j : ℕ) :
    (i.key a.m).w j ≤ a.meter.fine := by
  have hi := i.occupied
  unfold Plan.Leaf.key Plan.Leaf.year
  cases e : i.stand with
  | ahead => exact (h.ahead (e ▸ hi)).elim
  | now => exact a.meter.shelf_fine ..

theorem Pocket.extendsAt (h : u.Pocket b U) (hr : a.Terminal u.root) :
    Score.ExtendsAt a.D (a.last u.root ⊤) b (a.meter.localWidth U) := by
  intro n hn f hf θ x
  obtain ⟨g, hg, e⟩ := hf
  change Hol (fun y => DSL.Sheet.gather f b.1 (θ,b.2,y)) _
  rw [← e]
  by_cases hx : x ∈ U
  · rw [a.meter.local_in hx]
    exact hr.porch.point le_rfl b hn hg x
  · rw [a.meter.local_out hx]
    exact h.root hn hg x hx

variable [Finite σ] [Pen.Press] [Pen.Chief] {plus : a.Plus} {f : a.Drapes} {G : a.board.Stack}

/-- At every cut we retain local widths on generated expressions. -/
theorem Installed.extendsAt (h : u.Installed plus f G) (hp : u.Pocket b U)
    {s} (hs : IsLowerSet s) :
    Score.ExtendsAt a.D (a.board.cuts G s) b (a.meter.localWidth U) := by
  have hm := h.service.licensed.meter.ok
  apply h.stack.extendsAt hs
  · rw [h.last]
    exact hp.extendsAt h.booking.terminal
  · intro i x
    by_cases hx : x ∈ U
    · exact .inl ((h.stack.houses.ok i).fee.trans (a.meter.local_in hx).ge)
    cases i using p.packetCases with
    | pen i =>
      rw [room_pen]
      exact .inl ((hp.width i _).trans (hm.fine_local _ _))
    | guest j =>
      rw [room_guest]
      exact .inr fun _ hy he => hx ((hm.local_mem hp.wide hy).mp (hp.area j he))
    | tone j => exact (hp.tone j).elim

end User
end Crown
end

/-!
## Split budget on a pocket

Two-width pricing of the inputs.

* Everywhere, pay a local reserve over (net) wages: a large
  multiple of the local width.
* On seeds, and in the pocket, pay a higher reserve.
* Use the same stamps in both speed regions.
-/

section

open ZoomCalc Set
variable [Request] [Design] [Forecast]

namespace Counter.Meter

variable (q : Meter)

/-- Reserve for two-width evaluation. -/
def premium := q.m.z.reserve + 10^12 * q.ow

theorem premium_le : q.premium + q.w ≤ 2 * q.m.z.reserve := by
  rw [premium, two_mul, add_assoc]
  apply add_le_add_right
  calc
    _ ≤ 10^12 * q.ow + q.ow := add_le_add_right q.w_le _
    _ ≤ _ := by
      rw [← add_one_mul]
      exact q.reserve_budget (by norm_num)

theorem premium_budget : 10^12 * q.ow ≤ q.premium :=
  le_add_of_nonneg_left q.reserve_pos.le

theorem fine_cost : 10^12 * q.fine ≤ q.buffer :=
  (mul_le_mul_of_nonneg_right (by norm_num) q.fine_pos.le).trans q.buffer_budget

/-- Wages for two-width evaluation. -/
def flat (σ : Type) (_ : σ) := q.m.y.x

theorem weight_flat {σ : Type} [Finite σ] (n : MI σ) :
    MI.weight (q.flat σ) n = q.m.y.x * n.size := by
  unfold flat
  rw [MI.weight_const, nsmul_eq_mul, mul_comm]

variable [Zoom]

/-- Local reserve for a width cut on U. -/
def reserveAt (U : Set K4) (x : K4) := 10^12 * q.localWidth U x

theorem OK.fund {q : Meter} (h : q.OK) (U x) {m : ℝ} (hm : m ≤ 10^12) :
    m * q.localWidth U x ≤ q.reserveAt U x :=
  mul_le_mul_of_nonneg_right hm (h.local_pos ..).le

end Counter.Meter

namespace Crown.User

open Score (Cases)
open Pen (Press Chief)
open Raw (PriceOn)

variable [Zoom] {σ β ρ : Type} [Finite σ] {p : Plan} {a : Agency p σ β ρ}
variable [Press] [Chief]

/-- Two-width payments at the seed and bed level. -/
structure Split (u : User a) (f : a.Drapes) (k : Plays p σ β ρ) (b : Cases β ρ)
    (D : Set (MI σ)) (w : σ → ℝ) (R : ℝ) (U : Set K4) : Prop where
  pocket : u.Pocket b U
  ok : a.meter.OK
  down : MI.Down D
  through : D ⊆ a.D
  budget : 10^12 * a.meter.ow ≤ R
  lead (x) : x ∉ U → Logic.Background a.meter.fine (k.lead b x)
  cheap {n} : n ∈ D → n ≠ 0 →
    PriceOn Uᶜ (MI.weight w n + 10^12*a.meter.fine) ((k b).bed n)
  high {n} : n ∈ D → n ≠ 0 → PriceOn U (MI.weight w n + R) ((k b).bed n)
  seed {n} : n ∈ D → n ≠ 0 → ∀ i,
    Price (MI.weight w n + R + a.meter.w) ((u.ink f k b).seed i n)

variable {u : User a} {f : a.Drapes} {k : Plays p σ β ρ} {b : Cases β ρ}
variable {D : Set (MI σ)} {w : σ → ℝ} {R : ℝ} {U : Set K4}

namespace Split
variable (h : u.Split f k b D w R U)
include h

theorem cap (x) : a.meter.reserveAt U x ≤ R :=
  (mul_le_mul_of_nonneg_left ((h.ok.local_le ..).trans a.meter.w_le) (by norm_num)).trans h.budget

theorem base (hk : u.Use k) (x) :
    ∀ y ∈ disc (a.meter.localWidth U x) x, Logic.Background (a.meter.localWidth U x) (k.lead b y) := by
  intro y hy
  by_cases hx : x ∈ U
  · rw [a.meter.local_in hx]
    exact hk.bed.header.vac b y
  · rw [a.meter.local_out hx]
    exact h.lead _ ((h.ok.local_mem h.pocket.wide hy).not.mpr hx)

theorem bed (x) {n} (hn : n ∈ D) (hn0 : n ≠ 0) :
    PriceOn (disc (a.meter.localWidth U x) x)
      (MI.weight w n + a.meter.reserveAt U x) ((k b).bed n) := by
  intro y hy
  have e := h.ok.local_mem h.pocket.wide hy
  by_cases hx : x ∈ U
  · exact (h.high hn hn0 _ (e.mpr hx)).mono (add_le_add_right (h.cap x) _)
  · rw [Counter.Meter.reserveAt, a.meter.local_out hx]
    exact h.cheap hn hn0 _ (e.not.mpr hx)

theorem view {n} (hn : n ∈ D) (hn0 : n ≠ 0) :
    PriceOn (a.hall.view b) (MI.weight w n + R) ((k b).bed n) :=
  fun _ hx => h.high hn hn0 _ (h.pocket.view hx)

end Split

theorem Weights.split (h : u.Weights k b D w U) (ha : a.Credible) (hf : a.Allows f) :
    u.Split f k b D (a.meter.net w) a.meter.half U where
  pocket := h.pocket
  ok := ha.basic.meter.ok
  down := h.down
  through := h.through
  lead := h.lead
  budget := a.meter.half_budget (by norm_num)
  cheap hn hn0 :=
    (h.cheap hn hn0).mono (add_le_add_right (le_min
      ((mul_le_mul_of_nonneg_left (ha.basic.meter.ok.fine_le.trans a.meter.w_le)
        (by norm_num)).trans ((a.meter.half_budget (by norm_num)).trans a.meter.half_le))
      a.meter.fine_cost) _)
  high hn hn0 := (h.bed hn hn0).mono (add_le_add_right a.meter.half_le _)
  seed _ hn0 := h.marked.seed ha hf
    ((add_le_add_right a.meter.w_le _).trans (a.meter.wt_seed w hn0))
    (fun e => (h.pocket.tone e).elim)

/-- In the evaluation regime. -/
abbrev Package (u : User a) (f : a.Drapes) (k : Plays p σ β ρ) (b : Cases β ρ) (U : Set K4) :=
  u.Split f k b a.D (a.meter.flat σ) a.meter.premium U

theorem Dual.split (h : u.Dual k b U) (ha : a.Credible) (hf : a.Allows f) :
    u.Package f k b U where
  pocket := h.pocket
  ok := ha.basic.meter.ok
  down := ha.basic.down
  through := Subset.rfl
  lead := h.lead
  budget := a.meter.premium_budget
  cheap hn hn0 := by
    rw [a.meter.weight_flat]
    exact (h.cheap hn hn0).mono (add_le_add_right a.meter.fine_cost _)
  high hn hn0 := by
    rw [a.meter.weight_flat]
    exact (h.bed hn hn0).mono (add_le_add_right
      ((le_add_of_nonneg_right a.meter.w_pos.le).trans a.meter.premium_le) _)
  seed hn hn0 i := by
    rw [a.meter.weight_flat, add_assoc]
    exact (h.deposit.seed ha hf hn hn0 i).mono (add_le_add
      (mul_le_mul_of_nonneg_right ha.basic.meter.ok.x_spin (Nat.cast_nonneg _))
      a.meter.premium_le)

end Crown.User
end

/-!
## Refreshing the bed

For the mixed-width evaluation, pilots have to be safe even on the
metric including the evaluated corrections to the bed. Here are
checks for the renewed background, pen tolerances, and guest safety.
The correction is expensive on the scale of the local width (which
is at least as expensive as a page width of any pen used in this mode),
and expensive on the global scale where the guest can work.
-/

section
namespace Crown

open ZoomCalc Set
open Score (Cases)
open Raw (PriceOn)
open Pen (Press Chief)

variable [Zoom]

/-- Move the background by a symmetric, expensive increment. -/
theorem renew {w : ℝ} {g m : KM} (hg : Logic.Background w g)
    (hw : 0 < w) (hm : m.IsSymm) (hp : Price (10^12*w) (m - g)) :
    Logic.Background w m := by
  have h : Price (-w) m := by
    rw [← sub_add_cancel m g]
    exact (hp.mono (by linarith only [hw])).add hg.price
  have pair : Logic.PairPay (10*w) (-w) m g :=
    ⟨h, hg.price, hp.mono (by linarith only [hw])⟩
  have high : High w (m.det.re - g.det.re) := by
    rw [← KC.sub_re]
    exact (pair.det hw.le).diff.re.high (by linarith only [hw])
  refine ⟨hm,h,?_,?_⟩
  · have e := (le_abs_self _).trans_lt (high.abs_lt hg.lower)
    rwa [abs_of_neg hg.negative, sub_lt_iff_lt_add, neg_add_cancel] at e
  · rw [← add_sub_cancel g.det.re m.det.re]
    exact hg.lower.add high

variable [Request] [Design] [Forecast] {p : Plan} {σ β ρ : Type}
variable {a : Agency p σ β ρ}

namespace User

variable {u : User a} {f : a.Drapes} {k : Plays p σ β ρ} {b : Cases β ρ}
variable {plus : a.Plus} {G : a.board.Stack} {U : Set K4}

structure Refresh (u : User a) (k : Plays p σ β ρ) (b : Cases β ρ)
    (U : Set K4) (m : MF) : Prop where
  uniform : UniformZ a.meter.w m
  hol (i x) : x ∈ (u.room i).area b → Hol m (disc (u.room i).entry x)
  bg (x) : Logic.Background a.meter.w (m x)
  price (x) : Price (a.meter.reserveAt U x) (m x - k.lead b x)

variable [Press]

theorem Use.uniform [Finite ρ] [RawTheory] (h : u.Use k) (hu : u.Booking)
    {n} (hn : n ∈ a.D) (b) : UniformZ a.meter.w ((k b).bed n) :=
  uniform_matrix.mpr fun i j =>
    (hu.terminal.porch.read hn (h.bed.ok hn i j) b.1).freeze b.2

namespace Refresh

variable {m : MF}

theorem hol_pen (h : u.Refresh k b U m) (i : p.Leaf) (x) (hx : x ∈ (a.snap i b).area) :
    Hol m (disc ((i.key a.m).w 0) x) := by
  have hz := h.hol i.seat.packet x
  rw [room_pen] at hz
  exact hz hx

theorem accepts (h : u.Refresh k b U m) (hk : u.Use k) (hp : u.Pocket b U)
    (ho : a.meter.OK) (i : p.Leaf) :
    (a.snap i b).Accepts (i.key a.m) m := by
  intro x hx
  have hw : (i.key a.m).w 800000 ≤ a.meter.reserveAt U x :=
    (hp.width i _).trans <| (ho.fine_local ..).trans <|
      le_mul_of_one_le_left (ho.local_pos ..).le (by norm_num)
  exact ((h.price x).mono hw).sub_trans (hk.accepts.pen i b x hx)

theorem guest (h : u.Refresh k b U m) (hk : u.Use k) (hp : u.Pocket b U)
    (v : p.visits) :
    ∀ θ, ((u.guest v).line.pilot b θ).Safe a.meter.w m := by
  apply (hp.protects v).refresh (hk.accepts.guest v) h.uniform h.bg
  · simpa only [room_guest] using h.hol (p.guestSeat v).packet
  · intro x hx
    have e := h.price x
    rw [Counter.Meter.reserveAt, a.meter.local_in (hp.area v hx)] at e
    exact e

end Refresh

variable [Chief] [Finite σ]

theorem Installed.bed_hol (h : u.Installed plus f G) (hk : u.Use k) (b)
    {n} (hn : n ∈ a.D) (i x) (hx : x ∈ (u.room i).area b) :
    Hol ((k b).bed n) (disc (u.room i).entry x) := by
  have reach := h.stack.houses.reach i
  have v := h.stack.valid isLowerSet_univ
  rw [h.last] at reach v
  have entry (j l) : Hol (fun y => (k b).bed n y j l) (disc (u.room i).entry x) :=
    (reach hn (v.read_top hn (hk.bed.bed hn j l)) b 0 x hx).comp
      ((Hol.const 0).pair ((Hol.const b.2).pair Hol.id))
      (fun _ hy => High.pair (mem_disc.mp mem_disc_self)
        (High.pair (mem_disc.mp mem_disc_self) hy))
  exact fun _ he hm j l => entry j l he hm

theorem Package.refresh [Finite ρ] [RawTheory]
    (h : u.Package f k b U) (hi : u.Installed plus f G)
    (hk : u.Use k) (hd : u.Deposit k b) :
    u.Refresh k b U ((u.ink f k b).base a.cap) := by
  classical
  let m := (u.ink f k b).base a.cap
  let s := MI.cap (σ := σ) a.cap
  have cap {n} (hn : n ∈ s) := hd.cap n (MI.mem_cap.mp hn)
  have eval (x) : m x = ∑ n ∈ s, (k b).bed n x := Finset.sum_apply ..
  have symm (x) : (m x).IsSymm := by
    rw [eval]
    exact Finset.sum_induction _ _ (fun _ _ => Matrix.IsSymm.add) Matrix.isSymm_zero
      (fun _ hn => hd.symmetric (cap hn) x)
  have price (x) : Price (a.meter.reserveAt U x) (m x - k.lead b x) := by
    change Price _ (m x - (k b).bed 0 x)
    rw [eval, ← Finset.add_sum_erase _ _ (show 0 ∈ s by simp [s]), add_sub_cancel_left]
    refine Price.sum fun n hn => ?_
    obtain ⟨h0,hn⟩ := Finset.mem_erase.mp hn
    apply (h.bed x (cap hn) h0 x mem_disc_self).mono
    rw [a.meter.weight_flat]
    exact le_add_of_nonneg_left (mul_nonneg a.m.y.pos.le (Nat.cast_nonneg _))
  refine ⟨?_, ?_, ?_, price⟩
  · exact UniformZ.sum (s := s) (fun n hn => hk.uniform hi.booking (cap hn) b)
  · intro i x hx
    change Hol m _
    rw [funext eval]
    exact Hol.sum fun n hn => hi.bed_hol hk b (cap hn) i x hx
  · intro x
    exact (renew (h.base hk x x mem_disc_self) (h.ok.local_pos ..) (symm x)
      (price x)).mono (h.ok.local_le ..)

end User
end Crown
end

/-! ## Pricing wave responses, using the local width -/

section
namespace Crown.User

open Pen Score ZoomCalc Set

variable [Request] [Design] [Forecast] [Zoom] {p : Plan} {σ β ρ : Type}
variable [Finite σ] [Press] [Chief] {a : Agency p σ β ρ}
variable {u : User a} {f : a.Drapes} {G : a.board.Stack}
variable {k : Plays p σ β ρ} {b : Cases β ρ}
variable {D : Set (MI σ)} {w : σ → ℝ} {R : ℝ} {U : Set K4}

namespace Built

theorem certified (h : u.Built f G) (i : p.Leaf) (j) (b θ) :
    Certified (i.key a.m) (a.snap i b) (a.snap i b).Roll
      ((u.lines f (i.seat.note j)).pilot b θ) := by
  rw [pilot_pen]
  exact (h.approved.static i b).pilot_roll i.seat j θ

theorem pilot_ok (h : u.Built f G) (i) (b θ) :
    ((u.lines f i).pilot b θ).OK (a.hall.Λ b) a.meter.w a.meter.gain :=
  (h.stack.chain.fit i.packet i.idx).ok b θ

/-- We can pay for the pilot primitive `T` out of half
of the local reserve. For ordinary leaves we can make its
fee cheap (`Pocket.width`); for the guest the room is in the
pocket so we can use the expensive fee there. -/
theorem ticket (h : u.Built f G) (hp : u.Pocket b U) (i θ) :
    ((u.lines f i).pilot b θ).Ticketable (a.meter.reserveAt U) := by
  have ho := h.licensed.meter.ok
  cases i using p.noteCases with
  | pen i j =>
    have hΛ : Price (-(i.key a.m).w 0) (a.hall.Λ b) :=
      h.licensed.lambda.mono (neg_nonpos.mpr ((i.key a.m).pos _).le)
    refine Raw.Ops.ticketable_fee (fun _ _ => ((h.certified i j b θ).ok hΛ).contracts.T) ?_
    intro _ _ z _
    exact (mul_le_mul_of_nonneg_left ((hp.width i _).trans (ho.fine_local _ _))
      (by norm_num)).trans (ho.fund _ _ (by norm_num))
  | guest v =>
    refine Raw.Ops.ticketable_fee (fun _ _ => (h.pilot_ok _ b θ).contracts.T) ?_
    rw [lines_guest]
    intro y hy z hz
    have he := a.meter.local_in (hp.area v
      (not_not.mp fun hx => hz ((hp.protects v).supported θ hy z hx)))
    exact (congrArg (2 * ·) he).ge.trans (ho.fund _ _ (by norm_num))
  | tone v _ => exact (hp.tone v).elim

theorem safe [Finite ρ] [ArcTheory] (h : u.Built f G)
    (hk : u.Use k) (hp : u.Pocket b U) {m} (hm : u.Refresh k b U m) (i θ) :
    ((u.lines f i).pilot b θ).Safe a.meter.w m := by
  cases i using p.noteCases with
  | pen i j =>
    have ha := hm.accepts hk hp h.licensed.meter.ok i
    refine (h.certified i j b θ).safe (h.licensed.toBasic.key_w i _)
      (ha.weather (h.approved.ready i b) ?_) hm.uniform hm.bg
    exact fun x hx => (hm.hol_pen i x hx).mono
      (disc_anti ((i.key a.m).mono (Nat.zero_le _)))
  | guest v =>
    rw [lines_guest]
    exact hm.guest hk hp v θ
  | tone v _ => exact (hp.tone v).elim

end Built

namespace Split
variable (h : u.Split f k b D w R U) (hb : u.Built f G) (hk : u.Use k)
include h hb hk

theorem valid :
    a.hall.SplitBudget (u.lines f) (a.board.cuts G) (u.ink f k) b D w R
      (a.meter.reserveAt U) (a.meter.localWidth U) where
  down := h.down
  sub := h.through
  pos := h.ok.local_pos _
  fund x := h.ok.fund _ _ (by norm_num)
  cap := h.cap
  lambda x := hb.licensed.lambda.mono (neg_nonpos.mpr (h.ok.local_pos ..).le)
  lead := h.base hk
  bed x := h.bed x
  seed i := fun _ hn hn0 => h.seed hn hn0 i
  extendsAt := hb.extendsAt h.pocket isLowerSet_empty
  ticketable := hb.ticket h.pocket

variable [Finite ρ] [Score.Theory]

theorem hol (x) {n} (hn : n ∈ D) (θ) :
    Hol (freeze ((a.hall.score (u.lines f) b).fabric (u.ink f k b) n) θ)
      (disc (a.meter.localWidth U x) x) :=
  ((hb.played hk).correct.splitBudget (h.valid hb hk)).hol (θ, x) hn

variable [Logic.Theory] [RawTheory] [ArcTheory]

theorem wave {n} (hn : n ∈ D) (hn0 : n ≠ 0) (i) :
    Price (MI.weight w n + R)
      ((a.hall.score (u.lines f) b).wave (u.ink f k b) i n) :=
  ((hb.played hk).dual (h.valid hb hk) i).price hn hn0

theorem weighted :
    a.hall.Weights (u.lines f) b (u.ink f k b) D w a.meter.ow :=
  have hR : 10^9 * a.meter.ow ≤ R :=
    (mul_le_mul_of_nonneg_right (by norm_num) a.meter.ow_pos.le).trans h.budget
  { vac := a.meter.w_le
    opt := le_rfl
    down := h.down
    through := h.through
    wave hn hn0 i := (h.wave hb hk hn hn0 i).mono (add_le_add_right hR _)
    disc x := ⟨_, h.ok.local_pos U x, h.ok.local_le ..,
      (h.valid hb hk).lambda x, h.base hk x,
      fun _ hn hn0 => (h.bed x hn hn0).mono (add_le_add_right (h.ok.fund _ _ (by norm_num)) _),
      fun _ hn => h.hol hb hk x hn⟩
    view hn hn0 := (h.view hn hn0).mono (add_le_add_right hR _) }

end Split

variable [Finite ρ] [Score.Theory] [Logic.Theory] [RawTheory] [ArcTheory]

namespace Package

omit [Press] [Chief] [Finite ρ] [Score.Theory] [Logic.Theory] [RawTheory] [ArcTheory] in
theorem rate (a : Agency p σ β ρ) (b) (n : MI σ) :
    a.m.y.x * n.size + (a.world b).r + 10^12 * (a.world b).w =
      MI.weight (a.meter.flat σ) n + a.meter.premium := by
  rw [a.meter.weight_flat, add_assoc]
  rfl

theorem mixed (h : u.Package f k b U) (hb : u.Built f G) (hk : u.Use k) (hd : u.Deposit k b) :
    a.hall.Mixed (u.lines f) b (u.ink f k b) (a.world b) a.cap a.m.y.x where
  wave hn hn0 := by
    rw [rate]
    exact h.wave hb hk (hd.cap _ hn) hn0
  disc x := by
    refine ⟨_, h.ok.local_pos U x, h.ok.local_le .., (h.valid hb hk).lambda x,
      h.base hk x, ?_, fun _ hn => h.hol hb hk x (hd.cap _ hn)⟩
    intro n hn hn0
    apply (h.bed x (hd.cap _ hn) hn0).mono
    rw [a.meter.weight_flat]
    exact add_le_add_right (h.ok.fund _ _ (by norm_num)) _
  refresh := hb.safe hk h.pocket (h.refresh hb.toInstalled hk hd)
  view hn hn0 := by
    rw [rate]
    exact h.view (hd.cap _ hn) hn0

end Package

variable [Score.EvalTheory]

theorem Paid.mixed (h : u.Paid k b) (hb : u.Built f G) (hk : u.Use k) :
    a.hall.Mixed (u.lines f) b (u.ink f k b) (a.world b) a.cap a.m.y.x := by
  have hd := h.deposit
  cases h with
  | ordinary h =>
    have hm := hb.licensed.toBasic.meter.ok
    exact (hb.played hk).mixed hd.cap (hd.symm f) (hb.licensed.represents b)
      (hb.licensed.toBasic.far b) (h.ordinary hb.credible hb.allows hm.x_spin)
  | dual h => exact (h.split hb.credible hb.allows).mixed hb hk hd

end Crown.User
end

/-! ## Final verification -/

open ZoomCalc

variable [Request] [Design] [Forecast]

private theorem margin (q : Counter.Meter) (p : ℝ) :
    p ≤ p + q.half - 10^4 * q.ow ∧
    p ≤ p + q.half ∧
    p ≤ p + q.half + q.half - 10^4 * q.ow :=
  have h := le_add_of_nonneg_right (a := p) q.half_pos.le
  have k (x : ℝ) : x ≤ x + q.half - 10^4 * q.ow :=
    le_sub_iff_add_le.mpr (add_le_add_right (q.half_budget (by norm_num)) _)
  ⟨k _, h, h.trans (k _)⟩

private theorem margin_shift (q : Counter.Meter) (p d : ℝ) :
    p + d ≤ p + q.half + d - 10^4 * q.ow ∧
    p + d ≤ p + q.half + d ∧
    p + d ≤ p + q.half + d + q.half - 10^4 * q.ow := by
  rw [add_right_comm p q.half]
  exact margin ..

namespace Crown

open Score Pen

theorem verification [Press] [Chief] [Score.Theory] [PriceTheory] [EvalTheory]
    [Logic.Theory] [RawTheory] [ArcTheory]
    [Zoom] {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {a : Agency p σ β ρ} {u : User a} {f G}
    (h : u.Built f G) : u.Rated f where
  cost {k b D w n} hk hi hn hn0 := by
    obtain ⟨l,p,g⟩ := margin a.meter (a.meter.wt w n)
    rw [← h.score]
    exact ((h.played hk).cost hi.pricePlan (hi.funds h.credible h.allows) hn hn0).mono l p g
  delta {k k' b D w d n} hk hk' hi hi' c hn hn0 := by
    obtain ⟨l,p,g⟩ := margin_shift a.meter (a.meter.wt w n) d
    rw [← h.score]
    exact ((h.played hk).delta (h.played hk') hi.pricePlan
      (hi.funds h.credible h.allows) (hi'.funds h.credible h.allows)
      (hi.close hi' c h.credible h.allows) hn hn0).mono l p g
  weights hk hw hn hn0 hs := by
    rw [← h.score]
    exact (h.played hk).weights ((hw.split h.credible h.allows).weighted h hk) hn hn0 hs
  mixed hk hp := hp.mixed h hk
  audit hk hp hr := by
    rw [← h.score]
    exact (h.played hk).audit_mixed hp.deposit.cap (hp.deposit.symm f)
      (h.licensed.represents _) (h.licensed.toBasic.far _) (hp.mixed h hk) hr

theorem performance [Press] [Chief] [Score.Theory] [PriceTheory] [EvalTheory]
    [Logic.Theory] [RawTheory] [ArcTheory] : Performance where
  rated := verification

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Crown.performance

end Crown

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
