module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Cache

/-! Checking the boxes: stamp tickets, both-mode totals, cache.

Second verification job family in layer; assumes true mixer choice and pattern as certified
by survey.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Box counters. -/
@[oom_inline] abbrev Field := Bool ⊕ (Bool ⊕ Bool)

/-- Low counter. -/
abbrev Field.lo : Field := .inl false

/-- High counter. -/
abbrev Field.hi : Field := .inl true

/-- Positive exponent part. -/
abbrev Field.pos : Field := .inr (.inl false)

/-- Negative exponent part (magnitude). -/
abbrev Field.neg : Field := .inr (.inl true)

/-- Emitted width charged here in mode. -/
abbrev Field.cost (m : Bool) : Field := .inr (.inr m)

/-- Box reports. -/
@[oom_inline] abbrev Invoice := Form c t.Boxes Field

/-- Local contribution: low and high counters, positive and negative parts of exponent,
emitted widths in each mode. -/
def charge (s : Stock f) (supply : t.Pack) (k : t.Ticket) : Field → ℕ
  | .inl false => k.lo.val
  | .inl true => k.hi.val
  | .inr (.inl false) => k.exponent.val.toNat
  | .inr (.inl true) => (-k.exponent.val).toNat
  | .inr (.inr m) => (supply.1.2 m).kept (tile s supply).req (fee k)

/-- Pick mode by reported emitted widths. -/
def pick (r : t.Invoice) :=
  decide (roll r (.cost true) < roll r (.cost false))

/-- Ticket exponent sum from report. -/
def delta (r : t.Invoice) : ℤ :=
  (roll r .pos : ℤ) - roll r .neg

/-- Cut test on reported counters. -/
def within (P : t.Protocol) (r : t.Invoice) : Prop :=
  roll r .lo ≤ P.budget ∧ roll r .hi ≤ P.budget

/-- Validator for box jobs. -/
abbrev Cashier := Validator c (t.Index × t.Map) Bool Field

namespace Memory

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (m : Memory P s)

/-- Check ticket validity and box word against expected pack data (`p`), contribute
statistics. -/
def tally (p : t.Pack) (w : Word c) : Mark Field :=
  let k := m.ticket w
  ((P.seller (tile s p)).valid k ∧ w = m.save (p, k), t.charge s p k)

/-- Lap: two chunks (old file and box file). Job parameters are mixer index and local
pattern info. -/
def inspect (a : t.Index × t.Map) (y : t.Y) (z : Bool → Bits c.q) : Mark Field :=
  m.tally (a.2, fun k => s.short (s.o.see (z false) ((t.mix a.1).get (y, k))))
    (m.o.see (z true) y)

lemma cashier :
    ∃ v : t.Cashier, Reserved (m.n + 1) (m.n + 2) (v.Need m.inspect) := by
  refine Validator.build _ (fun a y l => ?_) (by oom) (by oom)
    (short_of_width _ _ (by oom)) (by oom) (by have := m.room; omega)
  exact (Read.map
    ((Read.array fun k => s.o.read (l false) ((t.mix a.1).get (y, k))).pair (m.o.read (l true) y))
    (fun p => m.tally (a.2, s.short ∘ p.1) p.2)).le (by intro; oom)

/-- Issue jobs. -/
def sell (v : t.Cashier) (p : t.Pat) (i : t.Index) (r : t.Invoice) :=
  v.jobs (fun b => (i, t.map p b)) r fun b flag => if flag then m.box.loc b else s.p.loc b.1

@[wire_rule] lemma sell_gates (v : t.Cashier) :
    Gates (fun a : t.Pat × t.Index × t.Invoice => m.sell v a.1 a.2.1 a.2.2)
      (toll c ⌜210000⌝) := by
  unfold sell map
  wire [v.jobs_gates (I := t.Boxes) (by oom) (by oom)]; oom

lemma sell_uses (v : t.Cashier) (p i r a) :
    (∑ b, (m.sell v p i r b).uses a) ≤ rent c := by
  simp only [sell, Validator.jobs, v.uses, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    sum_add_distrib]
  refine le_trans (Nat.add_le_add (m.box.charge a) le_rfl) ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine le_trans (Nat.add_le_add le_rfl (sum_le_sum fun _ _ => s.p.charge a)) (by oom)

end Memory

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s) (m : Memory P s)

/-- Intended statistics per box. -/
def cost (z : t.Tickets) (b : t.Box) := t.charge s (x.pack b) (z b)

/-- Intended box reports given tickets. -/
def invoice (z) := fill c (x.cost z)

lemma cost_le (z b k) : x.cost z b k ≤ c.p ^ ⌜2050⌝ := by
  have h (i d) : (tile s (x.pack b)).req i d ≤ f.loadCap := by
    change x.net.ask x.row.web b i d ≤ _
    unfold Pattern.ask
    split
    · exact (x.row.web.load_one _ _).trans (x.load _)
    · exact Nat.zero_le _
  rcases k with (_ | _) | ((_ | _) | q) <;> simp only [cost, charge]
  · oom
  · oom
  · oom
  · oom
  · simp only [Routes.kept, fee]
    oom [h]

/-- Invoice reports fit. -/
lemma invoice_eq (z b k) :
    (x.invoice z b k).val = ∑ y, x.cost z (b, y) k :=
  fill_eq _ _ _ _ (by oom [x.cost_le])

lemma roll_invoice (z k) : roll (x.invoice z) k = ∑ b, x.cost z b k :=
  roll_eq _ _ (x.invoice_eq z) k

lemma pick (z) : t.pick (x.invoice z) = x.mode z := by
  rw [Turn.pick, x.roll_invoice, x.roll_invoice]
  rfl

lemma within (z) :
    x.auction.accepts z ∧ t.within P (x.invoice z) ↔ x.wins z := by
  rw [Turn.within, x.roll_invoice, x.roll_invoice]
  rfl

lemma delta (z) : t.delta (x.invoice z) = Auction.change z := by
  rw [Turn.delta, x.roll_invoice, x.roll_invoice, Auction.change]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  change (↑(z b).exponent.val.toNat : ℤ) - ↑(-(z b).exponent.val).toNat = _
  omega

/-- Jobs verify exactly ticket acceptance, invoice report and canonical box file (relative
to tickets read). -/
lemma sold (v : t.Cashier) (d e u) (need : v.Need m.inspect d)
    (see : x.b = s.tape.get u) (b : t.BoxFile) (get : m.saved.get u = b)
    (z) (tz : m.tickets b = z) (r) :
    verdict d e u (m.sell v x.net x.i r) =
      yes (x.auction.accepts z ∧ r = x.invoice z ∧ b = x.boxes m z) := by
  let f (w) : Mark Field := ((x.auction.panel w |>.valid (z w)) ∧
    b w = x.boxes m z w, x.cost z w)
  rw [Memory.sell, need.eval _ _ _ _ _ (fun i y => f (i, y))]
  · rw [claims_iff _ (x.invoice z) (x.invoice_eq z)]
    simp only [f, forall_and, ← funext_iff, Auction.accepts]
    rw [and_assoc, @and_comm (b = _)]
  · intro i y
    have h : f (i, y) = m.tally (x.pack (i, y)) (b (i, y)) := by
      subst z
      rfl
    rw [h, ← get]
    unfold pack
    rw [see]
    rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn.Point
