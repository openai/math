module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Bench

/-! One-lane sign evaluation and its adaptive time budget.

Given a panel, produce processor for the job: per lane read metadata to get gate and
offsets, read exterior letters and incident cable values, and return sign. Use `scan_sign`
to scan lanes and multiply, guaranteeing correctness when per-lane and total times fit (see
Evaluate.lean).
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Index.Panel

variable {c : Scale} {f : Format c}
variable (w : Panel f) (k : Index f) (i : f.X)

/-- Exterior bit for given line shift. -/
def airBit (j : f.J) (s : Stripe c) (y : Inbox c) (b : Block c) :=
  y (w.ports.number (line (i.1, j))) (Seed.grid c (s + i.2, b))

/-- Exterior letter: read block if present. -/
def letter (y : Inbox c) (j : f.J) :=
  (w.ext (i.1, j)).elim 0 fun s => (Seed.blockEquiv c (w.airBit i j s y)).val

/-- Letter bits charged when present. -/
def letterTime (j : f.J) := if (w.ext (i.1, j)).isSome then L c else 0

lemma letter_read (j : f.J) : Read (fun y => w.letter i y j) (fun _ => w.letterTime i j) := by
  unfold letter letterTime
  cases w.ext (i.1, j) with
  | none => exact Read.const _
  | some s =>
    have h : Read (w.airBit i j s) (fun _ => L c) :=
      ((Read.array (fun _ => Read.bit _ _))).le (fun _ => by oom)
    exact h.map (fun z => (Seed.blockEquiv c z).val)

/-- Gate from row input. -/
def gate (y : Inbox c) :=
  k.s.gate (k.s.o.see (y (w.ports.number main)) i)

lemma gate_read : Read (w.gate k i) (fun _ => word c) :=
  (k.s.o.read _ _).map _

/-- Cable offset from index file. -/
def start (p : f.Side) (y : Inbox c) :=
  (dec f (k.s.o.see (y (w.ports.number (index p))) (w.turn p + i)) p.1).val

/-- Read bit on arc. -/
def stripBit (p : f.Side) (y : Inbox c) (n : ℕ) :=
  y (w.ports.number (plug p (part c n))) (pin c n)

/-- Read variable-width payload on arc. -/
def strip (p : f.Side) (begin length : ℕ) (y : Inbox c) :=
  Ribbon.parse length (fun j => w.stripBit p y (begin + j))

lemma strip_read (p : f.Side) (begin length : ℕ) :
    Read (w.strip p begin length) (fun _ => length) := by
  have h : Read (fun y (i : Fin length) => w.stripBit p y (begin + i.val)) (fun _ => length) :=
    (Read.array (fun _ => Read.bit _ _)).le (fun _ => by oom)
  exact h.map (fun z => (Ribbon.codec length z).val)

/-- Incident cable value. -/
def feed (y : Inbox c) (p : f.Side) :=
  w.strip p (w.start k i p y) ((w.gate k i y).w p) y

lemma feed_read (p : f.Side) : Read (fun y => w.feed k i y p)
    (fun y => word c + word c + (w.gate k i y).w p) :=
  have h : Read (w.start k i p) (fun _ => word c) :=
    (k.s.o.read _ _).map (fun z => (dec f z p.1).val)
  (h.pair (w.gate_read k i)).bind (fun z => w.strip_read p z.1 (z.2.w p))

/-- Sign by local reads. -/
def sign (y : Inbox c) :=
  SignType.sign ((w.gate k i y).sign (w.letter i y) (w.feed k i y))

/-- Total exterior charge this lane. -/
def extTime := ∑ j, w.letterTime i j

/-- Time charged: metadata budget + exterior time + widths. -/
def time (y : Inbox c) :=
  probe c + w.extTime i + ∑ p, (w.gate k i y).w p

lemma sign_read : Read (w.sign k i) (w.time k i) :=
  ((((w.gate_read k i).pair (Read.pi (w.letter_read i))).pair
    (Read.pi (w.feed_read k i))).map
      (fun z => SignType.sign (z.1.1.sign z.1.2 z.2))).le fun y => by
        rw [time, extTime, sum_add_distrib]
        have : word c + (∑ _ : f.Side, (word c + word c)) ≤ probe c := by oom
        rw [← add_assoc]
        exact Nat.add_le_add (by omega) le_rfl

lemma ext_time_le : w.extTime i ≤ c.p ^ ⌜2048⌝ := by
  unfold extTime letterTime; oom

/-- Each present exterior chunk costs q over its low lanes. -/
lemma ext_time_sum : (∑ i, w.extTime i) = #w.wired * c.q := by
  have h : Fintype.card (Vec (lo c)) * L c = c.q := by oom
  unfold extTime letterTime
  rw [Fintype.sum_prod_type, ← sum_const_nat (fun _ _ => rfl), wired, sum_filter,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : (w.ext (v, j)).isSome
  · simpa [e] using h
  · simp [e]

/-- Computes scanned sign product whenever query charges fit. -/
def Computes (p : c.Processor) : Prop :=
  ∀ y : Inbox c, (∀ i, w.time k i y ≤ maxLap c) →
    (∑ i, w.time k i y) ≤ 8 * (w.ports.size.val + 1) * c.q →
    p.eval (w.ports.size.val + 1) y = ∏ i, w.sign k i y

lemma computes : ∃ p, w.Computes k p := by
  obtain ⟨p, h⟩ := scan_sign _ _ (w.sign_read k) (by oom)
  exact ⟨p, h _⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Panel
