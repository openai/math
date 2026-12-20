module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Builder
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Cashier
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Send

/-! Canonical layer branches and public header update. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Public guesses: three reports. -/
@[oom_inline] abbrev Seed := t.Summary × t.Invoice × t.Returns

/-- Branch: add private files. -/
@[oom_inline] abbrev Branch := t.Seed × t.Secret

/-- Underlying tickets/digits. -/
@[oom_inline] abbrev Play := t.Tickets × t.Digits

/-- New exponent from reports. -/
def change (a : Header f) (inv : t.Invoice) (ret : t.Returns) : ℤ :=
  a.exponent.val + (t.delta inv + ↑(roll ret ()))

/-- Exponent update with overflow fallback. -/
def exponent (a : Header f) (inv : t.Invoice) (ret : t.Returns) :
    Signed (radius c) :=
  let n := t.change a inv ret
  if h : n.natAbs ≤ radius c then ⟨n, h⟩ else default

@[wire_rule] lemma exponent_gates :
    Gates (fun p : Header f × t.Invoice × t.Returns => t.exponent p.1 p.2.1 p.2.2)
      (toll c ⌜200000⌝) := by
  unfold exponent change delta roll
  wire; oom

/-- Assemble new header. -/
def header (g : Frame t.D t.Cells t.Y) (l : t.NewLines) (n : Signed (radius c)) :
    Header t.next := ⟨g, l, n⟩

@[wire_rule] lemma header_gates :
    Gates (fun p : Frame t.D t.Cells t.Y × t.NewLines × Signed (radius c) =>
      t.header p.1 p.2.1 p.2.2) 0 := by
  change Gates (fun p : t.next.Graph × t.next.Lines × Signed (radius c) =>
    (⟨p.1, p.2.1, p.2.2⟩ : Header t.next)) 0
  wire; exact le_rfl

/-- Header update from reports. -/
def update (a : Header f) (r : t.Seed) : Header t.next :=
  let p := t.pattern a r.1
  let mode := t.pick r.2.1
  t.header (p.plan mode).graph (t.send a.lines p mode (t.vote r.1))
    (t.exponent a r.2.1 r.2.2)

@[wire_rule] lemma pick_gates : Gates t.pick (toll c ⌜200000⌝) := by
  unfold pick roll; wire; oom

@[wire_rule] lemma update_gates :
    Gates (fun p : Header f × t.Seed => t.update p.1 p.2) (toll c ⌜240000⌝) := by
  unfold update
  wire; oom

variable {t : Turn f} {P : t.Protocol} {s : Stock f}

/-- Recover play from branch. -/
def Memory.decode (m : Memory P s) (b : t.Branch) : t.Play :=
  (m.tickets b.2.1, m.digits b.2.2)

namespace Point

variable (x : Point P s) (m : Memory P s)

/-- Canonical reports. -/
def seed (z : t.Tickets) (j : t.Digits) : t.Seed :=
  (x.summary, x.invoice z, t.returns j)

/-- Canonical globals and files for a play. -/
def branch (r : t.Play) : t.Branch :=
  (x.seed r.1 r.2, x.boxes m r.1, x.cells m r.1 r.2)

lemma left : Function.LeftInverse m.decode (x.branch m) :=
  fun _ => Prod.ext (x.tickets m _) (x.digits_read m _ _)

/-- Legality: precisely one branch per winning play (and none outside window). -/
def legal (b : t.Branch) : Prop :=
  P.window x.a ∧ x.wins (m.decode b).1 ∧ b = x.branch m (m.decode b)

/-- Updated header on canonical reports. -/
def up (z j) := t.update x.a (x.seed z j)

/-- Intended exponent fits on such branch. -/
lemma up_exponent (hw : P.window x.a) (z j) :
    (x.up z j).exponent.val = x.shift z j := by
  have small : (t.change x.a (x.invoice z) (t.returns j)).natAbs ≤ radius c := by
    unfold Protocol.window at hw
    unfold change Turn.delta
    oom
  change (t.exponent x.a (x.invoice z) (t.returns j)).val = _
  simp only [exponent, small, ↓reduceDIte]
  simp only [change, x.delta, t.roll_returns, shift]

lemma up_lines (z j) :
    (x.up z j).lines = x.net.nextLines (x.mode z) (t.mix x.i) x.a.lines := by
  change t.send x.a.lines x.net (t.pick (x.invoice z)) x.i = _
  rw [t.send_eq, x.pick]

lemma up_ext (z j) (e) :
    (x.up z j).lines.ext (air e) = (x.swap z).nextExt (x.ext e) := by
  rw [x.up_lines]
  exact (x.net.advance_nextLines (x.mode z) (t.mix x.i) x.a.lines (air e)).symm

lemma up_row (z j) :
    m.cell.row (x.up z j) (x.cells m z j) = (x.swap z).raw.digit j := by
  have g : (x.up z j).graph = (x.swap z).raw.graph := by
    change (x.net.plan (t.pick (x.invoice z))).graph = _
    rw [x.pick]
    rfl
  have a : m.cell.gate ∘ x.cells m z j = ((x.swap z).raw.digit j).gate :=
    funext (x.gate_next m z j)
  exact congrArg₂ Row.mk g a

/-- Child satisfies invariant for winning play. -/
lemma up_valid (z j) (hz : x.wins z) :
    m.cell.Valid P.after P.next (x.up z j) (x.cells m z j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [x.up_lines]
    exact x.net.thin_nextLines _ _ _ x.valid x.ok.thin
  · rw [x.up_row]
    exact (x.swap z).raw_good
  · rw [x.up_row]
    exact (x.swap z).raw.digit_small j
  · rw [x.up_row]
    exact x.load_next z hz.1
  · rw [x.up_row]
    exact x.safe_next z hz

/-- New term value given branch. -/
def value (e : c.Exterior) (b : t.Branch) := m.cell.value (t.update x.a b.1) b.2.2 e

/-- Thus child value on canonical branch within window is the intended term. -/
lemma value_eq (hw : P.window x.a) (e) (r : t.Play) :
    x.value m e (x.branch m r) = x.term e r.1 r.2 := by
  change m.cell.value (x.up r.1 r.2) (x.cells m r.1 r.2) e = _
  rw [Stock.value, x.up_exponent hw, x.up_row, x.up_ext]; rfl

set_option synthInstance.maxSize 1024 in -- `Fintype` for the branches
/-- Sum over legal branches approximates parent: expansion over winning plays within window;
discard otherwise. -/
lemma near_all (e : c.Exterior) :
    Near (aim c) (s.value x.a x.b e)
      (∑ b, if x.legal m b then x.value m e b else 0) := by
  by_cases hw : P.window x.a
  · simp only [legal, hw, true_and]
    have pay := sum_pay _ _ (x.left m) (fun r => x.wins r.1) (x.value m e)
    have aux := Eq.mp (congrArg (Near (aim c) (s.value x.a x.b e)) pay.symm) (by
      simp_rw [x.value_eq m hw]
      rw [Fintype.sum_prod_type]
      exact x.near e hw)
    refine Eq.mp (congrArg (Near _ _) (sum_congr rfl ?_)) aux
    intro b _
    split <;> rfl
  · simp only [legal, hw, false_and, ↓reduceIte, sum_const_zero]
    exact x.ok.far e (le_of_not_ge hw)

lemma legal_ok (b) (h : x.legal m b) :
    m.cell.Valid P.after P.next (t.update x.a b.1) b.2.2 := by
  rw [h.2.2]
  exact x.up_valid m (m.decode b).1 (m.decode b).2 h.2.1

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn.Point
