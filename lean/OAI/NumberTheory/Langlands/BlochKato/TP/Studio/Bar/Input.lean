module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Order.Filter.Basic

/-!
# Packet extension: input

Abstract hypotheses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter

/-- Packet geometry for a bed; see `OK`, `Wind` for properties. -/
structure Bar (P S B : Type) [AddCommGroup P] [AddCommGroup S] [AddCommGroup B] where
  bed : Bed P S B
  null : AddSubgroup S
  sep : S → S → Prop

namespace Bar

variable {P S B R E : Type} [AddCommGroup P] [AddCommGroup S] [AddCommGroup B]

local notation "D" => Twist P S

variable (t : Bar P S B)

def Null (d : D) : Prop := ∀ r, d.2 r ∈ t.null

variable [Lattice P] [PartialOrder S] [Turn S] [Lattice B]

def High (d : D) : Prop := t.Null d ∧ ∀ i, 0 ≤ t.bed.w d i

/-- An effective subpiece of packet `x` in arm `p`. -/
structure Piece (x p u : S) : Prop where
  nonneg : 0 ≤ u
  le : u ≤ p
  packet : u - x ∈ t.null

/-- Null separated arms. -/
structure Arms (p q : S) : Prop where
  lp : 0 ≤ p
  lq : 0 ≤ q
  np : p ∈ t.null
  nq : q ∈ t.null
  sep : t.sep p q

/-- Geometry requirements for finite meet extension; also used over the hyper setting. -/
structure OK : Prop where
  bed : t.bed.OK
  rug : ∀ i, t.bed.rug i = 0
  gratis {x} : x ∈ t.null → t.bed.ask x 0
  exchange {x bill} : 0 ≤ bill → t.bed.ask x bill →
    ∃ p q u v, t.Arms p q ∧ t.Piece x p u ∧ t.Piece x q v ∧ t.bed.charges (p+q) ≤ bill

variable [Ring R] [AddCommGroup E] [Module R E] (X : Twist P S → Submodule R E)

/-- Contact meet for a pair of increments, at high widths. -/
def Touch (p q : D) : Prop :=
  ∀ d, t.High d → X (d+p) ⊓ X (d+q) ≤ X d

/-- Cover equality (other inclusion by monotonicity alone). -/
def Cover (p q : D) (d : D) : Prop := X (d+p+q) ≤ X (d+p) ⊔ X (d+q)

/-- Monotone data with high meets for unary and arm pairs.
No hypothesis on `X d` away from `High d`. -/
structure Seed : Prop where
  ok : t.OK
  mono : MonotoneOn X {d | t.High d}
  unary (i : ℕ) {a b : P} : 0 ≤ a → 0 ≤ b → a ⊓ b = 0 → t.Touch X (mark i a) (mark i b)
  arms (r : Pair) {p q} : t.Arms p q → t.Touch X (stitch r p) (stitch r q)

/-- Saturated extension to all twists (computable by finite meets). -/
def sat (d : D) : Submodule R E :=
  ⨅ e, ⨅ (_ : t.High e), ⨅ (_ : d ≤ e), X e

/-- High CRT and vanishing; high meet of horizontal tag versus seam. -/
structure Source : Prop extends Seed t X where
  crt (i : ℕ) {a b : P} : 0 ≤ a → 0 ≤ b → a ⊓ b = 0 →
    ∀ d, t.High d → Cover X (mark i a) (mark i b) d
  zero (i : ℕ) (d : D) : t.High d → t.bed.w d i = 0 → X d = ⊥
  cross (r : Pair) {a : P} {p : S} : 0 ≤ a → 0 ≤ p → p ∈ t.null →
    t.Touch X (mark r.i a) (stitch r p)

/-- Further geometry (tiny cost rules). Widths in `tiny` pay directional packet demands,
and the directional masses are bounded by a fixed cap. Pins are disjoint from
a source of arbitrary-width payments. -/
structure Wind where
  pin : P → Prop
  tiny : Filter B
  cap : B
  nonneg : 0 ≤ cap
  left (x : S) :
    ∃ᶠ ε in tiny, ε ≤ cap ∧ ∃ b, 0 ≤ b ∧ t.bed.ask x b ∧ b.1 ≤ ε
  right (x : S) :
    ∃ᶠ ε in tiny, ε ≤ cap ∧ ∃ b, 0 ≤ b ∧ t.bed.ask x b ∧ b.2 ≤ ε
  zero : pin 0
  positive {a} : pin a → 0 ≤ a
  add {a b} : pin a → pin b → pin (a+b)
  anchor (y : B) : 0 ≤ y → ∃ a : P, 0 ≤ a ∧ t.bed.pole a = y ∧ ∀ h, pin h → h ⊓ a = 0

variable (g : t.Wind)

/-- Fuel hypotheses after hyper transfer. -/
structure Fueled : Prop extends Source t X where
  /-- Contact killed by some pin at either endpoint (chosen after twist fixed).
  Only needed at widths high enough (extra cap at endpoints). -/
  kill (r : Pair) {p q} : t.Arms p q → ∀ d, t.High d →
    g.cap ≤ t.bed.w d r.i → g.cap ≤ t.bed.w d r.j → ∀ i ∈ r.ends,
      ∃ h, g.pin h ∧ X (d + stitch r p + stitch r q) ≤
        X (d + stitch r p + mark i h) ⊔ X (d + stitch r q + mark i h)
  /-- Tiny vertical mass means zero contact with fixed horizontal mark, for any
  high twist of fixed spectator widths. -/
  pad (r : Pair) {a : P} : g.pin a → ∀ d, t.High d →
    ∀ᶠ ε in g.tiny, ∀ e, t.High e → (∀ k ∉ r.ends, t.bed.w d k = t.bed.w e k) →
      ∀ p, 0 ≤ p → p ∈ t.null → t.bed.mass (turn p) ≤ ε →
        Cover X (mark r.i a) (stitch r p) e
  /-- Tiny unary mass means no change. -/
  steady (i : ℕ) (d : D) : t.High d →
    ∀ᶠ ε in g.tiny, ∀ a, 0 ≤ a → t.bed.pole a ≤ ε →
      X (d + mark i a) = X d ∧ (t.High (d - mark i a) → X (d - mark i a) = X d)

/-! ## Small convenience lemmas -/

section
omit [Lattice P] [PartialOrder S] [Turn S] [Lattice B]

section
variable {t}

lemma Null.add {d e : D} (h : t.Null d) (k : t.Null e) : t.Null (d+e) :=
  fun r => t.null.add_mem (h r) (k r)

lemma Null.sub {d e : D} (h : t.Null d) (k : t.Null e) : t.Null (d-e) :=
  fun r => t.null.sub_mem (h r) (k r)

end

@[simp] lemma null_zero : t.Null 0 := fun _ => t.null.zero_mem

@[simp] lemma null_rect (p : ℕ →₀ P) : t.Null (rect p) := fun _ => t.null.zero_mem

@[simp] lemma null_mark (i : ℕ) (a : P) : t.Null (mark i a) := fun _ => t.null.zero_mem

@[simp] lemma null_stitch (r : Pair) (p : S) : t.Null (stitch r p) ↔ p ∈ t.null := by
  constructor
  · intro h; simpa using h r
  · intro h s
    by_cases e : s = r
    · simpa [e]
    · simp [e]

end

variable {t}

lemma High.wide {d : D} (h : t.High d) (ok : t.OK) : t.bed.Wide d :=
  ⟨0, ⟨le_rfl, fun r _ => ok.gratis (h.1 r)⟩, fun i _ => by
    simpa [ok.rug] using h.2 i⟩

variable [IsOrderedAddMonoid B]

lemma OK.pay_none (ok : t.OK) {d : D} (h : t.bed.Wide d) : ∀ i, 0 ≤ t.bed.w d i := by
  obtain ⟨σ, hσ, h⟩ := h
  intro i
  refine le_trans ?_ (h i (Set.mem_univ _))
  simpa [Bed.due, ok.rug] using Bills.total_nonneg hσ.1 i

lemma High.up {d e : D} (h : t.High d) (ok : t.OK) (l : d ≤ e) (n : t.Null e) :
    t.High e :=
  ⟨n, fun i => le_trans (h.2 i) (ok.bed.w_mono l i)⟩

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

lemma High.add {d e : D} (h : t.High d) (ok : t.OK) (he : 0 ≤ e) (n : t.Null e) :
    t.High (d + e) :=
  h.up ok (le_add_of_nonneg_right he) (h.1.add n)

lemma High.rect {d : D} {p : ℕ →₀ P} (h : t.High d) (ok : t.OK) (hp : 0 ≤ p) :
    t.High (d + Studio.rect p) :=
  h.add ok (rect_nonneg.mpr hp) (t.null_rect _)

lemma High.mark {d : D} {i : ℕ} {a : P} (h : t.High d) (ok : t.OK) (ha : 0 ≤ a) :
    t.High (d + Studio.mark i a) :=
  h.add ok (mark_nonneg.mpr ha) (t.null_mark _ _)

lemma High.stitch {d : D} {r : Pair} {p : S} (h : t.High d) (ok : t.OK)
    (hp : 0 ≤ p) (n : p ∈ t.null) : t.High (d + Studio.stitch r p) :=
  h.add ok (stitch_nonneg.mpr hp) ((t.null_stitch ..).mpr n)

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
