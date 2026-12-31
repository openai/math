module

public import OAI.Geometry.PlaneColoring.Parity.Path
public import OAI.Geometry.PlaneColoring.OrdinaryPhases

/-!
# Tests interface for parity

The exclusions in `Tests` are the geometric hypotheses of the parity argument. Colors 0
through 5 denote A through F.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Parity
open Words

/-! ### Locations -/

def centerFour : Palette := {0,1,2,3}
def centerFive : Palette := {0,1,2,3,4}

def Bounded (H : Cover) : Prop := ∀ x, (H.M x).card ≤ 5

def HasBlockers (H : Cover) : Prop := ∀ x, 4 ≤ (H.M x).card → ∃ p, H.Blocker x p

structure EmptyFour (H : Cover) (x : ℂ) : Prop where
  bound : Bounded H
  center : H.M x = centerFour
  empty (p) : ¬ H.Blocker x p

structure Five (H : Cover) (x : ℂ) : Prop where
  bound : Bounded H
  blockers : HasBlockers H
  center : H.M x = centerFive
  bad : Bad H x

/-- Blocker edges of the five colors lie on a path or a triangle-plus-edge. -/
def Shape (H : Cover) (x : ℂ) (a b c d e : Color) : Prop :=
  ¬ Link H x a d ∧ ¬ Link H x b d ∧ ¬ Link H x a e ∧
  ¬ Link H x b e ∧ ¬ Link H x c e ∧ ¬ (Link H x a c ∧ Link H x c d)

def NoShape (H : Cover) (x : ℂ) : Prop :=
  ∀ a b c d e, H.M x = {a,b,c,d,e} → ¬ Shape H x a b c d e

/-! ### Words -/

/-- An angle with a sample on either side. False: left; true: right. -/
structure Shot where
  α : ℝ
  w : Bool → Word

def Valid (H : Cover) (x : ℂ) (p : Shot) : Prop :=
  ∀ t, p.w t ∈ (H.plot x).cl p.α t

/-- At position 0, a color firmly read on the left but missing in the right sample. -/
def Change (H : Cover) (x : ℂ) (p : Shot) : Prop :=
  ∃ c, (∀ w ∈ (H.plot x).cl p.α false, c ∈ w 0) ∧ c ∉ p.w true 0

def parity (k : Hex) : Bool := k.val % 2 == 1

/-- The word has F's of parity b at all but at most one position in that
parity, and no other F. -/
def Stripe (b : Bool) (w : Word) : Prop :=
  ∀ k, parity k ≠ b → 5 ∉ w k ∧ (5 ∈ w (k - 1) ∨ 5 ∈ w (k + 1))

def FullStripe (b : Bool) (w : Word) : Prop :=
  ∀ k, parity k = b → 5 ∈ w k

/-- Crossing pattern F D · F D · -/
def Cross (w : Word) : Prop := 5 ∈ w 0 ∧ 5 ∈ w 3 ∧ 3 ∈ w 1 ∧ 3 ∈ w 4

def ShiftCross (w : Word) : Prop := 5 ∈ w 5 ∧ 5 ∈ w 2 ∧ 3 ∈ w 0 ∧ 3 ∈ w 3

def Unparsed (w : Word) : Prop :=
  (∀ b, ¬ Stripe b w) ∧ (∀ k, ¬ Cross (rho k w)) ∧ (∀ k, ¬ Cross (mirror (rho k w)))

/-! ### Case X -/

/-- First and last of a crossing (possibly the same). The two patterns hold
firmly on opposite sides; the other sides have samples violating them. -/
structure Collision (H : Cover) (x : ℂ) (p q : Shot) : Prop where
  first : ∀ w ∈ (H.plot x).cl p.α false, Cross w
  miss_first : ¬ Cross (p.w true)
  last : ∀ w ∈ (H.plot x).cl q.α true, ShiftCross w
  miss_last : ¬ ShiftCross (q.w false)
  normalized : 5 ∈ p.w true 3 → 5 ∈ p.w true 0

/-- The middle phase requirement at position 3; only when samples differ. -/
def Switch (H : Cover) (x : ℂ) (p m q : Shot) : Prop :=
  p.w true 3 ≠ q.w false 3 →
  (∀ w ∈ (H.plot x).cl m.α false, p.w true 3 = w 3) ∧ p.w true 3 ≠ m.w true 3

/-! ### Case U -/

def AllStriped (H : Cover) (x : ℂ) : Prop :=
  ∀ θ w, H.plot x θ w → ∃ b, Stripe b w

/-- On one side of a shot, a parity holds firmly and our sample minimizes
the F count (if full then so are all words of the cluster). -/
def Firm (H : Cover) (x : ℂ) (p : Shot) (t b : Bool) : Prop :=
  ∀ w ∈ (H.plot x).cl p.α t,
    Stripe b w ∧ (FullStripe b (p.w t) → FullStripe b w)

/-- Samples: left of parity b, right of opposite parity; a count ordering. -/
structure Anchor (H : Cover) (x : ℂ) (p : Shot) (b : Bool) : Prop where
  left : Firm H x p false b
  right : Stripe (!b) (p.w true)
  full : FullStripe b (p.w false) → FullStripe (!b) (p.w true)

/-- Normalization of the anchor by rotation and color sorting.
In use with `b = false`. -/
structure Ordered (p : Shot) : Prop where
  rotated : 5 ∈ p.w false 2 ∧ 5 ∈ p.w false 4
  columns (a b : Color) (t : Bool) (k : Hex) :
    a < b → b < 5 → b ∈ p.w t k → a ∉ p.w t k →
      ∃ u l, (u < t ∨ (u = t ∧ l.val < k.val)) ∧ a ∈ p.w u l ∧ b ∉ p.w u l

/-- Local data with closed occurrence, use the pointwise inclusion order.
In particular, given M, Live determines pair blockers. -/
def record (H : Cover) (z : ℂ) : Palette × Set (Color × Color) × Set Palette :=
  (H.M z, {p | H.Edge z p.1 p.2}, {q | H.Live z q})

def tip (x : ℂ) (θ : ℝ) (k : Hex) : ℂ :=
  x + ray (θ + k.val)

/-- Consequences of finding a phase in a recurrent part of the flip set. -/
structure Recurring (H : Cover) (x : ℂ) (θ : ℝ) : Prop where
  ordinary : H.Ordinary x θ
  repeat_words : (H.plot x).cl θ false ⊆ (H.plot x).cl θ true
  tangent (k : Hex) (c : Color) : c ∈ H.M (tip x θ k) →
    H.Tangent (tip x θ k) c (θ + k.val + 3/2)

/-- Using two such phases; q is mate to anchor p of parity b. -/
structure Mate (H : Cover) (x : ℂ) (p q : Shot) (b : Bool) : Prop where
  gap : p.α < q.α ∧ q.α < p.α + 1
  anchor_rec : Recurring H x p.α
  mate_rec : Recurring H x q.α
  firm : Firm H x q false (!b)
  swaps (t) : p.w t = q.w (!t)
  repeats : (H.plot x).cl p.α true = (H.plot x).cl q.α true
  tips (k : Hex) : record H (tip x p.α k) = record H (tip x q.α k)

/-! ### Interface -/

/-- The geometric tests: necessary conditions / forbidden observations. -/
structure Tests : Prop where
  four {H : Cover} [H.Good] {x p} :
    EmptyFour H x → Valid H x p → ¬ Change H x p

  shape {H : Cover} [H.Good] {x} :
    Five H x → ¬ NoShape H x

  parse {H : Cover} [H.Good] {x p} :
    Five H x → Shape H x 0 1 2 3 4 →
    Valid H x p → ¬ Unparsed (p.w false)

  single {H : Cover} [H.Good] {x p} :
    Five H x → Shape H x 0 1 2 3 4 →
    Valid H x p → ¬ Collision H x p p

  triple {H : Cover} [H.Good] {x p m q} :
    Five H x → Shape H x 0 1 2 3 4 →
    Valid H x p → Valid H x m → Valid H x q →
    p.α < m.α → m.α < q.α → q.α < p.α + 1 →
    Collision H x p q → ¬ Switch H x p m q

  isolated {H : Cover} [H.Good] {x p} :
    Five H x → AllStriped H x →
    Valid H x p → Anchor H x p false → Ordered p →
    ¬ Firm H x p true true

  perfect {H : Cover} [H.Good] {x p q} :
    Five H x → AllStriped H x →
    Valid H x p → Anchor H x p false → Ordered p →
    Valid H x q → ¬ Mate H x p q false

end OAI.Geometry.PlaneColoring.Parity
