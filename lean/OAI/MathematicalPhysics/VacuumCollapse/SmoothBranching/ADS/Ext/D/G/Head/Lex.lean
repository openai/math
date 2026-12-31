module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GPalette

/-!
# Keys and lexical rules for the transition waves

See ADS `dann`, G actuators; F.C2. Each color has a mask clock (in turns) and
a number of integer coordinates on hard clocks. Each of these clock coordinates
indexes a kind of hard digit. We only need *knots*, ordinary counts of vertices of
one pool in the color (mod constant vector), and *ticks*, moments of such counts
against a single slot index. This digit design cooperates with the chirped transaction
phases, avoiding the arrays of F.C2. In an eligible mode of a color we will have
only one pool playing and a single (possibly rational) slot index `σ` such that
`tick = σ • knot`; this file defines the lexical rules even on junk. In particular:

* detect a hard color (active knot) or soft one (mask mode only),
* for one hard color in isolation, distinguish a vertex mode which is secular,
* separate normal hard modes (Appreciable Penrose longitude) from exceptions
  (multiple of half in an optical pool),
* in several colors, select the boost type (`Pattern`): in particular a mode with
  one normal hard color and one or more exceptions is treated with a different
  boost from either a single hard color or the other hard mixtures,
* choose an anchor color and, in the secular case, a driving mask harmonic
  from other colors.

Coordinates are named types, not structures, to allow reuse of instances.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Classical

section

variable {R : Type} [AddCommGroup R]

abbrev Label (R : Type) := Fin 23 → R

namespace Label

/-- Omit the last vertex. -/
def full (k : Label R) : Fin 24 → R := Fin.snoc k 0

/-- Complete a string relative to knot k. Normally the last entry is omitted,
except if k looks like a multiple of that last vertex, in which case omit the
first. For scores of a single color the knot and tick must be completed using
the same choice; this makes the choice of secular representative automatic. -/
def atLast (k t : Label R) : R := if ∀ i, k i = k 0 then -(t 0) else 0

def fill (k t : Label R) (i : Fin 24) : R := t.full i + k.atLast t

def ofCounts (c : Fin 24 → R) : Label R := fun i => c i.castSucc - c (Fin.last _)

def single (i : Fin 24) (n : R) : Label R :=
  ofCounts (fun j => if i = j then n else 0)

/-- Knot label of a nonzero signed vertex multiple. -/
def sings (k : Label R) (i : Fin 24) : Prop :=
  k ≠ 0 ∧ k = single i (k.fill k i)

def half (n : R) : Label R := fun i => if i.val < 12 then n else 0

def pair (k : Label R) : Bool := decide (k ≠ 0 ∧ k = half (k 0))

end Label

end

variable [Request] [Design] [Forecast] {m : Menu} {R : Type}

def solo : Pool m → Bool
  | .solo _ => true
  | _ => false

def pole : Pool m → Bool
  | .pole .. => true
  | _ => false

def vertexSet (p : Pool m) : Finset (Fin 24) :=
  if solo p then {0} else Finset.univ

abbrev Knots (m : Menu) (R : Type) := Pool m → Label R

abbrev Hard (m : Menu) (R : Type) := Knots m R × Knots m R

abbrev Row (m : Menu) (R : Type) := Hard m R × R

abbrev Score (m : Menu) (R : Type) := Hue m → Row m R

/-- A selector. Uses only the truth table of p. -/
def select {ι : Type} (p : ι → Prop) (base : ι) : ι :=
  if h : ∃ i, p i then h.choose else base

def first {ι : Type} [LinearOrder ι] (s : Finset ι) (base : ι) : ι :=
  if h : s.Nonempty then s.min' h else base

namespace Hard

abbrev knot (d : Hard m R) := d.1

abbrev tick (d : Hard m R) := d.2

section
variable [Zero R] (d : Hard m R)

/-- Play flag at a hard label. Depends only on knot. -/
def play : Bool := decide (d.knot ≠ 0)

def pool : Pool m := select (fun p => d.knot p ≠ 0) (.solo 0)

abbrev label : Label R := d.knot d.pool

def pin : Fin 23 := select (fun i => d.label i ≠ 0) 0

def teeth : Prop :=
  ∀ p, solo p → ∀ i, i ≠ 0 → d.knot p i = 0 ∧ d.tick p i = 0

end

section
variable [AddCommGroup R] (d : Hard m R)

def exc : Bool := pole d.pool && d.label.pair

def vertex : Fin 24 := select d.label.sings 0

def sec : Bool := decide (d.label.sings d.vertex)

def count : R := d.label.fill d.label d.vertex

end

section
variable [Field R]

def slot (d : Hard m R) : R :=
  if d.play then d.tick d.pool d.pin / d.label d.pin else 0

/-- Canonical form, permitting rational slot indices. -/
structure Unison (d : Hard m R) : Prop where
  single : ∀ p, p ≠ d.pool → d.knot p = 0
  tick : ∀ p i, d.tick p i = d.slot * d.knot p i
  teeth : d.teeth

def strike (p : Pool m) (k : Label R) (σ : R) : Hard m R :=
  let knots : Knots m R := fun t => if t = p then k else 0
  (knots, fun t i => σ * knots t i)

end
end Hard

namespace Row

abbrev hard (r : Row m R) := r.1

abbrev mask (r : Row m R) := r.2

def play [Zero R] (r : Row m R) : Bool := r.hard.play || decide (r.mask ≠ 0)

def read (f : Pin m → R) : Row m R :=
  (((fun p i => f (.knot p i)), fun p i => f (.tick p i)), f .mask)

def write (r : Row m R) : Pin m → R
  | .knot p i => r.hard.knot p i
  | .tick p i => r.hard.tick p i
  | .mask => r.mask

theorem read_write (r : Row m R) : read r.write = r := rfl

theorem write_read (f : Pin m → R) : (read f).write = f := by
  funext pin
  cases pin <;> rfl

end Row

/-- The boost choice. `soft` also used at zero. -/
inductive Pattern
  | single
  | many     -- ≥2 normal hard colors
  | hinge    -- one normal hard and one or more exceptional
  | choir    -- exceptional only, ≥2
  | soft
deriving DecidableEq

namespace Score

abbrev hard (s : Score m R) (h : Hue m) := (s h).hard

abbrev mask (s : Score m R) (h : Hue m) := (s h).mask

def read (f : Key m → R) : Score m R := fun h => Row.read (fun p => f (h,p))

def write (s : Score m R) : Key m → R := fun q => (s q.1).write q.2

theorem read_write (s : Score m R) : read s.write = s := rfl

theorem write_read (f : Key m → R) : (read f).write = f := by
  funext ⟨h, pin⟩
  cases pin <;> rfl

def readDial [E.Size] (f : Fin (dim m) → R) : Score m R :=
  read (fun q => f (dial m (.inl q)))

def defaultHue (m : Menu) : Hue m := toLex (0,0)

section
variable [Zero R] (s : Score m R)

def pegs : Finset (Hue m) := Finset.univ.filter (fun h => (s.hard h).play)

def masks : Finset (Hue m) := Finset.univ.filter (fun h => s.mask h ≠ 0)

def play : Bool := decide (s.pegs.Nonempty ∨ s.masks.Nonempty)

end

variable [AddCommGroup R] (s : Score m R)

def horns : Finset (Hue m) := s.pegs.filter (fun h => ¬ (s.hard h).exc)

def pattern : Pattern :=
  if s.pegs.card = 0 then .soft
  else if s.pegs.card = 1 then .single
  else if s.horns.card = 0 then .choir
  else if s.horns.card = 1 then .hinge
  else .many

/-- Anchor: first normal hard color, else first hard color, else fastest mask. -/
def anchor : Hue m :=
  first s.horns (first s.pegs (first s.masks (defaultHue m)))

def exc : Bool := s.pattern == .single && (s.hard s.anchor).exc

def sec : Bool := s.pattern == .single && (s.hard s.anchor).sec

/-- First active mask other than the anchor. Used in the secular case,
to apply a derivative along the ruling. -/
def driver : Option (Hue m) :=
  let t := s.masks.filter (· ≠ s.anchor)
  if ht : t.Nonempty then some (t.min' ht) else none

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head
