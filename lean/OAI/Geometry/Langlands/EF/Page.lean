module

public import OAI.Geometry.Langlands.EF.Scale
public import OAI.Geometry.Langlands.EF.Word
public import OAI.Geometry.Langlands.EF.Bit
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Page tensor format

External interface from Shrink to Assembly.
Pages share one ternary dictionary indexed by a key, row and short strings (cords).
Pins accessed once, internal edges twice. Edge widths add up **across rows**;
no fixed widths prescribed per row.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Page

variable (s : Scale)

def pages : ℕ := s.e / (s.P * s.b^20)
def ports : ℕ := s.b^12
def edges : ℕ := pages s * ports s

abbrev Node := Fin (pages s)
abbrev Port := Fin (ports s)
abbrev Row := Face (s.n^4)
abbrev Key := BitVec (ports s)
abbrev Edge := Fin (edges s)

/-- A port source, independent of row. -/
inductive Source (s : Scale) (p : ℕ) where
  | empty
  | pin (q : Fin p)
  | tap (e : Edge s) (side : Bool)

/-- Variable-length string. -/
abbrev Cord := Σ n, Fin n → Bool

abbrev RString := Σ n : Fin (s.b^80 + 1), Fin n.val → Bool
abbrev Packet := Row s → Fin s.f → Bool

/-- Descriptor (product Bits encoding). Per port:
`(active, isEdge, index, edgeEnd, xorMask)`. -/
abbrev Desc :=
  (Node s → Key s × (Port s → Bool × Bool × BitVec (s.h^2) × Bool × Row s)) ×
    (Edge s → BitVec (s.h^2))

structure Dict where
  read : Key s → Row s → (Port s → Cord) → ℤ
  small : ∀ k r a, |read k r a| ≤ 1

variable {s : Scale}

def Desc.key (g : Desc s) (v : Node s) : Key s := (g.1 v).1

def Desc.mask (g : Desc s) (v : Node s) (i : Port s) : Row s :=
  ((g.1 v).2 i).2.2.2.2

def Desc.len (g : Desc s) (e : Edge s) : ℕ := (g.2 e).toNat

def Desc.src (g : Desc s) (p : ℕ) (v : Node s) (i : Port s) : Source s p :=
  let (active, isEdge, n, side, _) := (g.1 v).2 i
  if !active then .empty
  else if isEdge then
    if h : n.toNat < edges s then .tap ⟨_, h⟩ side else .empty
  else
    if h : n.toNat < p then .pin ⟨_, h⟩ else .empty

/-- At most one use of each packet; exactly twice for positive-length edges. -/
structure Desc.Valid (g : Desc s) (p budget : ℕ) : Prop where
  small (e : Edge s) : g.len e ≤ s.P * s.b^80
  total : ∑ᶠ e, g.len e ≤ budget
  pin (q : Fin p) (x y : Node s × Port s) :
    g.src p x.1 x.2 = .pin q → g.src p y.1 y.2 = .pin q → x = y
  tap (e : Edge s) (side : Bool) (h : 0 < g.len e) :
    ∃! x : Node s × Port s, g.src p x.1 x.2 = .tap e side

def Source.cord {p : ℕ} (z : Fin p → Packet s) (x : Edge s → Row s → RString s)
    (r : Row s) : Source s p → Cord
  | .empty => ⟨0, fun _ => false⟩
  | .pin q => ⟨s.f, z q r⟩
  | .tap e _ => ⟨(x e r).1.val, (x e r).2⟩

def Desc.matchLens (g : Desc s) (x : Edge s → Row s → RString s) : Prop :=
  ∀ e, ∑ᶠ r, (x e r).1.val = g.len e

open scoped Classical in
def Desc.contract (g : Desc s) (d : Dict s) {p : ℕ} (z : Fin p → Packet s) : ℤ :=
  ∑ᶠ x, if g.matchLens x then
    ∏ᶠ v, ∏ᶠ r, d.read (g.key v) r (fun i => (g.src p v i).cord z x (r + g.mask v i))
  else 0

/-- A common bundling over lanes, and an enumeration of all packets. -/
structure Layout (s : Scale) (α : Type) [Bits α] where
  high : ℕ
  count : ℕ
  lane : Fin high × Row s × Fin s.f ≃ s.Lane
  packet : Fin count ≃ pos α × Fin high

variable {α : Type} [Bits α]

def Layout.pins (l : Layout s α) (z : s.Lane → α) : Fin l.count → Packet s :=
  fun q r f => bits (z (l.lane ((l.packet q).2, r, f))) (l.packet q).1

def Layout.eval (l : Layout s α) (d : Dict s) (g : Desc s) (z : s.Lane → α) : ℤ :=
  g.contract d (l.pins z)

end OAI.Geometry.Langlands.EF.Page
