module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Pattern

/-! Stamp fees and effect on load. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

/-- Demand widths at a box (or just the type for holding old pin values on a pack). -/
abbrev Request (k : ℕ) (D : Type) := Vec k → Port D → ℕ

variable {g : Shape} {k : ℕ} {D D' B Y : Type}

/-- Demand: one wire per old pin to connect body to exit (width zero on inactive positions). -/
def Pattern.ask (p : Pattern g k D D' B Y) (f : Fabric D B (Y × Vec k))
    (b : Box g B Y) : Request k D :=
  fun i d => if (p.layout b.1).active i then f.w (b.1.1, b.2, i) d else 0

variable [Fintype D]

/-- Total demand width at box. -/
def mass (w : Request k D) := ∑ i, ∑ d, w i d

/-- Widths acquired from supplies and combined counter, for one transaction branch. -/
structure Fee (g : Shape) where
  width : g.A → ℕ
  counter : ℕ

/-- Width emitted (count old cables at source). -/
def Routes.kept (r : Routes g k D D') (w : Request k D) (fee : Fee g) : ℕ :=
  (∑ i, ∑ d, if (r.old i (d, false)).1.isSome then w i (d, false) else 0) +
  ∑ a, if (r.supply a).1.isSome then fee.width a else 0

namespace Pattern

variable [Fintype B] [Fintype Y]
  (p : Pattern g k D D' B Y) (f : Fabric D B (Y × Vec k))
  (fee : Box g B Y → Fee g)

/-- Total emitted width in mode. -/
def kept (m : Bool) : ℕ :=
  ∑ b, ((p.plan m).routes b.1).kept (p.ask f b) (fee b)

/-- Selected mode, minimizing total emitted width. -/
def best : Bool := decide (p.kept f fee true < p.kept f fee false)

/-- Pin width pile including old and supply cables, counting each incident end. -/
def pile (b : Box g B Y) : ℕ :=
  mass (p.ask f b) + 2 * ∑ a, (fee b).width a

/-- Coarse bounds sufficient for geometry. -/
structure Outcome [Fintype D'] [AddCommGroup Y]
    (f' : Fabric D' (CellBase g B) Y) : Prop where
  load (z) : f'.load z ≤ ∑ c : g.C, p.pile f fee
      ((p.plan (p.best f fee)).pullNode (z, c)).1
  W (m) : f'.W ≤ p.kept f fee m

end Pattern

end OAI.NumberTheory.HeckeWeil.Flats.Press
