module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Row
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Fee

/-! Network with layout, before (tiles) and after (sheets) transactions. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

/-- A box equipped with old gates. -/
structure Tile (g : Shape) (k : ℕ) (D J : Type) where
  layout : Layout g k D
  slot : Vec k → Gate D J

/-- Socket data for a pack. -/
abbrev PackExt (k : ℕ) (J : Type) := Vec k → J → ℕ

namespace Tile

variable (t : Tile g k D J)

/-- Demand widths. -/
def req : Request k D := fun i d => if t.layout.active i then (t.slot i).w d else 0

/-- Gates ternary. -/
def Small : Prop := ∀ i, (t.slot i).Small

/-- Old gate value (neutral on inactive slots). -/
def slotSign (e : PackExt k J) (x : Request k D) (i : Vec k) : ℤ :=
  if t.layout.active i then (t.slot i).sign (e i) (x i) else 1

/-- Product for active positions (those taken by this box). -/
def eval (e : PackExt k J) (x : Request k D) : ℤ := ∏ i, t.slotSign e x i

end Tile

/-- After transaction (one ticket): fee plus integral node tables (one per site) seeing
socket data, old cable pins and supplies. -/
structure Sheet (g : Shape) (k : ℕ) (D J : Type) where
  fee : Fee g
  node : g.S → PackExt k J → Request k D → (Port g.A → ℕ) → ℤ

namespace Sheet

/-- Product of node tables summed over the box's supply wires. -/
def eval (s : Sheet g k D J) (e : PackExt k J) (x : Request k D) : ℤ :=
  ∑ y ∈ page s.fee.width, ∏ a, s.node a e x (fun p => y p.1)

/-- Magnitude bound; locality of each node (sockets at bodies, old pins at exits, both ends
of supplies at their sites). -/
structure OK [Fintype D] (t : Tile g k D J) (s : Sheet g k D J) : Prop where
  bound (a e x y) : |s.node a e x y| ≤ 2 ^ mass t.req
  loc {a e e' x x' y y'} :
    (∀ i, t.layout.active i → t.layout.body i = a → e i = e' i) →
    (∀ i d, t.layout.active i → t.layout.exit i d = a → x i d = x' i d) →
    (∀ i p, g.market.endpt i p = a → y (i, p) = y' (i, p)) →
    s.node a e x y = s.node a e' x' y'

end Sheet

/-- Position in box's pack. -/
def coord (b : Box g B Y) (i : Vec k) : B × Y × Vec k := (b.1.1, b.2, i)

/-- Row on packed positions. -/
abbrev Packed (k : ℕ) (D B Y J : Type) := Row D B (Y × Vec k) J

/-- Pack socket data at box. -/
def exts (e : B × Y × Vec k → J → ℕ) (b : Box g B Y) : PackExt k J :=
  fun i => e (coord b i)

/-- Pack pin data at box. -/
def Row.cables [AddCommGroup Y] (r : Packed k D B Y J)
    (x : Cable D B (Y × Vec k) → ℕ) (b : Box g B Y) : Request k D :=
  fun i => r.graph.feed x (coord b i)

namespace Pattern

variable (p : Pattern g k D D' B Y)
    (r : Packed k D B Y J)

/-- Equip box with pack's gates. -/
def tile (b : Box g B Y) : Tile g k D J :=
  ⟨p.layout b.1, fun i => r.gate (coord b i)⟩

lemma small (h : r.Small) (b) : (p.tile r b).Small := fun _ => h _

@[simp] lemma coord_box (z) : coord (p.box z) z.2.2 = z := rfl

variable [AddCommGroup Y]

lemma box_coord {f} (h : p.Valid f) (b : Box g B Y) (i : Vec k) (hi : (p.layout b.1).active i) :
    p.box (coord b i) = b := by
  rcases b with ⟨⟨b, r⟩, y⟩
  have := (h.partition b r i).mp hi
  subst r; rfl

variable [Fintype B] [Fintype Y]

@[to_additive]
lemma prod_active {f} (h : p.Valid f) {M : Type} [CommMonoid M]
    (v : Box g B Y → Vec k → M) :
    (∏ b, ∏ i, if (p.layout b.1).active i then v b i else 1) =
      ∏ z, v (p.box z) z.2.2 := by
  simp only [Fintype.prod_prod_type]
  refine prod_congr rfl fun b _ => ?_
  rw [prod_comm]; refine prod_congr rfl fun y _ => ?_
  rw [prod_comm]; refine prod_congr rfl fun i _ => ?_
  simp [box, h.partition]

variable [Fintype D]

lemma sum_req {f} (h : p.Valid f) :
    ∑ b, mass (p.tile r b).req = ∑ z, r.web.load z := by
  have he b : mass (p.tile r b).req = ∑ i, if (p.layout b.1).active i
      then r.web.load (coord b i) else 0 := by
    simp [mass, Tile.req, tile, Fabric.load, Row.web]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases active : (p.layout b.1).active i <;> simp [active]
  simp_rw [he]
  exact p.sum_active h (fun b i => r.web.load (coord b i))

/-- Old evaluation as sum over cables of product of tiles. -/
lemma tile_eval {f} (h : p.Valid f) (e) :
    r.eval e =
      ∑ x ∈ r.input, ∏ b, (p.tile r b).eval (exts e b) (r.cables x b) :=
  sum_congr rfl fun x _ =>
    (p.prod_active h (fun b i => (r.gate (coord b i)).sign (e (coord b i))
      (r.cables x b i))).symm

end Pattern

/-- As in `tile_eval` but using sheets instead of tiles. -/
def Row.contract [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
    (r : Packed k D B Y J) (s : Box g B Y → Sheet g k D J)
    (e : B × Y × Vec k → J → ℕ) : ℤ :=
  ∑ x ∈ r.input, ∏ b, (s b).eval (exts e b) (r.cables x b)

end OAI.NumberTheory.HeckeWeil.Flats.Press
