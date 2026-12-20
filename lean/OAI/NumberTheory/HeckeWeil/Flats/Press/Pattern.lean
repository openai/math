module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Net

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

/-- Sites `S`, supplies `A` for a stamp transaction. -/
structure Market where
  S : Alphabet
  A : Alphabet
  endpt : A → Bool → S
  cost : A → ℚ
  pos : ∀ a, 0 < cost a
  size : 2 ≤ Fintype.card S.ty
  connected (x : S) (P : S → Prop) : P x → (∀ a, P (endpt a false) → P (endpt a true)) → ∀ y, P y
  ε : ℚ
  εpos : 0 < ε

/-- Market and index sets for a layer. -/
structure Shape where
  market : Market
  R : Alphabet  -- box bases per old base (i.e. boxes per pack)
  L : Alphabet  -- new bases per old
  C : Alphabet  -- nodes per cell
  T : Alphabet  -- cable labels (tags)

/-- Sites. -/
@[oom_inline] abbrev Shape.S (g : Shape) := g.market.S

/-- Supplies. -/
@[oom_inline] abbrev Shape.A (g : Shape) := g.market.A

/-- Layout at a box: which of the pack's positions is the box taking, and which site gets
each body (old gate) and exit (old cable pin)? -/
structure Layout (g : Shape) (k : ℕ) (D : Type) where
  active : Vec k → Bool
  body : Vec k → g.S
  exit : Vec k → Port D → g.S

/-- How to route a cable: stay internal to a cell (`none`), or emit (along indicated
direction); also mark with tag. -/
@[oom_inline] abbrev Trace (g : Shape) (D' : Type) := Option D' × g.T

/-- Routing indicated locally at box; for old pins, meaningful at active positions. -/
structure Routes (g : Shape) (k : ℕ) (D D' : Type) where
  old : Vec k → Port D → Trace g D'
  supply : g.A → Trace g D'

/-- Base for new-lane family of boxes. -/
@[oom_inline] abbrev BoxBase (g : Shape) (B : Type) := B × g.R

/-- Base for new-lane family of cells. -/
@[oom_inline] abbrev CellBase (g : Shape) (B : Type) := B × g.L

/-- House one market transaction. -/
@[oom_inline] abbrev Box (g : Shape) (B Y : Type) := BoxBase g B × Y

/-- New position. -/
@[oom_inline] abbrev Cell (g : Shape) (B Y : Type) := CellBase g B × Y

/-- A regrouping and route plan (one per mode); each cell pulls a fixed family of nodes (box
× site). -/
structure Plan (g : Shape) (k : ℕ) (D D' B Y : Type) where
  graph : Frame D' (CellBase g B) Y
  pull : CellBase g B → g.C → BoxBase g B × Y × g.S
  routes : BoxBase g B → Routes g k D D'

/-- Layout partitioning positions among boxes; plans for two modes. -/
structure Pattern (g : Shape) (k : ℕ) (D D' B Y : Type) where
  layout : BoxBase g B → Layout g k D
  owner : B → Vec k → g.R
  plan : Bool → Plan g k D D' B Y

variable {g : Shape} {k : ℕ} {D D' B Y : Type}

/-- Which node a cell pulls (for a given index). -/
def Plan.pullNode [AddCommGroup Y] (a : Plan g k D D' B Y)
    (z : Cell g B Y × g.C) : Box g B Y × g.S :=
  let t := a.pull z.1.1 z.2
  ((t.1, t.2.1 + z.1.2), t.2.2)

/-- Which box owns a position. -/
def Pattern.box (p : Pattern g k D D' B Y) (z : B × Y × Vec k) : Box g B Y :=
  ((z.1, p.owner z.1 z.2.2), z.2.1)

/-- A cable address. -/
@[oom_inline] abbrev At (g : Shape) (D' B Y : Type) := Cell g B Y × Trace g D'

/-- Where opposite pin would be from here (`t` false here at source). -/
def shift [AddCommGroup Y] (f : Frame D' (CellBase g B) Y) (t : Bool)
    (v : At g D' B Y) : At g D' B Y :=
  (v.2.1.elim v.1 (fun d => f.send (d, t) v.1), v.2)

namespace Pattern

variable (p : Pattern g k D D' B Y) (m : Bool) (host : Box g B Y → g.S → Cell g B Y)

/-- Address of old pin in routing. -/
def oldAt (z : B × Y × Vec k) (d : Port D) : At g D' B Y :=
  (host (p.box z) ((p.layout (p.box z).1).exit z.2.2 d),
   ((p.plan m).routes (p.box z).1).old z.2.2 d)

/-- Address of supply pin in routing. -/
def supplyAt (b : Box g B Y) (a : g.A) (t : Bool) : At g D' B Y :=
  (host b (g.market.endpt a t), ((p.plan m).routes b.1).supply a)

/-- Source addresses for old and supply cables. -/
def srcBoth : ((B × Y × Vec k) × D) ⊕ (Box g B Y × g.A) → At g D' B Y
  | .inl (z, d) => p.oldAt m host z (d, false)
  | .inr (b, a) => p.supplyAt m host b a false

/-- Given `host` assigning nodes to cells: pulls respect hosts; addresses at both cable ends
agree up to shift (`old` for old cables and `supply` for supplies); source address
identifies cable. -/
structure Hosted [AddCommGroup Y] (f : Frame D B (Y × Vec k)) : Prop where
  place (u) : let x := (p.plan m).pullNode u; host x.1 x.2 = u.1
  old (z d) :
    p.oldAt m host (f.send (d, false) z) (d, true) =
      shift (p.plan m).graph false (p.oldAt m host z (d, false))
  supply (b a) :
    p.supplyAt m host b a true = shift (p.plan m).graph false (p.supplyAt m host b a false)
  inject : Function.Injective (p.srcBoth m host)

/-- Layout partitions positions (each active at its owner box only). Both plans arrange a
good frame on cells, a bijective pull of nodes and consistent routing of cables. -/
structure Valid [AddCommGroup Y] (f : Frame D B (Y × Vec k)) : Prop where
  partition (b r i) : (p.layout (b, r)).active i ↔ r = p.owner b i
  graph (m : Bool) : (p.plan m).graph.Good
  bij (m : Bool) : Function.Bijective (p.plan m).pullNode
  hosted (m : Bool) : ∃ h, p.Hosted m h f

end Pattern

end OAI.NumberTheory.HeckeWeil.Flats.Press
