module

public import OAI.NumberTheory.EllipticRank.Inv.Palette
public import OAI.NumberTheory.EllipticRank.Gems.Token
public import OAI.NumberTheory.EllipticRank.Gems.Laws
public import Mathlib.Analysis.Convex.Hull

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

def SlotList.total {W V : Type*} [AddCommMonoid V] (l : SlotList W) (f : W → V) : V :=
  ∑ i, f (l.slot i)

def SlotList.All {W : Type*} (l : SlotList W) (f : W → Prop) : Prop :=
  ∀ i, f (l.slot i)

def Catalog.Slot.All {g : Grid} {C : Catalog g} (f : C.Key → Prop) : C.Slot → Prop
  | .key k => f k
  | .aux _ => True

/-- Both sides for starts; only upper bound needed on other reads. -/
def Block.Clamp {W : Type*} {α : W → Type} {P : Ports} (A : Block α P) (d : ℝ) : Prop :=
  (∀ i, |A.s i| ≤ d) ∧ ∀ r ∈ A.t, r.depth ≤ d

/-- Entropy of single key. -/
def Db.rkey {g : Grid} {C : Catalog g} {K : Clock} (p : Db C.Sym K) (k : C.Key) : ℝ :=
  p.rate (.key k)

namespace Catalog.Fork

variable {g : Grid} {C : Catalog.{0,0} g}

@[implicit_reducible] def input (f : C.Fork) : Bundle C.tokens (f.K.shape.prod f.I.shape) :=
  (f.src.wrap C.tokens).turn f.e

end Catalog.Fork

end OAI.NumberTheory.EllipticRank.Gems

namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable (P : Palette)

/-- The blanket price table. -/
abbrev Table := Db P.C.tokens.Sym P.K

def Good (t : P.C.Tok) : Prop := t.Fits P.s.M ∧ t.depth ≤ P.s.J

def GoodFork (f : P.C.Fork) : Prop := f.Fits P.s.M ∧ f.depth ≤ P.s.J

def GoodLot (l : SlotList P.C.Tok) : Prop := l.size ≤ P.s.M ∧ l.All P.Good

/-- Token menus. -/
structure Menu where
  keys : Finset P.C.Tok
  card : keys.card ≤ P.s.M
  good : ∀ t ∈ keys, P.Good t

/-- Additional envelope. Arbitrary invariant requested as a ticket (for example
physical realization of prices on contexts using a menu's generators).
Constraint asks for membership in its convex hull. -/
abbrev Extra := P.Menu → Set P.Table

variable {P}

/-- Slots in scope of this menu. Allows primitives and auxiliaries, subject to total size. -/
def Menu.fits (m : P.Menu) (l : SlotList P.C.tokens.Slot) : Prop :=
  l.size ≤ P.s.M ^ 5 ∧ l.All (Catalog.Slot.All fun t =>
    t ∈ m.keys ∨ ∃ k, t = .seed k)

/-- Global price laws on the table (not just slots in scope of menus). -/
structure Blanket (p : P.Table) : Prop extends Db.Invariant p where
  bound (v A) {d} (hd : 0 ≤ d) (c : Block.Clamp A d) :
    |p.cost v A| ≤ d * (P.s.M : ℝ) ^ 20
  fresh (a : P.C.Slot) :
    |p.rate (P.C.offer.slot a) - P.rate a| ≤ (P.s.M : ℝ)⁻¹

/-- Menu-local price laws. -/
structure Prices (E : P.Extra) (m : P.Menu) (p : P.Table) : Prop where
  supports (c : Ctx P.C.tokens.Sym) (hc : m.fits c.toSlotList) :
    Db.Local p c (P.s.M : ℝ)⁻¹
  cap (t : P.C.Tok) (ht : t ∈ m.keys) :
    p.rkey t ≤ t.shape.vol

  abs_self (t : P.C.Tok) (ht : t ∈ m.keys) :
    p.diff (.single P.C.tokens t) (.single P.C.tokens t) ≤ p.rkey t + P.s.slack t.shape.vol
  extra : p ∈ convexHull ℝ (E m)

/-- Projection rate, split rate, and absorption laws. -/
structure Cut (p : P.Table) (f : P.C.Fork) : Prop where
  proj : |p.proj f.input - p.rkey f.i| ≤ (P.s.M : ℝ)⁻¹
  rate : |f.src.total p.rkey - p.rkey f.k - p.rkey f.i| ≤ (P.s.M : ℝ)⁻¹
  abs_ker : p.minusK f.input (.single P.C.tokens f.k) ≤ f.src.total p.rkey + P.s.slack f.shape.vol
  abs_img : p.minusI (.single P.C.tokens f.i) f.input ≤ p.rkey f.i + P.s.slack f.shape.vol

variable (P) in
/-- Height transactions (one per requested height law).
`reset` (change bundle on same shape); `split` (with or without rebate);
`cash` (exercise coupon). -/
inductive Trade
  | reset {α : Shape P.g} (x y : Bundle P.C.tokens α)
      (hx : P.GoodLot x.l) (hy : P.GoodLot y.l)
  | split (f : P.C.Fork) (good : P.GoodFork f) (earn : Bool)
  | cash (d : Coupon P.C P.roll) (accept : P.accept d)
      (x : Bundle P.C.tokens d.src) (good : P.GoodLot x.l)

namespace Trade

def input : P.Trade → SlotList P.C.Tok
  | .reset x .. => x.l
  | .split f .. => f.src
  | .cash _ _ x _ => x.l

def output : P.Trade → SlotList P.C.Tok
  | .reset _ y .. => y.l
  | .split f .. => .prod (.single f.k) (.single f.i)
  | .cash .. => .nil _

/-- Discount multiplier on height outputs. -/
def payout : P.Trade → ℝ
  | .split _ _ true => 1 - P.s.disc
  | _ => 1

/-- Payoff required (up to slack) to be covered by height debit in `Honest`. -/
def payoff (p : P.Table) : P.Trade → ℝ
  | .reset x y .. =>
      -P.s.L * (2 * p.diff x y - x.l.total p.rkey - y.l.total p.rkey)
  | .split _ _ false => 0
  | .split f _ true => p.rebate P.s.B f.input
  | .cash d _ x _ =>
      (P.s.L * x.l.total p.rkey - 2 * P.s.L * d.ask P.C.offer p x - d.S) / (1 + P.s.disc)

def vol (t : P.Trade) : ℝ := t.input.total (fun k => k.shape.vol)

/-- Height of input covers discounted output height plus payoff, up to slack. -/
def Honest (p : P.Table) (h : P.C.Tok → ℝ) (t : P.Trade) : Prop :=
  t.payout * t.output.total h + t.payoff p ≤ t.input.total h + P.s.slack t.vol

end Trade

/-- Global height laws. -/
structure Cap (h : P.C.Tok → ℝ) : Prop where
  nn (t) : 0 ≤ h t
  le (t) : h t ≤ (P.s.G : ℝ) ^ 3 * t.shape.vol
  offer (k) : h (.seed k) ≤ P.cost (.key k)

variable (P)

/-- Requests near-additivity for a disjoint juxtaposition. -/
structure Joint where
  v : Option P.K.V
  list : SlotList (Block P.C.tokens.Sym (P.K.ports v))
  size : list.size ≤ P.s.M
  total : (Block.pi list.slot).slots.size ≤ P.s.M ^ 5
  clamp (j) : (list.slot j).Clamp P.s.M
  good (j) : (list.slot j).slots.All (Catalog.Slot.All P.Good)

/-- A request unit: local price laws on a menu;
split price laws; height transaction; or a near-additivity instance.
For requirements see `Holds`. -/
inductive Ticket
  | menu (m : P.Menu)
  | cut (f : P.C.Fork) (good : P.GoodFork f)
  | trade (t : P.Trade)
  | add (j : P.Joint)

variable {P}

def Joint.Adds (p : P.Table) (j : P.Joint) : Prop :=
  |p.cost j.v (.pi j.list.slot) - j.list.total (p.cost j.v)| ≤ (P.s.M : ℝ)⁻¹

def Holds (E : P.Extra) (p : P.Table) (h : P.C.Tok → ℝ) : P.Ticket → Prop
  | .menu m => Prices E m p
  | .cut f _ => Cut p f
  | .trade t => t.Honest p h
  | .add j => j.Adds p

/-- **Inventory pricing contract.** Simultaneous prices and heights for every
small set of tickets. -/
def Contract (E : P.Extra) : Prop :=
  ∀ s : Finset P.Ticket, s.card ≤ P.s.M →
    ∃ (p : P.Table) (h : P.C.Tok → ℝ),
      Blanket p ∧ Cap h ∧ ∀ t ∈ s, Holds E p h t

end OAI.NumberTheory.EllipticRank.Inv.Palette
