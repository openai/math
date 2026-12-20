module

public import OAI.NumberTheory.EllipticRank.Inv.Contract

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open scoped Classical

variable (P)

/-- Port annotation: rate with error allowance; optional key indicating toll;
hero flag (for ports holding execution results); id for freshness. -/
structure Stamp where
  id : ℕ
  source : Option P.C.Key
  hero : Bool
  rate : ℝ
  err : ℝ
  nn : 0 ≤ err

/-- A wallet port. -/
structure Port where
  shape : Shape P.g
  stamp : P.Stamp

/-- Wallet catalog. -/
abbrev W : Catalog P.g where
  Key := P.Port
  shape := Port.shape
  Aux := P.C.Aux
  auxSym := P.C.auxSym

/-- Slot list in the wallet catalog. -/
abbrev Lot := SlotList P.W.Slot

/-- Fresh port stamp associated to a key. -/
def tag (k : P.C.Key) : P.Stamp where
  id := 0
  source := some k
  hero := false
  rate := P.rate (.key k)
  err := P.s.dust
  nn := by
    unfold Scale.dust Scale.H
    exact inv_nonneg_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)

abbrev supplier (k : P.C.Key) : P.Port :=
  ⟨P.C.shape k, P.tag k⟩

def supply : Rename P.C.Sym P.W.Sym where
  slot
    | .key k => .key (P.supplier k)
    | .aux a => .aux a
  alphabet s := by cases s <;> exact .refl _

variable {P} {α K I : Shape P.g}

/-- Supplier port tagged by a primitive key (unlimited). -/
def Port.Native (t : P.Port) : Prop := ∃ k, t = P.supplier k

def wrate : P.W.Slot → ℝ
  | .key k => k.stamp.rate
  | .aux a => P.rate (.aux a)

def werr : P.W.Slot → ℝ
  | .key k => k.stamp.err
  | .aux _ => P.s.dust

/-- Cost charged for using this slot in a move. -/
def toll : P.W.Slot → ℝ
  | .key k => k.stamp.source.elim 0 fun b => P.cost (.key b)
  | .aux a => P.cost (.aux a)

def Lot.bill (l : P.Lot) : ℝ := l.total toll

/-- Summed fixed rate. -/
def wr (x : Bundle P.W α) : ℝ := x.slots.total wrate

/-- Summed error allowance on rate. -/
def we (x : Bundle P.W α) : ℝ := x.slots.total werr

/-- The one-key bundle associated to a stamp. -/
@[implicit_reducible] def Stamp.one (s : P.Stamp) (α : Shape P.g) : Bundle P.W α :=
  Bundle.single P.W ⟨α,s⟩

variable (P) in
/-- Assign a wallet port for each token; for seeds use the supplier port. -/
structure Mask where
  tag : P.C.Tok → P.Stamp
  seed (k) : tag (.seed k) = P.tag k

abbrev Mask.port (m : P.Mask) (t : P.C.Tok) : P.Port := ⟨t.shape, m.tag t⟩

def Mask.play (m : P.Mask) : Rename P.C.tokens.Sym P.W.Sym where
  slot
    | .key t => .key (m.port t)
    | .aux a => .aux a
  alphabet s := by cases s <;> exact .refl _

@[implicit_reducible] def Mask.portfolio (m : P.Mask) (x : Bundle P.C.tokens α) : Bundle P.W α :=
  ⟨x.l.map m.port, x.coords⟩

variable (P) in
/-- Wallet state. Shelf counts, ink and net spend for accounting;
`q` price table; `wire` auxiliary price used in comparisons. -/
structure Wallet where
  shelf : P.Port → ℕ
  ink : ℝ
  spent : ℝ
  q : Db P.W.Sym P.K
  wire {K I : Shape P.g} (b : Bundle P.W (K.prod I)) (i : Bundle P.W I) : ℝ

/-- Requested cash redemption on a target portfolio. List of approved coupons,
applied *jointly* on components of the wired portfolio; see bank laws for conditions. -/
structure Bill (P : Palette) where
  coupons : SlotList (Coupon P.C P.roll)
  accept : coupons.All P.accept
  target : Bundle P.W (Coupon.pi coupons.slot).src

abbrev Bill.ticket (b : P.Bill) := Coupon.pi b.coupons.slot

def Bill.fee (b : P.Bill) := b.coupons.total fun d => P.s.fee d.src.vol

namespace Wallet

/-- Number of copies needed. -/
def needs (l : P.Lot) (k : P.Port) : ℕ :=
  l.total fun s => if s = .key k then 1 else 0

/-- A list can be drawn, counting occurrences of each port not supplied fresh. -/
def Has (w : P.Wallet) (l : P.Lot) : Prop :=
  ∀ k : P.Port, ¬ k.Native → needs l k ≤ w.shelf k

/-- A cold query. -/
abbrev Cold (P : Palette) := Block P.W.Sym Clock.dry

def cold (w : P.Wallet) (A : Cold P) := w.q.cost none A

structure Move (w : P.Wallet) (l : P.Lot) (w' : P.Wallet) : Prop where

  shelf (k) : w.shelf k ≤ w'.shelf k + needs l k
  ink : w'.ink ≤ w.ink + l.size
  spent : w'.spent ≤ w.spent + l.bill
  cold (A : Cold P) (h : w.Has (l.prod A.slots)) : w'.cold A ≤ w.cold A
  wire {K I : Shape P.g} (b : Bundle P.W (K.prod I)) (i : Bundle P.W I)
      (h : w.Has (l.prod (b.slots.prod i.slots))) : w'.wire b i ≤ w.wire b i

/-- Mint copies on a previously unstocked port with no toll. -/
structure Mint (w w' : P.Wallet) (t : P.Port) (hero : Bool) (n : ℕ) : Prop where
  source : t.stamp.source = none
  hero : t.stamp.hero = hero
  fresh : w.shelf t = 0
  copies : n ≤ w'.shelf t

/-- Warm-up block per hot place. -/
abbrev Warm (P : Palette) := ∀ v : P.K.V, Block P.W.Sym (P.K.ports (some v))

@[implicit_reducible] def back (ws : Warm P) : (v : Option P.K.V) → Block P.W.Sym (P.K.ports v)
  | none => .nil
  | some v => ws v

/-- Block price after masking, as marginal in presence of warm-up. -/
def quotes (w : P.Wallet) (ws : Warm P) (m : P.Mask) (v : Option P.K.V)
    (A : Block P.C.tokens.Sym (P.K.ports v)) : ℝ :=
  w.q.cost v ((back ws v).prod (A.map m.play)) - w.q.cost v (back ws v)

end Wallet

end OAI.NumberTheory.EllipticRank.Inv.Palette
