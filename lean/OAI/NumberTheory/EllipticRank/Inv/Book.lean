module

public import OAI.NumberTheory.EllipticRank.Inv.API.Good

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

/-- Tokens to prepare in advance, closed under ancestors and siblings.
We price cuts for every fork present here. -/
structure Cabinet (P : Palette) where
  tokens : Finset P.C.Tok
  size : tokens.card ≤ P.s.T ^ 3
  good {t} : t ∈ tokens → P.Good t
  down {f : P.C.Fork} {b : Bool} : f.child b ∈ tokens →
    (∀ b', f.child b' ∈ tokens) ∧ f.src.All (· ∈ tokens)

/-- Finite ticket book. We price every menu using cabinet tokens and every cut
in the cabinet; also the listed joints and trades. -/
structure Book (P : Palette) extends Cabinet P where
  joints : Finset P.Joint
  nj : joints.card ≤ P.s.M
  joint {j} : j ∈ joints → ∀ i, (j.list.slot i).slots.All (Catalog.Slot.All (· ∈ tokens))
  trades : Finset P.Trade
  nt : trades.card ≤ P.s.M ^ 2
  ne : trades.Nonempty
  input {t} : t ∈ trades → t.input.All (· ∈ tokens)
  output {t} : t ∈ trades → t.output.All (· ∈ tokens)

namespace Cabinet

variable {C : P.Cabinet} {f : P.C.Fork}

/-- Fork present (both outputs in cabinet and thus also inputs). -/
def Knows (C : P.Cabinet) (f : P.C.Fork) : Prop := f.k ∈ C.tokens

theorem knows_of {b} (h : f.child b ∈ C.tokens) : C.Knows f :=
  (C.down h).1 false

theorem Knows.child (h : C.Knows f) (b) : f.child b ∈ C.tokens := (C.down h).1 b

theorem Knows.src (h : C.Knows f) : f.src.All (· ∈ C.tokens) := (C.down h).2

theorem Knows.good (h : C.Knows f) : P.GoodFork f :=
  (good_child false).mp (C.good h)

/-- Cabinet tokens, plus all primitives. -/
def Visible (C : P.Cabinet) (t : P.C.Tok) : Prop :=
  t ∈ C.tokens ∨ ∃ k, t = .seed k

theorem Visible.good {t} (h : C.Visible t) : P.Good t := by
  rcases h with h|⟨k,rfl⟩
  · exact C.good h
  · exact good_seed k

theorem Visible.knows {b} (h : C.Visible (f.child b)) : C.Knows f := by
  rcases h with h|⟨k,e⟩
  · exact knows_of h
  · have := congrArg Catalog.Tok.view e
    simp at this

/-- Visible slots. -/
def Fits (C : P.Cabinet) (l : SlotList P.C.tokens.Slot) : Prop :=
  l.All (Catalog.Slot.All C.Visible)

theorem fits_of_lot {l : SlotList P.C.Tok} (h : l.All (· ∈ C.tokens)) :
    C.Fits (l.map .key) :=
  fun i => show C.Visible (l.slot i) from .inl (h i)

theorem fits_of_mem {l : SlotList P.C.tokens.Slot} (h : l.All (Catalog.Slot.All (· ∈ C.tokens))) :
    C.Fits l := by
  refine h.imp ?_
  rintro (_|_)
  · exact fun h => Or.inl h
  · exact fun _ => trivial

theorem Fits.prod {l m} (h : C.Fits l) (k : C.Fits m) :
    C.Fits (l.prod m) :=
  (SlotList.all_prod ..).mpr ⟨h,k⟩

end Cabinet

namespace Book

variable (B : P.Book)

theorem split {f h earn} (t : Trade.split f h earn ∈ B.trades) :
    B.Knows f :=
  B.output t (Sum.inl ())

theorem fits {j} (h : j ∈ B.joints) (i) :
    B.Fits (j.list.slot i).slots :=
  Cabinet.fits_of_mem (B.joint h i)

/-- Price-table requirements alone. -/
structure Quoted (E : P.Extra) (p : P.Table) : Prop where
  blanket : P.Blanket p
  menu {m : P.Menu} : m.keys ⊆ B.tokens → Prices E m p
  cut {f} : B.Knows f → Cut p f
  joint {j} : j ∈ B.joints → j.Adds p

/-- The book is solved if all trades can additionally be priced by height. -/
def Solved (E : P.Extra) : Prop :=
  ∃ (p : P.Table) (h : P.C.Tok → ℝ), B.Quoted E p ∧ Cap h ∧ ∀ t ∈ B.trades, t.Honest p h

end Book

end OAI.NumberTheory.EllipticRank.Inv.Palette
