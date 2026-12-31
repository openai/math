module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorVault

/-!
# Wear load certificate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}

variable {E : Costumer K} {S : Theme I} {T : Theme J}
variable {U : UFrame I} {V : UFrame J}

variable {x : Deck E S U} {y : Deck E T V}
variable {b : U.Branch V}

open Supply

abbrev Deck.rod (x : Deck E S U) := x.years.rod x.recs

abbrev chest (E : Costumer K) (T : Tray) (c d : Atom K Grade) :=
  bip c.aux (d.aux ⊗ₒ E.collect T (d.g - c.g))

/-- Range pair, using the vendor deposit to regard the numerator as landing in a wire
object determined by tray and atom labels. This fixes a concrete choice of lift. -/
def Deck.tag (x : Deck E S U) (i : I) (T : Tray) (c d : Atom K Grade)
    (p : (x.rod i).peg c) (f : (x.rod i).entry c d) :
    (x.sys i).pred (chest E T c d) :=
  (x.port i).tag ((x.actor i).range (x.view i) ((x.actor i).pair p
    ((x.actor i).lift (x.recs i) T c d f)))

namespace Helix

variable (k : Helix x b y)

/-- Motion of range-pairs: yearwise across the branch. We use the same tray on both sides
so the tags have the same ambient object (trays will agree eventually). -/
def Loads (c d : I → Atom K Grade) (p : ∀ i, (x.rod i).peg (c i))
    (f : ∀ i, (x.rod i).entry (c i) (d i))
    (q : ∀ j, (y.rod j).peg (c (b.base j)))
    (g : ∀ j, (y.rod j).entry (c (b.base j)) (d (b.base j))) : Prop :=
  ∀ᶠ i in U.f, (k.twist i).rel
    (x.tag i (x.tray i) (c i) (d i) (p i) (f i))
    (fun j => y.tag j (x.tray i) (c i) (d i)
      (b.slice (fun v j => (y.rod j).peg (c v)) q i j)
      (b.slice (fun v j => (y.rod j).entry (c v) (d v)) g i j))

variable [Serre.Available.{0}]

def manifest (F : Supply.Face) : Manifest (x.lot F) b.base (y.lot F) where
  sends c d p f q g := k.Loads c.atom d.atom p f.shoot q g.shoot

/-- End-user criterion: compare at seed level. -/
structure Floats (σ : Seal.Mode) (F : Supply.Face) (G : (x.venue σ F).C ⟶ (y.venue σ F).C) :
    Prop where
  valid : k.Valid
  wears : Nonempty (Wears (k.manifest F) ((x.key σ F).post G.h) (y.key σ F))

/-- Auxiliary criterion: can postcompose after `Floats`. -/
structure Pulls (σ : Seal.Mode) (F : Supply.Face) (G : (x.venue σ F).C ⟶ (y.venue σ F).C) :
    Prop where
  valid : k.Valid
  tacks : Nonempty (Tacks (k.manifest F) ((x.key σ F).post G.h) (y.key σ F))

end Helix

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
