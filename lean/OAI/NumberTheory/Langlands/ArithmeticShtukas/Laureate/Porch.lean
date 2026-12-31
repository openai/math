module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Track
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Factory

/-!
# Upgrade certificate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

open Carousel

abbrev jar (e : Diag G.shape C) (g : Diag G.shape A) (F : Enh A C)
    (p : J → Price A.triCat) (r : J → Price C.triCat) :
    Seal (base e r) where
  S := A
  gen := g
  test := F
  price := p

/-- Ready for upgrading. -/
def Gateau (p : J → Price A.triCat) (r : J → Price C.triCat) (F : Enh A C) : Prop :=
  ∃ (G : Graph) (g : Diag G.shape A),
    (lot g F p r).Spec .direct ∧ Bright p g.ob

/-- Carousel records for upgrade. -/
def Porch (p : J → Price A.triCat) (q : J → Price B.triCat) (r : J → Price C.triCat)
    (d : Enh A B) (F : Enh A C) (H : Enh B C) : Prop :=
  ∃ (G : Graph) (g : Diag G.shape A) (h : Diag G.shape B),
    Track (lot g F p r) .direct ∧
    Upgrade (lot g F p r) (jar (F.comp g) h H q r) d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
