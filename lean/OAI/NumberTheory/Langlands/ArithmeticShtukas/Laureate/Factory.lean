module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Sprig

/-!
# Seal constructors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

abbrev base (k : Diag G.shape A) (p : J → Price A.triCat) : SealBase where
  K := G.shape
  T := A
  eval := k
  I := J
  price := p

abbrev lot (g : Diag G.shape A) (F : Enh A B)
    (p : J → Price A.triCat) (q : J → Price B.triCat) :
    Seal (base (F.comp g) q) where
  S := A
  gen := g
  test := F
  price := p

/-- Being sealed (existential enhancement of given representation). -/
def Cured (m : Seal.Mode) (p : J → Price A.triCat) (q : J → Price B.triCat)
    (v : G.Rep A.Obj) (F : Enh A B) : Prop :=
  ∃ g : Diag G.shape A, Nonempty (g.sketch ≅ v) ∧ (lot g F p q).Spec m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
