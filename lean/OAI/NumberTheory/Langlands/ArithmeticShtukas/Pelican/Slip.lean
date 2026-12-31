module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Drip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Wing

/-!
# Slip

Keep the receipt (κ) for the generating kernel action,
indexed by a category of cells and a label singled out.
We formulate the receipt interface with arbitrary markings on
the cells.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG Carousel LatticeModifications.Cache

structure Slip (M : Type) (Marks : Type*) where
  r : Type
  [cat : SmallCategory r]
  [add : Preadditive r]
  [lin : Linear ℚ r]
  K : DGCat.{0}
  [stable : Stable K]
  S : Diag seq (cpx r) → Prop
  j : Enh (cpx r) K
  κ : Row M K.Obj
  mark : r → Marks
  q₀ : r

attribute [instance] Slip.cat Slip.add Slip.lin Slip.stable

variable {M : Type} [GeneralizedBooleanAlgebra M] {Marks : Type*}

structure Slip.Valid (s : Slip M Marks) (Ω : M) : Prop where
  route : Route s.S s.j
  src : s.κ.src = s.j.ob (cpx.single s.r s.q₀)
  taps : ∃ t, Taps Ω s.κ t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
