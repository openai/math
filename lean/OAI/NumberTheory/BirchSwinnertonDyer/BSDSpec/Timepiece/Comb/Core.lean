module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.Array
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Prelude
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Box

/-!
# Grading package
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
  {X : C} {D : Type*} [Category* D] [Abelian D] [Length D]
  {I E : Type} [Fintype I] [Fintype E]

namespace Mesh

/-- Independence hypotheses on an ungraded net. -/
@[expose] def Prepared (N : Net (E ⊕ Bool) X) : Prop :=
  ∃ A B : Subring (End X), Independent A B ∧
    (∀ t : Term E, ∃ y : LM E (End X),
      N.eval (Term.onAxes .inl t) = onAxes .inl y ∧ ∀ i j, y.entry i j ∈ A) ∧
    (∀ t : Term Bool, ∃ y : LM Bool (End X),
      N.eval (Term.onAxes .inr t) = onAxes .inr y ∧ ∀ i j, y.entry i j ∈ B)

/-- Rescaling on one edge. -/
structure Compatible (e : Edge I) (N N' : Net I X) (d : ℝ) : Prop where
  pos : 0 < d
  leaf (t) : N.cut (high (ax e.i) t) = N'.cut (high (ax e.i) (d*t))
  pair (t) :
    N.cut (high (total.comp (restrict e.emb)) t) =
      N'.cut (high (total.comp (restrict e.emb)) (d*t))
  wr (r a) : N.wr e r a = N'.wr e (d*r) (d*a)

end Mesh

open Mesh

/-- Total grading. -/
structure Mesh (X : C) (Y : D) (E : Type) [Fintype E] where
  len_eq : len Y = len X
  killed (n : ℕ) : (n : End X) = 0 → (n : End Y) = 0
  gr : Net (E ⊕ Bool) X → Net (E ⊕ Bool) Y
  c_eq (N) : (gr N).c = N.c
  graded (N) : (gr N).Graded
  box (N t s u) : ((gr N).eval t).boxRank s u ≤ (N.eval t).boxRank s u
  stable (N : Net (E ⊕ Bool) X) (t m) :
    stableRank ((N.eval t).entry m m) ≤ stableRank (((gr N).eval t).entry m m)
  transitive (N : Net (E ⊕ Bool) X) (r) : N.Transitive r → (gr N).Transitive r
  passage (N) : Prepared N → (gr N).Passage
  click (e N N' d) : Compatible e N N' d →
    ∀ r s, (gr N).Click e r s ↔ (gr N').Click e (d*r) (d*s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
