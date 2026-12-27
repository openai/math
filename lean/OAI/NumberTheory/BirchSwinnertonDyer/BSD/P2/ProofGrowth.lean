module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Status

/-!
# Additional marked-forest flexibility

Here we specify growth in the variant with user-supplied guard
moves. See `IsFrame.agrees_grown` in Adapter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory BSD.SharedCat

variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Mass S ℝ]
variable {C : Type*} [Category* C] [Abelian C] (R : ChDiagram (Twist I P S) C)

open scoped Classical

/-- The seam cut allows pole transfer by guards: arbitrarily large
marks on i, in pairs with disjoint guards on j. -/
def HasTurn (i j : I) (r : Cut S) : Prop :=
  ∀ M : ℝ, ∃ p₁ p₂ g₁ g₂ : Cut P,
    IsGuard R [seamCut i j r, unaryCut i p₁] (unaryCut j g₁) ∧
    IsGuard R [seamCut i j r, unaryCut i p₂] (unaryCut j g₂) ∧
    apart g₁.val g₂.val ∧ M ≤ mass p₁.val ∧ M ≤ mass p₂.val

/-- Growth with roots and guarded leaves. -/
inductive Grown : Finset I → List (Cut (Twist I P S)) → ℝ → Prop where
  | nil : Grown Finset.univ [] 1
  | perm {s ps qs w} : Grown s ps w → ps.Perm qs → Grown s qs w
  | root {s ps w i} (h : Grown s ps w) (hi : i ∈ s) (p : Cut P) :
      Grown (s.erase i) (unaryCut i p :: ps) (w * mass p.val)
  | leaf {s ps w i j} (h : Grown s ps w) (hi : i ∈ s) (hj : j ∉ s) (r : Cut S)
      (hr : HasTurn R i j r) :
      Grown (s.erase i) (seamCut i j r :: ps) (w * mass r.val)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
