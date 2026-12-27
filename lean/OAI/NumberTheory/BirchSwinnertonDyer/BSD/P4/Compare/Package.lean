module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Algebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Returns.Power

/-!
# Comparison package on pairs and slots at infinity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Preadditive
open BSD.P3.Paired BSD.P4.Rec

namespace BSD.P4.Compare


open BSD.Depth BSD.Bound BSD.P3.Vol Returns

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

/-- Strict estimate at family parameter lane number. -/
def FastSlots (X Y : ℤ → PropCat C) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ a : ℝ, 0 < a ∧ Clear X Y lane (fun _ => a) f

abbrev archFrame {A B X : PropCat C} (s : SumFrame A B X) (f : A ⟶ B) :
    SumFrame A B X :=
  (s.swap.shear f).swap

structure ArchPackage (P : Slots (PropCat C)) (R X : ℤ → PropCat C)
    (s : ∀ i, SumFrame (P.term i) (R i) (X i))
    (dr : ∀ i, R i ⟶ R (i+1)) (dx : ∀ i, X i ⟶ X (i+1))
    (Y : Pair (PropCat C) ℤ) where
  shear (i : ℤ) : P.term i ⟶ R i
  d (i : ℤ) : P.term i ⟶ P.term (i+1)
  sq i : d i ≫ d (i+1) = 0
  π_chain i : dx i ≫ (archFrame (s _) (shear _)).snd =
    (archFrame (s _) (shear _)).snd ≫ dr i
  kernel_chain i : d i ≫ (archFrame (s _) (shear _)).inl =
    (archFrame (s _) (shear _)).inl ≫ dx i
  shear_fast : FastSlots P.term R shear
  strict : FastSlots P.term (fun i => P.term (i+1)) (fun i => d i - P.d0 i)
  f : Y ⟶ P.pair d sq
  ticket : Ticket Y.R P.lane (turn Y) (turn (P.pair d sq)) f.f

namespace ArchPackage

variable {P : Slots (PropCat C)} {R X : ℤ → PropCat C}
    {s : ∀ i, SumFrame (P.term i) (R i) (X i)}
    {dr : ∀ i, R i ⟶ R (i+1)} {dx : ∀ i, X i ⟶ X (i+1)}
    {Y : Pair (PropCat C) ℤ}
    (H : ArchPackage P R X s dr dx Y)

abbrev frame (i : ℤ) := archFrame (s i) (H.shear i)
abbrev kernel := P.pair H.d H.sq

end ArchPackage
end BSD.P4.Compare

end OAI.NumberTheory.BirchSwinnertonDyer
