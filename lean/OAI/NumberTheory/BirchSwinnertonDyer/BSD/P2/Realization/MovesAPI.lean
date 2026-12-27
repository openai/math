module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Moves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MasksFresh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.TameAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Mixed

/-!
# Mixed comparisons using two slots

`mask_moves`: two fixed outer tables A, B. At each place, pick inner tables
EA per index of A, EB per index of B, paying local full allowance.
Pass joint suppression to a rank bound for the difference of operators.

This also re-exports rank and tame APIs for one slot at a time.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P4.Masks P3 SharedCat Filter

variable (R : Realization) [R.World] (x : ℝ) (s t : PencilSlot)
variable {I I' J : Type} [Fintype I] [Fintype I'] [Fintype J]
variable {A : Table s.P s.a I} {B : Table s.P s.a I'}

lemma mask_commute (hs : s.P.Fit) (ht : t.P.Fit) (hne : s ≠ t)
    (hA : A.Valid) {C : Table t.P t.a J} (hC : C.Valid) (a : Set I) (c : Set J) :
    Commute (R.mask x s A a) (R.mask x t C c) := by
  exact R.mask_commute_aux x s t hs ht hne hA hC a c

variable {v : Place ℚ} {S U : Pane v}
variable {a : LocallyConstant (PlaceOver v) (Motion (R.sWire x) (R.sWire x))}
variable {p q : Pole}

lemma mask_moves (hs : s.P.Fit) (ht : t.P.Fit) (hne : s ≠ t)
    (hA : A.Admissible p) (hB : B.Admissible p)
    (hmove : S.CanMove (p+q) U) {E : Pole} (hE : 0 ≤ E)
    (h : ∀ y ∈ U.region,
      ∃ (σ : Qbar →+* ℂ) (EA : I → Table t.P t.a J) (EB : I' → Table t.P t.a J),
      ∃ sA sB η,
      (∀ w, ‖σ w‖ = y.val.abs w) ∧
      (∀ i, (EA i).FitsAt y.val (q y.lab)) ∧
      (∀ i, (EB i).FitsAt y.val (q y.lab)) ∧
      A.Moves B atTop σ σ EA EB sA sB (S.depth y.lab) η ∧
      a y = (∑ i, R.mask x s A {i} * R.mask x t (EA i) (sA i)) -
            (∑ i, R.mask x s B {i} * R.mask x t (EB i) (sB i)) ∧
      η * S.depth y.lab + (p y.lab + q y.lab) ≤ E y.lab) :
    S.Allows U a ∧ R.rankA.raw (S.transport U a).raw ≤ E.width / R.b := by
  exact R.mask_moves_aux x s t hs ht hne hA hB hmove hE h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
