module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.SplitImpl

/-!
# Desk operation API, including height splitting

`Stock.reveal` splits off the entropy of a signal. `Stock.cut` splits
along a hyperplane, making opposite directions free on the two sides.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

namespace Stock
variable (X : Stock F A)

theorem reveal {e : Axis} (he : X.Ready e) (f : A → B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Stock F A) (I : Type) (_ : Fintype I) (_ : Nonempty I) (Z : Stock F (I → B)),
      Y.Ready e ∧ Z.Ready e ∧
      X.Continues e Y ∧ (∀ i, (X.map f).Continues e (Z.map fun z => z i)) ∧
      (Y.map f).Also e.val ∧
      Y.entropy e.val = X.entropy e.val - (X.map f).entropy e.val ∧
      Z.entropy e.val = Fintype.card I * (X.map f).entropy e.val ∧
      Y.height + Z.height / Fintype.card I ≤ X.height + ε := by
  exact SplitImpl.reveal X he f hε

theorem cut (e : Axis) (v : Base) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Stock F A) (I : Type) (_ : Fintype I) (_ : Nonempty I) (Z : Stock F (I → A)),
      Y.Ready e ∧ Z.Ready e ∧
      X.Continues e Y ∧ (∀ i, X.Continues e (Z.map fun z => z i)) ∧
      Y.entropy v = 0 ∧ Z.entropy (-v) = 0 ∧
      Y.entropy e.val + Z.entropy e.val / Fintype.card I = X.entropy e.val ∧
      Y.height + Z.height / Fintype.card I ≤ X.height + ε := by
  exact SplitImpl.cut X e v hε

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
