module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Head
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.HandleExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.HandleImpl

/-!
# The head as a path morphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory


open Common TruncPath Sing
open scoped Common.Analytic

namespace QP
variable {k V : Type} [Field k]
variable (X : QP k) [X.Linked]

section
variable (c : k →+* ℂ) {d : ℕ} (x : X.pt c) (h : 1 ≤ d)

theorem exact_head :
    Function.Surjective (aug.prod (head x h)) ∧
      ∀ p, aug p = 0 → (head x h p = 0 ↔ p ∈ length 2) := by
  exact impl_exact_head X c x h

end

theorem path_head (b : V → k →+* Qbar) {d : ℕ} (x : X.Seat) (h : 1 ≤ d) :
    (X.path b d x x).Pair (X.cordN b 1) (Cord.unit _)
      (fun v => head (x.tip (arch (b v))) h) := by
  exact impl_path_head X b x h

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
