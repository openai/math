module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Read
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Gates

/-!
# Arithmetic gates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory

variable {s : Setting} {q : Motif} {X : Scene s} {i : ℝ}

namespace Blank

variable (A : Blank X q) (hi : i ∈ X.face) (ho : s.k.o ∈ X.face)
include hi ho

/-- Arithmetic interval gate on the relative phase. -/
theorem gate {s' : Set ℝ} (h : s'.OrdConnected) :
    s.Earns X.face (A.mask.cut (s.k.theta i ⁻¹' s')) := by
  exact ((Query.interval s h).token A hi ho).earns 0

lemma gate_bin (x : s.k.Bin) :
    s.Earns X.face (A.mask.cut (s.k.theta i ⁻¹' s.k.range x)) :=
  A.gate hi ho Set.ordConnected_Ico

end Blank

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
