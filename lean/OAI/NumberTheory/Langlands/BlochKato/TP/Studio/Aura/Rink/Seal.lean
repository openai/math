module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Goalie.Witness
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Stability
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Aligned.Recall

/-!
# Produce the goalie
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

open ED Scale _root_.Filter Horizontal
open Y hiding badge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}
variable (r : A.Rink R χ) {I : Batch}
variable (s : A.Shines R) (a : A.Alloy) (q : QBatch I) (S : Finset (Place ℚ))

theorem goalie : Nonempty (r.Goalie s a q S) := by
  have mesh (x : ℕ) := (s.boarded q).X_use.loom.toAligned.mesh (x := x)
  exact ⟨{
    pin x p := (mesh x).pin S (r.receive s q x p)
    fits hx hp l := (mesh _).fits S _ _ (fun v => receive_gap s q v hx hp l)
    critical := fun {_ _} hx hp {_ _ _} he ht {_ _ _ _} hu hi tf =>
      received s q hx hp he ht hu hi tf
    fund x p := (mesh x).fund S (r.receive s q x p)
    fund_tail _ _ _ _ := rfl
    dot := fun {_ _} hx hp {_} hh l => (mesh _).dot S _ _ _ hh
      (fun v => receive_fixed s q v hx hp l hh a)
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
