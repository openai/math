module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Mer

/-!
# Scalar meromorphic jets
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}

variable (n) in
/-- Scalar meromorphic sections of a line bundle. -/
def merLine (L : (P.D n).Line) : Submodule k (Jet k (Mark d) n) :=
  (P.mer ((1 : (P.D n).TB Unit).twist L)).comap (LinearMap.pi fun _ ↦ LinearMap.id)

lemma mem_merLine {L : (P.D n).Line} {z : Jet k (Mark d) n} :
    z ∈ P.merLine n L ↔ (fun _ ↦ z) ∈ P.mer ((1 : (P.D n).TB Unit).twist L) := .rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
