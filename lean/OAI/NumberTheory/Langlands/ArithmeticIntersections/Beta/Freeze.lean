module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Stage
public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
public import OAI.NumberTheory.Langlands.Rack.Defs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Stage.Link
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Frozen inputs via linkage
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open BLine Jensen

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {b : Box K} {c : K}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}

/-- Frozen data linked to a marking on the trunk. -/
def Berg (h : pt c ∈ b.trunk) (g : Rack.Gens S K) {A : Row C}
    (x : Places b → S A) : Prop :=
  ∃ y, MarkOn S b.trunk g y ∧ (placeStage h).Link x y

lemma joint_bergs [IsAlgClosed K] [CompleteSpace K] [Rack.NatTransferWorks.{0,0}]
    (h : pt c ∈ b.trunk) {g : Rack.Gens S K} (on : On S b.trunk g) :
    Rack.Joint (placeTest h) S (fun _ => {x | Berg h g x}) :=
  Stage.place_joint h (on.markedOn b.isOpen_trunk) (fun k => k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
