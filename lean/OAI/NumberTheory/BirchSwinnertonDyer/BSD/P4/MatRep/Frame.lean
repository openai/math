module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Weights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Mer
public import OAI.NumberTheory.BirchSwinnertonDyer.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameModel


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open Disk

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Predicate of being a frame at frequency p^j. -/
def IsFrame (X : LocalRep p ι) (j : ℤ) (B : MIso ι ι (Mer p)) : Prop := by
  exact X.FrameTests j B

variable (X : LocalRep p ι)

@[expose] noncomputable section

/-- Chosen frame at each frequency when X is de Rham. -/
def frame (j : ℤ) : MIso ι ι (Mer p) :=
  letI : Nonempty (MIso ι ι (Mer p)) := ⟨1⟩
  (Classical.epsilon (X.IsFrame 0)).map (Mer.phi p j)

lemma frame_zero :
    letI : Nonempty (MIso ι ι (Mer p)) := ⟨1⟩
    X.frame 0 = Classical.epsilon (X.IsFrame 0) := by
  simp only [frame, Mer.phi_zero, MIso.map_id]

lemma map_phi_frame (i j : ℤ) :
    (X.frame j).map (Mer.phi p i) = X.frame (j + i) := by
  rw [add_comm]
  simp only [frame, MIso.map_map, Mer.phi_add]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
