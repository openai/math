module

public import OAI.NumberTheory.BSD.C05.Grid.Sect.Basic
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Ortho

@[expose] public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05.Rep

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {C : Stage} (d : GDiag M ι C)

/-- Full volume on all faces orthogonal for the pairing `p`. -/
def OrthoFull (m : ℝ) (p : DPairing ι) : Prop :=
  ∀ f : DFace ι, f.Ortho p → d.FullAt m f

/-- Full volume at the empty face in the limit as either color grows. -/
def Grows (m : ℝ) : Prop :=
  ∀ W : DWidth ι, W.PD → ∀ (b : Bool) (ε : ℝ), 0 < ε →
    ∃ U : DWidth ι, U.PD ∧ U (!b) = W (!b) ∧ m - ε < d.rvol ⊥ U

structure Good (k : C.Scalars Kalg) (m : ℝ) (p : DPairing ι) : Prop extends Grid d k m where
  ortho : d.OrthoFull m p
  grows : d.Grows m

end OAI.NumberTheory.BSD.C05.Rep
