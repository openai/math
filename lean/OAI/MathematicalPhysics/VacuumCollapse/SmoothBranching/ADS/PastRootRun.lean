module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectrum

/-!
# The pair of fields to be estimated during reversal

Following ADS §§Y setup (`(ψ,ℓ)`):
one wave field and a doubled elliptic component,
complex fields in the circle convention.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace RM

/-! First, elementary block operations in the matrix calculus. -/

variable {I J K L : Type}

def sumLeft : COp (I ⊕ J) I :=
  MatOp.reindex fun p => (p.1, .inl p.2)

def sumRight : COp (I ⊕ J) J :=
  MatOp.reindex fun p => (p.1, .inr p.2)

def sumPair (x : CField I) (y : CField J) : CField (I ⊕ J) :=
  sumLeft† x + sumRight† y

def sumRow (A : COp I K) (B : COp J K) : COp (I ⊕ J) K :=
  A ⊚ sumLeft + B ⊚ sumRight

def sumCol (A : COp K I) (B : COp K J) : COp K (I ⊕ J) :=
  sumLeft† ⊚ A + sumRight† ⊚ B

def sumDiag (A : COp I K) (B : COp J L) : COp (I ⊕ J) (K ⊕ L) :=
  sumCol (A ⊚ sumLeft) (B ⊚ sumRight)

end RM

namespace Years
open RM

abbrev RawIx := Action.Ix.State
abbrev EllIx := RawIx ⊕ RawIx
abbrev RunIx := WaveIx ⊕ EllIx

abbrev RawField := CField RawIx
abbrev WaveField := CField WaveIx
abbrev EllField := CField EllIx
abbrev RunField := CField RunIx

abbrev wavePart : COp RunIx WaveIx := sumLeft
abbrev ellPart : COp RunIx EllIx := sumRight

end Years

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
