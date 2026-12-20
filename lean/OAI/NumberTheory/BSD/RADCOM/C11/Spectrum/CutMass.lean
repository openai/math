module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Scene

/-!
# Deterministic mass theorem

For any invariant cut there is a mass giving every pure line
degree increment there, at the corresponding column probes.

This does not assume the scene centered.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open C11EC

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable (D : Scene S β I)

namespace Scene

def Measures (K : C.Cut) (v : Mass I) : Prop :=
  ∀ a x, (v a).quad x =
    (D.col x fstDir).deg (D.line (onlyLine fstDir (FreeAbelianGroup.of a))) K -
    (D.col x fstDir).deg D.base K

def mass (K : C.Cut) : Mass I :=
  Classical.epsilon (D.Measures K)

structure HasMass (K : C.Cut) : Prop where
  isMass : IsMass (D.mass K)
  col (B : BiDir) x U V :
    (D.col x B.z).deg (D.line (B.pureLine U V)) K =
    monoScore (D.mass K) x U + (D.col x B.z).deg D.base K
  lens (B : BiDir) (l : Lens I) U V :
    (D.lens l B.z).deg (D.line (B.pureLine U V)) K =
    l.value (D.mass K) U + (D.lens l B.z).deg D.base K

end Scene

class MassTheorem : Prop where
  holds {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
    {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
    {D : Scene S β I} {K} : D.Invariant K → D.HasMass K

theorem Scene.Invariant.hasMass [MassTheorem] {D : Scene S β I} {K} (h : D.Invariant K) :
    D.HasMass K :=
  MassTheorem.holds h

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
