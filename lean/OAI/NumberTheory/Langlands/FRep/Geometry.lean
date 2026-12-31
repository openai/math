module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock.Block
public import OAI.NumberTheory.Langlands.GeoSign
public import OAI.NumberTheory.Langlands.FRep.HT

/-!
# Archimedean prescription for pure geometric representations

For shift factors we follow the orientation of `archEmb`. For a real place we
use the dimension of the (+)-eigenspace of complex conjugation to fix signs.
Used in P8 (Hasse–Weil) and P9 (mixed formula).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

open _root_.NumberField Langlands.GaloisReciprocity

variable [PeriodRings] {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F)) (ι : QpBar p ≃+* ℂ)

/-- Label the chosen side of complex places using the local identification. -/
def archHT (v : InfinitePlace F) : Multiset ℤ :=
  X.ht (ι.symm.toRingHom.comp ((archEmb v.Comp).comp (algebraMap F _)))

/-- Archimedean prescription at geometric weight w. -/
def hodgeBlocks (w : ℤ) (v : InfinitePlace F) : Multiset HodgeBlock :=
  HodgeBlock.decode (absDegree v.Comp) w (X.archHT ι v) (X.plusDim v)

/-- Γℝ shifts. -/
def hodgeShifts (w : ℤ) (v : InfinitePlace F) : Multiset ℤ :=
  (X.hodgeBlocks ι w v).bind HodgeBlock.shifts

end OAI.NumberTheory.Langlands.FRep
