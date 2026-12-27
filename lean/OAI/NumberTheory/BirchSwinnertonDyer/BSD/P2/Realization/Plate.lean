module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OddArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Backdrop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Iso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock.Single

/-!
# Archimedean plate

On each unary Betti slot we consider, sensorwise, the image of the
section reading map. No claim that this yet lifts to an integral
subobject.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Real

namespace BSD.P2.Realization
open P3 P3.Odd P4

variable (R : Realization) [R.World]

/-- Archimedean section image for a word. Used when D has archimedean
pole −s. -/
noncomputable def plate (x : ℝ) (w : Wrd Unit) (D : Pole) (s t : ℝ)
    (p : Nat.Primes) (n : ℕ) :
    Subobject ((R.eye p n).obj (R.archL x w.ι s t)) := by
    let S : Sense R p Unit := ⟨n, .single (phy x)⟩
    exact Limits.imageSubobject (S.slide w s t D (APcut p s t))

/-- The primary case, at cutoff `a`. -/
abbrev sheet (x : ℝ) (P : Primary) (b : Backdrop) (a s t : ℝ)
    (p : Nat.Primes) (n : ℕ) :
    Subobject ((R.eye p n).obj (R.archL x P.obj.ι s t)) :=
  R.plate x (Wrd.ins (.plus P) () (log a)) (b.atDepth s) s t p n

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
