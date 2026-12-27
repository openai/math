module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs

/-!
# Conditions to characterize a high class

These are used as input for comparing Betti classes via
period computations on flags. Kept independent of any of the
precious class, realization-extension and K-theory machinery:
we just ask for degree, signed action, period and Galois conditions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Plate Sing CategoryTheory

namespace Edge.Family

variable {D t : ℕ} [NeZero D] {X : QP ℚ} {A : Scene (X.pt here)}
    {b : Book D t A} (fam : Family X b)

structure Ray (row : Polar.Tile D → ℚ) (x : X.B here ℚ) : Prop where
  deg : (X.B here ℚ).Deg ((t+1 : ℕ) : ℤ) x
  signed (g : Signed t) : (fam.turn g).B here ℚ x = Signed.sign g • x
  fits : ∃ α, ∃ ha : A.dR.Cycle α, A.dR.Deg ((t+1 : ℕ) : ℤ) α ∧
    Polar.Fits b α.val row ∧
    A.per (A.dR.cl α ha) = bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom x
  gal (p : Nat.Primes) (g : GalAbs ℚ) :
    ((Common.cyc ℚ p g).val : ℚ_[p]) ^ (t+1) •
      X.gact (algebraMap ℚ Qbar) ℚ_[p] g (bCoeff _ (algebraMap ℚ ℚ_[p]).toAddMonoidHom x)
      = bCoeff _ (algebraMap ℚ ℚ_[p]).toAddMonoidHom x

end Edge.Family
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
