module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.RawFrame
public import OAI.NumberTheory.Langlands.PeriodRealization

/-!
# Direct comparison frame, with splitting

Variant of `PlusSt.RawFrame` for the setting of Paper 8.
Here the frame goes in the other direction.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands

open Polynomial FF Filter Topology
open scoped TensorProduct

variable [PeriodRings] [PeriodRingModel] [Theory] [Theta] [PeriodRealization]
variable (p : ℕ) [Fact p.Prime]

def toDRPlus : Poly p →ₐ[ℚ_[p]] BdRPlus p :=
  aevalTower ((BdRPlus.ofCircle p).comp (B.res p _ (Region.le_allPlus _)))
    ((BdRPlus.dvr p).log (BdRPlus.ofCircle p (BSt.ratio p)))

variable (L : Type) [Field L] [Algebra ℚ_[p] L]

abbrev toDRPlusL := Algebra.TensorProduct.map (.id L L) (toDRPlus p)

abbrev constDRPlusL := Algebra.TensorProduct.map (.id L L)
  (IsScalarTower.toAlgHom ℚ_[p] (QpBar p) (BdRPlus p))

abbrev tDRPlusL : L ⊗[ℚ_[p]] BdRPlus p := (1 : L) ⊗ₜ BdRPlus.t p

variable {p L} {ι : Type} [Fintype ι] [DecidableEq ι]

structure DirectFrame (w : ℕ) (ρ : Gp p → Matrix ι ι L) where
  B : Matrix ι ι (L ⊗[ℚ_[p]] Poly p)
  D : Matrix ι ι (L ⊗[ℚ_[p]] Poly p)
  F : Matrix ι ι L
  N : Matrix ι ι L
  unit : IsUnit F
  nilpotent : IsNilpotent N
  relation : N * F = (p : ℚ_[p]) • (F * N)
  BD : B * D = tL p L ^ w • (1 : Matrix ι ι _)
  DB : D * B = tL p L ^ w • (1 : Matrix ι ι _)
  phi_B : B.map (phiL p L) = B * F.map (algebraMap _ _)
  phi_D : F.map (algebraMap _ _) * D.map (phiL p L) = (p : ℚ_[p]) ^ w • D
  diff_B : B.map (diffL p L) = -(B * N.map (algebraMap _ _))
  diff_D : D.map (diffL p L) = N.map (algebraMap _ _) * D
  galois_B : ∀ᶠ g in 𝓝 1, (ρ g).map (algebraMap _ _) * B.map (galoisL p L g) = B

/-- Frame over positive periods of width `w` split at jumps `h`. `B` is the
comparison matrix from semistable to representation coordinates.
`P` identifies a de Rham splitting. -/
structure SplitFrame (w : ℕ) (h : ι → Fin (w+1)) (ρ : Gp p → Matrix ι ι L)
    extends DirectFrame w ρ where
  P : Matrix ι ι (L ⊗[ℚ_[p]] QpBar p)
  Q : Matrix ι ι (L ⊗[ℚ_[p]] QpBar p)
  PQ : P * Q = 1
  col (i j : ι) : tDRPlusL p L ^ (h j).val ∣
    (B.map (toDRPlusL p L) * P.map (constDRPlusL p L)) i j
  row (i j : ι) : tDRPlusL p L ^ (w - (h i).val) ∣
    (Q.map (constDRPlusL p L) * D.map (toDRPlusL p L)) i j

end OAI.ArithmeticGeometry.Langlands.PlusSt
