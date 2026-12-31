module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Galois
public import OAI.NumberTheory.Langlands.Tilt.Kummer

/-!
# Comparison matrices over the positive semistable period ring

We use a polynomial variable X = log([p-flat]/p). This module describes only
identities on matrices; the link with WD inputs is elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands

open FF Polynomial

open scoped TensorProduct

variable [Theory] (p : ℕ) [Fact p.Prime]

abbrev Plus := Bt p (Cp p) .allPlus

abbrev Poly := (Plus p)[X]

abbrev coeffIncl : Plus p →ₐ[ℚ_[p]] Poly p := IsScalarTower.toAlgHom ..

def phi : Poly p →ₐ[ℚ_[p]] Poly p :=
  aevalTower ((coeffIncl p).comp (B.frob p _).toAlgHom) ((p : Poly p) * X)

def shift (g : Gp p) : Plus p :=
  (Tilt.kummerP p g : ℚ_[p]) • FF.t ..

def galois (g : Gp p) : Poly p →ₐ[ℚ_[p]] Poly p :=
  aevalTower ((coeffIncl p).comp (B.galois _ g)) (X + C (shift p g))

def diff : Poly p →ₗ[ℚ_[p]] Poly p := derivative.restrictScalars _

variable (L : Type) [Field L] [Algebra ℚ_[p] L]

abbrev tL : L ⊗[ℚ_[p]] Poly p := (1 : L) ⊗ₜ C (FF.t ..)

abbrev phiL := Algebra.TensorProduct.map (.id L L) (phi p)
abbrev galoisL (g : Gp p) := Algebra.TensorProduct.map (.id L L) (galois p g)
abbrev diffL := (diff p).baseChange L

variable {p L} {ι H : Type} [Fintype ι] [DecidableEq ι]

/-- Raw effective comparison matrix of width `w`. The input matrices are
the root of arithmetic Frobenius, WD monodromy, and Galois representation
(in possibly different bases, but of the same shape).

We normalize `P` to go in the direction from Galois to WD. -/
structure RawFrame (w : ℕ) (F N : Matrix ι ι L) (j : H → Gp p) (ρ : H → Matrix ι ι L) where
  P : Matrix ι ι (L ⊗[ℚ_[p]] Poly p)
  Q : Matrix ι ι (L ⊗[ℚ_[p]] Poly p)
  PQ : P * Q = tL p L ^ w • (1 : Matrix ι ι _)
  QP : Q * P = tL p L ^ w • (1 : Matrix ι ι _)
  phi_P : P.map (phiL p L) = F.map (algebraMap _ _) * P
  phi_Q : Q.map (phiL p L) * F.map (algebraMap _ _) = (p : ℚ_[p]) ^ w • Q
  diff_P : P.map (diffL p L) = N.map (algebraMap _ _) * P
  diff_Q : Q.map (diffL p L) = -(Q * N.map (algebraMap _ _))
  galois_P (g : H) : P.map (galoisL p L (j g)) = P * (ρ g).map (algebraMap _ _)

end OAI.ArithmeticGeometry.Langlands.PlusSt
