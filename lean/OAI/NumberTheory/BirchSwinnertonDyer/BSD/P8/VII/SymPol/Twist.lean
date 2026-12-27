module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
public import Mathlib.FieldTheory.Galois.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol.TwistImpl

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSD.Common CategoryTheory

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- Transport of the line and polarization across a sign twist. -/
theorem SymPol.twist [CharZero K] [FiniteDimensional K F] [IsGalois K F]
    {A B : AV K} (p : SymPol A)
    (e : B.toGS.bc (algebraMap K F) ≅ A.toGS.bc (algebraMap K F))
    (h : ∀ σ : Gal(F/K), e.hom.gal σ = e.hom ∨ e.hom.gal σ = -e.hom) :
    ∃ q : SymPol B, q.degree = p.degree ∧ (IsIso p.φ → IsIso q.φ) ∧
      (B.poincare.bc (algebraMap K F)).IsAdjoint (A.poincare.bc (algebraMap K F)).flip
        (e.hom ≫ p.φ.bc (algebraMap K F)) (e.inv ≫ q.φ.bc (algebraMap K F)) ∧
      (q.L.bc (algebraMap K F)).cl = e.hom.space.pullCls (p.L.bc (algebraMap K F)).cl := by
  exact p.twist_impl e h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
