module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Amplify
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Adjoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Column.Intertwiner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Column.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Column.Transpose


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
open scoped TensorProduct RepNotation

namespace AV

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [NumberField F] [Algebra K F]

/-- Projected rank is unchanged by restriction of scalars. -/
theorem projRank_res (B : AV F) (b : ℂ ⊗[ℤ] End B.toGS) :
    (B.res K).projRank (B.resCoeff K b) = B.projRank b :=
  (rangeCongr (B.resPoints K) (B.resPoints_resCoeff K b)).finrank_eq

variable (A : AV K)
variable {T : Type*} [AddCommGroup T] [Module ℂ T]
variable (τ : Representation ℂ Gal(F/K) T)

local notation "η" => algebraMap K F
local notation "B" => AV.res K (AV.bc A η)

/-- Choices for reduction. -/
structure Reduction where
  ι : Type
  [fin : Fintype ι]
  column : Column τ ι
  X : AV K
  amp : Amplification ι (AV.toGS B) X.toGS

namespace Reduction

attribute [instance] fin

variable {τ}

/-- Directly on `B` if using one column. -/
def single (c : Column τ Unit) : Reduction A τ :=
  ⟨Unit, c, B, .single _⟩

def many {ι : Type} [Fintype ι] (c : Column τ ι) : Reduction A τ where
  ι := ι
  column := c
  X := pi fun _ => B
  amp := {
    inj := GS.piι _
    pr := GS.piπ _
    inj_pr := GS.piι_π_same _
    inj_pr_ne := GS.piι_π_ne _
    sum_pr_inj := GS.pi_total _
  }

variable (τ) in
/-- Use the single column if irreducible. -/
def choose [FiniteDimensional ℂ T] : Reduction A τ := by
  classical
  let c := Column.full τ (Module.finBasis ℂ T)
  exact if _ : τ.IsIrreducible then single A c.single.some else many A c

variable {A}
variable (R : Reduction A τ)
variable (e : ℂ ⊗[ℤ] End A.toGS)

/-- The column projector. -/
def proj : ℂ ⊗[ℤ] End R.X.toGS :=
  R.amp.proj R.column (A.labelCoeff F e)

/-- Its transpose. -/
def coeff : ℂ ⊗[ℤ] End R.X.dual.toGS :=
  R.X.dualCoeff (R.proj e)

variable {e}

theorem proj_idem (he : IsIdempotentElem e) : IsIdempotentElem (R.proj e) :=
  R.amp.proj_idem _ _ (A.labelCoeff_mul F he)

theorem coeff_idem (he : IsIdempotentElem e) : IsIdempotentElem (R.coeff e) :=
  R.X.dualCoeff_idem (R.proj_idem he)

/-- The multiplicity side matches projected rank. -/
theorem point (he : IsIdempotentElem e) :
    A.twistMultiplicity e τ = R.X.dual.projRank (R.coeff e) := by
  rw [coeff, R.X.projRank_dualCoeff _ (R.proj_idem he)]
  exact (R.column.intertwiner (A.ptAction ℂ η e) (A.ptsRep ℂ F) (A.ptAction_comm F e)
    (he.map _) (R.X.ptAction ℂ (algebraMap K K) (R.proj e))
    (R.amp.arrays (GS.ptRealization ℂ (algebraMap K K)) (A.labelPoints F))
    (R.amp.arrays_proj R.column (A.labelCoeff F e) (GS.ptRealization ℂ _)
      (A.labelPoints F) (fun g x => A.ptAction ℂ η e (A.ptsRep ℂ F g x))
      (A.labelPoints_labelCoeff F e))).finrank_eq.symm

variable [IsGalois K F]
variable (i : F →ₐ[K] AlgebraicClosure K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

local notation "infl" => Representation.pull
  (ContinuousMonoidHom.toMonoidHom (GalAbs.quotient i)) τ

theorem regular (he : IsIdempotentElem e) :
    Nonempty (R.X.projρVC ℓ (R.proj e) ≃ᵣ (infl).linHom (A.projρVC ℓ e)) := by
  refine ⟨R.column.regular (A.actVpC ℓ e) (he.map _) (R.X.actVpC ℓ (R.proj e))
    (R.amp.arrays (GS.vpcCoeff ℓ) (A.labelsVpC ℓ i))
    (R.amp.arrays_proj R.column (A.labelCoeff F e) (GS.vpcCoeff ℓ) (A.labelsVpC ℓ i)
      (fun g x h => A.actVpC ℓ e (x (h * g)))
      (fun g x => funext (A.labelsVpC_labelCoeff ℓ i e g x)))
    _ (A.ρVC ℓ) (R.X.ρVC ℓ) ?_ (GS.actVpC_comm ℓ _) (GS.actVpC_comm ℓ _)⟩
  intro γ y j h
  change A.labelsVpC ℓ i ((R.amp.pr j).onVpC ℓ _) h = _
  rw [GS.onVpC_intertwines]
  exact A.labelsVpC_action ℓ i γ h ((R.amp.pr j).onVpC ℓ y)

/-- Matching Tate representation, before passing to inertia invariants. -/
theorem tate [FiniteDimensional ℂ T] (he : IsIdempotentElem e) :
    Nonempty ((A.dual.projρVC ℓ (A.dualCoeff e)).tprod infl ≃ᵣ
      R.X.dual.projρVC ℓ (R.coeff e)) :=
  Column.transpose
    (W := LinearMap.range (A.actVpC ℓ e))
    (W' := LinearMap.range (A.dual.actVpC ℓ (A.dualCoeff e)))
    (Y := LinearMap.range (R.X.actVpC ℓ (R.proj e)))
    (Y' := LinearMap.range (R.X.dual.actVpC ℓ (R.coeff e)))
    (D := (GS.Gm K).VpC ℓ)
    infl (A.projρVC ℓ e) ((GS.Gm K).ρVC ℓ)
    (A.dual.projρVC ℓ _) (R.X.projρVC ℓ _) (R.X.dual.projρVC ℓ _)
    (A.projρVC_dualCoeff e ℓ he) (R.X.projρVC_dualCoeff _ ℓ (R.proj_idem he))
    (R.regular i ℓ he)

end Reduction
end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
