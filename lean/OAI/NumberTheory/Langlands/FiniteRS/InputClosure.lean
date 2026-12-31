module
public import OAI.NumberTheory.Langlands.FiniteRS.Crossing
public import OAI.NumberTheory.Langlands.FiniteRS.EqualScale
import OAI.NumberTheory.Langlands.FiniteRS.IntegrationProof
import OAI.NumberTheory.Langlands.MatrixGroupScale
import OAI.NumberTheory.Langlands.AdeleFourierBasic
import OAI.NumberTheory.Langlands.FourierChange
import OAI.NumberTheory.Langlands.AddCharacter.FourierInversion
import OAI.NumberTheory.Langlands.BZ.BasicTheoryClosure
import OAI.NumberTheory.Langlands.BZ.ExponentBoundClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.BZ.WhTheoryClosure
import OAI.NumberTheory.Langlands.BZ.WhInductionClosure
import OAI.NumberTheory.Langlands.BZ.LowerAssociationClosure
import OAI.RepresentationTheory.Langlands.GK.Closure
import OAI.RepresentationTheory.Langlands.Mirabolic.Closure

/-!
# Input theory

Discharge the fieldwise prerequisites. In particular, the self-dual
measures in our functional equations are justified by Fourier inversion.
-/

public section
namespace OAI.NumberTheory.Langlands.FiniteRS

open RepresentationTheory.Langlands

open MGL

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]

theorem fourier : Fourier K := by
  exact
  { sb_hat := fun h _ _ => AddCharacter.fourierVec_sb h
    haar_inv := fun _ => AddCharacter.haar_inv _
    inversion := by
      intro ψ h m Φ hΦ
      funext y
      rw [AddCharacter.inv_fourierVec,AddCharacter.fourierVec_twice h hΦ,neg_neg]
    hat_add := fun _ _ _ _ => AddCharacter.fourierVec_add _
    hat_smul := fun _ _ _ _ => AddCharacter.fourierVec_smul _ _
    hat_vecT := by
      intro ψ h m Φ _ g y
      unfold vecT
      rw [AddCharacter.fourierVec_vecMul,nu_apply,Complex.cpow_neg_one,
        ← Matrix.vecMul_transpose]; rfl }


theorem fourierScale : FourierScale K := by
  constructor
  intro ψ h a m Φ _ y
  rw [AddCharacter.scale_fourierVec h, Fintype.card_fin]
  congr 1
  let x := uvol a
  have hx : 0 ≤ x := (uvol_pos _).le
  rw [nu_apply,detNorm_scalar, Real.coe_sqrt]
  change (↑√x : ℂ)^m = (↑(x ^ m) : ℂ) ^ (1/2:ℂ)
  have e : √x ^ m = √(x ^ m) := by
    rw [← Real.sqrt_sq (show 0 ≤ √x ^ m by positivity), pow_right_comm,Real.sq_sqrt hx]
  rw [← Complex.ofReal_pow, e, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (pow_nonneg hx _)]
  push_cast
  rfl

theorem crossingInput : CrossingInput := by
  exact
  { gk := GK.theory
    unique := Mirabolic.uniqueness
    embed := Mirabolic.embeddingTheory
    sum := sumTheory
    exp := BZ.exponentBound
    basic := BZ.basicTheory
    fourier := fun k _ _ _ _ _ => fourier k
    jacobian := fun k _ _ _ _ _ => jacobian k
    classification := BZ.classification
    wh := BZ.whTheory
    wind := BZ.whInduction
    assoc := BZ.lowerAssociation }

end OAI.NumberTheory.Langlands.FiniteRS
