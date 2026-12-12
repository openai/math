module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Variety
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# SampleSpaces with fixed field
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

open scoped TensorProduct

structure AffineChart (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] where
  A : Type
  [ring : CommRing A]
  [alg : Algebra E A]
  [rat : Algebra ℚ A]
  [smooth : Algebra.Smooth E A]
  geometric (F : Type) [Field F] [Algebra E F] : IsDomain (A ⊗[E] F)
  a : Sol (algebraMap E ℂ) A

attribute [instance] AffineChart.ring AffineChart.alg AffineChart.rat AffineChart.smooth

namespace AffineChart

abbrev H (U : AffineChart E) : Hall where
  E := E
  A := U.A
  geometric := U.geometric
  a := U.a

abbrev Pt (U : AffineChart E) := U.H.Pt

variable (U V : AffineChart E)

instance : IsDomain U.A := PeriodBounds.MarkedSystems.instIsDomainA U.H
@[reducible] instance : Var U.Pt := AG.instVarPt U.H
@[reducible] instance : QForm U.Pt := AG.instQFormPt U.H
open _root_.AlgebraicGeometry in
instance : Smooth (model U.Pt).π := AG.instSmoothπModelPt U.H
instance : PathConnectedSpace U.Pt := Hall.instPathConnectedSpacePt U.H
instance : StronglyLocallyContractibleSpace U.Pt := Hall.instStronglyLocallyContractibleSpacePt U.H

variable {U V}

/-- Between huts, MarkedSystems morphisms and algebra maps are the same. -/
def hom (f : V.A →ₐ[E] U.A) : Hom U.H V.H where
  ψ := f.toRingHom
  le := le_rfl
  comm := f.commutes

def algHom (f : Hom U.H V.H) : V.A →ₐ[E] U.A :=
  { f.ψ with commutes' := f.comm }

@[simp] lemma algHom_hom (f : V.A →ₐ[E] U.A) : algHom (hom f) = f := rfl
@[simp] lemma hom_algHom (f : Hom U.H V.H) : hom (algHom f) = f := rfl
@[simp] lemma hom_ψ (f : V.A →ₐ[E] U.A) : (hom f).ψ = f.toRingHom := rfl
@[simp] lemma algHom_apply (f : Hom U.H V.H) (a) : algHom f a = f.ψ a := rfl

end AffineChart
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
