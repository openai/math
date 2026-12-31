module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Presentation
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam

/-!
# Finite presentation with ramification
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} (P : Prolong K ι v)

open UpperRam

/-- Data for one finite place. -/
structure Data where
  S : Presentation P
  upper : UpperRam S.W
  left (r : ℝ) : upper.ram r = ⨅ t < r, upper.ram t
  image (r : ℝ) : (upper.ram r).map S.π.toMonoidHom = ram r

namespace Data

open Langlands

variable {P} (X : Data P)
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- Supplies the model of the local API. -/
def model : FinitePlaceModel v.Comp (ZF K ι) where
  W := X.S.W
  ram := X.upper
  proj := X.S.π
  loc := P.D.subtypeₜ.comp X.S.joint

/-- Contact law before extending to other fields. -/
def Formula [HasContact K] : Prop :=
  ∀ (m : ℕ), P.fieldContact.restrict {z | z.1.toAdd = m * step v} =
    ENNReal.ofReal (step v) • mapOffOne X.model.loc (kernelSlice X.model.W m)

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Data
