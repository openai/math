module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Definition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Base
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-! # Existence of Néron models: API -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Interface for Néron models over the base curves. -/
class Neron : Prop where
  /-- Existence. -/
  exists_model (B : Base) (A : AGp (Sp B.K)) (a : A.AbVar) :
    Nonempty (NeronModel B.η.hom A)
  /-- Quasiprojectivity. -/
  qp (B : Base) {A : AGp (Sp B.K)} (a : A.AbVar) (N : NeronModel B.η.hom A) :
    IsQuasiProjective N.G.alg.π
  /-- Good reduction on some nonempty open. -/
  ab_var (B : Base) {A : AGp (Sp B.K)} (a : A.AbVar) (N : NeronModel B.η.hom A) :
    ∃ U : B.X.Opens, genericPoint B.X ∈ U ∧ (N.G.baseChange U.ι).AbVar
  /-- Points over DVRs of ramification index one. -/
  dvr (B : Base) {A : AGp (Sp B.K)} (a : A.AbVar) (N : NeronModel B.η.hom A)
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {F : Type} [Field F] [Algebra R F] [IsFractionRing R F]
    (v : B.V) (φ : v.O →+* R)
    (he : (IsLocalRing.maximalIdeal v.O).map φ = IsLocalRing.maximalIdeal R)
    {s : B.X.pt R} {t : B.X.pt F}
    (hs : v.localPt.map φ = s) (ht : s.map (algebraMap R F) = t) :
    Function.Bijective (N.G.map _ ht)

end OAI.AlgebraicGeometry.FunctionFieldBSD
