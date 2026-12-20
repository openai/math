module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalPoly
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Completion


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison

open LocalPoly

variable {B : Base} (v : B.V)

abbrev integers := integralClosure v.Ô (AlgebraicClosure v.K)

def residueAction (m : ℕ) (σ : Gal v.K) : Prop :=
  ∀ x : integers v, ∃ y : integers v, y.val = σ x.val ∧ ¬ IsUnit (y^m - x)

class LocalSetup : Prop where
  localRing {B : Base} (v : B.V) : IsLocalRing (integers v)
  inertia_iff {B : Base} (v : B.V) (σ : Gal v.K) :
    residueAction v 1 σ ↔ inertia σ
  geometric_iff {B : Base} (v : B.V) (σ : Gal v.K) :
    residueAction v v.q σ ↔ geomFrob v.q σ
  exists_lift {B : Base} (v : B.V) : ∃ σ : Gal v.K, geomFrob v.q σ

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
