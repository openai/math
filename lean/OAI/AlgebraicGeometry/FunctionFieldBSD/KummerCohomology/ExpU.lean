module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Level
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Frame

/-!
# Constant coefficients to units via a Kummer root
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


variable {X : Scheme.{0}} {n : ℕ}

abbrev switch (X : Scheme.{0}) (A : Type) [AddCommGroup A] (i : ℤ) :
    (AbSh.const (EtSite X) A).H i ≃+ Et.cohom A X i :=
  OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Constant.switch (EtSite X) A i

/-- From constant étale cohomology to G_m cohomology, using μ coordinates z. -/
def expU (z : KummerRoot.On n X) (i : ℤ) : Et.cohom (ZMod n) X i →+ HU X i :=
  (z.expSh.H i).comp (switch X (ZMod n) i).symm.toAddMonoidHom

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
