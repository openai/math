module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Launch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Aura

/-!
# Accredited brokers can launch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Aero Supply Emission DG

class HeroLaw : Prop where
  launch [Serre.Available.{0}] [Db.Law]
      {F : Type} [Field F] [NumberField F]
      {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
      {A : Air g K}
      {Y X : Galaxy g K} {q p : Pole g K}
      {b : Spark g} {a : Pilot q p} {s : Droit}
      {M : Type} [GeneralizedBooleanAlgebra M] {br : A.Broker b a M}
      {Yf : A.Feed Y} {Xf : A.Feed X} {Ω : M}
      (k : br.Boarding Yf Xf s Ω) (h : br.Accredits) :
    Nonempty A.Spool ∧ ∀ e, br.Launch Yf Xf s Ω e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
