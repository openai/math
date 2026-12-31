module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tally

/-!
# Earnings on full poles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Supply Emission DG

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]


variable [Serre.Available.{0}] [Db.Law]
    (A : Air g K) {Ξ : Galaxy g K}

/-- Beam issuance on every regular exercise — the wage reprise interface. -/
def Earnings (o : Payroll A.D A.gov Ξ) : Prop :=
  ∀ {v n i j} {x y : Swatch g},
    Trial A.gov v n x y i j →
    ∀ {p : Aero.Pole g K}, p.Full Ξ v → ∀ c u,
      Counts A.f mainU x.shape i.data A.mode
        (o.wide v c (x.palette mainU) (y.palette mainU) i j p.d p.good u)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
