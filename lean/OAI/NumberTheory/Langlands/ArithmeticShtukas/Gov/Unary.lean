module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Radiance

/-!
# Nominality on a unary promotion appointment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable {g : Config F}
variable [Serre.Available.{0}]

variable {W I : Type}

def Gov.Unary (H : Gov g W L) (D : Depot L) (U : UFrame I)
    (d : District g W I) : Prop :=
  ∀ {i} {p : Palette g.clock U} {m : H.Pad U} {col},
    d.Pal i p →
    (H.bureau.patch d p.toRamp).Apt p.shape p.shape m →
    Paints U d.r p.toRamp col →
    (D.hub (H.years I) p.shape m).P.Nominal (StarPower.polar col p.shape)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
