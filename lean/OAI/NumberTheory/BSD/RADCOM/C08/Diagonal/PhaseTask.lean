module
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Rotor
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceDefs

/-!
# Bridge: universal price for phase RFs, before fullness
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

class C08.PhasePriceTheory [EvalTheory] : Prop where
  bridge {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
    {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Prefull R) :
    R.rotor.HasTapes ∧
    (∀ w, ∀ {P : Profile G}, P.Lsc → F.h w P = R.rotor.price.cost w P) ∧
    (∀ {P : Profile G}, F.Test P ↔ R.rotor.price.Regular P)

namespace PhaseRF.Prefull

variable [EvalTheory] [C08.PhasePriceTheory]
variable {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
  {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
  (h : F.Prefull R)

include h

theorem hasTapes : R.rotor.HasTapes :=
  (C08.PhasePriceTheory.bridge h).1

theorem h_eq_price (w) {P : Profile G} (hP : P.Lsc) :
    F.h w P = R.rotor.price.cost w P :=
  (C08.PhasePriceTheory.bridge h).2.1 _ hP

theorem test_iff {P : Profile G} : F.Test P ↔ R.rotor.price.Regular P :=
  (C08.PhasePriceTheory.bridge h).2.2

end PhaseRF.Prefull
end OAI.NumberTheory.BSD.RADCOM
