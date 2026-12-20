module
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Landing
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Tour

/-!
# Trim and cold-price services
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Stamp

open OAI.NumberTheory.HeckeWeil.T Filter Topology

/-- Unmarked price convergence on ordinary finite tensors suffices
for convergence on any fixed scored tensor. -/
class ColdTransfer : Prop where
  common {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
      {τ : Type} (D : Decor τ) (P : Price Site (Tariff.cold ℚ)) (s : Spec S)
      (h : ∀ {X : Type} [Finite X] (L : OAI.NumberTheory.Transcendence.Tensor.Layout Site X) (T : X → ℚ),
        Tendsto (fun q : S.Pair => q.2.real L (fun x => (T x : K))) s.u (𝓝 (P.real L T))) :
    s.Common (D := D) (fun g => (D.quote P g).unbotD 0)

end Stamp
end OAI.NumberTheory.BSD.RADCOM
