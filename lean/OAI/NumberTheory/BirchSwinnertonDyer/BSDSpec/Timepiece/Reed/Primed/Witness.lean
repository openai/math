module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Primed.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Exists
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Normalize

/-! Non-vacuity via arithmetic. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Primed

open BSD Common.Hodge SharedCat P2
open _root_.CategoryTheory CategoryTheory Limits

lemma gauge (C : Type 1) [SmallCategory C] [Abelian C] [Length C] [Length.Complete C] :
    Gauge (len : C → ℝ) where
  iso := (Length.std C).iso'
  nonneg := len_nonneg
  zero _ := ⟨fun h => Length.faithful h, (Length.std C).zero'⟩
  exact _ := (Length.std C).exact'
  complete _ := ⟨inferInstance, fun _ _ => rfl, inferInstance⟩

lemma Cell.gauss {p : Nat.Primes} {R : Realization} [R.World] (B : Cell R p) :
    Gauss B.stack :=
  B.tuned.gauss B.wide

theorem witness' (p : Nat.Primes) :
    ∃ (C : Type 1) (_ : SmallCategory C) (_ : Abelian C)
      (len : C → ℝ) (L : Levels) (M : Type) (W : Windows p len L)
      (S : Stack (Cp p) M W), Gauge len ∧ L.set = Set.univ ∧ Gauss S := by
  obtain ⟨R, _, _⟩ := Realization.exists_world 1 zero_lt_one
  let B := Cell.full R p 0 0
  exact ⟨_, _, _, _, _, _, _, B.stack, gauge _, rfl, B.gauss⟩

end Primed
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
