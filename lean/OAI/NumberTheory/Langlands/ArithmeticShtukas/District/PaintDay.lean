module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paints
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bureau
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Horizontal paint
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace District

variable {W : Type}

def HasPaint (d : District g W I) (U : UFrame I) : Prop :=
  ∀ ⦃x⦄, d.Eligible U x → ∃ col, Paints U d.r x col

lemma county_hasPaint {c : County g K I} (hc : c.OK U) : c.district.HasPaint U := by
  intro x hx
  apply exists_paints
  intro a ha
  cases c with
  | absolute p =>
    obtain ⟨t, _, ht⟩ := hx.all a ha
    refine ⟨g.clock.shift (-p.vista.r) t, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [ht] with j e
    rw [e]
    rfl
  | long p => exact LongPlan.OK.rel hc (hx.all a ha)

lemma generic_hasPaint : (g.district s I).HasPaint U := by
  intro x hx
  apply exists_paints
  intro a ha
  obtain ⟨t, ht, _⟩ := hx.all a ha
  use t
  change Tendsto (fun j => g.clock.shift (-0) (x.col a j)) _ _
  simp only [neg_zero, ClockData.shift_zero]
  exact ht

end District
end OAI.NumberTheory.Langlands.ArithmeticShtukas
