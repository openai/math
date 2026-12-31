module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Forecast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Cuts

/-!
# Thick portions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open MeasureTheory CategoryTheory

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} {V : Set G} {m : Jordan μ}

lemma Cuts.drops {C : Type*} [Category* C] [Preadditive C]
    {x : Jordan μ → C} (cuts : Cuts (Thick V) x)
    (h : Thick V m) (p : Finpartition m) :
    Dealt (x m) (fun i : Mizzle.drops p => x i) := by
  classical
  have e : Mizzle.drops p = p.parts.filter (Thick V) := by
    ext k
    rw [Finset.mem_filter]
    exact ⟨fun hk => ⟨(mem_drops.mp hk).1,h.drop hk⟩,
      fun a => mem_drops.mpr ⟨a.1,a.2.1⟩⟩
  rw [e]
  exact cuts.deal h p

variable [IsFiniteMeasureOnCompacts μ]

lemma Thick.void (h : Thick V m)
    {d} (le : d ≤ m) (n : ¬ Thick V d)
    {c} (sub : c ≤ d) :
    μ.real c = 0 := by
  have u : (d : Set G) ⊆ V := Set.Subset.trans (show (d : Set G) ⊆ m from le) h.2
  have np : ¬ 0 < μ.real d := fun t => n ⟨t,u⟩
  have fin : μ d ≠ ⊤ := (lt_of_le_of_lt (measure_mono subset_closure)
    (d.isJordan.compact.measure_lt_top)).ne
  exact le_antisymm ((measureReal_mono sub fin).trans (not_lt.mp np)) measureReal_nonneg

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
