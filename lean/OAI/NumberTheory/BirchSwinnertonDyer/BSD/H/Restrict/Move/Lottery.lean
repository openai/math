module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ultrafilter for high-probability events

Take an ultrafilter on the base (rounds), with a finite nonempty stage
lottery on each round. We want an ultrafilter on the total space
containing every event whose probabilities approach one along the
base ultrafilter. Equivalently, make every nonnegative variable with
vanishing means tend to zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move

open Filter Topology Finset
open scoped BigOperators

variable {α : Type}

/-- A high-probability lift to the total space. -/
structure Deck (u : Ultrafilter α) (β : α → Type) [∀ i, Fintype (β i)] where
  v : Ultrafilter (Sigma β)
  base : Tendsto (fun x : Sigma β => x.fst) v u
  vanish (f : Sigma β → ℝ) : 0 ≤ f →
    Tendsto (fun i => 𝔼 j, f ⟨i,j⟩) u (𝓝 0) → Tendsto f v (𝓝 0)

namespace Deck

variable (u : Ultrafilter α) (β : α → Type) [∀ i, Fintype (β i)]

private def probable : Filter (Sigma β) where
  sets := {S | ∃ f : Sigma β → ℝ, 0 ≤ f ∧
    Tendsto (fun i => 𝔼 j, f ⟨i,j⟩) u (𝓝 0) ∧
    ∀ᶠ i in u, ∀ j, f ⟨i,j⟩ < 1 → (⟨i,j⟩ : Sigma β) ∈ S}
  univ_sets := ⟨0,le_rfl, by simp, .of_forall fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := fun ⟨f,h,t,m⟩ k =>
    ⟨f,h,t,m.mono fun _ i j b => k (i j b)⟩
  inter_sets := fun ⟨f,h,t,m⟩ ⟨g,k,t',m'⟩ =>
    ⟨f+g,add_nonneg h k,
     by simpa [expect_add_distrib] using t.add t',
     (m.and m').mono fun _ i j b =>
      ⟨i.1 j ((le_add_of_nonneg_right (k _)).trans_lt b),
       i.2 j ((le_add_of_nonneg_left (h _)).trans_lt b)⟩⟩

variable [∀ i, Nonempty (β i)]

private instance : (probable u β).NeBot := by
  constructor
  intro k
  obtain ⟨f,h,t,m⟩ : ∅ ∈ probable u β := k.symm ▸ mem_bot
  apply not_le.mpr (show (0:ℝ)<1 from zero_lt_one)
  exact ge_of_tendsto t (m.mono fun _ i => le_expect univ_nonempty fun j _ =>
    not_lt.mp (i j))

theorem exists_lift : Nonempty (Deck u β) := by
  refine ⟨Ultrafilter.of (probable u β), ?_, fun f h t => ?_⟩
  · intro s hs
    rw [Filter.mem_map]
    apply Ultrafilter.of_le
    exact ⟨0,le_rfl,by simp, (eventually_mem_set.mpr hs).mono fun _ i _ _ => i⟩
  · rw [tendsto_order]
    refine ⟨fun _ k => .of_forall fun _ => k.trans_le (h _),fun a ha => ?_⟩
    apply Ultrafilter.of_le
    refine ⟨fun x => f x / a, fun x => div_nonneg (h x) ha.le, ?_,
      .of_forall fun _ _ => (div_lt_one ha).mp⟩
    simpa only [div_eq_mul_inv, ← expect_mul, zero_mul] using t.mul_const a⁻¹

end Deck
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move
