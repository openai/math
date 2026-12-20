module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Loeb.Core
public import Mathlib.Order.Filter.Pi

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
namespace OAI.NumberTheory.BSD.C05


namespace Loeb

/-- Index for all the sample ultraproducts. -/
abbrev Index := Ultrafilter ℕ → ℕ

/-- Fixed ultrafilter for all sample ultraproducts. -/
def ultra : Ultrafilter Index := Ultrafilter.of (Filter.pi (fun u : Ultrafilter ℕ => u.toFilter))

lemma map_ultra_eval (u : Ultrafilter ℕ) :
    ultra.map (fun x => x u) = u := by
  have h : Tendsto id ultra.toFilter (Filter.pi (fun u : Ultrafilter ℕ => u.toFilter)) :=
    tendsto_id.mono_right (Ultrafilter.of_le _)
  exact Ultrafilter.eq_of_le (tendsto_pi.mp h u)

lemma exists_map_ultra {α : Type*} [Countable α] (u : Ultrafilter α) :
    ∃ f : Index → α, ultra.map f = u := by
  have : Nonempty α := u.toFilter.nonempty_of_neBot
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α
  refine ⟨Function.invFun e ∘ (fun x => x (u.map e)), ?_⟩
  rw [← Ultrafilter.map_map, map_ultra_eval, Ultrafilter.map_map,
    (Function.leftInverse_invFun he).id, Ultrafilter.map_id]

variable {S : Samples} {P : OpenProb}
variable (L : Loeb S P)

/-- Series representing a point. -/
def seq (x : P.Ω) : Index → S.Space :=
  (exists_map_ultra (L.point x)).choose

lemma map_ultra_seq (x : P.Ω) : ultra.map (L.seq x) = L.point x :=
  (exists_map_ultra _).choose_spec

/-- Characterize limit observables using the fixed ultrafilter. -/
lemma realizes_iff {α : Type*} [TopologicalSpace α] {f : S.Space → α} {F : P.Ω → α} :
    L.Realizes f F ↔ ∀ x, Tendsto (fun i => f (L.seq x i)) ultra (𝓝 (F x)) := by
  refine forall_congr' fun x => ?_
  rw [← L.map_ultra_seq x, Ultrafilter.coe_map]
  exact tendsto_map'_iff

end Loeb
end OAI.NumberTheory.BSD.C05
