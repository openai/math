module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
## Sampling a spanning list
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

variable (k : Type*) {G V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The sample spans the whole range, expressed by induction. -/
def Sample (f : G → V) (l : List G) : Prop :=
  ∀ P : V → Prop, (∀ g ∈ l, P (f g)) → P 0 →
    (∀ x y, P x → P y → P (x + y)) → (∀ (a : k) x, P x → P (a • x)) → ∀ g, P (f g)

theorem exists_sample [FiniteDimensional k V] (f : G → V) :
    ∃ l, Sample k f l := by
  classical
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := k) (Set.range f)).mp
    (Module.Finite.iff_fg.mp inferInstance)
  choose j hj using (show ∀ x : s, ∃ g, f g = x from fun x => hs x.property)
  refine ⟨(Finset.univ : Finset (↥s)).toList.map j, fun P m z a b g => ?_⟩
  have h : f g ∈ Submodule.span k (s : Set V) := by
    rw [← e]; exact Submodule.subset_span ⟨_, rfl⟩
  refine Submodule.span_induction (p := fun x _ => P x) ?_ z
    (fun x y _ _ => a x y) (fun t x _ => b t x) h
  intro x hx
  exact (show f (j ⟨x,hx⟩) = x from hj _) ▸
    m _ (List.mem_map.mpr ⟨⟨x,hx⟩, by simp, rfl⟩)

end OAI.NumberTheory.Langlands.FRep
