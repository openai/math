module

public import OAI.NumberTheory.Langlands.FRep.Cocycles
public import OAI.NumberTheory.Langlands.FRep.Action

/-!
# Classes trivialized by periods

No topology is required on the period ring. Vanishing after period extension
is expressed directly by existence of a coboundary there. (With topologies
and continuous actions chosen, this also expresses vanishing in continuous
cohomology; there is no difference as to this degree-one kernel.)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k E G : Type} [Field k] [Field E] [Algebra k E] [Group G]
    [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalRing E]
    (X : FRep E G)
    {A : Type} [AddCommGroup A] [Module k A] (σ : Representation k G A)

/-- Cocycles trivialized by tensoring with a period `a`. -/
def trivializedZ (a : A) : Submodule E X.Z1 where
  carrier := {c | ∃ x, ∀ g, PT.tmul k E (c g) a = X.diag σ g x - x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro c d ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, fun g => by simp [hx, hy]; abel⟩
  smul_mem' := by
    rintro e c ⟨x, hx⟩
    exact ⟨e • x, fun g => by simp [hx, smul_sub]⟩

/-- Classes trivialized by tensoring with a period `a`.
Only intended to use with invariant `a`; see `mkH1_mem_trivialized`. -/
def trivialized (a : A) : Submodule E X.H1 := (X.trivializedZ σ a).map X.mkH1

lemma mkH1_mem_trivialized {a : A} (ha : ∀ g, σ g a = a) (c : X.Z1) :
    X.mkH1 c ∈ X.trivialized σ a ↔ ∃ x, ∀ g, PT.tmul k E (c g) a = X.diag σ g x - x := by
  constructor
  · rintro ⟨d, ⟨x, hx⟩, h⟩
    obtain ⟨y, hy⟩ := (mkH1_eq_mkH1 c d).mp h.symm
    refine ⟨x + PT.tmul k E y a, fun g => ?_⟩
    rw [sub_eq_iff_eq_add.mp (hy g)]
    simp only [map_add, map_sub, diag_tmul, ha, LinearMap.add_apply, LinearMap.sub_apply, hx]
    abel
  · exact fun h => ⟨c, h, rfl⟩

end OAI.NumberTheory.Langlands.FRep
