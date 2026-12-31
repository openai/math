module

public import OAI.GroupTheory.Langlands.GC.Fields
public import OAI.GroupTheory.Langlands.GC.Induced

/-!
# Inclusions over the finite cover
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

variable {G J Δ : Type} [Group G] [TopologicalSpace G]
  [Group Δ]

/-- Furnish an inclusion over a finite cover from a commuting quotient diagram. -/
theorem via {G' J' : Type}
    (c : Cover G Δ) (P : Subgroup Δ) (i : J' → G')
    (a : G' → G) (b : J' → J) (j : J → G)
    (sa : Function.Surjective a) (sb : Function.Surjective b)
    (sq : ∀ x, j (b x) = a (i x))
    (h : ∀ x, (∃ y, i y = x) ↔ c.q (a x) ∈ P)
    (x) :
    (∃ y, j y = x) ↔ c.q x ∈ P := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := sb y
    rw [sq]
    exact (h _).mp ⟨_,rfl⟩
  · obtain ⟨x,rfl⟩ := sa x
    intro hx
    obtain ⟨y,rfl⟩ := (h _).mpr hx
    exact ⟨_,sq y⟩

namespace Layer

open NumberTheory.Langlands

open Filter

variable {K L E : Type} [Field K] [Field L] [Field E]
  (f : Layer K L) (P : Subgroup f.Δ)

def sub : OpenSubgroup (AbsGal K) :=
  ⟨P.comap f.q, isOpen_iff_mem_nhds.mpr fun g (hg : f.q g ∈ P) ↦
    (f.locally_constant g).mono fun _ e ↦ show f.q _ ∈ P from e.symm ▸ hg⟩

theorem self : f.r.range = (f.sub ⊥).toSubgroup :=
  SetLike.ext fun _ ↦ f.mem

variable [CharZero K] [CharZero E]
  (r : ClosureHom K E) (fin : r.base.Finite)
  (h : r.range = (f.sub P).toSubgroup)

omit [CharZero K] [CharZero E] in
include h in
theorem preimage (x) : (∃ y, r.galMap y = x) ↔ f.q x ∈ P := by
  change x ∈ r.range ↔ _
  rw [h]; rfl

abbrev incl :=
  Incl.ofCompact f.cover P r.galMap (r.injective_galMap fin) (f.preimage P r h)

theorem over : Incl.Over f.cover P (f.incl P r fin h) :=
  f.preimage P r h

end Layer

end OAI.GroupTheory.Langlands.GC
