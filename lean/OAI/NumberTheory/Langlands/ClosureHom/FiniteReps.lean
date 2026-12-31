module

public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.NumberTheory.Langlands.OpenSubgroup

@[expose] public section
namespace OAI.NumberTheory.Langlands.ClosureHom

variable {K L : Type} [Field K] [Field L] [PerfectField K]

/-- Lifts of a fixed embedding up to pre-composition by a given open subgroup admit
finitely many representatives. -/
theorem finite_auto_reps (f : K →+* L) (S : OpenSubgroup (AbsGal K)) :
    ∃ A : Set (ClosureHom K L), A.Finite ∧ (∀ α ∈ A, α.base = f) ∧
      ∀ β : ClosureHom K L, β.base = f →
        ∃ α ∈ A, ∃ σ : S, α.comp (auto σ) = β := by
  let r (i : AbsGal K ⧸ S.toSubgroup) := (of f).comp (auto i.out)
  refine ⟨Set.range r, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨_, rfl⟩
    rfl
  intro β h
  obtain ⟨τ, rfl⟩ := (of f).exists_auto β h.symm
  let i : AbsGal K ⧸ S.toSubgroup := τ
  have ht : i.out⁻¹ * τ ∈ S.toSubgroup :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' i)
  refine ⟨_, Set.mem_range_self i, ⟨_, ht⟩, ?_⟩
  simp only [r, comp_assoc, ← auto_mul, mul_inv_cancel_left]

end OAI.NumberTheory.Langlands.ClosureHom
