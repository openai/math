module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Relative
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AuthenticPolicy.FullPolicy

/-! Rephrase `permitted` via `Relative.kernel`. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open GlobalLanglandsGroup Relative

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
  {S : Finset Nat.Primes}

theorem Relative.mem_kernel (x : K) :
    x ∈ kernel g K S ↔
      ∀ y, ∃ z : KF K g.i, z.val = y*x*y⁻¹ ∧
        ∃ a ∈ Idele.finiteUnits g.E,
          (∀ v : FinPlace g.E, v.p ∈ S → a v.toPlace = 1) ∧
          IdeleClass.mk g.E a = picard K g.i (1, z) := by
  constructor
  · intro h y
    obtain ⟨z, ⟨a, ha, hp⟩, e⟩ := h y
    obtain ⟨ha,hv⟩ := (mem_offUnits _ a).mp ha
    exact ⟨z, e, a, ha, hv, hp⟩
  · intro h y
    obtain ⟨z, e, a, ha, hv, hp⟩ := h y
    exact ⟨z, ⟨a, (mem_offUnits _ a).mpr ⟨ha,hv⟩, hp⟩, e⟩

theorem AuthenticPolicy.permitted' [Evaluators K] [LevelPolicy K] [AuthenticPolicy g K]
    (s : g.S₀ ⊆ S) :
    ∃ L : LieQuotient K, L.kernel ≤ KF K g.i ∧
      policyLevel K S = L.kernel ⊓ kernel g K S := by
  obtain ⟨L,hL,he⟩ := permitted (g := g) (K := K) s
  refine ⟨L,hL,?_⟩
  ext x
  rw [he, Subgroup.mem_inf, mem_kernel]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
