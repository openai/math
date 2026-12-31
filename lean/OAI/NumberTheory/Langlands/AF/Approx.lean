module

public import OAI.NumberTheory.Langlands.AF.Rank
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.PreRange

/-!
# Approximation by PP pairs
-/

public section

namespace OAI.NumberTheory.Langlands.AF

variable {C D E : Ac} [Abel D] [Measured D] [Abel E] [Measured E]
  {X : C} {i : AF C D} {F G : AF D E} {r s : ℝ}

private theorem cont (hf : F.Scales r) (X : D) : Continuous (F.sub (X := X)) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨r, hf.nonneg⟩) (by
    intro p q
    rw [Sb.dist_eq, Sb.dist_eq]
    exact (hf.sbDist_mul p q).le)).continuous

theorem approximable_iff (p : Sb (i X)) :
    i.Approximable p ↔
      p ∈ closure {q | ∃ (Y Z : C) (f : Mor X Z) (g : Mor Y Z), i.preRange f g = q} := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨Y, Z, f, g, k⟩ := h ε he
    exact ⟨_, ⟨Y, Z, f, g, rfl⟩, by rwa [dist_comm, Sb.dist_eq]⟩
  · intro h ε he
    obtain ⟨_, ⟨Y, Z, f, g, rfl⟩, k⟩ := h ε he
    exact ⟨Y, Z, f, g, by rwa [← Sb.dist_eq, dist_comm]⟩

theorem isClosed_approximable (i : AF C D) (X) : IsClosed {p : Sb (i X) | i.Approximable p} := by
  simp_rw [approximable_iff]
  exact isClosed_closure

theorem approximable_preRange (i : AF C D) {Y Z : C} (f : Mor X Z) (g : Mor Y Z) :
    i.Approximable (i.preRange f g) :=
  (approximable_iff _).mpr (subset_closure ⟨Y, Z, f, g, rfl⟩)

namespace Approximable

variable {p : Sb (i X)}

theorem induction (hp : i.Approximable p)
    {motive : Sb (i X) → Prop}
    (base : ∀ {Y Z} (f : Mor X Z) (g : Mor Y Z), motive (i.preRange f g))
    (closed : IsClosed {x | motive x}) : motive p :=
  closure_minimal (by rintro _ ⟨_, _, f, g, rfl⟩; exact base f g)
    closed ((approximable_iff _).mp hp)

theorem sub (hp : i.Approximable p) (hf : F.Scales r) :
    (i.seq F).Approximable (F.sub p) := by
  refine hp.induction (motive := fun q => (i.seq F).Approximable (F.sub q)) ?_ ?_
  · intro Y Z f g
    rw [hf.exact.sub_preRange]
    exact approximable_preRange _ _ _
  · exact (isClosed_approximable (i.seq F) X).preimage (cont hf _)

attribute [local instance] RankMetric.orderClosedTopology

/-- Naturality extends to rank closures. -/
theorem sends (hp : i.Approximable p) (hf : F.Scales r) (hg : G.Scales s)
    (a : AT (i.seq F) (i.seq G)) :
    (a.app X).Sends (F.sub p) (G.sub p) := by
  refine hp.induction (motive := fun q => (a.app X).Sends (F.sub q) (G.sub q)) ?_ ?_
  · intro Y Z f g
    rw [hf.exact.sub_preRange, hg.exact.sub_preRange]
    exact a.sends_preRange _ _
  · exact isClosed_le (cont hf _) ((a.app X).continuous_pull.comp (cont hg _))

end Approximable

end OAI.NumberTheory.Langlands.AF
