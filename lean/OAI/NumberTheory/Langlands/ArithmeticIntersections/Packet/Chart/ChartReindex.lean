module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-!
# Reindexing charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
variable {G ι κ υ : Type} [TopologicalSpace G] [MeasurableSpace G]

namespace Chart

variable (P : Chart G ι) (f : MP G ι) (σ : ι → κ)

theorem reindex_cut : (P.cut f).reindex σ = (P.reindex σ).cut (f.mapDomain σ) := by
  refine Chart.ext rfl ?_
  exact Finsupp.mapDomain_add

@[simp] theorem reindex_chart (p : Pack) :
    (p.chart : Chart G ι).reindex σ = p.chart :=
  Chart.ext rfl (Finsupp.mapDomain_zero (f := σ))

@[simp] theorem reindex_id : P.reindex id = P :=
  Chart.ext rfl Finsupp.mapDomain_id

theorem reindex_reindex (τ : κ → υ) : (P.reindex σ).reindex τ = P.reindex (τ ∘ σ) :=
  Chart.ext rfl Finsupp.mapDomain_comp.symm

theorem exists_reindex {P : Chart G ι} {σ : κ → ι} (hσ : Function.Injective σ)
    (h : ↑P.base.support ⊆ range σ) :
    ∃ Q : Chart G κ, Q.reindex σ = P :=
  ⟨⟨P.pack, P.base.comapDomain σ hσ.injOn⟩,
    Chart.ext rfl (Finsupp.mapDomain_comapDomain σ hσ P.base h)⟩

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

@[simp] theorem width_reindex : (P.reindex σ).width = P.width := by simp [width]

end Chart

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
