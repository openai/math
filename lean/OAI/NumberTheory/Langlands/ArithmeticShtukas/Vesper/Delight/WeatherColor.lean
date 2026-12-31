module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Tenant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Balmy
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
open Filter _root_.Topology

variable {I : Type} {U : UFrame I} {f : Face} {v : I → Vesper l y} {fits P}

lemma Delight.singing (h : Delight U f v fits P) {c} (hc : c ∈ f) :
    ∃ B : ℝ, ∀ᶠ i in U.f,
      (v i).Singing c ∧ ‖(v i).base.colors c‖ ≤ B := by
  obtain ⟨_,_,g,q,-⟩ := h.has
  have ch := q.climate.chamber c hc
  have color : Tendsto (fun i => (v i).base.colors c) U.f (𝓝 (g.colors c)) :=
    q.climate.colors c hc
  have side : ∀ᶠ i in U.f, (v i).base.side c = g.side c := q.climate.side c hc
  obtain ⟨B,hB⟩ := exists_gt ‖g.colors c‖
  refine ⟨B,?_⟩
  filter_upwards [h.tunes _ (Finset.mem_image_of_mem Prod.fst hc), color.eventually ch.1.eventually,
    color.eventually ch.2.eventually, side,
    color.norm.eventually (ge_mem_nhds hB)] with i tune a b e d
  exact ⟨⟨tune,e.symm ▸ And.intro a b⟩,d⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
