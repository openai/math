module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SeamsReindex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeamsMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceConst
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPSupport

/-!
# Slots lift to a joint constant space
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι κ : Type} {S : Space}

namespace Slots.Seams

variable {A : Slots G ι S}

theorem exists_lift (h : A.Seams) [Infinite κ] (L : S.Subspace)
    {σ : κ → ι} (hσ : Function.Injective σ)
    (hm : ∀ p k f, L.mem (A.core p (.single (σ k) f))) :
    ∃ B : Slots G κ L.space, B.Seams ∧ B.map L.emb.toHom = A.reindex σ ∧
      B.number = A.number := by
  have ha := h.reindex hσ
  have mem (p : Pack) (F : MP G κ) : L.mem ((A.reindex σ).core p F) := by
    apply MP.support_induction F
    · simpa only [core_reindex, Finsupp.mapDomain_zero, Finsupp.single_zero]
        using hm p (Classical.arbitrary κ) 0
    · intro f g hf hg
      rw [ha.mds.sup]
      exact L.sup hf hg
    · intro k _
      rw [core_reindex, Finsupp.mapDomain_single]
      exact hm ..
  let B : Slots G κ L.space := ⟨fun p F => L.ofMem _ (mem p F)⟩
  have e : B.map L.emb.toHom = A.reindex σ := rfl
  refine ⟨B, (B.seams_map_iff L.emb).mp ?_, e, ?_⟩
  · rw [e]; exact ha
  · rw [← B.number_map L.emb, e, h.number_reindex hσ]

theorem exists_const (h : A.Seams) [Infinite κ] (H : Set S.Gauge)
    {σ : κ → ι} (hσ : Function.Injective σ)
    (hm : ∀ g ∈ H, ∀ p k f, g (A.core p (.single (σ k) f)) = 0) :
    ∃ B : Slots G κ (S.const H).space, B.Seams ∧
      B.map (S.const H).emb.toHom = A.reindex σ ∧ B.number = A.number :=
  h.exists_lift _ hσ fun p k f => (S.const_mem H _).mpr (fun g hg => hm g hg p k f)

end Slots.Seams

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
