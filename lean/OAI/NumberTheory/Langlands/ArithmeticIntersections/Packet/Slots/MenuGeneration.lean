module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuCovariance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotReindex
import Mathlib.Data.Finset.Sort

/-!
# Generating triangles from menu indiscernibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι κ υ : Type} {S : RankPP Mat}

namespace Slots

variable {A : Slots G ι S} {P Q P' Q' : Chart G ι}

theorem Covariant.menu_eq (h : A.Covariant)
    (e : P.wire ≠ Q.wire) (e' : P'.wire ≠ Q'.wire)
    (hp : P.width = P'.width) (hq : Q.width = Q'.width)
    [Fintype κ] (X Y : κ → MP G ι) :
    (A.box P Q).size (A.menu P Q X Y) =
      (A.box P' Q').size (A.menu P' Q' X Y) := by
  simpa [MP.zoom_one] using h e e' 1 1 (by simpa) (by simpa) X Y

variable [LinearOrder ι] {E : Set ι}

private theorem exists_shift (hE : E.Infinite) (υ : Type) [LinearOrder υ] [Finite υ] :
    ∃ j : υ → ι, StrictMono j ∧ ∀ k, j k ∈ E := by
  let := Fintype.ofFinite υ
  obtain ⟨t, ht, hcard⟩ := hE.exists_subset_card_eq (Fintype.card υ)
  let e := (Fintype.orderIsoFinOfCardEq υ rfl).symm
  exact ⟨t.orderEmbOfFin hcard ∘ e, (t.orderEmbOfFin hcard).strictMono.comp e.strictMono,
    fun k => ht <| Finset.orderEmbOfFin_mem t hcard (e k)⟩

namespace MenuIndisc

theorem sampler_reindex_eq (h : A.MenuIndisc)
    [LinearOrder υ] [Finite υ] {σ τ : υ → ι} (hσ : StrictMono σ) (hτ : StrictMono τ)
    [Fintype κ] (P Q : Chart G υ) (i : κ → υ) (s t : κ → Strip G) :
    (A.box (P.reindex σ) (Q.reindex σ)).size
        (A.sampler (P.reindex σ) (Q.reindex σ) (σ ∘ i) s t) =
      (A.box (P.reindex τ) (Q.reindex τ)).size
        (A.sampler (P.reindex τ) (Q.reindex τ) (τ ∘ i) s t) := by
  rw [← sampler_reindex, ← box_reindex, ← sampler_reindex, ← box_reindex]
  exact h hσ hτ P Q _ _

variable [S.Complete]

theorem generate_pack (h : A.MenuIndisc) (hE : E.Infinite) (p q : Pack) (f : Profile G) :
    A.triOn p.chart q.chart f E = A.tri p.chart q.chart f := by
  apply triOn_eq_of_movable
  intro κ _ i s t
  obtain ⟨j, hj, hjE⟩ := exists_shift hE (range i)
  refine ⟨j ∘ rangeFactorization i, fun k => hjE _, ?_⟩
  have v : StrictMono ((↑) : range i → ι) := fun _ _ hk => hk
  simpa only [Chart.reindex_chart] using!
    h.sampler_reindex_eq v hj p.chart q.chart (rangeFactorization i) s t

theorem generate (h : A.MenuIndisc) (cov : A.Covariant)
    (hpq : P.wire ≠ Q.wire) (hE : E.Infinite) (f : Profile G) :
    A.triOn P Q f E = A.tri P Q f := by
  apply triOn_eq_of_movable
  intro κ _ i s t
  obtain ⟨x, -⟩ := hE.nonempty
  let F := insert x (range i)
  let i' : κ → F := fun k => ⟨i k, mem_insert_of_mem x (mem_range_self _)⟩
  let τ : ι → F := fun _ => ⟨x, mem_insert ..⟩
  have : Finite F := ((finite_range i).insert x).to_subtype
  obtain ⟨j, hj, hjE⟩ := exists_shift hE F
  refine ⟨j ∘ i', fun k => hjE _, ?_⟩
  let P' := P.reindex τ
  let Q' := Q.reindex τ
  have this (σ : F → ι) :
      (A.box P Q).size (A.sampler P Q (σ ∘ i') s t) =
        (A.box (P'.reindex σ) (Q'.reindex σ)).size
          (A.sampler (P'.reindex σ) (Q'.reindex σ) (σ ∘ i') s t) := by
    apply cov.menu_eq hpq
    · exact hpq
    · simp [P']
    · simp [Q']
  have v : StrictMono ((↑) : F → ι) := fun _ _ hk => hk
  exact (this (↑)).trans <| (h.sampler_reindex_eq v hj P' Q' i' s t).trans (this j).symm

end MenuIndisc

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
