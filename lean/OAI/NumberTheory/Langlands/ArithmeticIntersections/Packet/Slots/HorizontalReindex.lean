module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ArrowTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotReindex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor

/-!
# Horizontal arrows on restricting epochs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {κ : Type} {σ : κ → ι}
variable {P Q : Chart G κ}

section

variable {S : PP Mat} {A : Slots G ι S} {a : Cut S}

lemma Horizontal.reindex (ha : A.Horizontal (P.reindex σ) (Q.reindex σ) a) :
    (A.reindex σ).Horizontal P Q a where
  hom := by rw [obj_reindex,obj_reindex]; exact ha.hom
  slot_le X := by rw [slot_reindex,slot_reindex]; exact ha.slot_le _

lemma HIso.reindex (ha : A.HIso (P.reindex σ) (Q.reindex σ) a) :
    (A.reindex σ).HIso P Q a :=
  ⟨ha.horizontal.reindex,ha.rev_horizontal.reindex⟩

lemma ontoAt_reindex (A : Slots G ι S) (σ : κ → ι) (P Q) (a) (i) :
    (A.reindex σ).OntoAt P Q a i ↔ A.OntoAt (P.reindex σ) (Q.reindex σ) a (σ i) := by
  simp only [OntoAt, slot_reindex, Finsupp.mapDomain_single]

lemma res_reindex (A : Slots G ι S) (σ : κ → ι) (Q X a) :
    (A.reindex σ).res Q X a = A.res (Q.reindex σ) (X.mapDomain σ) a := by
  rw [res,res,proj_reindex]

end

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {a : Cut S} [A.DetectionLaws]

namespace Seams

variable [Infinite κ] (h : A.Seams)
include h

lemma detects_reindex (hσ : Function.Injective σ) :
    A.Detects (Set.range fun X : MP G κ => X.mapDomain σ) := by
  apply (h.detects (Set.infinite_range_of_injective hσ)).mono
  rintro _ ⟨_, ⟨i,rfl⟩, f, rfl⟩
  exact ⟨.single i f, Finsupp.mapDomain_single⟩

lemma horizontal_reindex_iff (hσ : Function.Injective σ) :
    (A.reindex σ).Horizontal P Q a ↔ A.Horizontal (P.reindex σ) (Q.reindex σ) a := by
  refine ⟨fun ha => (h.detects_reindex hσ).horizontal ?_ ?_,fun ha => ha.reindex⟩
  · rw [← obj_reindex,← obj_reindex]; exact ha.hom
  · rintro _ ⟨X,rfl⟩
    rw [← slot_reindex,← slot_reindex]
    exact ha.slot_le X

lemma hiso_reindex_iff (hσ : Function.Injective σ) :
    (A.reindex σ).HIso P Q a ↔ A.HIso (P.reindex σ) (Q.reindex σ) a :=
  ⟨fun ha => ⟨(h.horizontal_reindex_iff hσ).mp ha.horizontal,
    (h.horizontal_reindex_iff hσ).mp ha.rev_horizontal⟩, fun ha => ha.reindex⟩

lemma arrowIso_reindex_iff (hσ : Function.Injective σ) {P' Q' b} :
    (A.reindex σ).ArrowIso P Q a P' Q' b ↔
    A.ArrowIso (P.reindex σ) (Q.reindex σ) a (P'.reindex σ) (Q'.reindex σ) b := by
  simp only [ArrowIso,h.hiso_reindex_iff hσ]

lemma inv_reindex_iff (hσ : Function.Injective σ) {x : Cut S} :
    (A.reindex σ).Inv P x ↔ A.Inv (P.reindex σ) x := by
  constructor
  · intro k
    exact ⟨by rw [← obj_reindex]; exact k.has, fun g _ ha => k.image g (HIso.reindex ha)⟩
  · intro k
    exact ⟨by rw [obj_reindex]; exact k.has,
      fun g _ ha => k.image g ((h.hiso_reindex_iff hσ).mp ha)⟩

lemma good_of_reindex (hσ : Function.Injective σ) (ha : (A.reindex σ).Good P Q a) :
    A.Good (P.reindex σ) (Q.reindex σ) a := by
  refine ⟨(h.horizontal_reindex_iff hσ).mp ha.horizontal, ?_⟩
  apply (ha.infinite.image hσ.injOn).mono
  rintro _ ⟨i,hi,rfl⟩
  exact (A.ontoAt_reindex ..).mp hi

end Seams

variable [Uncountable κ] [A.ArrowLaws]

lemma Scene.good_reindex_iff (h : A.Scene) (hσ : Function.Injective σ) :
    (A.reindex σ).Good P Q a ↔ A.Good (P.reindex σ) (Q.reindex σ) a := by
  refine ⟨h.toSeams.good_of_reindex hσ, fun ha => ⟨ha.horizontal.reindex, ?_⟩⟩
  simp only [ontoAt_reindex]
  suffices ∀ s : Set κ, sᶜ.Countable → s.Infinite from this _ ((ha.countable h).preimage hσ)
  intro s hs hf
  exact Set.not_countable_univ (s.union_compl_self ▸ hf.countable.union hs)

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
