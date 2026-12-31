module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Horizontal
public import OAI.NumberTheory.Langlands.CutMapMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMap

/-!
# Mapping horizontal arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {P Q R T' : Chart G ι}

section

variable {S T : PP Mat} {A : Slots G ι S} {a b : Cut S} (F : S.Hom T)

@[simp] lemma map_res (A : Slots G ι S) (Q : Chart G ι) (X : MP G ι) (a : Cut S) :
    (A.res Q X a).map F = (A.map F).res Q X (a.map F) := by
  rw [res, res, Cut.map_seq, map_proj]

lemma Horizontal.map (ha : A.Horizontal P Q a) :
    (A.map F).Horizontal P Q (a.map F) where
  hom := by simpa only [map_obj] using ha.hom.map F
  slot_le X := by simpa only [Cut.map_image, map_slot] using Cut.map_mono F (ha.slot_le X)

lemma HIso.map (ha : A.HIso P Q a) :
    (A.map F).HIso P Q (a.map F) where
  horizontal := ha.horizontal.map F
  rev_horizontal := by rw [← Cut.map_rev]; exact ha.rev_horizontal.map F

lemma OntoAt.map {i : ι} (ha : A.OntoAt P Q a i) :
    (A.map F).OntoAt P Q (a.map F) i := by
  intro f
  rw [← map_slot, ← map_slot, ← Cut.map_image, ha f]

lemma Good.map (ha : A.Good P Q a) :
    (A.map F).Good P Q (a.map F) :=
  ⟨ha.horizontal.map F, ha.infinite.mono (fun _ h => OntoAt.map F h)⟩

lemma ArrowIso.map (ha : A.ArrowIso P Q a R T' b) :
    (A.map F).ArrowIso P Q (a.map F) R T' (b.map F) := by
  obtain ⟨u,v,hu,hv,e⟩ := ha
  exact ⟨_,_,hu.map F,hv.map F, by rw [← Cut.map_seq, ← Cut.map_seq,e]⟩

end

variable {S T : PP Mat} {A : Slots G ι S} {F : S.Hom T} {a : Cut S}
variable (hf : F.Injective)
include hf

lemma map_horizontal_iff :
    (A.map F).Horizontal P Q (a.map F) ↔ A.Horizontal P Q a := by
  refine ⟨fun h => ⟨hf.hom_iff.mp ?_, fun X => hf.cut_le_iff.mp ?_⟩, Horizontal.map F⟩
  · rw [map_obj,map_obj]; exact h.hom
  · rw [Cut.map_image,map_slot,map_slot]; exact h.slot_le X

lemma map_hiso_iff :
    (A.map F).HIso P Q (a.map F) ↔ A.HIso P Q a := by
  refine ⟨fun h => ⟨(map_horizontal_iff hf).mp h.horizontal,(map_horizontal_iff hf).mp ?_⟩,
    HIso.map F⟩
  rw [Cut.map_rev]
  exact h.rev_horizontal

lemma map_ontoAt_iff {i} :
    (A.map F).OntoAt P Q (a.map F) i ↔ A.OntoAt P Q a i := by
  refine ⟨fun h f => hf.cut_inj ?_, OntoAt.map F⟩
  rw [Cut.map_image,map_slot,map_slot,h f]

lemma map_good_iff :
    (A.map F).Good P Q (a.map F) ↔ A.Good P Q a :=
  ⟨fun h => ⟨(map_horizontal_iff hf).mp h.horizontal,
    h.infinite.mono (fun _ => (map_ontoAt_iff hf).mp)⟩, Good.map F⟩

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
