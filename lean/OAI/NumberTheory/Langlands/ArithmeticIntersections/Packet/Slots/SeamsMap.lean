module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.CutNomEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotSpan

/-!
# Seams under nominal embeddings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
variable {G ι κ υ : Type} [TopologicalSpace G] [MeasurableSpace G]

namespace Slots

theorem mobile_map_iff {R : Type} [CommRing R] [LinearOrder R] {S T : MobilePP R}
    (A : Slots G ι S) (e : S.NomEmb T) :
    (A.map e.toHom).Mobile ↔ A.Mobile := by
  simp only [Mobile, core_map, ← e.app_smul, e.app_inj]

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable {S T : Space} (A : Slots G ι S) (e : S.NomEmb T)

@[simp] theorem number_map : (A.map e.toHom).number = A.number := by
  funext f d d'
  simp only [number, ← map_box, ← A.map_tri e.cut_isometry.continuous, e.size_map]

@[simp] theorem generated_map_iff : (A.map e.toHom).Generated ↔ A.Generated := by
  have hm : (A.map e.toHom).MDS ↔ A.MDS := mds_map_iff ⟨e.toHom, e.len_app⟩
  constructor <;> rintro ⟨mds, mob, gen⟩
  · refine ⟨hm.mp mds, (A.mobile_map_iff e).mp mob, ?_⟩
    intro P Q h f E hE
    rw [← e.cut_map_inj, A.map_triOn e.cut_isometry.continuous,
      A.map_tri e.cut_isometry.continuous]
    exact gen h f hE
  · refine ⟨hm.mpr mds, (A.mobile_map_iff e).mpr mob, ?_⟩
    intro P Q h f E hE
    rw [← A.map_triOn e.cut_isometry.continuous,
      ← A.map_tri e.cut_isometry.continuous, gen h f hE]

@[simp] theorem seams_map_iff : (A.map e.toHom).Seams ↔ A.Seams := by
  constructor <;> rintro ⟨gen, market, size, band, kernel, gap⟩
  · simp only [generated_map_iff, number_map, ← map_box,
      ← A.map_tri e.cut_isometry.continuous, ← A.map_kernel e.cut_isometry.continuous,
      e.size_map, e.gap_map] at gen market size band kernel gap
    exact ⟨gen, market, @size, @band, @kernel, @gap⟩
  · refine ⟨(A.generated_map_iff e).mpr gen, by simpa only [number_map], ?_, ?_, ?_, ?_⟩
    · simpa only [number_map, ← map_box, ← A.map_tri e.cut_isometry.continuous, e.size_map]
    · simpa only [← map_box, ← A.map_tri e.cut_isometry.continuous, e.size_map]
    · simpa only [← map_box, ← A.map_kernel e.cut_isometry.continuous, e.size_map]
    · simpa only [← A.map_kernel e.cut_isometry.continuous, e.gap_map]

variable {A} in
theorem Seams.map (h : A.Seams) (e : S.NomEmb T) : (A.map e.toHom).Seams :=
  (A.seams_map_iff e).mpr h

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
