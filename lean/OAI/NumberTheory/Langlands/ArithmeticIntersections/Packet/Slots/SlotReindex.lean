module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart.ChartReindex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric

/-!
# Reindexing slots and triangles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
variable {G ι κ υ : Type} [TopologicalSpace G] [MeasurableSpace G]

namespace Slots

section
variable {S T : PP Mat} (A : Slots G ι S) (σ : κ → ι)
    (P Q : Chart G κ) (X Y : MP G κ)

@[simp] theorem reindex_id : A.reindex id = A := by
  ext
  rw [core_reindex, Finsupp.mapDomain_id]

theorem reindex_reindex (τ : υ → κ) :
    (A.reindex σ).reindex τ = A.reindex (σ ∘ τ) := by
  ext; simp only [core_reindex, Finsupp.mapDomain_comp]

theorem reindex_map (e : S.Hom T) :
    (A.map e).reindex σ = (A.reindex σ).map e := rfl

theorem atPack_reindex (p) :
    (A.reindex σ).atPack p X = A.atPack p (X.mapDomain σ) := rfl

theorem obj_reindex :
    (A.reindex σ).obj P = A.obj (P.reindex σ) := rfl

theorem unitObj_reindex :
    (A.reindex σ).unitObj P = A.unitObj (P.reindex σ) := rfl

theorem slot_reindex :
    (A.reindex σ).slot P X = A.slot (P.reindex σ) (X.mapDomain σ) := by
  simp only [slot, obj_reindex, Chart.reindex_cut]

theorem proj_reindex :
    (A.reindex σ).proj P X = A.proj (P.reindex σ) (X.mapDomain σ) := by
  simp only [proj, obj_reindex, Chart.reindex_cut]

theorem unitSlot_reindex :
    (A.reindex σ).unitSlot P X = A.unitSlot (P.reindex σ) (X.mapDomain σ) := by
  simp only [unitSlot, unitObj_reindex, Chart.reindex_cut]

theorem box_reindex :
    (A.reindex σ).box P Q = A.box (P.reindex σ) (Q.reindex σ) := rfl

theorem rect_reindex :
    (A.reindex σ).rect P Q X Y =
      A.rect (P.reindex σ) (Q.reindex σ) (X.mapDomain σ) (Y.mapDomain σ) := by
  simp only [rect, obj_reindex, slot_reindex]

theorem menu_reindex [Fintype υ] (X Y : υ → MP G κ) :
    (A.reindex σ).menu P Q X Y =
      A.menu (P.reindex σ) (Q.reindex σ)
        (fun i => (X i).mapDomain σ) (fun i => (Y i).mapDomain σ) := by
  simp only [menu, box_reindex, rect_reindex]

theorem Mobile.reindex {R : Type} [CommRing R] [LinearOrder R] {S : MobilePP R}
    {A : Slots G ι S} (ha : A.Mobile) (σ : κ → ι) : (A.reindex σ).Mobile :=
  fun _ _ _ => ha ..

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

theorem tile_reindex (i s t) :
    (A.reindex σ).tile P Q i s t =
      A.tile (P.reindex σ) (Q.reindex σ) (σ i) s t := by
  simp only [tile, rect_reindex, Finsupp.mapDomain_single]

theorem sampler_reindex [Fintype υ] (i : υ → κ) (s t) :
    (A.reindex σ).sampler P Q i s t =
      A.sampler (P.reindex σ) (Q.reindex σ) (σ ∘ i) s t := by
  simp only [sampler, menu_reindex, Finsupp.mapDomain_single, Function.comp_apply]

end

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : RankPP Mat}

theorem MDS.reindex {A : Slots G ι S} (ha : A.MDS)
    {σ : κ → ι} (hσ : Function.Injective σ) : (A.reindex σ).MDS where
  sup := by
    intro p f g
    simp only [core_reindex, MP.mapDomain_sup _ _ hσ, ha.sup]
  len := by
    intro p f
    rw [core_reindex, ha.len, MP.mass_mapDomain]

variable [S.Complete] (A : Slots G ι S) (σ : κ → ι)
    (P Q : Chart G κ)

theorem triOn_reindex (f E) :
    (A.reindex σ).triOn P Q f E =
      A.triOn (P.reindex σ) (Q.reindex σ) f (σ '' E) := by
  apply eq_of_forall_ge_iff
  intro B
  rw [triOn_le, triOn_le, box_reindex]
  simp only [tile_reindex, forall_mem_image]

theorem tri_reindex (f) :
    (A.reindex σ).tri P Q f =
      A.triOn (P.reindex σ) (Q.reindex σ) f (range σ) := by
  rw [tri, triOn_reindex, image_univ]

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
