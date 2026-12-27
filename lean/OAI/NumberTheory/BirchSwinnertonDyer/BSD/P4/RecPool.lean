module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RecCompass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Whistle

/-! # Soundings through the chamber plateau -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4
open Rect SharedCat Shore Rope Rec P3.Stars

namespace Basin

variable (B : Basin) (Y : Primary) (n : ℤ) (j : Center n)

abbrev pontoon := B.dock (tier Y) n j

abbrev poolRim : B.Rim :=
  let s := B.pontoon Y n j
  ⟨{ s.val with wind := fun _ _ => broadPane (tier Y) },
    (B.stars_valid _).mpr ((B.stars_valid s.val).mp s.prop.1), fun i _ =>
    ⟨_,_,by radii₀,
      fun _ t h => Set.Ioo_subset_Icc_self ((P₀.pos_plateau _ zero_lt_one).mp h)⟩⟩

abbrev tiling := B.sail sounder (front n)

include j in
lemma tiling_slab (i : ℝ) : (B.tiling n).slab i = sounder :=
  liftSlab_eq (front_ne n j)

lemma pool_thick : Thick Y.height (B.poolRim Y n j).val (B.tiling n) := by
  refine ⟨(B.anchor_eq (front_ne n j)).symm, fun i _ => ?_⟩
  rw [B.tiling_slab n j, B.tiling_slab n j]
  exact (deep Y).cover

lemma pool_contact :
    Contact Y.height (.step (B.poolRim Y n j).val sounder) (.cell (B.tiling n)) := by
  have c := Contact.showCell (B.pool_thick Y n j)
  rwa [B.tiling_slab n j] at c

lemma camp_clip : (B.poolRim Y n j).Clip (B.pontoon Y n j) (B.camp n j) := by
  refine ⟨⟨⟨Finset.Subset.rfl,rfl,fun i hi => ?_⟩,rfl⟩, B.camp_sector n j,fun t ht i hi => ?_⟩
  · change (B.dock _ _ _).val.wind i () ≤ broadPane _
    rw [B.dock_wind _ _ _ _ hi]
    exact window_broadPane _
  · change (B.dock _ _ _).val.wind i () (t i - t (B.axis j)) = broadPane _ (t i - t (B.axis j))
    obtain ⟨l,r⟩ := B.camp_range n j ht hi.1
    rw [B.dock_wind _ _ _ _ hi,
        P₀.window_eq _ (by constructor <;> linarith [P₀.T_eq]),
        broadPane_eq _ (by constructor <;> linarith [T₀_large])]

lemma pontoon_clip :
    (B.back.ribbon (B.poolRim Y n j).val).Clip (B.back.ribbon (B.pontoon Y n j).val)
      (B.camp n j) :=
  B.rock_clip ((B.camp_clip Y n j).incl (B.forget_short _))

abbrev plank :=
  B.back.unclipStep Y (B.rim_here _) (B.rim_here _) sounder (B.pontoon_clip Y n j)

abbrev floatBoat :=
  B.canopy.go Y (B.pool_contact Y n j)

abbrev leg :=
  B.plank Y n j ≫ (cabinAQ _).map (B.floatBoat Y n j)

lemma caisson :
    Pass (B.poolRim Y n j).val (B.pontoon Y n j).val sounder sounder :=
  (Backdrop.shrinkElem (B.pontoon_clip Y n j).toShrink).pass le_rfl

abbrev harborCut (s : B.Rim) (I) :=
  (B.back.stile Y (B.rim_here s) I).cut (B.camp n j)

private lemma pontoon_read {K}
    (e : (B.tiling n).slab (B.poolRim Y n j).val.root = K)
    (c : Contact Y.height (.step (B.poolRim Y n j).val K) (.cell (B.tiling n))) :
    B.harborCut Y n j (B.poolRim Y n j) K ≫ (cabinAQ _).map (B.canopy.go Y c) =
      (cabinAQ _).map (B.canopy.go Y c) ≫ B.ensign Y n j := by
  subst K
  exact Badge.read _ (B.pool_thick Y n j) (B.camp_sector n j)

lemma leg_cut :
    (cabinAQ _).map (B.canopy.turn Y (B.caisson Y n j)) ≫
      B.harborCut Y n j (B.pontoon Y n j) sounder ≫ B.leg Y n j =
      (cabinAQ _).map (B.floatBoat Y n j) ≫ B.ensign Y n j := by
  have h := B.pontoon_clip Y n j
  have a := B.rim_here (B.poolRim Y n j)
  have b := B.rim_here (B.pontoon Y n j)
  erw [leg,plank,B.back.shrink_cut_assoc Y a b h.toShrink _ h.sector,
       B.back.turn_unclip_assoc Y a b h, PartialSectorProj.idem_assoc _ h.sector]
  exact B.pontoon_read Y n j (B.tiling_slab n j _) _

end Basin

namespace Rec.Venue

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

attribute [local instance_reducible] IP.const PIP.const Pro.const

abbrev shallows n := (E.foil lakeBed).obj (front n)

abbrev floatRim (n j) := E.B.poolRim E.Y n j
def floatGauge (n j) : E.blue.F.desk n ⟶ E.vessel (E.floatRim n j) sounder :=
  E.foam.proj (E.floatRim n j) (s:=E.B.curb n) le_rfl ≫
  E.gauge (E.floatRim n j) sounder

private lemma spray_pool (n j) {K}
    (e : (E.B.tiling n).slab (E.floatRim n j).val.root = K)
    (c : Contact E.Y.height (.step (E.floatRim n j).val K) (.cell (E.B.tiling n))) :
    (E.spray sounder_tall).app (front n) =
      E.foam.proj (E.floatRim n j) le_rfl ≫ E.gauge (E.floatRim n j) K ≫
      E.vqa.map (E.B.canopy.go _ c) := by
  subst K
  exact E.spray_thick _ _ (E.B.pool_thick E.Y n j)

lemma spray_float (n j) :
    (E.spray sounder_tall).app (front n) =
      E.floatGauge n j ≫ E.vqa.map (E.B.floatBoat E.Y n j) := by
  rw [floatGauge,assoc]
  exact E.spray_pool n j (E.B.tiling_slab n j _) _

def leg (n j) : E.vessel (E.B.pontoon E.Y n j) sounder ⟶ E.sounding n :=
  E.visor.map (E.B.leg E.Y n j)

abbrev creel (n j) : E.blue.cell (tier E.Y) n j ⟶ E.sounding n :=
  E.gauge (E.B.pontoon E.Y n j) sounder ≫ E.leg n j

lemma probe_float (n j) :
    E.blue.F.probe (tier E.Y) n j ≫ E.gauge (E.B.pontoon E.Y n j) sounder =
      E.floatGauge n j ≫ E.vqa.map (E.B.canopy.turn E.Y (E.B.caisson E.Y n j)) := by
  rw [floatGauge, assoc, E.gauge_turn (s:=E.floatRim n j) (t:=E.B.pontoon E.Y n j)]
  exact (E.foam.proj_map_assoc (homOfLE
    (show E.floatRim n j ≤ E.B.pontoon E.Y n j from (E.B.caisson E.Y n j).le)) ..).symm

lemma zone_gauge (n j) :
    E.blue.zone (tier E.Y) n j ≫ E.gauge (E.B.pontoon E.Y n j) sounder =
      E.gauge (E.B.pontoon E.Y n j) sounder ≫
        E.visor.map (E.B.harborCut E.Y n j (E.B.pontoon E.Y n j) sounder) :=
  (E.whistle_square (E.through_shutter (P₀.cell (tier E.Y) n j) (zone n j) sounder).symm).symm

lemma spray_creel (n j) :
    (E.spray sounder_tall).app (front n) ≫ E.ensign n j =
      E.blue.F.probe (tier E.Y) n j ≫ E.blue.zone (tier E.Y) n j ≫ E.creel n j := by
  rw [E.spray_float n j, creel, reassoc_of% (E.zone_gauge n j),
    reassoc_of% (E.probe_float n j)]
  erw [assoc,ensign,Functor.comp_map,← Functor.map_comp,← E.B.leg_cut,
      Functor.map_comp,Functor.map_comp]
  rfl

/-- Key capture through the chamber plateau. -/
lemma mer_rally (n) :
    E.merIn.f n ≫ E.peek sounder_tall n ≫ E.rally n =
      ∑ j, E.blue.eye (tier E.Y) n j ≫ E.blue.zone (tier E.Y) n j ≫ E.creel n j := by
  rw [peek,assoc,← assoc,← HomologicalComplex.comp_f,E.mer_hang]
  refine (box.cochainMap_π_assoc (E.spray sounder_tall) _ _ _).trans ?_
  erw [E.rally_eq,comp_sum,comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [E.spray_creel]
  exact (assoc ..).symm

end Rec.Venue
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
