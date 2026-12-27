module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice

/-! # The zoned sounder -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4
open Rect Badge SharedCat Shore Rope Rec

namespace Basin
variable (B : Basin) (Y : Primary)

abbrev shoal (n) := renameSector B.axis (Relay.spanCut (front n) P₀.T)

lemma shoal_sector (n) : IsSector (B.curb n) (B.shoal n) :=
  (Relay.sector_spanCut ..).rename _

lemma camp_subset (n j) : B.camp n j ⊆ B.shoal n :=
  fun _ h => h.2

lemma camp_partition (n) (h : (front n).Nonempty) :
    B.shoal n = ⋃ j : Center n, ⋃ (_ : j ∈ Finset.univ), B.camp n j := by
  refine le_antisymm (fun t ht => ?_) (Set.iUnion₂_subset fun _ _ => B.camp_subset ..)
  obtain ⟨i,g⟩ := Relay.chamber_exists h (t ∘ B.axis)
  exact Set.mem_iUnion₂.mpr ⟨⟨_,g.1⟩,Finset.mem_univ _,g,ht⟩

lemma camp_disjoint (n) {i j : Center n} (ne : i ≠ j) :
    Disjoint (B.camp n i) (B.camp n j) :=
  Set.disjoint_left.mpr fun _ x y =>
    Set.disjoint_left.mp (Relay.chamber_disjoint fun e => ne (Subtype.ext e)) x.1 y.1

abbrev pennant (n) := badge B.toContext Y (B.sail sounder (front n))

abbrev ensign (n j) := (B.pennant Y n).cut (B.camp n j)

abbrev rally (n) := (B.pennant Y n).cut (B.shoal n)

lemma sector_sail (n) {u} (h : IsSector (B.curb n) u) (I) :
    IsSector (B.sail I (front n)).face u :=
  h.mono (B.anchor_sub _)


@[reassoc] lemma rally_ensign (n j) :
    B.rally Y n ≫ B.ensign Y n j = B.ensign Y n j :=
  (B.pennant Y n).comp_of_superset (B.sector_sail n (B.camp_sector ..) _)
    (B.sector_sail n (B.shoal_sector ..) _) (B.camp_subset ..)

lemma rally_eq (n) :
    B.rally Y n = ∑ j, B.ensign Y n j := by
  rcases (front n).eq_empty_or_nonempty with h|h
  · exact ((cabinAQ _).map_isZero (show IsZero (B.canopy.cell Y (B.sail sounder (front n))) by
      rw [h]; exact B.sail_empty Y _)).eq_of_src ..
  rw [rally,B.camp_partition n h]
  exact (B.pennant Y n).biUnion (fun _ _ => B.sector_sail n (B.camp_sector ..) _)
    (fun _ _ _ _ ne => B.camp_disjoint n ne)

lemma lake_zone (n) :
    (badge B.toContext Y (B.sail lakeBed (front n))).cut (B.shoal n) = 𝟙 _ := by
  apply (action _ _ (B.sector_sail n (B.shoal_sector n) _)).eq Acts.univ
  refine .of_forall fun _ h => iff_of_true ?_ trivial
  intro i hi j hj
  have k := liftSlab_eq (I:=lakeBed) (show (front n).Nonempty from ⟨_,hi⟩)
  have x := (h _ (B.anchor_sub _ (Finset.mem_map_of_mem _ hi))).1
  have y := (h _ (B.anchor_sub _ (Finset.mem_map_of_mem _ hj))).2
  change (liftSlab lakeBed _).lo ≤ _ at x
  change _ < (liftSlab lakeBed _).hi at y
  rw [k] at x y
  change r₀.φ ≤ _ at x
  change _ < r₀.ν at y
  simp only [Function.comp_apply,Pi.neg_apply]
  radii₀

lemma rally_nip (n) :
    B.rally Y n ≫ (cabinAQ _).map ((B.nip Y sounder_lake).app (front n)) =
      (cabinAQ _).map ((B.nip Y sounder_lake).app (front n)) := by
  have g := (action B.toContext Y (B.sector_sail n (B.shoal_sector n) _)).activate
    (action _ Y (B.sector_sail n (B.shoal_sector n) _)) (B.sail_narrow sounder_lake _)
  rw [B.lake_zone, comp_id] at g
  exact g

private lemma flag_cut (n j) {A I} (g : Gen (B.tent n j) A) (e : A.slab (B.tent n j).root = I)
    (c : Contact Y.height (.cell A) (.step (B.tent n j) I)) :
    (badge B.toContext Y A).cut (B.camp n j) ≫ (cabinAQ _).map (B.canopy.go Y c) =
      (cabinAQ _).map (B.canopy.go Y c) ≫
      (B.back.stile Y (B.rim_here (B.dock 1 n j)) I).cut (B.camp n j) := by
  subst I
  exact skim _ g (B.camp_sector n j)

lemma ensign_chop (n j) :
    B.ensign Y n j ≫ (cabinAQ _).map (B.chop Y n j beam_hot) =
      (cabinAQ _).map (B.chop Y n j beam_hot) ≫
      (B.back.stile Y (B.rim_here (B.dock 1 n j)) beam).cut (B.camp n j) := by
  have h := B.camp_sector n j
  have u (I) := action B.toContext Y (A:=B.flagPlate n j beam I)
    (h.mono (B.flagPlate_face n j beam I).ge)
  rw [chop,Functor.map_comp,Functor.map_comp]
  have a := (action _ Y (B.sector_sail n h _)).activate (u _) (B.flagPlate_sail n j (halo_le beam))
  have b := (u _).extend (u _) (B.flagPlate_narrow n j beam (skirt_le beam)) rfl
  exact (CommSq.vert_comp ⟨a⟩ (CommSq.vert_comp ⟨b⟩
    ⟨B.flag_cut Y n j (B.flag_gen n j beam_hot) (B.flagPlate_root n j _ _) _⟩)).w

end Basin

namespace Rec.Venue
variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

abbrev sounding (n) := (E.foil sounder).obj (front n)

abbrev ensign (n) (j : Center n) : E.sounding n ⟶ E.sounding n :=
  E.visor.map (E.B.ensign E.Y n j)

abbrev rally (n) : E.sounding n ⟶ E.sounding n :=
  E.visor.map (E.B.rally E.Y n)

lemma rally_eq (n) : E.rally n = ∑ j, E.ensign n j := by
  rw [rally,E.B.rally_eq, E.visor.map_sum]

abbrev tender (n) := (E.Narrow sounder_lake).app (front n)

@[reassoc] lemma rally_tender (n) :
    E.rally n ≫ E.tender n = E.tender n :=
  (E.visor.map_comp ..).symm.trans (congrArg E.visor.map (E.B.rally_nip E.Y n))

lemma rally_script (n) :
    E.rally n ≫ E.script beam_hot n = E.script beam_hot n := by
  rw [script,comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : E.rally n ≫ E.ensign n j = E.ensign n j :=
    (E.visor.map_comp ..).symm.trans (congrArg E.visor.map (E.B.rally_ensign E.Y n j))
  have h : E.ensign n j ≫ E.vqa.map (E.B.chop E.Y n j beam_hot) ≫ E.bearing beam n j =
      E.vqa.map (E.B.chop E.Y n j beam_hot) ≫ E.bearing beam n j := by
    erw [ensign,Functor.comp_map,← Functor.map_comp_assoc,E.B.ensign_chop,
      Functor.map_comp_assoc,E.bearing_stop (z_pos.trans beam_hot) beam_le n j]
  erw [← h,reassoc_of% e]

end Rec.Venue
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
