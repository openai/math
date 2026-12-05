module

public import OAI.DifferentialTopology.Handles.AccessibleNeighborhoods
public import OAI.DifferentialTopology.Handles.TwoSheetMove

/-! Relative perturbations of selected sheets in a disk system. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {I : Type} {A : Set I} {d : I → ambientSelfMap} {U V : Set complexTwoSpace}

variable {J : Type} {o : J → FingerChart complexTwoSpace} {p : J → FingerMove complexTwoSpace}
def upperSlab : Set fingerCoordinates := Prod.fst ⁻¹' Ioi (1/2 : ℝ)
def lowerSlab : Set fingerCoordinates := Prod.fst ⁻¹' Iio (1/2 : ℝ)
def movingRegions (o : J → FingerChart complexTwoSpace) := ⋃j, sheetImage (o j) upperSlab
lemma lowerSlab_open : IsOpen lowerSlab := isOpen_Iio.preimage continuous_fst
lemma upperSlab_open : IsOpen upperSlab := isOpen_Ioi.preimage continuous_fst

structure DiskFingerCharts (o : J → FingerChart complexTwoSpace) : Prop where
   admissible :∀ j, RegularFingerChart (o j)
   disjoint : Pairwise fun i j => Disjoint (o i).image (o j).image

lemma DiskFingerCharts.isOpen_movingRegions (h : DiskFingerCharts o) : IsOpen (movingRegions o) := by
 refine isOpen_iUnion fun j =>?_
 have e := h.admissible j
 exact (e.diffeoOn.mono inter_subset_left).image (e.isOpen_domain.inter upperSlab_open)
lemma DiskFingerCharts.mem_movingRegions_iff (h : DiskFingerCharts o) (i : J)
    (q : fingerCoordinates) (t : q ∈ (o i).domain) :
 (o i).chart q ∈ movingRegions o ↔ q ∈ upperSlab := by
 constructor
 · intro v
   obtain ⟨j, w⟩ := mem_iUnion.mp v
   have b : i = j := not_not.mp fun m =>
     disjoint_left.mp (h.disjoint m) (mem_image_of_mem _ t) (sheetImage_subset w)
   subst j
   exact ((h.admissible i).mem_sheetImage_iff t).mp w
 exact fun y => mem_iUnion.mpr ⟨i, q, ⟨t, y⟩, rfl⟩

lemma DiskFingerCharts.eventually_outside_movingRegions (h : DiskFingerCharts o) {i : J}
    {x : complexTwoSpace} (y : x ∈ sheetImage (o i) fixedPanel) :
  ∀ᶠw in 𝓝 x,w∉movingRegions o:=by
 have a : x ∈ sheetImage (o i) lowerSlab := by
    obtain ⟨q, ⟨u, r⟩, rfl⟩ := y
    exact ⟨q, ⟨u, show q.1 < 1/2 by rw[r.1]; norm_num⟩, rfl⟩
 filter_upwards [((h.admissible i).diffeoOn.mono inter_subset_left |>.image
    ((h.admissible i).isOpen_domain.inter lowerSlab_open)).mem_nhds a]
 rintro _ ⟨q, ⟨v, s⟩, rfl⟩ k
 exact lt_asymm (show q.1<1/2 from s) ((h.mem_movingRegions_iff _ _ v).mp k)

variable {P : Set complexTwoSpace} {T : Set (timeParameter → complexTwoSpace)}
abbrev ExteriorFingerMoves (d : I → ambientSelfMap) (A : Set I) (V P : Set complexTwoSpace)
    (T : Set (timeParameter → complexTwoSpace))
    (o : J → FingerChart complexTwoSpace) (p : J → FingerMove complexTwoSpace) :=
 SimultaneousFingers o p (diskExterior d A V) V (regularExterior d A V P) (regularExterior d A V P) P T

lemma ExteriorFingerMoves.diskFingerCharts (h : ExteriorFingerMoves d A V P T o p) :
    DiskFingerCharts o :=
  ⟨fun i => (h.admissible i).toRegularFingerChart, h.disjoint⟩
lemma ExteriorFingerMoves.movingPanel_description (h : ExteriorFingerMoves d A V P T o p) (j : J) :
  StandardSheets (diskImages d A \ movingRegions o) (diskImages d A ∩ movingRegions o) (o j) movingPanel := by

 have a (q : fingerCoordinates) (i : q ∈ (o j).domain) :
   ((o j).chart q ∈ diskImages d A \ movingRegions o ↔ q ∈ fixedPanel) ∧
   ((o j).chart q ∈ diskImages d A ∩ movingRegions o ↔ q ∈ movingPanel) := by
   have f := (h.admissible j).incidence _ i
   rw [Set.mem_sdiff, mem_inter_iff, h.diskFingerCharts.mem_movingRegions_iff _ _ i,←diskExterior_iff f.contained.1, f.panel_iff, mem_union]
   have t : q ∈ fixedPanel → q ∉ upperSlab := fun u =>
      show ¬_ < q.1 by rw[u.1]; norm_num
   have y : q ∈ movingPanel → q ∈ upperSlab := fun u =>
      show 1/2<q.1 by rw[u.1]; norm_num
   tauto
 exact ⟨localSheet_eq fun _ m => (a _ m).1, localSheet_eq fun _ m => (a _ m).2⟩

lemma ExteriorFingerMoves.mem_regularExterior (h : ExteriorFingerMoves d A V P T o p)
    {x : complexTwoSpace}
  (r : x ∈ diskImages d A) (m : x ∈ fingerNeighborhoods o) : x ∈ regularExterior d A V P := by
 obtain ⟨j, q, i, rfl⟩ := mem_iUnion.mp m
 have f := (h.admissible j).incidence _ i
 exact Or.elim (f.panel_iff.mp (fun z => z.2 r)) f.fixedSheet f.movingSheet

variable {C D:Set complexTwoSpace}{e:complexTwoSpace ≃ₜ complexTwoSpace}
def moveWithin (C:Set complexTwoSpace)(e:complexTwoSpace≃ₜcomplexTwoSpace):complexTwoSpace→complexTwoSpace:= by
 classical exact fun x => if x ∈ C then e x else x

lemma moveWithin_of_mem {x} (t : x ∈ C) : moveWithin C e x = e x := ite_eq_left t
lemma moveWithin_of_not_mem {x} (t : x ∉ C) : moveWithin C e x = x := ite_eq_right t

lemma image_moveWithin :
 moveWithin C e '' D = (D\C) ∪ e '' (D ∩ C) := by
 ext
 constructor
 · rintro ⟨x, k, rfl⟩
   by_cases i : x ∈ C
   · rw [moveWithin_of_mem i]; exact Or.inr ⟨x, ⟨k, i⟩, rfl⟩
   rw [moveWithin_of_not_mem i]; exact Or.inl ⟨k, i⟩
 rintro (⟨i, j⟩|⟨x, ⟨k, l⟩, rfl⟩)
 · exact ⟨_, i, moveWithin_of_not_mem j⟩
 exact ⟨x, k, moveWithin_of_mem l⟩

def moveWithinFamily (d:I→ambientSelfMap)(C:Set complexTwoSpace)(e:complexTwoSpace≃ₜcomplexTwoSpace):I→ambientSelfMap:= fun i=>moveWithin C e ∘ d i
lemma diskImages_moveWithinFamily :
 diskImages (moveWithinFamily d C e) A = (diskImages d A\C) ∪ e '' (diskImages d A ∩ C) :=
 Eq.trans (image_image (moveWithin C e) (evaluateDiskFamily d) _).symm image_moveWithin

lemma moveWithinFamily_relativeDiskPerturbation (b : GenericDiskFamily d A V)
    (s : IsAmbientIsotopyEnd e U) : RelativeDiskPerturbation d (moveWithinFamily d C e) A U := by
 have a (z : I× ℂ) (i : z ∈ diskParameters A) (v : evaluateDiskFamily d z ∉ U) :
    SameDiskGerm d (moveWithinFamily d C e) z := by
      unfold SameDiskGerm
      filter_upwards [(b.localDiffeoAt _ i).smoothAt.continuousAt.eventually
           (s.germ.filter_mono (nhds_le_nhdsSet
               (show evaluateDiskFamily d z ∈ Uᶜ from v)))] with w l
      change moveWithin C e (d _ w) = _
      by_cases p : d z.1 w ∈ C
      · exact (moveWithin_of_mem p).trans l
      exact moveWithin_of_not_mem p
 refine ⟨a, fun z i v => EventuallyEq.symm (a z i (fun l => v ?_))⟩
 change moveWithin C e (evaluateDiskFamily d z) ∈ U
 by_cases h : evaluateDiskFamily d z ∈ C
 · rw[moveWithin_of_mem h]; exact s.mapsTo_support l
 rwa[moveWithin_of_not_mem h]

abbrev pushSheets (d:I→ambientSelfMap)(o:J→FingerChart complexTwoSpace)(e:complexTwoSpace≃ₜcomplexTwoSpace):I→ambientSelfMap:=moveWithinFamily d (movingRegions o) e

structure PerturbedDisks (d : I → ambientSelfMap) (A : Set I) (V P : Set complexTwoSpace)
    (T : Set (timeParameter → complexTwoSpace))
  (o:J→FingerChart complexTwoSpace)(p:J→FingerMove complexTwoSpace)(e:complexTwoSpace≃ₜcomplexTwoSpace):Prop where
   fingerMoves : ExteriorFingerMoves d A V P T o p
   genericDisks : GenericDiskFamily d A V
   boundaryOutside : BoundaryOutside d A V
   ambientIsotopy : IsAmbientIsotopyEnd e (fingerNeighborhoods o)
   panelIncidences :∀ j, StandardSheets (diskImages d A \ movingRegions o) (e '' (diskImages d A ∩ movingRegions o)) (o j) (displacedPanel (p j).height)

lemma PerturbedDisks.pushSheets_relative (s : PerturbedDisks d A V P T o p e) :
 RelativeDiskPerturbation d (pushSheets d o e) A (fingerNeighborhoods o) := moveWithinFamily_relativeDiskPerturbation s.genericDisks s.ambientIsotopy
lemma PerturbedDisks.pushSheets_boundaryOutside (s : PerturbedDisks d A V P T o p e) :
 BoundaryOutside (pushSheets d o e) A V :=
 fun _ i y => s.boundaryOutside _ i (((s.pushSheets_relative.mono le_rfl (s.fingerMoves.neighborhoods_subset.trans sdiff_subset)).mem_iff i).mp y)

variable {u w : I× ℂ}

lemma PerturbedDisks.mem_movingRegions_unchanged (s : PerturbedDisks d A V P T o p e)
    (i : u ∈ diskParameters A) (m : evaluateDiskFamily (pushSheets d o e) u ∈ fingerNeighborhoods o) :
    ∀ᶠz in 𝓝 (u.2,(0:ℂ)),(d u.1 z∈movingRegions o ↔ evaluateDiskFamily d u∈movingRegions o):=by
 by_cases h : evaluateDiskFamily d u ∈ movingRegions o
 · exact (((s.genericDisks.localDiffeoAt _ i).smoothAt.continuousAt.eventually
     (s.fingerMoves.diskFingerCharts.isOpen_movingRegions.mem_nhds h))).mono fun _ t => iff_of_true t h
 obtain ⟨j, t⟩ := mem_iUnion.mp ((s.pushSheets_relative.mem_iff i).mp m)
 have l : evaluateDiskFamily d u ∈ sheetImage (o j) fixedPanel :=
    (s.fingerMoves.movingPanel_description j).1 ▸ ⟨⟨mem_image_of_mem _ i, h⟩, t⟩
 exact ((s.genericDisks.localDiffeoAt _ i).smoothAt.continuousAt.eventually
    (s.fingerMoves.diskFingerCharts.eventually_outside_movingRegions l)).mono fun _ y => iff_of_false y h

lemma PerturbedDisks.pushSheets_localDiffeoAt (s : PerturbedDisks d A V P T o p e)
   (i : u ∈ diskParameters A) : LocalDiffeoAt (pushSheets d o e u.1) (u.2, 0) := by
 have c := s.genericDisks.localDiffeoAt _ i
 by_cases m : evaluateDiskFamily (pushSheets d o e) u ∈ fingerNeighborhoods o
 swap
 · exact c.congrNear (EventuallyEq.symm (s.pushSheets_relative.movesInside _ i m))
 by_cases h : evaluateDiskFamily d u ∈ movingRegions o
 · exact (c.join (s.ambientIsotopy.localDiffeoAt _)).congrNear ((s.mem_movingRegions_unchanged i m).mono fun _ x => moveWithin_of_mem (x.mpr h))
 exact c.congrNear ((s.mem_movingRegions_unchanged i m).mono fun _ x => moveWithin_of_not_mem (x.not.mpr h))

lemma PerturbedDisks.injOn_same_region (s : PerturbedDisks d A V P T o p e)
    (i : u ∈ diskParameters A) (j : w ∈ diskParameters A)
    (m : evaluateDiskFamily (pushSheets d o e) u ∈ fingerNeighborhoods o)
    (h : evaluateDiskFamily (pushSheets d o e) u = evaluateDiskFamily (pushSheets d o e) w)
    (c : evaluateDiskFamily d u ∈ movingRegions o ↔ evaluateDiskFamily d w ∈ movingRegions o) :
    u = w := by
 refine unique_preimage (s.fingerMoves.mem_regularExterior (mem_image_of_mem _ i) ((s.pushSheets_relative.mem_iff i).mp m)).1.2 i j rfl ?_
 change moveWithin (movingRegions o) e (evaluateDiskFamily d u) = moveWithin _ _ (evaluateDiskFamily d w) at h
 by_cases a : evaluateDiskFamily d u ∈ movingRegions o
 · rw[moveWithin_of_mem a, moveWithin_of_mem (c.mp a)] at h
   exact e.injective h.symm
 rwa [moveWithin_of_not_mem a, moveWithin_of_not_mem (c.not.mp a), eq_comm] at h

lemma PerturbedDisks.pushed_point_mem_fixedPanel (s : PerturbedDisks d A V P T o p e)
   (i : u ∈ diskParameters A)
   {j} (h : evaluateDiskFamily (pushSheets d o e) u ∈ (o j).image) :
   ∀ᶠz in 𝓝 u.2,
    (evaluateDiskFamily d u ∈ movingRegions o → diskMap (pushSheets d o e u.1) z ∈ sheetImage (o j) (displacedPanel (p j).height)) ∧
    (evaluateDiskFamily d u ∉ movingRegions o → diskMap (pushSheets d o e u.1) z ∈ sheetImage (o j) fixedPanel) := by

 have b : evaluateDiskFamily (pushSheets d o e) u ∈ fingerNeighborhoods o := mem_iUnion.mpr ⟨j, h⟩
 filter_upwards [closedUnitDisk_nhds (s.pushSheets_boundaryOutside _ i (s.fingerMoves.neighborhoods_subset b).1),
    (immersionAt_column _).smoothAt.continuousAt.eventually (s.mem_movingRegions_unchanged i b),
    ((immersionAt_column _).join (s.pushSheets_localDiffeoAt i).toImmersionAt).smoothAt.continuousAt.eventually
       ((s.fingerMoves.diskFingerCharts.admissible _).isOpen_chartImage.mem_nhds h)] with z t a r
 have l : d u.1 (z, 0) ∈ diskImages d A := ⟨(u.1, z), ⟨i.1, t⟩, rfl⟩
 change (_ → moveWithin _ _ _ ∈ _) ∧ (_ → moveWithin _ _ _ ∈ _)
 change moveWithin (movingRegions o) e (d u.1 (z, 0)) ∈ (o j).image at r
 constructor
 · intro q
   rw[moveWithin_of_mem (a.mpr q)] at r ⊢
   rw [←(s.panelIncidences _).2]
   exact ⟨mem_image_of_mem _ ⟨l, a.mpr q⟩, r⟩
 intro q
 rw[moveWithin_of_not_mem (a.not.mpr q)] at r ⊢
 rw[←(s.panelIncidences _).1]
 exact ⟨⟨l, a.not.mpr q⟩, r⟩

lemma PerturbedDisks.transverse_intersection (s : PerturbedDisks d A V P T o p e)
    (i : u ∈ diskParameters A) (k : w ∈ diskParameters A)
    (m : evaluateDiskFamily (pushSheets d o e) u ∈ fingerNeighborhoods o)
    (q : evaluateDiskFamily (pushSheets d o e) u = evaluateDiskFamily (pushSheets d o e) w)
    (n : evaluateDiskFamily d u ∉ movingRegions o) (b : evaluateDiskFamily d w ∈ movingRegions o) :
   TransverseAt (diskMap (pushSheets d o e u.1)) (diskMap (pushSheets d o e w.1)) u.2 w.2 := by
 obtain ⟨j, h⟩ := mem_iUnion.mp m
 have t : evaluateDiskFamily (pushSheets d o e) w ∈ (o j).image := q ▸ h
 exact (s.fingerMoves.crossings j).transverse_crossing (s.fingerMoves.diskFingerCharts.admissible _)
    ((immersionAt_column _).join (s.pushSheets_localDiffeoAt i).toImmersionAt)
    ((immersionAt_column _).join (s.pushSheets_localDiffeoAt k).toImmersionAt)
    q (localDim_complex _) (localDim_complex _)
    ((s.pushed_point_mem_fixedPanel i h).mono fun _ a => a.2 n)
    ((s.pushed_point_mem_fixedPanel k t).mono fun _ a => a.1 b)

lemma PerturbedDisks.generic_pushSheets (s : PerturbedDisks d A V P T o p e) :
 GenericDiskFamily (pushSheets d o e) A V := by
 refine ⟨fun _ i => s.pushSheets_localDiffeoAt i,?_⟩
 intro u w i j g v q
 by_cases a : evaluateDiskFamily (pushSheets d o e) u ∈ fingerNeighborhoods o
 swap
 · exact s.pushSheets_relative.preserves_doublePointCondition i j a q fun z => s.genericDisks.doublePoints i j g (z.symm ▸ v)
 have c : evaluateDiskFamily d u ∉ movingRegions o ↔ evaluateDiskFamily d w ∈ movingRegions o := by
     have x := mt (s.injOn_same_region i j a q) g
     tauto
 constructor
 · by_cases h : evaluateDiskFamily d u ∈ movingRegions o
   · exact (s.transverse_intersection j i (q ▸ a) q.symm (mt (c.mpr) (not_not.mpr h)) h).swap
   exact s.transverse_intersection i j a q h (c.mp h)
 intro z k t
 by_cases u': evaluateDiskFamily d u ∈ movingRegions o ↔ evaluateDiskFamily d z ∈ movingRegions o
 · exact .inl (s.injOn_same_region i k a t.symm u').symm
 exact Or.inr (s.injOn_same_region k j (t ▸ a) (t.trans q) (by tauto))

lemma PerturbedDisks.modifiedExterior (s : PerturbedDisks d A V P T o p e)
  [Finite I] (v : IsOpen V) :
 ModifiedExterior o p (diskExterior d A V) (diskExterior (pushSheets d o e) A V) := by
 refine ⟨s.generic_pushSheets.trivialMeridian v,?_, agreeOutside_of ?_⟩
 · intro j q i
   have g := s.fingerMoves.admissible j
   rw[diskExterior_iff (g.incidence q i).contained.1,
      show pushSheets d o e = moveWithinFamily d (movingRegions o) e from rfl, diskImages_moveWithinFamily]
   simpa only [mem_compl_iff, not_not] using (s.panelIncidences j).complement_iff_panel_union g.toRegularFingerChart q i
 intro w i
 exact ⟨fun z => ⟨z.1, mt (s.pushSheets_relative.mem_diskImages_of_not_mem i) z.2⟩, fun z => ⟨z.1, mt (s.pushSheets_relative.symm.mem_diskImages_of_not_mem i) z.2⟩⟩

lemma ExteriorFingerMoves.exists_perturbedDisks [Finite J] (h : ExteriorFingerMoves d A V P T o p)
  (b : GenericDiskFamily d A V) (m : BoundaryOutside d A V) :
 ∃ e, PerturbedDisks d A V P T o p e := by
 obtain ⟨e, t, q⟩ := combine_isotopies_of_disjoint h.disjoint (fun i => (h.crossings i).ambientIsotopy)
 exact ⟨_, h, b, m, t, fun i => (h.crossings i).panelIncidence_after_move (h.movingPanel_description i) (h.diskFingerCharts.admissible i) (q i)⟩

end DifferentialTopology.Handles

end

end

end OAI
