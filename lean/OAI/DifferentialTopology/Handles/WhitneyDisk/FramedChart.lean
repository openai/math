module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.PushOff
public import OAI.DifferentialTopology.Handles.WhitneyDisk.Corners

/-! A framed chart near the arcs bounding a Whitney bigon. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

abbrev commonExterior (A B : Set M) := Aᶜ ∩ Bᶜ
abbrev exteriorImage (A B : Set M) (q : M → complexTwoSpace) := q '' commonExterior A B

structure SheetPair (A B D : Set M) (q : M → complexTwoSpace) : Prop where
 firstClosed : IsClosed A
 secondClosed : IsClosed B
 subset : D ⊆ A
 diffeoOn : DiffeoOn q Aᶜ
 inessential : InessentialIn (exteriorImage A B q) (exteriorImage A B q)

variable {A B D : Set M} {q : M → complexTwoSpace} {N : Type}
  {J : N → complexTwoSpace → M}

namespace SheetPair
variable (h : SheetPair A B D q)
include h

lemma isOpen_commonExterior : IsOpen (commonExterior A B) :=
    h.firstClosed.isOpen_compl.inter h.secondClosed.isOpen_compl
lemma diffeoOn_commonExterior : DiffeoOn q (commonExterior A B) := h.diffeoOn.mono inter_subset_left
lemma isOpen_exteriorImage : IsOpen (exteriorImage A B q) :=
    h.diffeoOn_commonExterior.image h.isOpen_commonExterior
lemma exists_exterior_chart [Nonempty M] :∃ e : OpenPartialHomeomorph M complexTwoSpace,
 e.source = commonExterior A B ∧ e.target = exteriorImage A B q ∧ ⇑e = q := by
 obtain ⟨e, s, rfl⟩ := h.diffeoOn_commonExterior.exists_partialHomeomorph h.isOpen_commonExterior
 exact ⟨e, s, by rw[exteriorImage,←s, e.image_source_eq_target], rfl⟩
end SheetPair

/-- A framed neighborhood of the Whitney bigon compatible with both sheets. -/
structure FramedNeighborhood (A B D : Set M) (q : M → complexTwoSpace)
    (J : N → complexTwoSpace → M) (r : ℝ) (U : Set complexTwoSpace) : Prop where
 sheets : SheetPair A B D q
 radius_pos : 0<r
 containsCollar : truncatedBigon r ⊆ U
 openDomain : IsOpen U
 compatible : SheetNeighborhood A B D J U

 charts_diffeoOn :∀ i, DiffeoOn (J i) U
 nullFrameLoop :∀ i, HasNullFrameLoop (q ∘ J i ∘ scaledDiskChart r)

/-- The complement of the two model sheets in U. -/
def modelExterior (U : Set complexTwoSpace) : Set complexTwoSpace :=
    {x|x ∈ U ∧¬OnUpperSheet x ∧¬OnLowerSheet x}
variable {U : Set complexTwoSpace} {r : ℝ}
lemma isOpen_modelExterior (v : IsOpen U) : IsOpen (modelExterior U) := by
 rw [show modelExterior U = U ∩ ({x|OnUpperSheet x}ᶜ ∩ {x|OnLowerSheet x}ᶜ) from rfl]
 exact v.inter (IsOpen.inter
   (isOpen_compl_iff.mpr <| IsClosed.inter
      (isClosed_eq (f := fun x : complexTwoSpace => x.1.im) (g := fun _ => 1) (by fun_prop) continuous_const)
      (isClosed_eq (f := fun x : complexTwoSpace => x.2.im) (g := fun _ => 0) (by fun_prop) continuous_const))
   (isOpen_compl_iff.mpr <| IsClosed.inter
      (isClosed_eq (f := fun x : complexTwoSpace => x.1.im) (g := fun x => x.1.re^2) (by fun_prop) (by fun_prop))
      (isClosed_eq (f := fun x : complexTwoSpace => x.2.re) (g := fun _ => 0) (by fun_prop) continuous_const)))
lemma truncatedBigon_modelExterior {z} (h : z ∈ truncatedBigon r) (w : z ∈ U) :
    z ∈ modelExterior U ↔ z ∈ openCollar r := by
 rw[openCollar_side, and_iff_right h]
 exact ⟨fun v => by_contra fun b => (boundary_mem_either_sheet <| (mem_boundary_iff h).mpr b).elim v.2.1 v.2.2,
    fun v => ⟨w, openBigon_avoids_sheets v⟩⟩

namespace FramedNeighborhood
variable (h : FramedNeighborhood A B D q J r U) (i : N)
include h

lemma compatibleCharts {x} (e : x ∈ U) : CompatibleCharts A B D (J i) x :=
 (h.compatible.agreesNear i).self_of_nhdsSet _ e
lemma mem_modelExterior_iff {x} (e : x ∈ U) :
    x ∈ modelExterior U ↔ J i x ∈ commonExterior A B := by
  show (x ∈ U ∧ ¬OnUpperSheet x ∧ ¬OnLowerSheet x) ↔ J i x ∉ A ∧ J i x ∉ B
  rw [(h.compatibleCharts i e).1, (h.compatibleCharts i e).2.1, and_iff_right e]
lemma mem_collar_iff {x} (e : x ∈ truncatedBigon r) : x ∈ openCollar r ↔ J i x ∈ commonExterior A B :=
  (truncatedBigon_modelExterior e (h.containsCollar e)).symm.trans (h.mem_modelExterior_iff i (h.containsCollar e))

lemma collar_subset_modelExterior : openCollar r ⊆ modelExterior U := fun _ j => (truncatedBigon_modelExterior j.1 (h.containsCollar j.1)).mpr j
lemma mapsTo_commonExterior : MapsTo (J i) (modelExterior U) (commonExterior A B) := fun _ x => (h.mem_modelExterior_iff i x.1).mp x
lemma mapsTo_exteriorImage : MapsTo (q ∘ J i) (modelExterior U) (exteriorImage A B q) :=
   (mapsTo_image ..).comp (h.mapsTo_commonExterior i)
lemma diffeoOn_modelExterior : DiffeoOn (q ∘ J i) (modelExterior U) :=
   ((h.charts_diffeoOn i).mono (fun _ => And.left)).join h.sheets.diffeoOn_commonExterior (h.mapsTo_commonExterior i)

lemma pairwise_disjoint_chart_images : Pairwise
    (Disjoint on fun i => (q ∘ J i) '' modelExterior U) := by
  intro a b u
  apply disjoint_left.mpr
  rintro _ ⟨x, l, rfl⟩ ⟨y, r, t⟩

  exact disjoint_left.mp (h.compatible.disjoint u) ⟨x, l.1, rfl⟩
    ⟨y, r.1, h.sheets.diffeoOn_commonExterior.injOn (h.mapsTo_commonExterior b r) (h.mapsTo_commonExterior a l) t⟩

lemma isOpen_exterior_diff_collar : IsOpen (exteriorImage A B q \ (q ∘ J i) '' openCollar r) := by

 have j : commonExterior A B \ J i '' truncatedBigon r = commonExterior A B \ J i '' openCollar r := by
   apply Subset.antisymm (sdiff_subset_sdiff Subset.rfl (image_mono sdiff_subset))
   rintro t ⟨m, u⟩
   exact ⟨m, fun ⟨x, w, e⟩ => u ⟨_, (h.mem_collar_iff i w).mpr (e.symm ▸ m), e⟩⟩

 have o := h.sheets.isOpen_commonExterior.sdiff ((isCompact_truncatedBigon r).image_of_continuousOn
    ((h.charts_diffeoOn i).cont.mono h.containsCollar)).isClosed
 rw[j] at o
 have n : J i '' openCollar r ⊆ commonExterior A B := image_subset_iff.mpr
   ((h.mapsTo_commonExterior i).mono_left h.collar_subset_modelExterior)
 have := (h.sheets.diffeoOn_commonExterior.mono sdiff_subset).image o
 rw [h.sheets.diffeoOn_commonExterior.injOn.image_sdiff, inter_eq_self_of_subset_right n,←image_comp] at this
 exact this

lemma diffeoOn_collar_subset (K : Set complexTwoSpace) (e : K ⊆ openCollar r) : DiffeoOn
    (q ∘ J i) K := (h.diffeoOn_modelExterior i).mono (e.trans h.collar_subset_modelExterior)
lemma mapsTo_collar : MapsTo (scaledDiskChart r) attachingCircle (openCollar r) := fun _ d =>
  (scaledDiskChart_openCollar h.radius_pos).mpr ⟨(attachingCircle_iff.mp d).1.ge, (attachingCircle_iff.mp d).2⟩
def boundaryCircle : FramedCircle :=
    ⟨q ∘ J i ∘ scaledDiskChart r, (diffeoOn_scaledDiskChart h.radius_pos attachingCircle).join (h.diffeoOn_collar_subset i _ Subset.rfl) h.mapsTo_collar, h.nullFrameLoop i⟩
lemma boundary_support_eq_image : (h.boundaryCircle i).support = (q ∘ J i) ''
    (scaledDiskChart r '' attachingCircle) :=
  image_comp (q ∘ J i) (scaledDiskChart r) _
lemma openCollar_root : (h.boundaryCircle i).support ⊆ (q ∘ J i) '' openCollar r := by
 rw [h.boundary_support_eq_image]
 exact image_mono (image_subset_iff.mpr h.mapsTo_collar)

lemma outerRegion_eq_image :
   ((q ∘ J i) '' openCollar r)\(h.boundaryCircle i).support = (q ∘ J i ∘ scaledDiskChart r) '' diskExterior := by
 have t : _ ⊆ openCollar r := image_subset_iff.mpr h.mapsTo_collar
 have m := (h.diffeoOn_collar_subset i _ Subset.rfl).injOn.image_sdiff (t := scaledDiskChart r '' attachingCircle)
 rw [outer_openCollar h.radius_pos, inter_eq_self_of_subset_right t] at m
 rw[h.boundary_support_eq_image, ←m]
 exact (image_comp (q ∘ J i) _ _).symm

lemma mem_collar_image_iff {z} (x : scaledDiskChart r z ∈ openCollar r) :
   ∀ᶠy in 𝓝 z,(h.boundaryCircle i).chart y∈(q∘J i) '' openCollar r↔1≤‖y.1‖∧y.2=0:=by
 filter_upwards[((diffeoOn_scaledDiskChart h.radius_pos univ).smoothAt _ trivial).continuousAt.eventually
      ((isOpen_modelExterior h.openDomain).eventually_mem <| h.collar_subset_modelExterior x)] with y m
 show (q ∘ J i) (scaledDiskChart r y) ∈ _ ↔ _
 rw[←scaledDiskChart_openCollar h.radius_pos]
 exact ⟨fun ⟨u, t, e⟩ => ((h.diffeoOn_modelExterior i).injOn (h.collar_subset_modelExterior t) m e) ▸ t, mem_image_of_mem _⟩

lemma diffeoOn_outer :
    DiffeoOn (q ∘ J i ∘ scaledDiskChart r) diskExterior :=
   (diffeoOn_scaledDiskChart h.radius_pos _).join (h.diffeoOn_collar_subset i _ Subset.rfl) fun _ y =>
     (scaledDiskChart_openCollar h.radius_pos).mpr ⟨y.1.le, y.2⟩

lemma outer_regularSheetPoint {y} (e : y ∈ (h.boundaryCircle i).chart '' diskExterior) :
    RegularSheetPoint ((q ∘ J i) '' openCollar r) y := by
 obtain ⟨z, t, rfl⟩ := e
 refine ⟨_, _, rfl, h.diffeoOn_outer i |>.localDiffeoAt _ t, t.2,?_⟩
 have u := h.mem_collar_image_iff i ((scaledDiskChart_openCollar h.radius_pos (x := z)).mpr ⟨t.1.le, t.2⟩)
 filter_upwards [u, continuousAt_fst.norm.eventually (lt_mem_nhds (show 1<‖z.1‖ from t.1))]
     with x v w using v.trans (and_iff_right w.le)

def boundaryCollar : Collar (exteriorImage A B q) :=
 {boundary := h.boundaryCircle i
  support := (q ∘ J i) '' openCollar r
  containsBoundary := h.openCollar_root i
  subset := image_subset_iff.mpr ((h.mapsTo_exteriorImage i).mono_left h.collar_subset_modelExterior)
  openComplement := h.isOpen_exterior_diff_collar i
  boundaryModel := fun _ e => h.mem_collar_image_iff i (h.mapsTo_collar e)
  regularInterior := fun _ s => h.outer_regularSheetPoint i ((h.outerRegion_eq_image i).le s)
  connected := (h.outerRegion_eq_image i).symm ▸ isPreconnected_diskExterior.image _ (h.diffeoOn_outer i).cont}

lemma disjoint_collars : Pairwise (Disjoint on fun i => (h.boundaryCollar i).support) := fun _ _ t =>
   (h.pairwise_disjoint_chart_images t).mono (image_mono h.collar_subset_modelExterior) (image_mono h.collar_subset_modelExterior)

end FramedNeighborhood

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
