import OAI.Geometry.Skein.ParallelPair

/-!
Disjoint torus collars indexed by the edges of a graph give two nullhomotopies with the same framed
parallel tori at their common endpoint.
-/

/-! Choose a slot on Y. Construct the endomorphism representative (e→e) in the oriented collar
pipe, independently of marked tubes of X. Give it the bounding lift on this one slot. We
calculate both locations, frames, and even the tangent orientations relative to ∂O. Thus,
with this order, these are the tori as oriented also in the seam-volume convention `−D`. -/

namespace OAI.Geometry.Skein.ThomCollapse

open scoped _root_.Topology ContDiff _root_.Manifold Function
open Function Set Filter Metric Manifold.PartialDiffeomorph
noncomputable section

local instance : ChartedSpace (TorusModel × ℝ) (Torus × ℝ) := prodChartedSpace TorusModel Torus ℝ ℝ
local instance : ChartedSpace (ℝ × (TorusModel × ℝ)) (ℝ × (Torus × ℝ)) :=
  prodChartedSpace ℝ ℝ _ _

/-- Normalize coordinates on a slot, Tor and polygon arc. -/
structure TorusCollar (Y : Type) [TopologicalSpace Y]
    [ChartedSpace Manifold.SupportedIsotopy.SeamSpace Y] where
  band : @Manifold.SmoothPartialEquiv (TorusModel × ℝ) Manifold.SupportedIsotopy.SeamSpace (Torus × ℝ) Y _ _ _ _ _
    (prodChartedSpace TorusModel Torus ℝ ℝ) _ _
  subset_source : univ ×ˢ Ioo (-3 : ℝ) 3 ⊆ band.source

namespace TorusCollar
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace AmbientSpace X] [ChartedSpace Manifold.SupportedIsotopy.SeamSpace Y]

private def translateTime : ℝ ≃ₘ[ℝ] ℝ where
  toFun := fun x => x+4
  invFun := fun x => x-4
  left_inv _ := by simp
  right_inv _ := by simp
  contMDiff_toFun := contDiff_id.add contDiff_const |>.contMDiff
  contMDiff_invFun := contDiff_id.sub contDiff_const |>.contMDiff

private def reorderCoordinates :
    TorusTube ≃ₘ⟮𝓘(ℝ, TubeModel), 𝓘(ℝ, ℝ × TorusModel × ℝ)⟯ (ℝ × Torus × ℝ) where
  toFun z := (translateTime (Manifold.SupportedIsotopy.axes z.2).2, z.1, (Manifold.SupportedIsotopy.axes z.2).1)
  invFun p := (p.2.1, Manifold.SupportedIsotopy.axes.symm (p.2.2, translateTime.symm p.1))
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  contMDiff_toFun := by
    have h : ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, TorusModel).prod 𝓘(ℝ, ℝ))) ∞
        (fun z : TorusTube => (translateTime (Manifold.SupportedIsotopy.axes z.2).2, z.1, (Manifold.SupportedIsotopy.axes z.2).1)) := by
      exact (translateTime.contMDiff.comp
          (((contDiff_snd.comp Manifold.SupportedIsotopy.axes.contDiff).contMDiff).comp
        contMDiff_snd)).prodMk (contMDiff_fst.prodMk
        (((contDiff_fst.comp Manifold.SupportedIsotopy.axes.contDiff).contMDiff).comp contMDiff_snd))
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at h
    -- Time × band.
    change ContMDiff 𝓘(ℝ, TubeModel) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, TorusModel×ℝ)) _ _ at h
    rw [← modelWithCornersSelf_prod] at h
    exact h
  contMDiff_invFun := by
    have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, TorusModel).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞
        (fun p : ℝ × Torus × ℝ => (p.2.1, Manifold.SupportedIsotopy.axes.symm (p.2.2, translateTime.symm p.1))) := by
      apply (contMDiff_fst.comp contMDiff_snd).prodMk
      have g : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ Manifold.SupportedIsotopy.axes.symm := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact Manifold.SupportedIsotopy.axes.symm.contDiff.contMDiff
      exact g.comp ((contMDiff_snd.comp contMDiff_snd).prodMk
          (translateTime.symm.contMDiff.comp contMDiff_fst))
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at h
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, TorusModel×ℝ)) 𝓘(ℝ, TubeModel) _ _ at h
    rw [← modelWithCornersSelf_prod] at h
    exact h

local instance (priority := low) : ChartedSpace (ℝ × Manifold.SupportedIsotopy.SeamSpace) (ℝ × Y) :=
  prodChartedSpace ℝ ℝ Manifold.SupportedIsotopy.SeamSpace Y

abbrev sheetTime (v : Euclidean 2) : ℝ := v 1 + 4

abbrev bandCoordinate (v : Euclidean 2) : ℝ := v 0

lemma bounds {v : Euclidean 2} (h : v ∈ disk 2) :
    sheetTime v ∈ Ioo (0 : ℝ) 6 ∧ bandCoordinate v ∈ Ioo (-3 : ℝ) 3 := by
  have h' : ‖v‖ < 1 := by simpa [disk] using h
  have ht := abs_lt.mp (show |v 1| < 1 from lt_of_le_of_lt (PiLp.norm_apply_le v 1) h')
  have hw := abs_lt.mp (show |v 0| < 1 from lt_of_le_of_lt (PiLp.norm_apply_le v 0) h')
  refine ⟨?_, Ioo_subset_Ioo (by norm_num) (by norm_num) hw⟩
  obtain ⟨l, r⟩ := ht; unfold sheetTime; constructor <;> linarith

lemma time_mem {v : Euclidean 2} (h : v ∈ disk 2) : sheetTime v ∈ collarInterval :=
  Ioo_subset_Ioo (by norm_num) (by norm_num) (bounds h).1

variable (b : TorusCollar Y) (S : SeparatingCollar X Y)

def productChart :
    Manifold.SmoothPartialEquiv TubeModel (ℝ × Manifold.SupportedIsotopy.SeamSpace) TorusTube
      (ℝ × Y) :=
  reorderCoordinates.toPartialDiffeomorph.trans (Manifold.SupportedIsotopy.chartProd
      (refl ℝ ℝ) b.band)

lemma productChart_source {x : Torus} {v : Euclidean 2} (h : v ∈ disk 2) :
    (x, v) ∈ b.productChart.source := by
  refine ⟨by trivial, ?_⟩
  exact ⟨by trivial, b.subset_source (show (x, bandCoordinate v) ∈ _ from ⟨by trivial, (bounds h).2⟩)⟩

variable [Nonempty Y]

private def tubeChart :
    Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube (↑S.positiveBand) :=
  ((b.productChart.trans S.collar).trans (Manifold.SupportedIsotopy.incl AmbientSpace _
        S.positiveBand_nonempty).symm)

omit [Nonempty Y] in
private lemma mem_positiveBand (z : Torus) {v : Euclidean 2} (h : v ∈ disk 2) :
    S.collar (sheetTime v, b.band (z, bandCoordinate v)) ∈ S.positiveBand :=
  S.positiveBand_mem.mpr ⟨_, (bounds h).1, _, rfl⟩

private lemma tubeChart_source : univ ×ˢ disk 2 ⊆ (b.tubeChart S).source := by
  rintro ⟨x, v⟩ ⟨_, hv⟩
  refine ⟨⟨b.productChart_source (x := x) (v := v) hv, S.mem_source (b.band (x, _))
        (time_mem (v := v) hv)⟩, ?_⟩
  change S.collar _ ∈ (Manifold.SupportedIsotopy.incl AmbientSpace _ S.positiveBand_nonempty).target
  rw [Manifold.SupportedIsotopy.incl_target]; exact mem_positiveBand b S x hv

def tube : FramedTube (↑S.positiveBand) where
  chart := (b.tubeChart S).restrSource (univ ×ˢ disk 2) (isOpen_univ.prod isOpen_ball)
  source_contains _ h := ⟨tubeChart_source _ _ h, h⟩

lemma tube_apply (z : Torus) {v : Euclidean 2} (h : v ∈ disk 2) :
    Manifold.SupportedIsotopy.incl AmbientSpace _ S.positiveBand_nonempty
      ((b.tube S).chart (z, v)) = S.collar (sheetTime v, b.band (z, bandCoordinate v)) :=
  Manifold.SupportedIsotopy.coe_incl_symm AmbientSpace _ S.positiveBand_nonempty
    (mem_positiveBand b S z h)

/-- `t` as a representative in this e→e collar, with lift. -/
def torusPair [T2Space X] : NullSurface (↑S.positiveBand) := ParallelPair.nullSurface (b.tube S)

end TorusCollar

end

end OAI.Geometry.Skein.ThomCollapse

/-! ## Partial balancing for the comparison on the empty-link cuts -/

namespace OAI.Geometry.Skein.ThomCollapse

open scoped _root_.Manifold ContDiff Function _root_.Topology
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

section
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W]
  [ChartedSpace AmbientSpace X] [ChartedSpace AmbientSpace Y] [ChartedSpace AmbientSpace W]
  [T2Space X] [T2Space Y] [T2Space W]

namespace NullSurface

variable (s t u : NullSurface X) (h : Disjoint s.nullHomotopy.support t.nullHomotopy.support)

lemma disjointUnion_carrier :
    (s.disjointUnion t h).nullHomotopy.support = s.nullHomotopy.support ∪
      t.nullHomotopy.support := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (s.nullHomotopy.closed.union t.nullHomotopy.closed)
    rintro x ⟨i, hi⟩; by_cases hx : x ∈ s.nullHomotopy.support
    · exact Or.inl hx
    exact Or.inr (by by_contra H; exact hi ((s.nullHomotopy.disjointUnion_right t.nullHomotopy h hx i).trans (t.nullHomotopy.eq_base_off_support H i)))
  apply union_subset
  · apply closure_mono; rintro x ⟨i, hi⟩
    have hx : x ∈ s.nullHomotopy.support := subset_closure ⟨_, hi⟩
    exact ⟨i, fun he => hi ((s.nullHomotopy.disjointUnion_left _ h hx _).symm.trans he)⟩
  apply closure_mono; rintro x ⟨i, hi⟩
  have hx : x ∉ s.nullHomotopy.support := Set.disjoint_right.mp h (subset_closure ⟨_, hi⟩)
  exact ⟨i, fun he => hi ((s.nullHomotopy.disjointUnion_right _ h hx _).symm.trans he)⟩

end NullSurface
end

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace AmbientSpace X] [ChartedSpace Manifold.SupportedIsotopy.SeamSpace Y] [Nonempty Y]
  [T2Space X] (S : SeparatingCollar X Y)

local instance (priority := low) : ChartedSpace (ℝ × Manifold.SupportedIsotopy.SeamSpace) (ℝ × Y) := prodChartedSpace ℝ ℝ Manifold.SupportedIsotopy.SeamSpace Y

end

end OAI.Geometry.Skein.ThomCollapse

/-! ## Reading t first as a *local* cylinder representative -/

namespace OAI.Geometry.Skein.ThomCollapse.OpenBand

open scoped _root_.Topology unitInterval _root_.Manifold ContDiff
open Function Filter Set TopologicalSpace Manifold.PartialDiffeomorph
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace AmbientSpace X] [ChartedSpace Manifold.SupportedIsotopy.SeamSpace Y]
local instance : ChartedSpace (TorusModel × ℝ) (Torus × ℝ) := prodChartedSpace TorusModel Torus ℝ ℝ
local instance (priority := low) : ChartedSpace (ℝ × Manifold.SupportedIsotopy.SeamSpace) (ℝ × Y) := prodChartedSpace ℝ ℝ Manifold.SupportedIsotopy.SeamSpace Y
variable (C : SeparatingCollar X Y) (b : TorusCollar Y)

abbrev interval : Set ℝ := Ioo (-2) 2

def band : Opens Y :=
  ⟨b.band '' (univ ×ˢ interval), b.band.isOpen_image (isOpen_univ.prod isOpen_Ioo)
    ((prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))).trans b.subset_source)⟩

end

end OAI.Geometry.Skein.ThomCollapse.OpenBand

/-! Finite *disjoint* cylinder insertions. -/

namespace OAI.Geometry.Skein.ThomCollapse.CollarGraph

open Function Set Filter Metric Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff BigOperators Function
noncomputable section

namespace FiniteUnion
variable {X W E V : Type} [TopologicalSpace X] [TopologicalSpace W] [ChartedSpace AmbientSpace X]
  [ChartedSpace AmbientSpace W] [T2Space X] [T2Space W]
variable {β : Type} (g : β → NullSurface X)

variable (dis : Pairwise (Disjoint on fun i => (g i).nullHomotopy.support))

def unionWithSupport (j : List β) (h : j.Nodup) :
    {v : NullSurface X // v.nullHomotopy.support = ⋃ i ∈ j, (g i).nullHomotopy.support} :=
  match j with
  | [] => ⟨NullSurface.empty _, by simp [NullSurface.empty]⟩
  | x :: u =>
    let V := unionWithSupport u h.of_cons
    have hv : Disjoint (g x).nullHomotopy.support V.val.nullHomotopy.support := by
      rw [V.prop, Set.disjoint_left]
      intro z hz hi; obtain ⟨i, h'⟩ := mem_iUnion.mp hi; obtain ⟨w, hw⟩ := mem_iUnion.mp h'
      exact Set.disjoint_left.mp (dis (fun (l : x = i) => (List.nodup_cons.mp h).1 (l.symm ▸ w))) hz
        hw
    ⟨(g x).disjointUnion V.val hv, by
      rw [NullSurface.disjointUnion_carrier, V.prop]; ext; simp⟩

abbrev union (j : List β) (h : j.Nodup) : NullSurface X := (unionWithSupport g dis j h).val

lemma support_union (j : List β) (h : j.Nodup) :
    (union g dis j h).nullHomotopy.support = ⋃ i ∈ j, (g i).nullHomotopy.support :=
  (unionWithSupport g dis j h).prop

lemma union_cons (x : β) {s : List β} (h : (x::s).Nodup) (k) :
    union g dis (x::s) h = (g x).disjointUnion (union g dis s h.of_cons) k := by simp only [union,unionWithSupport]

lemma disjoint_tail (x : β) (s : List β) (h : (x::s).Nodup) :
    Disjoint (g x).nullHomotopy.support (union g dis s h.of_cons).nullHomotopy.support := by
  rw [support_union]
  refine Set.disjoint_left.mpr ?_
  intro z hz hi; obtain ⟨i, h'⟩ := mem_iUnion.mp hi; obtain ⟨w, hw⟩ := mem_iUnion.mp h'
  exact Set.disjoint_left.mp (dis (fun (l : x = i) => (List.nodup_cons.mp h).1 (l.symm ▸ w))) hz hw

lemma union_apply_of_mem (j : List β) (h : j.Nodup) (x : β) (k : x ∈ j) {y : X}
    (hx : y ∈ (g x).nullHomotopy.support) (s) :
    (union g dis j h).nullHomotopy.run (s, y) = (g x).nullHomotopy.run (s, y) := by
  induction j with
  | nil => exact False.elim (List.not_mem_nil k)
  | cons i j ih =>
    have hu := disjoint_tail g dis i j h; rw [union_cons g dis i _ hu]
    rcases List.mem_cons.mp k with he|he
    · subst i; exact (g x).nullHomotopy.disjointUnion_left _ hu hx s
    have hw : y ∈ (union g dis j h.of_cons).nullHomotopy.support := by
      rw [support_union]; exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨he, hx⟩⟩
    exact ((g i).nullHomotopy.disjointUnion_right _ hu (Set.disjoint_right.mp hu hw) s).trans
      (ih h.of_cons he)

end FiniteUnion
namespace BandCoordinates
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
   [ChartedSpace AmbientSpace X] [ChartedSpace Manifold.SupportedIsotopy.SeamSpace Y]
     (S : SeparatingCollar X Y)
local instance (priority := low) : ChartedSpace (ℝ × Manifold.SupportedIsotopy.SeamSpace) (ℝ×Y) := prodChartedSpace ℝ ℝ Manifold.SupportedIsotopy.SeamSpace Y

abbrev interval := Ioo (0 : ℝ) 6

def ofCoordinates (s : interval) (y : Y) : S.positiveBand :=
  ⟨S.collar (s.val, y), S.positiveBand_mem.2 ⟨_, s.prop, _, rfl⟩⟩

def coordinates (x : S.positiveBand) := S.collar.symm x.val

lemma mem_target (x : S.positiveBand) : x.val ∈ S.collar.target := by
  obtain ⟨t, h, y, e⟩ := S.positiveBand_mem.1 x.prop
  rw [← e]; exact S.collar.mem_target (S.mem_source _ (Ioo_subset_Ioo (by norm_num) (by norm_num) h))

lemma coordinates_apply (t : interval) (x) : coordinates S (ofCoordinates S t x) = (t.val, x) :=
  S.collar.symm_apply_apply (S.mem_source x (Ioo_subset_Ioo (by norm_num) (by norm_num) t.prop))

lemma continuous_coordinates : Continuous (coordinates S) :=
  continuous_iff_continuousAt.mpr fun x =>
  (S.collar.symm.continuousAt (BandCoordinates.mem_target S _)).comp
    (x := x) continuous_subtype_val.continuousAt

lemma exists_coordinates (x : S.positiveBand) : ∃ s y, x = ofCoordinates S s y := by
  obtain ⟨s, h, v, he⟩ := S.positiveBand_mem.1 x.prop; exact ⟨⟨s, h⟩, _, Subtype.ext he.symm⟩

def cylinder (v : TopologicalSpace.Opens Y) : TopologicalSpace.Opens (↑S.positiveBand) :=
  ⟨(Prod.snd ∘ coordinates S) ⁻¹' (v : Set Y), v.isOpen.preimage (continuous_snd.comp
        (continuous_coordinates S))⟩

lemma disjoint_cylinders (u v : TopologicalSpace.Opens Y) (h : Disjoint (↑u : Set Y) v) :
    Disjoint (↑(cylinder S u) : Set (↑S.positiveBand)) (cylinder S v) := Disjoint.preimage
      (Prod.snd ∘ coordinates S) h

private lemma subset_source : interval ×ˢ univ ⊆ S.collar.source := by
  rintro ⟨t, y⟩ ⟨hp, _⟩; exact S.mem_source _ (Ioo_subset_Ioo (by norm_num) (by norm_num) hp)

variable [CompactSpace Y]

lemma compact_preimage {K : Set ℝ} (h : IsCompact K) (hi : K ⊆ interval) : IsCompact
    ((Prod.fst ∘ coordinates S) ⁻¹' K) := by
  apply Topology.IsInducing.subtypeVal.isCompact_iff.mpr
  convert ((h.prod (isCompact_univ (X := Y))).image_of_continuousOn ((continuousOn S.collar).mono
    ((prod_mono hi Subset.rfl).trans (subset_source S)))) using 1
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩; obtain ⟨t, y, e⟩ := exists_coordinates _ u; subst u
    refine ⟨(t.val, y), ⟨?_, by trivial⟩, rfl⟩
    change (coordinates _ _).1 ∈ K at hu; rwa [coordinates_apply] at hu
  rintro ⟨⟨t, y⟩, ⟨ht, _⟩, rfl⟩
  refine ⟨ofCoordinates S ⟨t, hi ht⟩ y, ?_, rfl⟩
  change (coordinates _ _).1 ∈ K; rw [coordinates_apply]; exact ht

end BandCoordinates

end

end OAI.Geometry.Skein.ThomCollapse.CollarGraph

namespace OAI.Geometry.Skein.ThomCollapse.CollarGraph

open scoped _root_.Topology _root_.Manifold ContDiff Function BigOperators
open Function Set Filter TopologicalSpace Manifold.PartialDiffeomorph
noncomputable section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace Manifold.SupportedIsotopy.SeamSpace Y]
  [CompactSpace Y] [T2Space Y]
local instance : ChartedSpace (TorusModel × ℝ) (Torus × ℝ) := prodChartedSpace TorusModel Torus ℝ ℝ

structure Decomposition (Y E V : Type) [TopologicalSpace Y]
    [ChartedSpace Manifold.SupportedIsotopy.SeamSpace Y] where
  edge : E → TorusCollar Y
  region : V → Opens Y
  endpoint : E → Bool → V
  endpoints_ne (i : E) : endpoint i true ≠ endpoint i false
  mem_endpoint_region (i) (p : Torus) (s) : (edge i).band (p, ParallelTori.axis 0 s) ∈ region (endpoint i s)
  region_nonempty (v) : Nonempty (region v)
  covers (y : Y) : (∃ i, y ∈ region i) ∨ ∃ (j : E) (p : Torus) (x : ℝ), |x| < 1/4 ∧ y = (edge j).band (p,x)
  disjoint_bands : Pairwise (Disjoint on (fun i => (edge i).band.target))
  disjoint_regions : Pairwise (Disjoint on (fun i => (↑(region i) : Set Y)))

namespace BandProfile

private def bump : ContDiffBump (0 : ℝ) := ⟨1, 3/2, by norm_num, by norm_num⟩

def profile (s : ℝ) := bump s * (ParallelPair.smoothAbs s - 1/2) + (1-bump s)*(1/2)

lemma profile_near {s : ℝ} (h : |s| ≤ 1) : profile s = ParallelPair.smoothAbs s - 1/2 := by
  have he : bump s = 1 := bump.one_of_mem_closedBall (by change dist s 0 ≤ 1; simpa using h)
  rw [profile, he]; ring

lemma profile_far {s : ℝ} (h : 3/2 ≤ |s|) : profile s = 1/2 := by
  have he : bump s = 0 := bump.zero_of_le_dist (by change 3/2 ≤ dist s 0; simpa using h)
  rw [profile, he]; ring

lemma le_profile {s : ℝ} (h : 1 ≤ |s|) : 1/2 ≤ profile s := by
  unfold profile; rw [ParallelPair.smoothAbs_eq (by linarith : 1/4 ≤ |s|)]
  nlinarith [bump.nonneg (x := s)]

lemma bounds (s) : -(1 : ℝ)/2 ≤ profile s ∧ profile s ≤ 2 := by
  rcases le_total |s| 1 with h|h
  · rw [profile_near h]; constructor <;> linarith [ParallelPair.smoothAbs_nonneg s, ParallelPair.smoothAbs_le s]
  refine ⟨by linarith [le_profile h], ?_⟩
  rcases le_total |s| (3/2) with v|v
  · unfold profile; rw [ParallelPair.smoothAbs_eq (by linarith : 1/4 ≤ |s|)]
    nlinarith [bump.le_one (x := s), bump.nonneg (x := s)]
  rw [profile_far v]; norm_num

lemma smooth : ContDiff ℝ ∞ profile :=
  (bump.contDiff.mul (ParallelPair.smoothAbs_smooth.sub contDiff_const)).add
  ((contDiff_const.sub bump.contDiff).mul contDiff_const)

end BandProfile

variable {E V : Type}
namespace Decomposition
variable (S : Decomposition Y E V)

section
omit [CompactSpace Y] [T2Space Y]

open Classical in
private def bandContribution (b : TorusCollar Y) (x : Y) : ℝ :=
  if x ∈ b.band.target then BandProfile.profile (b.band.symm x).2 - 1/2 else 0

private lemma bandContribution_apply {x : Torus × ℝ} (b : TorusCollar Y) (hx : x ∈ b.band.source) :
    bandContribution b (b.band x) = BandProfile.profile x.2 - 1/2 := by
  simp only [bandContribution, ite_eq_left (b.band.mem_target hx), b.band.symm_apply_apply hx]

private lemma bandContribution_off {x : Y} (b : TorusCollar Y) (hx : x ∉ b.band.target) :
    bandContribution b x = 0 := by
  rw [bandContribution, ite_eq_right hx]

variable [Fintype E]

def profile (x : Y) := 1/2 + ∑ i : E, bandContribution (S.edge i) x

lemma profile_off {x} (h : ∀ i, x ∉ (S.edge i).band.target) : S.profile x = 1/2 := by
  simp [profile, bandContribution_off _ (h _)]

lemma profile_in {x} (i) (h : x ∈ (S.edge i).band.source) :
    S.profile ((S.edge i).band x) = BandProfile.profile x.2 := by
  classical
  unfold profile
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ht => by
    apply bandContribution_off; exact Set.disjoint_left.mp (S.disjoint_bands ht.symm) ((S.edge i).band.mem_target h)), bandContribution_apply _ h]; ring

lemma profile_bounds (x : Y) : -1/2 ≤ S.profile x ∧ S.profile x ≤ 2 := by
  by_cases he : ∀ i, x ∉ (S.edge i).band.target
  · rw [S.profile_off he]; norm_num
  push Not at he; obtain ⟨i, h⟩ := he; let A := (S.edge i).band
  obtain ⟨y, hy, rfl⟩ : x ∈ A '' A.source := ⟨_, A.mem_source h, A.apply_symm_apply h⟩
  change -1/2 ≤ S.profile ((S.edge i).band y) ∧ S.profile ((S.edge i).band y) ≤ 2
  rw [profile_in _ _ hy]; exact BandProfile.bounds _

end

variable [Fintype E]
omit [CompactSpace Y]
lemma profile_smooth : ContMDiff 𝓘(ℝ, Manifold.SupportedIsotopy.SeamSpace) 𝓘(ℝ, ℝ) ∞ S.profile := by
  apply contMDiff_const.add
  apply ContMDiff.sum; intro i _
  let b := S.edge i
  change ContMDiff _ _ _ (bandContribution b)
  intro x
  by_cases h : x ∈ b.band.target
  · have hf : ContMDiff 𝓘(ℝ, TorusModel × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : Torus×ℝ→ℝ) := by
      rw [modelWithCornersSelf_prod]; exact contMDiff_snd
    apply ((BandProfile.smooth.contMDiff.contMDiffAt.comp x
      ((hf _).comp x (b.band.symm.contMDiffAt h))).sub contMDiffAt_const).congr_of_eventuallyEq
    filter_upwards [b.band.open_target.mem_nhds h] with y hy
    exact ite_eq_left hy
  let A : Set (Torus×ℝ) := univ ×ˢ Icc (-2) 2
  have ht : A ⊆ b.band.source := (prod_mono Subset.rfl
    (Icc_subset_Ioo (by norm_num) (by norm_num))).trans b.subset_source
  have ho := ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    ((continuousOn _).mono ht)).isClosed
  apply (contMDiffAt_const (c := 0)).congr_of_eventuallyEq
  filter_upwards [ho.isOpen_compl.mem_nhds (show x ∉ b.band '' A by rintro ⟨x, hx, rfl⟩; exact h (b.band.mem_target (ht hx)))]
    with y hy
  by_cases hv : y ∈ b.band.target
  · have he : (b.band.symm y).2 ∉ Icc (-2 : ℝ) 2 :=
      fun he => hy ⟨_, ⟨by trivial, he⟩, b.band.apply_symm_apply hv⟩
    have hl : ¬|(b.band.symm y).2| ≤ 2 := fun H=> he (abs_le.mp H)
    simp only [bandContribution, ite_eq_left hv, BandProfile.profile_far
        (lt_of_le_of_lt (by norm_num : (3 : ℝ)/2 ≤ 2) (lt_of_not_ge hl)).le,
      sub_self]
  exact bandContribution_off b hv

end Decomposition

end

end OAI.Geometry.Skein.ThomCollapse.CollarGraph

namespace OAI.Geometry.Skein.ThomCollapse.CollarGraph

open scoped _root_.Manifold _root_.Topology ContDiff BigOperators Function
open Function Set Filter Manifold.PartialDiffeomorph TopologicalSpace
noncomputable section

open ParallelPair BandCoordinates
variable {X Y E V : Type} [TopologicalSpace X] [TopologicalSpace Y]
   [ChartedSpace AmbientSpace X] [ChartedSpace Manifold.SupportedIsotopy.SeamSpace Y] [Nonempty Y]
     [Fintype E]
  [T2Space X] (S : SeparatingCollar X Y)
  (G : Decomposition Y E V)
local instance : ChartedSpace (TorusModel × ℝ) (Torus × ℝ) := prodChartedSpace TorusModel Torus ℝ ℝ
local instance (priority := low) : ChartedSpace (ℝ × Manifold.SupportedIsotopy.SeamSpace) (ℝ × Y) :=
  prodChartedSpace ℝ ℝ Manifold.SupportedIsotopy.SeamSpace Y
namespace ShiftedCollapse

/-- Sweep toward the slot volumes (edge case), or away from the complementary cores (vertex
case). The shifted formula will also let us calculate the *difference* loops. Cylinder time
center at t=4. -/
def positiveShift (s : unitInterval) := 1/2-ParallelPair.center s

def negativeShift (s : unitInterval) := -3*(1-(s : ℝ))

def shift (den : Bool) := if den then positiveShift else negativeShift

def shiftedCollapse (den : Bool) (u t : ℝ) (s : unitInterval) :=
  collapse (Manifold.SupportedIsotopy.axes.symm (u+shift den s, t-4))

private lemma positiveShift_nonneg (s : unitInterval) : 0 ≤ positiveShift s := by
  unfold positiveShift ParallelPair.center radius
  linarith [s.prop.2]

lemma endpoint_eq (u t) : shiftedCollapse true u t 1 = shiftedCollapse false u t 1 := by
  simp [shiftedCollapse, shift, positiveShift, ParallelPair.center, negativeShift]

lemma initial_eq_infinity (den) (u t : ℝ) (hx : u ∈ Icc (-(1 : ℝ)/2) 2) :
    shiftedCollapse den u t 0 = infinity := by
  let z := Manifold.SupportedIsotopy.axes.symm (u+shift den 0, t-4)
  have he : radius ≤ |z 0| := by
    unfold z; simp only [Manifold.SupportedIsotopy.axes_symm_zero]; obtain ⟨ha, hb⟩ := hx
    cases den with
    | false =>
      change _ ≤ |u + -3*((1:ℝ)-0)|
      exact le_abs.mpr (Or.inr (by unfold radius; linarith))
    | true =>
      have hh : shift true 0=(1:ℝ)/2+radius := by simp [shift,positiveShift,ParallelPair.center]
      rw [hh]
      exact le_abs.mpr (Or.inl (by unfold radius; linarith))
  exact (collapse_tip z).2 (he.trans (show |z 0| ≤ ‖z‖ from PiLp.norm_apply_le z 0))

lemma bounds_of_ne_infinity {den x t s} (h : shiftedCollapse den x t s ≠ infinity) :
    |x+shift den s| < radius ∧ |t-4| < radius := by
  let v := Manifold.SupportedIsotopy.axes.symm (x+shift den s, t-4)
  have he : ‖v‖ < radius := lt_of_not_ge (fun H => h ((collapse_tip v).mpr H))
  have hi (i) : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
  have hl := lt_of_le_of_lt (hi 0) he
  have ht := lt_of_le_of_lt (hi 1) he
  unfold v at *
  rw [Manifold.SupportedIsotopy.axes_symm_zero] at hl; rw [Manifold.SupportedIsotopy.axes_symm_one] at ht; exact ⟨hl, ht⟩

lemma time_mem {den x t s} (h : shiftedCollapse den x t s ≠ infinity) : t ∈ Ioo 3 5 := by
  obtain h := abs_lt.mp (bounds_of_ne_infinity h).2
  unfold radius at h; constructor <;> linarith [h.1, h.2]

lemma lt_radius_of_ne_infinity {x t s} (h : shiftedCollapse true x t s ≠ infinity) : x < radius :=
  lt_of_le_of_lt (show x ≤ x+shift true s from le_add_of_nonneg_right (positiveShift_nonneg s))
    (abs_lt.mp (bounds_of_ne_infinity h).1).2

lemma continuous_shiftedCollapse (den) :
    Continuous (fun p : ℝ × ℝ × unitInterval => shiftedCollapse den p.1 p.2.1 p.2.2) := by
  apply collapse_cont.comp; apply Manifold.SupportedIsotopy.axes.symm.continuous.comp; cases den
  · change Continuous (fun p : ℝ×ℝ×unitInterval => (p.1+negativeShift p.2.2, p.2.1-4))
    unfold negativeShift; fun_prop
  change Continuous (fun p : ℝ×ℝ×unitInterval => (p.1+positiveShift p.2.2, p.2.1-4))
  unfold positiveShift ParallelPair.center; fun_prop

end ShiftedCollapse

namespace Decomposition

def tube (i : E) := (G.edge i).tube S

def pair (i : E) : NullSurface (↑S.positiveBand) := (G.edge i).torusPair S

def openBand (i : E) : Opens Y := OpenBand.band (G.edge i)

omit [Fintype E] [T2Space X] in
lemma tube_coordinates (i) (x : Torus) {t : Euclidean 2} (h : t ∈ disk 2) :
    coordinates S ((tube S G i).chart (x, t)) = (TorusCollar.sheetTime t,
        (G.edge i).band (x, TorusCollar.bandCoordinate t)) :=
  let b := G.edge i
  calc
    _ = S.collar.symm (S.collar (TorusCollar.sheetTime t,
          b.band (x, TorusCollar.bandCoordinate t))) :=
      congrArg S.collar.symm (b.tube_apply S x h)
    _ = _ := S.collar.symm_apply_apply (S.mem_source _ (TorusCollar.time_mem h))

omit [Fintype E] in
lemma pair_support_subset (i) :
    (Decomposition.pair S G i).nullHomotopy.support ⊆ (cylinder S (G.openBand i) :
        Set (↑S.positiveBand)) := by
  intro x hx
  obtain ⟨⟨p, v⟩, ⟨_, hv⟩, rfl⟩ := (homotopy_sub (tube S G i)) hx
  change (coordinates _ _).2 ∈ G.openBand i; rw [tube_coordinates S G i p hv]; refine ⟨(p, TorusCollar.bandCoordinate v), ⟨by trivial, ?_⟩, rfl⟩
  have he : ‖v‖ < 1 := by simpa [disk] using hv
  apply abs_lt.mp
  change |v 0|<2
  exact lt_trans (lt_of_le_of_lt (PiLp.norm_apply_le v 0) he) (by norm_num)

omit [Nonempty Y] [Fintype E] in
lemma disjoint_openBands : Pairwise (Disjoint on fun i => (↑(G.openBand i) : Set Y)) := by
  have he (i : E) : (↑(G.openBand i) : Set Y) ⊆ (G.edge i).band.target := by
    rintro _ ⟨⟨x, t⟩, ⟨_, h⟩, rfl⟩; exact (G.edge i).band.mem_target ((G.edge i).subset_source
      (a := (x,t)) ⟨by trivial,Ioo_subset_Ioo (by norm_num) (by norm_num) h⟩)
  intro i j k
  exact (G.disjoint_bands k).mono (he _) (he _)

omit [Fintype E] in
lemma disjoint_pair_supports :
    Pairwise (Disjoint on fun i => (Decomposition.pair S G i).nullHomotopy.support) := by
  intro i j k
  exact (disjoint_cylinders S _ _ (G.disjoint_openBands k)).mono (G.pair_support_subset S i)
    (G.pair_support_subset S j)

def pairUnion (j : List E) (h : j.Nodup) : NullSurface (↑S.positiveBand) :=
  FiniteUnion.union (Decomposition.pair S G) (disjoint_pair_supports S G) j h

omit [T2Space X] in
private lemma pair_apply (i) (x : Torus) {v : Euclidean 2} (h : v ∈ disk 2) t :
    let u := coordinates S ((tube S G i).chart (x, v))
    collapse (fold t v) = ShiftedCollapse.shiftedCollapse true (G.profile u.2) u.1 t := by
  intro u; dsimp only [u]; rw [tube_coordinates S G i x h]; dsimp only
  let b := G.edge i
  have he :=
    b.subset_source (show (x, TorusCollar.bandCoordinate v) ∈
        _ from ⟨by trivial, (TorusCollar.bounds h).2⟩)
  have hp : ‖v‖ < 1 := by simpa [disk] using h
  have hx : |v 0| ≤ 1 := (lt_of_le_of_lt (PiLp.norm_apply_le v 0) hp).le
  rw [G.profile_in i he]; unfold fold ShiftedCollapse.shiftedCollapse
  change _ = collapse (Manifold.SupportedIsotopy.axes.symm (BandProfile.profile
        (v 0)+ShiftedCollapse.positiveShift t, v 1+4-4))
  rw [BandProfile.profile_near hx, add_sub_cancel_right, ShiftedCollapse.positiveShift]; congr 3; ring

lemma pairUnion_apply (j : List E) (h : j.Nodup) (all : ∀ i, i ∈ j) (t) (x : S.positiveBand) :
    (G.pairUnion S j h).nullHomotopy.run (t, x) = ShiftedCollapse.shiftedCollapse true
      (G.profile (coordinates S x).2) (coordinates S x).1 t := by
  by_cases he : ∃ i, x ∈ (Decomposition.pair S G i).nullHomotopy.support
  · obtain ⟨i, hi⟩ := he
    rw [show (G.pairUnion S j h).nullHomotopy.run _ = _ from FiniteUnion.union_apply_of_mem _ _ _ h
        i (all _) hi t]
    obtain ⟨⟨v, w⟩, ⟨_, hw⟩, rfl⟩ := (homotopy_sub (tube S G i)) hi
    exact (homotopy_inside (tube S G i) ((tube S G i).source_contains ⟨by trivial, hw⟩) t).trans
      (pair_apply S G i v hw t)
  rw [CompactHomotopy.eq_base_off_support _ (x := x) (show x ∉
        (G.pairUnion S j h).nullHomotopy.support from fun ht => by
    rw [pairUnion, FiniteUnion.support_union] at ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht; exact he ⟨i, (mem_iUnion.mp hi).choose_spec⟩)]
  symm; by_contra hx
  obtain hd := ShiftedCollapse.lt_radius_of_ne_infinity hx
  obtain ⟨s, y, hp⟩ := exists_coordinates S x
  subst x; rw [coordinates_apply] at hx hd
  by_cases H : ∀ i, y ∉ (G.edge i).band.target
  · dsimp only at hd; rw [G.profile_off H] at hd; norm_num at hd
  push Not at H; obtain ⟨i, u⟩ := H
  let b := G.edge i
  obtain ⟨⟨z, v⟩, hv, rfl⟩ : y ∈ b.band '' b.band.source :=
    ⟨_, b.band.mem_source u, b.band.apply_symm_apply u⟩
  change G.profile ((G.edge i).band (z, v)) < radius at hd
  rw [G.profile_in _ hv] at hd
  have hL : |v| < 1 := lt_of_not_ge (fun H=>by
    have hQ := BandProfile.le_profile H
    change BandProfile.profile v < _ at hd
    exact hd.not_ge (le_trans (by norm_num [radius] : radius ≤ 1/2) hQ))
  let p := Manifold.SupportedIsotopy.axes.symm (v, s.val-4)
  have ht : TorusCollar.sheetTime p=s.val := by rw [TorusCollar.sheetTime]; unfold p; rw [Manifold.SupportedIsotopy.axes_symm_one]; ring
  have hr : TorusCollar.bandCoordinate p = v := Manifold.SupportedIsotopy.axes_symm_zero v _
  have HH : collapse (fold t p) ≠ infinity := by
    convert hx using 2
    change collapse (Manifold.SupportedIsotopy.axes.symm (smoothAbs _-_, _)) =
      collapse (Manifold.SupportedIsotopy.axes.symm
        (G.profile ((G.edge i).band (z, v))+ShiftedCollapse.positiveShift t, _))
    rw [G.profile_in _ hv, BandProfile.profile_near hL.le]; dsimp only; unfold ShiftedCollapse.positiveShift p; rw [Manifold.SupportedIsotopy.axes_symm_zero, Manifold.SupportedIsotopy.axes_symm_one]; congr 3; ring
  have hs := norm_le_of_ne_infinity p t HH
  have hm : p ∈ disk 2 := by simpa only [disk,mem_ball_zero_iff] using hs.trans_lt (show (3:ℝ)/4<1 by norm_num)
  apply he; refine ⟨i, ?_⟩
  let C := tube S G i; let w := C.chart (z, p)
  rw [show ofCoordinates S s (b.band (z, v)) = w from Subtype.ext (by
    have H := b.tube_apply S z hm; rw [ht, hr] at H; exact H.symm)]
  have hu : (homotopy C).run (t, w) ≠ infinity := fun H => HH
    ((homotopy_inside C (C.source_contains (a := (z, p)) ⟨by trivial, hm⟩) t).symm.trans H)
  exact subset_closure (show w ∈ _ from ⟨t, hu⟩)

end Decomposition

end

end OAI.Geometry.Skein.ThomCollapse.CollarGraph

namespace OAI.Geometry.Skein.ThomCollapse.CollarGraph

open scoped _root_.Topology _root_.Manifold ContDiff BigOperators Function
open Function Set Filter Manifold.PartialDiffeomorph Metric TopologicalSpace
noncomputable section

open BandCoordinates ShiftedCollapse Decomposition

variable {X Y E V : Type} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace AmbientSpace X]
  [ChartedSpace Manifold.SupportedIsotopy.SeamSpace Y]
  [Nonempty Y] [T2Space X] [T2Space Y] [CompactSpace Y] [Fintype E]
  (S : SeparatingCollar X Y) (G : Decomposition Y E V)

-- Either path is supported in a common slice.

def centralBand : Set (↑S.positiveBand) := (Prod.fst ∘ coordinates S) ⁻¹' Set.Icc 3 5

omit [Nonempty Y] [T2Space X] [T2Space Y] in
lemma compact_centralBand : IsCompact (centralBand S) :=
  BandCoordinates.compact_preimage S isCompact_Icc
  (Set.Icc_subset_Ioo (by norm_num) (by norm_num))

omit [T2Space Y] [T2Space X] [Nonempty Y] [CompactSpace Y] in
lemma scaled_profile_mem (s : unitInterval) (x : S.positiveBand) :
    s.val * G.profile (coordinates S x).2 ∈ Icc (-(1 : ℝ)/2) 2 := by
  let w := G.profile (coordinates S x).2
  have he : -(1 : ℝ)/2 ≤ w ∧ w ≤ 2 := G.profile_bounds _
  change _ ∈ Set.Icc _ _
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left he.1 s.prop.1); nlinarith [s.prop.2]
  exact le_trans (mul_le_mul_of_nonneg_left he.2 s.prop.1) (by linarith [s.prop.2])

def collapseHomotopy (den : Bool) (s : unitInterval) :
    CompactHomotopy (↑S.positiveBand) infinity := by
  let f (x : S.positiveBand) (i : unitInterval) :=
    shiftedCollapse den (s.val * G.profile (coordinates S x).2) (coordinates S x).1 i
  refine ⟨⟨fun z => f z.2 z.1, ?_⟩, fun x => initial_eq_infinity _ _ _ (scaled_profile_mem S G _ x),
      ?_⟩
  · let k := fun z : unitInterval × (↑S.positiveBand) => coordinates S z.2
    have hk : Continuous k := (BandCoordinates.continuous_coordinates S).comp continuous_snd
    have he : Continuous fun z : unitInterval × (↑S.positiveBand) =>
        (s.val * G.profile (k z).2, (k z).1, z.1) :=
      (continuous_const.mul (G.profile_smooth.continuous.comp
        (continuous_snd.comp hk))).prodMk ((continuous_fst.comp hk).prodMk continuous_fst)
    have H := (continuous_shiftedCollapse den).comp he
    exact H
  refine (compact_centralBand S).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (compact_centralBand S).isClosed)
  rintro x ⟨t, ht⟩; exact Set.Ioo_subset_Icc_self (ShiftedCollapse.time_mem (den := den) (x := s.val * G.profile (coordinates S x).2)
    (t := (coordinates S x).1) (s := t) ht)

omit [Nonempty Y] in
lemma collapseHomotopy_apply (den) (v : unitInterval) (i) (x) :
    (collapseHomotopy S G den v).run (i, x) =
    shiftedCollapse den (v.val * G.profile (coordinates S x).2) (coordinates S x).1 i := rfl

omit [Nonempty Y] in
lemma endpoint_eq (s : unitInterval) :
    (collapseHomotopy S G false s).endpoint = (collapseHomotopy S G true s).endpoint := by
  ext x; exact (ShiftedCollapse.endpoint_eq ..).symm

open FiniteUnion
variable (j : List E) (h : j.Nodup) (en : ∀ i, i ∈ j)

include en in
lemma pairUnion_homotopy : (G.pairUnion S j h).nullHomotopy = collapseHomotopy S G true 1 := by
  apply CompactHomotopy.ext; ext ⟨t, x⟩
  rw [G.pairUnion_apply S _ _ en, collapseHomotopy_apply]; simp

def alternateLift : NullSurface (↑S.positiveBand) where
  surface := (G.pairUnion S j h).surface
  nullHomotopy := collapseHomotopy S G false 1
  representsSurface := by
    rw [CollarGraph.endpoint_eq S G, ← pairUnion_homotopy S G j h en]
    exact (G.pairUnion S j h).representsSurface

end

end OAI.Geometry.Skein.ThomCollapse.CollarGraph
