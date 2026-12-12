import OAI.Geometry.DifferentialTopology.Surgery.PuncturedSurfaces

/-!
Glue punctured tori into the spherical patches and describe the orientation, interior and inclusions
of the resulting surface.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace PuncturedDisk

structure SurfaceAtlas (C : PuncturedDisk) where
 Surface : Type
 [topology : TopologicalSpace Surface]
 [retract : SmoothRetract Surface]
 [compact : CompactSpace Surface]
 orientation : Orientation Surface ℂ
 sphereChart : SphereModel → Surface
 torusChart : DiskPatch → TwoTorus → Surface
 regular_sphere : InjectiveRegularOn sphereChart C.openSpherePart
 regular_torus : ∀p ∈ C.patches, InjectiveRegularOn (torusChart p) OpenPuncturedTorus
 disjoint : C.patches.PairwiseDisjoint (fun p => torusChart p '' OpenPuncturedTorus)
 gluing : ∀ ⦃p v t⦄, p ∈ C.patches→ v ∈ C.openSpherePart → t ∈ OpenPuncturedTorus →
          (sphereChart v = torusChart p t ↔ Seam p v t)
 cover : ∀z, z ∈ sphereChart '' C.openSpherePart ∨ ∃p ∈ C.patches, z ∈ torusChart p '' OpenPuncturedTorus

variable (C : PuncturedDisk)

private lemma atlas_empty : Nonempty (SurfaceAtlas empty) := by
 have e:empty.openSpherePart=univ:=by simp [empty, openSpherePart,omitSphericalPatches,omitPatches]
 exact ⟨{ Surface := SphereModel
          orientation := modelOrientation
          sphereChart := id
          torusChart := fun _ _ => complexSplit.pole
          regular_sphere := ⟨fun _ _ => RegularAt.id _, injOn_id _⟩
          regular_torus := by simp [empty]
          disjoint := by simp [empty]
          gluing := by simp [empty]
          cover := fun z => .inl ⟨z, e.symm ▸ mem_univ z, rfl⟩ }⟩

section indexed

private abbrev IndexedSeam (v : SphereModel) (t : C.patches × TwoTorus) := Seam t.1.val v t.2

private lemma singleValued :
    Gluing.SingleValued C.openSpherePart (univ×ˢ OpenPuncturedTorus) C.IndexedSeam where
 right_unique := by
   rintro _ ⟨p, x⟩ ⟨q, y⟩ _ _ _ ⟨a, i, e, d⟩ ⟨b, j, f, l⟩
   have n := complexSplit.invStereo_inj (e.trans f.symm)
   have g :=
     Subtype.ext (C.eq_of_mem_doubleDisk p.prop q.prop (DiskPatch.mem_image_disk _ i.2)
         (n.symm ▸ DiskPatch.mem_image_disk _ j.2))
   subst q
   obtain rfl := DiskPatch.inj _ n
   exact Prod.ext rfl (d.symm.trans l)
 left_unique := by
   rintro _ _ _ _ _ _ ⟨x, i, e, d⟩ ⟨y, j, f, g⟩
   have n :=
     injectiveRegularOn_torusPatch.inj (complexDisk_mem.mpr (closedOverlapAnnulus_inversion i).2)
       (complexDisk_mem.mpr (closedOverlapAnnulus_inversion j).2)
         (d.trans g.symm)
   have w := congrArg inversion n
   rw[inversion_inversion, inversion_inversion] at w
   exact e.symm.trans (w.symm ▸ f)

private lemma sphere_or_seam (v : SphereModel) (h : v ∈ C.openSpherePart) :
  v ∈ C.closedSpherePart ∨ ∃y ∈ (univ×ˢPuncturedTorus), C.IndexedSeam v y := by
 rcases C.either v h with m|⟨p,i,x,g,d,rfl⟩
 · exact .inl m
 have w : x ∈ closedOverlapAnnulus := ⟨g.le, d.le.trans one_le_two⟩
 have d' : 1 ≤ ‖inversion x‖ := by
   rw[norm_inversion]
   exact (one_le_inv₀ (norm_pos_iff.mpr (closedOverlapAnnulus_ne w))).mpr d.le
 exact .inr ⟨(⟨p, i⟩, _), ⟨trivial, (puncturedTorus_torusPatch
         (closedOverlapAnnulus_inversion w).2).mpr d'⟩,
      x, w, rfl, rfl⟩

private lemma torus_or_seam (y : C.patches × TwoTorus) (m : y ∈ univ×ˢ OpenPuncturedTorus) :
  y ∈ univ×ˢPuncturedTorus ∨ ∃x ∈ C.closedSpherePart, C.IndexedSeam x y := by
 rcases neighborhood_puncturedTorus y.2 m.2 with h|⟨z,t,v,g⟩
 · exact .inl ⟨trivial, h⟩
 have w : z ∈ closedOverlapAnnulus := ⟨t.le, v.le.trans one_le_two⟩
 refine .inr ⟨_, C.mem_closedSpherePart_iff.mpr ((C.near_patch_iff y.1.prop
         (closedOverlapAnnulus_inversion w).2).mpr ?_),
    _, closedOverlapAnnulus_inversion w, rfl, (congrArg torusPatch (inversion_inversion z)).trans g.symm⟩
 rw[norm_inversion]
 exact (one_le_inv₀ (norm_pos_iff.mpr (closedOverlapAnnulus_ne w))).mpr v.le

variable [TopologicalSpace C.patches][DiscreteTopology C.patches][SmoothRetract C.patches]

private lemma orientedOverlap_all :
    ∃b : Orientation (C.patches×TwoTorus) ℂ, Gluing.OrientedOverlap modelOrientation b
    C.openSpherePart (univ×ˢ OpenPuncturedTorus) C.IndexedSeam := by
 let a : ∀u : C.patches×TwoTorus, RegularAt Prod.snd u :=
   fun _ => (smoothInverseAt_mk _ _).flip.regularAt
 let b := torusOrientation.pullback Prod.snd a
 refine ⟨b, ?_, ?_⟩
 · rintro v ⟨p, h⟩ i w u
   obtain ⟨f, g, m, t, r⟩ := (C.orientedOverlap p.prop).shift i w.2 u
   refine ⟨(fun z => (p, z))∘f, g.compWith (smoothInverseAt_mk p _).regularAt, ?_, Prod.ext rfl t,
       r⟩
   have e := (smoothInverseAt_mk p (f v)).localSign_eq_inv (b := torusOrientation) (c := b)
   rw [localSign_compWith _ torusOrientation _ g (smoothInverseAt_mk p _).regularAt, e, m, one_mul]
   exact localSign_pullback torusOrientation _ a _
 rintro v ⟨p, h⟩ i w u
 have d : ∀ᶠz in 𝓝 (v, h),¬Seam p.val z.1 z.2 := (C.orientedOverlap p.prop).gap i w.2 u
 have n :
     Tendsto (fun z : SphereModel × C.patches × TwoTorus => (z.1, z.2.2)) (𝓝 (v, p, h))
       (𝓝 (v, h)) := by
   exact continuousAt_fst.prodMk (continuous_snd.continuousAt.comp continuousAt_snd)
 have r : Tendsto (fun z : SphereModel × C.patches × TwoTorus => z.2.1) (𝓝 (v, p, h)) (𝓝 p) :=
   continuousAt_fst.comp continuousAt_snd
 filter_upwards [n.eventually d, r.eventually (show ∀ᶠq in 𝓝 p, q = p by simp)]
 rintro ⟨_, _, _⟩ a e
 cases e
 exact a

private lemma atlas_nonempty [Nonempty C.patches] : Nonempty (SurfaceAtlas C) := by
 have := complexSplit.nonempty_sphere
 classical
 obtain ⟨_, f⟩ := orientedOverlap_all C
 obtain ⟨H, h, k, g, b, s, t, w, a, d⟩ := Gluing.glue_oriented
       ⟨_, C.omitSphericalPatches_pole _⟩ C.open_OpenSpherePart (isOpen_univ.prod open_OpenPuncturedTorus) C.closedSpherePart_subset (prod_mono
        (Subset.refl (univ : Set C.patches)) puncturedTorus_sub) C.isCompact_closedSpherePart
        (isCompact_univ.prod isCompact_puncturedTorus) f C.singleValued C.sphere_or_seam C.torus_or_seam
 let q (p : DiskPatch)(x : TwoTorus) :=
   if m : p ∈ C.patches then t (⟨p, m⟩, x) else s complexSplit.pole
 refine ⟨{
     Surface := H
     topology := h
     retract := g
     compact := k
     orientation := b
     sphereChart := s
     torusChart := q
     regular_sphere := a
     regular_torus := ?_
     disjoint := ?_
     gluing := ?_
     cover := ?_}⟩
 · intro p i
   simp only [q, dite_eq_left i]
   exact ⟨fun x j => (smoothInverseAt_mk (⟨p, i⟩ : C.patches) x).regularAt.compWith
       (d.regularAt _ ⟨trivial, j⟩),
          fun x j y k e=>congrArg Prod.snd <| d.inj (x₁:=(⟨p,i⟩,x)) (x₂:=(⟨p,i⟩,y)) ⟨trivial,j⟩ ⟨trivial,k⟩ e⟩

 · intro p i r j n
   rw [Function.onFun, disjoint_left]
   rintro _ ⟨x, u, rfl⟩ ⟨y, v, e⟩
   unfold q at e

   rw [dite_eq_left i, dite_eq_left j] at e
   exact n (congrArg (fun z:C.patches×TwoTorus=>z.1.val) <| d.inj ⟨trivial,u⟩ ⟨trivial,v⟩ e.symm)
 · intro p x y i u v
   simp only [q, dite_eq_left i]
   exact w.eq_iff (y := (⟨p, i⟩, y)) u ⟨trivial, v⟩
 intro z
 rcases w.cover (mem_univ z) with r|⟨⟨p,y⟩,j,rfl⟩
 · exact .inl r
 exact .inr ⟨_, p.prop, _, j.2, dite_eq_left p.prop⟩

end indexed

instance : Nonempty (SurfaceAtlas C) := by
 by_cases h : C.patches.Nonempty
 · have := h.to_subtype
   let : TopologicalSpace C.patches:=⊥
   have : DiscreteTopology C.patches := ⟨rfl⟩
   let := discreteRetract C.patches
   exact C.atlas_nonempty
 rw[show C = empty from PuncturedDisk.ext (not_nonempty_iff_eq_empty.mp h)]
 exact atlas_empty

def atlas := Classical.choice (inferInstance : Nonempty (SurfaceAtlas C))

def Surface : Type := C.atlas.Surface

instance : TopologicalSpace C.Surface := C.atlas.topology

instance : SmoothRetract C.Surface := C.atlas.retract

instance : CompactSpace C.Surface := C.atlas.compact

instance : Nonempty C.Surface := ⟨C.atlas.sphereChart complexSplit.pole⟩

def orientation : Orientation C.Surface ℂ := C.atlas.orientation

lemma hasDimension : HasDimension C.Surface 2 :=
   Complex.finrank_real_complex ▸ C.orientation.hasDimension

def sphereChart : SphereModel→C.Surface := C.atlas.sphereChart

def torusChart : DiskPatch→TwoTorus→C.Surface := C.atlas.torusChart

lemma regular_sphereChart : InjectiveRegularOn C.sphereChart C.openSpherePart :=
  C.atlas.regular_sphere

lemma regular_torusChart {p : DiskPatch} (m : p ∈ C.patches) :
    InjectiveRegularOn (C.torusChart p) OpenPuncturedTorus :=
  C.atlas.regular_torus p m

lemma disjoint_charts :
    C.patches.PairwiseDisjoint (fun p => C.torusChart p '' OpenPuncturedTorus) :=
  C.atlas.disjoint

lemma attach {p v t} (m : p ∈ C.patches) (u : v ∈ C.openSpherePart) (j : t ∈ OpenPuncturedTorus) :
     C.sphereChart v = C.torusChart p t ↔ Seam p v t := C.atlas.gluing m u j

lemma cover (z : C.Surface) :
    z ∈ C.sphereChart '' C.openSpherePart ∨ ∃p ∈ C.patches, z ∈
      C.torusChart p '' OpenPuncturedTorus :=
  C.atlas.cover z

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Entering and crossing a seam. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

-- Images of the annuli along the seam.
lemma unitCircleSet_torusPatch {x} (i : x ∈ unitCircleSet) : torusPatch x ∈ PuncturedTorus :=
  (puncturedTorus_torusPatch
   (show ‖x‖ ≤ 2 from (mem_unitCircleSet.mp i).le.trans one_le_two)).mpr (mem_unitCircleSet.mp i).ge

lemma openOverlapAnnulus_torusPatch {x} (i : x ∈ openOverlapAnnulus) :
    torusPatch x ∈ OpenPuncturedTorus :=
  (open_torusPatch i.2.le).mpr i.1

lemma unitCircleSet_of_inversion {x} (i : x ∈ closedOverlapAnnulus) (h : 1 ≤ ‖x‖)
    (j : 1 ≤ ‖inversion x‖) :
    x ∈ unitCircleSet := by
 rw [norm_inversion, one_le_inv₀ (norm_pos_iff.mpr (closedOverlapAnnulus_ne i))] at j
 exact mem_unitCircleSet.mpr (le_antisymm j h)

namespace PuncturedDisk
variable (C : PuncturedDisk)

def planarChart : ℂ→C.Surface := C.sphereChart ∘ complexSplit.invStereo

lemma regular_planarChart : InjectiveRegularOn C.planarChart C.openPlane :=
    (complexSplit.injectiveRegularOn_invStereo.mono (subset_univ _)).compWith C.regular_sphereChart
      (fun _ i => C.mem_openSpherePart_iff.mpr i)

variable {p q : DiskPatch} {x z : ℂ} {t t' : TwoTorus}

lemma annulus_mem (i : p ∈ C.patches) (w : x ∈ openOverlapAnnulus) : p.chart x ∈ C.openPlane :=
    (C.openPlane_beside i w.2.le).mpr w.1

lemma annulus_lt_one (i : p ∈ C.patches) (w : x ∈ closedOverlapAnnulus) : ‖p.chart x‖ < 1 :=
  C.norm_lt_one i (p.mem_image_disk w.2)

lemma charts_agree (i : p ∈ C.patches) (w : x ∈ openOverlapAnnulus) :
 C.planarChart (p.chart x) = C.torusChart p (torusPatch (inversion x)) :=
    (C.attach i (C.mem_openSpherePart_iff.mpr (C.annulus_mem i w)) (openOverlapAnnulus_torusPatch
          (openOverlapAnnulus_inversion w))).mpr
    ⟨_, openOverlapAnnulus_closedOverlapAnnulus w, rfl, rfl⟩

lemma agrees_on_circle (i : p ∈ C.patches) (w : x ∈ unitCircleSet) :
 C.planarChart (p.chart x) = C.torusChart p (torusPatch x) := by
   have t := C.charts_agree i (openOverlapAnnulus_unitCircleSet w)
   rwa[inversion_unitCircleSet w] at t

lemma overlap_annulus
    (i : p ∈ C.patches)(a : z ∈ C.openPlane)(b : t ∈ OpenPuncturedTorus)(h : C.planarChart z =
        C.torusChart p t) :
   ∃x ∈ openOverlapAnnulus, z = p.chart x ∧ t = torusPatch (inversion x) := by
   have k := C.mem_openSpherePart_iff.mpr a
   obtain ⟨x, w, t, u⟩ := C.overlap_coords i k b ((C.attach i k b).mp h)
   exact ⟨_, w, complexSplit.invStereo_inj t.symm, u.symm⟩

lemma overlap_circle (i : p ∈ C.patches) (a : z ∈ C.closedPlane) (b : t ∈ PuncturedTorus)
    (h : C.planarChart z = C.torusChart p t) : ∃x ∈ unitCircleSet, z = p.chart x ∧ t =
      torusPatch x := by
   obtain ⟨x, w, rfl, rfl⟩ := C.overlap_annulus i (C.closedPlane_subset a) (puncturedTorus_sub b) h
   have u :=
     unitCircleSet_of_inversion (openOverlapAnnulus_closedOverlapAnnulus w)
       ((C.near_patch_iff i w.2.le).mp a)
       ((puncturedTorus_torusPatch (openOverlapAnnulus_inversion w).2.le).mp b)
   exact ⟨_, u, rfl, by rw [inversion_unitCircleSet u]⟩

lemma torusChart_eq (a : p ∈ C.patches) (b : q ∈ C.patches) (u : t ∈ OpenPuncturedTorus)
    (v : t' ∈ OpenPuncturedTorus)
   (e : C.torusChart p t = C.torusChart q t') : p = q ∧ t = t' := by
 obtain rfl := C.disjoint_charts.elim a b (fun h => disjoint_left.mp h (mem_image_of_mem _ u)
      ⟨_, v, e.symm⟩)
 exact ⟨rfl, (C.regular_torusChart a).inj u v e⟩

def torusRegion : Set C.Surface := ⋃p ∈ C.patches, C.torusChart p '' PuncturedTorus

def surfaceRegion : Set C.Surface := C.planarChart '' C.planarRegion ∪ C.torusRegion

lemma isCompact_torusRegion : IsCompact C.torusRegion := C.finite.isCompact_biUnion
    fun _ m => isCompact_puncturedTorus.image_of_continuousOn
      ((C.regular_torusChart m).cont.mono puncturedTorus_sub)

lemma isCompact_region : IsCompact C.surfaceRegion :=
  (C.isCompact_planarRegion.image_of_continuousOn (C.regular_planarChart.cont.mono
        C.planarRegion_subset)).union C.isCompact_torusRegion

lemma maps_planarRegion (i : z ∈ C.planarRegion) : C.planarChart z ∈ C.surfaceRegion :=
  Or.inl (mem_image_of_mem _ i)

lemma collar_mem (i : p ∈ C.patches) (t) :
    t ∈ PuncturedTorus → C.torusChart p t ∈ C.surfaceRegion :=
 fun u => Or.inr (mem_iUnion₂.mpr ⟨_, i, mem_image_of_mem _ u⟩)

lemma mem_region {a : C.Surface} :
   a ∈ C.surfaceRegion ↔ a ∈ C.planarChart '' C.planarRegion ∨ ∃p ∈ C.patches,
     a ∈ C.torusChart p '' PuncturedTorus :=
 or_congr_right (by simp [torusRegion])

lemma planarChart_F (a : z ∈ C.openPlane) :
   C.planarChart z ∈ C.surfaceRegion ↔ z ∈ closedUnitDisk := by
 constructor
 · intro i'
   rcases C.mem_region.mp i' with ⟨x,m,e⟩|⟨p,i,t,j,h⟩
   · exact C.regular_planarChart.inj (C.planarRegion_subset m) a e ▸ m.1
   obtain ⟨x, w, rfl, _⟩ := C.overlap_annulus i a (puncturedTorus_sub j) h.symm
   exact mem_closedUnitDisk.mpr (C.annulus_lt_one i (openOverlapAnnulus_closedOverlapAnnulus w)).le
 intro h
 rcases C.either _ (C.mem_openSpherePart_iff.mpr a) with w|⟨p,i,x,j,u,g⟩
 · exact C.maps_planarRegion ⟨h, C.mem_closedSpherePart_iff.mp w⟩
 cases complexSplit.invStereo_inj g
 have w : x ∈ openOverlapAnnulus := ⟨j, u.trans_le one_le_two⟩
 rw[C.charts_agree i w]
 apply C.collar_mem i _ <| (puncturedTorus_torusPatch (openOverlapAnnulus_inversion w).2.le).mpr _
 rw [norm_inversion]
 exact (one_le_inv₀ (norm_pos_iff.mpr (closedOverlapAnnulus_ne
         (openOverlapAnnulus_closedOverlapAnnulus w)))).mpr u.le

lemma torusChart_F (a : p ∈ C.patches) (h : t ∈ OpenPuncturedTorus) :
    C.torusChart p t ∈ C.surfaceRegion := by
 rcases neighborhood_puncturedTorus _ h with u|⟨x,i,w,rfl⟩
 · exact C.collar_mem a _ u
 have w : x ∈ openOverlapAnnulus := ⟨i, w.trans_le one_le_two⟩
 have u := openOverlapAnnulus_inversion w
 have h := C.charts_agree a u
 rw [inversion_inversion] at h
 exact h ▸ (C.planarChart_F (C.annulus_mem a u)).mpr
    (mem_closedUnitDisk.mpr (C.annulus_lt_one a (openOverlapAnnulus_closedOverlapAnnulus u)).le)

def boundary : Set C.Surface := C.planarChart '' unitCircleSet

lemma isCompact_boundary : IsCompact C.boundary :=
  isCompact_unitCircleSet.image_of_continuousOn (C.regular_planarChart.cont.mono
      (C.planarRegion_side.trans C.planarRegion_subset))

lemma Boundary_F : C.boundary ⊆ C.surfaceRegion := by
  rintro _ ⟨x, i, rfl⟩;exact C.maps_planarRegion (C.planarRegion_side i)

lemma planarChart_Boundary (a : z ∈ C.openPlane) :
     C.planarChart z ∈ C.boundary ↔ z ∈ unitCircleSet :=
   ⟨fun ⟨_, i, e⟩ => C.regular_planarChart.inj (C.planarRegion_subset (C.planarRegion_side i)) a e ▸
       i,
     fun h => mem_image_of_mem _ h⟩

lemma torusChart_Boundary (a : p ∈ C.patches) (h : t ∈ OpenPuncturedTorus) :
     C.torusChart p t ∉ C.boundary := by
 rintro ⟨x, i, e⟩
 obtain ⟨y, d, rfl, _⟩ := C.overlap_annulus a (C.planarRegion_subset (C.planarRegion_side i)) h e
 exact (C.annulus_lt_one a (openOverlapAnnulus_closedOverlapAnnulus d)).ne (mem_unitCircleSet.mp i)

def interior : Set C.Surface := C.surfaceRegion \ C.boundary

lemma planarChart_Interior (a : z ∈ C.openPlane) :
     C.planarChart z ∈ C.interior ↔ ‖z‖ < 1 := by
 simp [interior, C.planarChart_F a, C.planarChart_Boundary a]
 exact lt_iff_le_and_ne.symm

lemma torusChart_in (a : p ∈ C.patches) (h : t ∈ OpenPuncturedTorus) :
    C.torusChart p t ∈ C.interior := ⟨C.torusChart_F a h, C.torusChart_Boundary a h⟩

lemma isOpen_interior : IsOpen C.interior := by
 rw [isOpen_iff_mem_nhds]
 rintro _ ⟨h, u⟩
 rcases C.mem_region.mp h with ⟨x,i,rfl⟩|⟨p,a,t,j,rfl⟩
 · have b := C.planarRegion_subset i
   have g : ‖x‖ < 1 := (C.planarChart_Interior b).mp ⟨C.maps_planarRegion i, u⟩
   refine mem_of_superset ((C.regular_planarChart.regularAt x b).image_mem_nhds
       (inter_mem (C.open_OpenPlane.mem_nhds b)
         (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr g)))) ?_
   rintro _ ⟨y, f, rfl⟩
   exact (C.planarChart_Interior f.1).mpr (mem_ball_zero_iff.mp f.2)
 exact (((C.regular_torusChart a).image open_OpenPuncturedTorus).eventually_mem
     (mem_image_of_mem _ (puncturedTorus_sub j))).mono
   fun z ⟨_, j, e⟩ => e ▸ C.torusChart_in a j

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]

lemma RegularAt.of_comp_regular {g : Y→Z} {f : X→Y} {x : X}
    (a : RegularAt (g ∘ f) x)(b : RegularAt f x) : RegularAt g (f x) := by
 obtain ⟨p, j⟩ := b.smoothInverseAt
 exact (j.flip.regularAt.compWith (h := g ∘ f) (j.left_apply.symm ▸ a)).congr
      (j.right.mono fun _ e => congrArg g e.symm)

namespace Surgery.PuncturedDisk

inductive GluingRelation (C D : PuncturedDisk) (z : DiskPatch) : C.Surface→D.Surface→Prop where
  | planar {x} (a:x∈C.openPlane) (b:z.chart x∈D.openPlane) : GluingRelation C D z (C.planarChart x) (D.planarChart (z.chart x))
  | torus {p t} (a:p∈C.patches) (b:z.comp p∈D.patches) (i:t∈OpenPuncturedTorus):
      GluingRelation C D z (C.torusChart p t) (D.torusChart (z.comp p) t)

variable {C D : PuncturedDisk} {z p : DiskPatch} {x : ℂ} {t : TwoTorus}

lemma GluingRelation.flip {v : C.Surface} {w : D.Surface} (a : GluingRelation C D z v w) :
    GluingRelation D C z.inverse w v := by
 cases a with
 | planar i j=>
    simpa using GluingRelation.planar (z := z.inverse) j (by rwa [z.inverse_chart])
 | torus i j u=>
    simpa using GluingRelation.torus (z := z.inverse) j (by rwa [z.inverse_comp]) u

private lemma agrees_on_seam (a : x ∈ C.openPlane) (i : p ∈ C.patches) (j : z.comp p ∈ D.patches)
    (w : t ∈ OpenPuncturedTorus)
    (e : C.planarChart x = C.torusChart p t) :
     D.planarChart (z.chart x) = D.torusChart (z.comp p) t := by
 obtain ⟨_, n, rfl, rfl⟩ := C.overlap_annulus i a w e
 simpa using D.charts_agree j n

lemma GluingRelation.unique {v : C.Surface} {w u : D.Surface} (a : GluingRelation C D z v w)
    (b : GluingRelation C D z v u) :
    w = u := by
 suffices ∀{s}, GluingRelation C D z s u → v = s → w = u from this b rfl

 clear b; intro s b
 rcases a with ⟨m,n⟩|⟨i,j,h⟩ <;>rcases b with ⟨a,k⟩|⟨c,d,g⟩ <;>intro q
 · cases C.regular_planarChart.inj m a q; rfl
 · exact agrees_on_seam m c d g q
 · exact (agrees_on_seam a i j h q.symm).symm
 obtain ⟨rfl, rfl⟩ := C.torusChart_eq i c h g q
 rfl

variable (C D z)

open Classical in
def inclusion (v : C.Surface) : D.Surface :=
  if h : ∃w, GluingRelation C D z v w then h.choose else D.sphereChart complexSplit.pole

def overlapDomain:Set C.Surface:={v |∃w,GluingRelation C D z v w}

variable {C z}

lemma GluingRelation.inclusion_eq {D v w} (a : GluingRelation C D z v w) : C.inclusion D z v = w :=
 have h : ∃w, GluingRelation C D z v w := ⟨_, a⟩
 (dite_eq_left h).trans (a.unique h.choose_spec).symm

lemma inclusion_planarChart (a : x ∈ C.openPlane) (b : z.chart x ∈ D.openPlane) :
    C.inclusion D z (C.planarChart x) = D.planarChart (z.chart x) :=
   (GluingRelation.planar a b).inclusion_eq

lemma inclusion_torusChart (a : p ∈ C.patches) (b : z.comp p ∈ D.patches)
    (w : t ∈ OpenPuncturedTorus) :
    C.inclusion D z (C.torusChart p t) = D.torusChart (z.comp p) t :=
   (GluingRelation.torus a b w).inclusion_eq

lemma injectiveRegularOn_inclusion (C D : PuncturedDisk) (z : DiskPatch) :
    InjectiveRegularOn (C.inclusion D z) (C.overlapDomain D z) := by
 constructor
 · rintro v ⟨w, j⟩
   cases j with
   | planar a b=>
      apply RegularAt.of_comp_regular _ (C.regular_planarChart.regularAt _ a)
      exact ((z.isDiffeomorphism.regularAt _).compWith (D.regular_planarChart.regularAt _ b)).congr
         (((C.open_OpenPlane.eventually_mem a).and
            (z.cont_chart.continuousAt.eventually (D.open_OpenPlane.eventually_mem b))).mono
            fun _ w => inclusion_planarChart D w.1 w.2)
   | torus a b k=>
      apply RegularAt.of_comp_regular _ ((C.regular_torusChart a).regularAt _ k)
      exact ((D.regular_torusChart b).regularAt _ k).congr
        ((open_OpenPuncturedTorus.eventually_mem k).mono
          fun _ w => inclusion_torusChart D a b w)
 rintro x ⟨r, j⟩ y ⟨s, k⟩ h
 rw[j.inclusion_eq, k.inclusion_eq] at h
 subst s
 exact j.flip.unique k.flip

structure NestedPatches (C D : PuncturedDisk) (z : DiskPatch) : Prop where
 maps_patches : ∀p ∈ C.patches, z.comp p ∈ D.patches
 maps_base : MapsTo z.chart C.planarRegion D.closedPlane

variable {D}
namespace NestedPatches

variable (a : NestedPatches C D z)
include a

lemma injectiveRegularOn_F : InjectiveRegularOn (C.inclusion D z) C.surfaceRegion :=
 (C.injectiveRegularOn_inclusion D z).mono <| by
   intro v i
   rcases C.mem_region.mp i with ⟨_,d,rfl⟩|⟨_,u,_,d,rfl⟩
   · exact ⟨_, GluingRelation.planar (C.planarRegion_subset d) (D.closedPlane_subset
           (a.maps_base d))⟩
   exact ⟨_, GluingRelation.torus u (a.maps_patches _ u) (puncturedTorus_sub d)⟩

lemma near_planarChart (m : x ∈ C.planarRegion) :
    C.inclusion D z∘C.planarChart=ᶠ[𝓝 x] D.planarChart∘z.chart :=
   ((C.open_OpenPlane.eventually_mem <| C.planarRegion_subset m).and <|
      z.cont_chart.continuousAt.eventually (D.open_OpenPlane.eventually_mem <| D.closedPlane_subset <| a.maps_base m)).mono
      fun _ i => C.inclusion_planarChart D i.1 i.2

lemma agrees_on_torus (u : p ∈ C.patches) (w : t ∈ OpenPuncturedTorus) :
    C.inclusion D z (C.torusChart p t) = D.torusChart (z.comp p) t := C.inclusion_torusChart D u
      (a.maps_patches _ u) w

lemma support_eq :
   C.inclusion D z '' C.surfaceRegion =
      D.planarChart '' (z.chart '' C.planarRegion) ∪ ⋃p ∈ C.patches,
        D.torusChart (z.comp p) '' PuncturedTorus := by
 rw[surfaceRegion, torusRegion, image_union, image_iUnion₂, ←image_comp, ←image_comp]

 congr 1
 · exact EqOn.image_eq (fun _ i => (a.near_planarChart i).eq_of_nhds)
 refine iUnion₂_congr fun _ h => ?_
 rw [←image_comp]
 exact EqOn.image_eq fun _ w => a.agrees_on_torus h (puncturedTorus_sub w)

lemma maps (m : MapsTo z.chart closedUnitDisk closedUnitDisk) :
    MapsTo (C.inclusion D z) C.surfaceRegion D.surfaceRegion := by
  intro v i
  rcases C.mem_region.mp i with ⟨x,w,rfl⟩|⟨p,u,t,h,rfl⟩
  · rw[C.inclusion_planarChart D (C.planarRegion_subset w) (D.closedPlane_subset (a.maps_base w))]
    exact D.maps_planarRegion ⟨m w.1, a.maps_base w⟩
  rw[a.agrees_on_torus u (puncturedTorus_sub h)]
  exact D.collar_mem (a.maps_patches _ u) t h

omit a in
lemma of_bij (b : z.comp '' C.patches = D.patches) : NestedPatches C D z where
 maps_patches p i := b ▸ mem_image_of_mem _ i
 maps_base _ w := by
   rw [closedPlane, D.omitPatches_iff, ← b]
   rintro _ ⟨p, i, rfl⟩
   suffices ∀x, (z.comp p).inverse.chart (z.chart x) = p.inverse.chart x by
     rw [this]
     exact C.omitPatches_iff.mp w.2 p i
   intro x
   apply (z.comp p).inj;rw [DiskPatch.chart_inverse, DiskPatch.comp_chart, comp_apply, DiskPatch.chart_inverse]

end NestedPatches

end Surgery.PuncturedDisk

end

end OAI.Geometry.DifferentialTopology
