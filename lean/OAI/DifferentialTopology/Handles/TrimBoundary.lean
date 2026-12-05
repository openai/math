module

public import OAI.DifferentialTopology.Handles.ReplaceBase

/-! Restriction of a tower along a smaller attaching circle. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace HandleSites
def zeroSectionOver (C : HandleSites) (A : Set ℂ) : Set (C.ambientSurface × ℂ) :=
    C.surfaceOver A ×ˢ {0}
end HandleSites

namespace FramedSurface
structure LocalSheetModel (t : FramedSurface) (z : ScaledDisk) (f : ambientSelfMap)
    (A : Set complexTwoSpace)
    (w : t.sites.ambientSurface × ℂ → complexTwoSpace) : Prop where
  fits : t.sites.FitsInside z
  chart : DiffeoOn w (t.sites.zeroSectionOver z.closedDisk)
  frameLoop : HasNullFrameLoop f
  boundaryMatches : SameBoundaryGerm (w ∘ t.sites.thickenedBase ∘ z.extendNormal) f
  fixed:∀x∈t.sites.axisCircles,w=ᶠ[𝓝 (x,0)]t.chart
  image_eq : w '' t.sites.zeroSectionOver z.closedDisk = A

variable {z : ScaledDisk} {A : Set complexTwoSpace} {t : FramedSurface} {f : ambientSelfMap} {w : t.sites.ambientSurface × ℂ → complexTwoSpace}

lemma realize_pattern
    (y : LocalSheetModel t z f A w) :
    ∃ r : FramedSurface, t.Reparametrization r z.compose ∧ r.image = A ∧ SameBoundaryGerm r.attachingBoundary.chart f := by
 obtain ⟨C, h⟩ := t.sites.exists_rescaled_handleSites _ y.fits
 have d : BijOn z.compose C.sites t.sites.sites := by rw [←h]; exact z.injective_compose.injOn.bijOn_image

 have g := HandleSites.CompatibleSites.compatible_of_image_eq h
 let link := Prod.map (C.inclusion t.sites z) (id (α := ℂ))
 let v := w ∘ link
 have c : DiffeoOn link C.zeroSection := g.diffeoOn_surface.prodMap (DiffeoOn.id _)
 have j : link '' C.zeroSection = t.sites.zeroSectionOver z.closedDisk := by
   rw[HandleSites.zeroSection, HandleSites.zeroSectionOver,←HandleSites.image_surface_eq_surfaceOver h, show link = Prod.map (C.inclusion t.sites z) id from rfl,
    prodMap_image_prod, image_id]

 have E : SameBoundaryGerm (v ∘ C.thickenedBase) f := by
   apply SameBoundaryGerm.trans _ y.boundaryMatches
   apply eventually_nhdsSet_iff_forall.mpr
   rintro _ ⟨x, rfl⟩

   have m := g.inclusion_agrees_near_base (C.unitCircle_subset_puncturedDisk x.prop)
   filter_upwards[(continuousAt_fst (p := circleInPlane x)).eventually m] with a u
   exact congrArg w (Prod.ext u rfl)
 let b (p) := t.twists (z.compose p)
 have O (p) (i : p ∈ C.sites) (u) :
   SameBoundaryGerm (v ∘ C.outletChart p u (b p u))
        (t.outgoingBoundary (⟨_, d.mapsTo i⟩, u)).chart := by
   have n := d.mapsTo i
   have s := t.smoothTwists _ n u
   have a := C.inclusion_outletChart g i u s
   have m := t.sites.relative_outlet_framing (⟨_, n⟩, u) s (fun x => y.fixed _ (t.sites.generatingCircle_axisCircles n u x))
   exact SameBoundaryGerm.trans (a.fun_comp w) m
 let r : FramedSurface := ⟨C, v,
     c.join y.chart (Set.mapsTo_iff_image_subset.mpr j.subset),
     y.frameLoop.congrNear E.symm,
     b, fun p i => t.smoothTwists _ (d.mapsTo i), fun p i u => (O p i u).left_nullFrameLoop⟩
 refine ⟨r, ⟨d, fun _ _ => rfl, O⟩,?_, E⟩
 rw[r.image_eq]
 change v '' C.zeroSection = A
 rw[image_comp, j, y.image_eq]

end FramedSurface

namespace Tower
variable {m : StageType} (r : TowerStage m)
   (h : r.Outlet → Tower)
   {A B : Set complexTwoSpace} {z : ScaledDisk} {f : ambientSelfMap} {w : r.surface.sites.ambientSurface × ℂ → complexTwoSpace}
lemma replace_stage_pattern (o : (attach r h).Admissible)
     (p : r.surface.LocalSheetModel z f A w)
     (safe : Disjoint A (upperStages r h)) :
    ∃ x : Tower, x.Admissible ∧ SameBoundaryGerm x.attachingBoundary.chart f ∧
        x.support = replaceBase r h A ∧ ∀ l, (attach r h).HasLevels l → x.HasLevels l := by
 obtain ⟨k, t, rfl, e⟩ := FramedSurface.realize_pattern p
 obtain ⟨x, i, u, v⟩ := adjust r h o t safe
 exact ⟨_, i, u.symm ▸ e, v⟩

end Tower
end DifferentialTopology.Handles
end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def boundaryAnnulus (f : ambientSelfMap) (s : ℝ) := f '' zeroSlice (closedUnitAnnulus s)

structure Tower.BoundaryRestriction (x y : Tower) (f : ambientSelfMap) (s : ℝ) : Prop where
   pos : 0<s
   le_one : s ≤ 1
   diffeoOn : DiffeoOn f (zeroSlice (closedUnitAnnulus s))
   initialBoundary : SameBoundaryGerm x.attachingBoundary.chart f
   finalBoundary : SameBoundaryGerm y.attachingBoundary.chart (f ∘ radialScaling s)
   union_eq : x.support = y.support ∪ boundaryAnnulus f s
   disjoint : Disjoint y.interiorSupport (boundaryAnnulus f s)

variable {s : ℝ}
def ScaledDisk.centered (d : 0<s) : ScaledDisk := ⟨0, s, d⟩
lemma ScaledDisk.validScales_rescaled (d : 0<s) : (centered d).extendNormal = radialScaling s := by
  ext x <;> simp [extendNormal, parametrize, centered, radialScaling_eq]
lemma ScaledDisk.closedDisk_centered (d : 0<s) : (centered d).closedDisk = Handles.closedDisk s := by
  ext x
  rw[closedDisk, mem_image_iff, mem_closedUnitDisk_iff, closedDisk_mem]
  simp [inverse, parametrize, centered, abs_of_pos d]
  rw[inv_mul_le_iff₀ d, mul_one]

lemma mem_trimmedDisk (d : 0<s) (u : s ≤ 1) :
   MapsTo (radialScaling s) attachingCircle (zeroSlice (closedUnitAnnulus s)) := by
   rintro _ ⟨x, rfl⟩
   exact scaledCircle_zeroSlice ⟨le_rfl, u⟩ d.le _

lemma small_line (d : 0<s) {x : complexTwoSpace} (m : x ∈ zeroSlice (closedUnitAnnulus s))
    (n :‖x.1‖ ≤ s) : x ∈ radialScaling s '' attachingCircle := by
 refine ⟨radialScaling s⁻¹ x, attachingCircle_iff.mpr ⟨?_, m.2⟩, radialScaling_rinv d.ne' _⟩
 rw[radialScaling_eq]
 rw[norm_smul, Real.norm_of_nonneg (inv_pos.mpr d).le,
      n.antisymm m.1.1, inv_mul_cancel₀ d.ne']

namespace HandleSites
variable (C : HandleSites)
lemma zeroSectionOver_sub (h : s ≤ 1) : C.zeroSectionOver (closedDisk s) ⊆ C.zeroSection :=
   prod_mono (union_subset_union_left _ (image_mono (inter_subset_inter_left _
     (closedBall_subset_closedBall h)))) .rfl

lemma trimmed_margin :
   ∀ᶠs in 𝓝 (1:ℝ),∀z∈closedUnitAnnulus s,z∈C.puncturedDisk∧C.planeInclusion z∉C.handles:=by
   apply eventually_on_closedAnnulus
   intro x i
   have n : C.planeInclusion x ∉ C.handles := by
     intro t
     obtain ⟨p, u, d, v, e⟩ := mem_iUnion₂.mp t
     exact C.torusInclusion_boundary u (puncturedTorus_subset_chart v) ⟨_, i, e.symm⟩

   have e := nhds_le_nhdsSet
      (show x ∈ (ball 0 1)ᶜ from fun q => (mem_ball_zero_iff.mp q).ne (mem_unitCircleSet.mp i))
      C.puncturedPlane_mem_nhds_exterior
   filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e,
      (C.diffeoOn_planeInclusion.smoothAt _ (C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk i))).continuousAt.continuousWithinAt
         (s := closedUnitDisk) (C.isCompact_handles.isClosed.isOpen_compl.mem_nhds n)] with y a b e using ⟨⟨a, b⟩, e⟩

lemma trimmed_interior
   (m :∀ z ∈ closedUnitAnnulus s, z ∈ C.puncturedDisk ∧ C.planeInclusion z ∉ C.handles)
   {z : ℂ} (a : z ∈ closedUnitAnnulus s) (v : C.planeInclusion z ∈ C.surfaceOver (closedDisk s)) :‖z‖ ≤ s := by
   rcases v with ⟨y, ⟨i, h⟩, w⟩|e
   · exact C.diffeoOn_planeInclusion.injOn (C.puncturedPlane_subset_chart h) (C.puncturedDisk_subset_chart (m z a).1) w ▸ closedDisk_mem.mp i
   exact ((m z a).2 e).elim

lemma trimmed_cover {y : C.ambientSurface × ℂ} (v : y ∈ C.zeroSection) :
     y ∈ C.zeroSectionOver (closedDisk s) ∨ ∃ x ∈ zeroSlice (closedUnitAnnulus s), C.thickenedBase x = y := by
 obtain ⟨u, r⟩ := v
 rcases u with ⟨z, h, b⟩|t
 · rcases le_total ‖z‖ s with e|e
   · exact Or.inl ⟨Or.inl ⟨_, ⟨closedDisk_mem.mpr e, h.2⟩, b⟩, r⟩
   exact Or.inr ⟨(z, 0), ⟨⟨e, mem_closedUnitDisk_iff.mp h.1⟩, rfl⟩, Prod.ext b r.symm⟩

 exact Or.inl ⟨Or.inr t, r⟩

end HandleSites
namespace Tower
variable {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower} {f : ambientSelfMap}
def PreservesLevels (x y : Tower) : Prop :=∀ l, x.HasLevels l → y.HasLevels l

lemma shrink
   (u : (attach r h).Admissible)
   (v : SameBoundaryGerm r.surface.attachingBoundary.chart f)
   (d : 0<s) (l : s ≤ 1)
   (c : r.surface.sites.FitsInside (ScaledDisk.centered d))
   (e :∀ z ∈ closedUnitAnnulus s, z ∈ r.surface.sites.puncturedDisk ∧ r.surface.sites.planeInclusion z ∉ r.surface.sites.handles)
   (n:∀x∈zeroSlice (closedUnitAnnulus s),r.surface.attachingBoundary.chart=ᶠ[𝓝 x] f):
   ∃ y : Tower, y.Admissible ∧ (attach r h).BoundaryRestriction y f s ∧ (attach r h).PreservesLevels y := by
 let A := r.surface.chart '' r.surface.sites.zeroSectionOver (closedDisk s)
 have a : A ⊆ r.surface.image := by
    rw[r.surface.image_eq]; exact image_mono (r.surface.sites.zeroSectionOver_sub l)
 let K := zeroSlice (closedUnitAnnulus s)
 have i : K ⊆ zeroSlice r.surface.sites.puncturedDisk := zeroSlice_mono fun _ x => (e _ x).1
 have stamp : DiffeoOn f K :=
   (((r.surface.sites.thickenedBase_diffeoOn.mono i).join r.surface.diffeoOn
      (r.surface.sites.thickenedBase_maps.mono_left i))).congrNear (fun z h => (n z h).symm)
 have p : r.surface.LocalSheetModel (ScaledDisk.centered d) (f ∘ radialScaling s) A r.surface.chart := by

    refine ⟨c, ScaledDisk.closedDisk_centered d ▸ r.surface.diffeoOn.mono (r.surface.sites.zeroSectionOver_sub l),
      ((v.symm).left_nullFrameLoop.nullFrameLoop_after_scaling d l stamp.localDiffeoAt), ?_, fun _ _ => EventuallyEq.rfl,
      by rw[ScaledDisk.closedDisk_centered]⟩
    rw[ScaledDisk.validScales_rescaled]; apply eventually_nhdsSet_iff_forall.mpr
    exact fun x h => (n _ (mem_trimmedDisk d l h)).comp_tendsto (radialScaling s).continuous.continuousAt

 obtain ⟨y, b, w, o, r'⟩ := replace_stage_pattern r h u p ((dis_upperStages r h u).mono_left a)
 rw[before] at o
 have maps : MapsTo f K r.surface.image := by
   rw[r.surface.image_eq]
   exact fun _ x => ⟨_, r.surface.sites.thickenedBase_maps (i x), (n _ x).eq_of_nhds⟩
 refine ⟨y, b, ⟨d, l, stamp, v, w,?_,?_⟩, r'⟩
 · rw[o,←use_image r h u, before]
   apply Subset.antisymm
   · apply union_subset _ (fun _ i => Or.inl (Or.inr i))
     rw[r.surface.image_eq]
     rintro _ ⟨x, s₁, rfl⟩
     rcases r.surface.sites.trimmed_cover (s:=s) s₁ with t|⟨y,m,rfl⟩
     · exact Or.inl <| Or.inl <| mem_image_of_mem _ t
     exact Or.inr ⟨_, m, (n _ m).eq_of_nhds.symm⟩
   exact union_subset (union_subset_union a Subset.rfl)
      (by rintro _ ⟨_, w, rfl⟩; exact Or.inl (maps w))

 apply disjoint_left.mpr
 rintro _ ⟨k, z⟩ ⟨x, m, rfl⟩
 rw[o] at k
 rcases k with ⟨v, p, h⟩|a
 · have t := r.surface.diffeoOn.injOn (r.surface.sites.zeroSectionOver_sub l p) (r.surface.sites.thickenedBase_maps (i m))
       (h.trans (n _ m).eq_of_nhds.symm)
   subst v
   have d' := r.surface.sites.trimmed_interior e m.1 p.1
   obtain ⟨u, h₂, rfl⟩ := small_line d m d'
   exact z ⟨_, h₂, w.eqOn_attachingCircle h₂⟩
 exact disjoint_left.mp (dis_upperStages r h u) (maps m) a

def IsTerminal (x : Tower) : Prop := x.HasLevels []

lemma Admissible.trim {x : Tower} (a : x.Admissible) (b :¬x.IsTerminal)
    (h : SameBoundaryGerm x.attachingBoundary.chart f) :
  ∀ᶠs in 𝓝[<] (1:ℝ),∃y:Tower,y.Admissible ∧ x.BoundaryRestriction y f s ∧ x.PreservesLevels y:=by
 cases x with
 | terminal g => exact False.elim (b (by simp [IsTerminal]))
 | attach r d =>
    have n :
      ∀ᶠs in 𝓝 (1:ℝ),∀x∈zeroSlice (closedUnitAnnulus s),r.surface.attachingBoundary.chart=ᶠ[𝓝 x]f:=by
        apply eventually_zeroSlice_subset
        erw[mem_nhdsSet_iff_forall]
        intro x i
        exact eventually_eventually_nhds.mpr (h.compactOpenNhds i)
    filter_upwards [r.surface.sites.fitsInside_near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      r.surface.sites.trimmed_margin.filter_mono nhdsWithin_le_nhds,
      n.filter_mono nhdsWithin_le_nhds]
    with z u (d : z<1) e p
    exact shrink a h u.1 d.le (u.2 u.1) e p

end Tower

end DifferentialTopology.Handles

end

end

end OAI
