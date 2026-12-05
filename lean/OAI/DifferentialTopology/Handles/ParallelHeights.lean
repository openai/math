module

public import OAI.DifferentialTopology.Handles.IncomingChart

/-! Height translations compatible with the incoming and outgoing circle charts. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma TorusFactor.preservesHeight (r : TorusFactor) :
    HeightTranslation.PreservesHeight r.outletCoordinates := by
 refine ⟨fun _ => rfl, fun s z => Prod.ext ?_ (Complex.ext ?_ ?_)⟩ <;> simp [HeightTranslation.translateHeight, outletCoordinates]

lemma HeightTranslation.PreservesHeight.comp {X Y Z : Type}
    {f : X × ℂ → Y × ℂ} {g : Y × ℂ → Z × ℂ}
 (a : HeightTranslation.PreservesHeight f) (b : HeightTranslation.PreservesHeight g) : HeightTranslation.PreservesHeight (g ∘ f) :=
    ⟨fun x => (b.height_eq _).trans (a.height_eq _), by intro t z; rw[comp_apply, comp_apply, a.commutes, b.commutes]⟩

namespace FramedSurface
variable (t : FramedSurface) {q : HeightTranslation}

def AdaptedSurface (q : HeightTranslation) : Prop :=∀ x ∈ t.sites.zeroSection, q.HeightChart t.chart x

lemma exists_adapted_translation : ∃ q, t.AdaptedSurface q ∧ q.TranslatesNear t.image t.image := by
 rw[t.image_eq]
 apply HeightTranslation.exists_adapted_translation t.diffeoOn t.sites.isCompact_zeroSection
 rintro ⟨x, y⟩ ⟨_, rfl⟩; rfl

variable {t : FramedSurface}
lemma AdaptedSurface.adapted_inlet (m : t.AdaptedSurface q) : q.AdaptedCircle t.attachingBoundary := fun _ i =>
  (m _ (t.sites.thickenedBase_mapsTo_zeroSection i)).inter_collar_eq (t.sites.diffeoOn_thickenedBase_attachingCircle.localDiffeoAt _ i) (.prodMap _)

lemma AdaptedSurface.adapted_outlet (m : t.AdaptedSurface q) (i : t.Outlet)
    (u : t.outletRotation i = 1) : q.AdaptedCircle (t.outgoingBoundary i) := by
 intro z x
 rw[t.outgoingBoundary_eq]
 apply HeightTranslation.HeightChart.inter_collar_eq (m _ (t.sites.outletChart_maps i.2 i.1.prop x))
    ((t.sites.outletChart_diffeoOn i.2 i.1.prop (t.smoothTwists _ i.1.prop i.2)).localDiffeoAt _ x)
 unfold outletRotation at u
 rw[u, HandleSites.outletChart, rotateNormal_one, comp_id]; exact i.2.preservesHeight.comp (.prodMap _)

/-- The height vanishes along a capped outlet, even for a nontrivial twist. -/
lemma AdaptedSurface.read_zero_near_outlet (m : t.AdaptedSurface q) (i : t.Outlet)
   {L : Set complexTwoSpace} {B : Set ℂ}
   (w : BoundaryModel (t.outgoingBoundary i) L B)
   {x : complexTwoSpace} (h : x ∈ (t.outgoingBoundary i).support) :
   ∀ᶠy in 𝓝 x,y∈L→q.height y=0:=by
 obtain ⟨z, n, rfl⟩ := h
 let l := t.sites.outletChart i.1 i.2 (t.outletRotation i)
 have a : q.HeightChart t.chart (l z) := m _ (t.sites.outletChart_maps i.2 i.1.prop n)
 have b : (ContinuousAt l z) :=
    ((t.sites.outletChart_diffeoOn i.2 i.1.prop (t.smoothTwists _ i.1.prop i.2)).smoothAt _ n).continuousAt
 filter_upwards[((t.outgoingBoundary i).diffeoOn.localDiffeoAt _ n).image_mem_nhds <| inter_mem (w _ n) (b.eventually a.height_eq)] with x m u
 obtain ⟨⟨k, d⟩, ⟨p, r⟩, rfl⟩ := m
 obtain ⟨_, rfl⟩ := p.mp u
 change q.height (t.chart (t.sites.outletChart _ _ _ _)) = (t.sites.outletChart _ _ _ _).2.im at r
 exact r.trans (by simp[t.sites.outletChart_base])

end FramedSurface

namespace TowerStage
variable {m : StageType} (r : TowerStage m)

lemma exists_adapted_translation :∃ q :
    HeightTranslation, q.TranslatesNear r.surface.image r.support ∧
  q.AdaptedCircle r.surface.attachingBoundary ∧ ∀ i : r.Outlet, q.AdaptedCircle (r.outletCircle i) := by
 obtain ⟨q, M, s⟩ := r.surface.exists_adapted_translation
 refine ⟨q,?_, M.adapted_inlet, fun i => M.adapted_outlet _ (r.freeFactorUntwisted _ i.prop)⟩
 by_cases e : m =.partiallyCapped
 case neg => rwa [r.support_of_single_sheet e]
 rw [r.support_eq_caps_union e, biUnion_eq_iUnion]
 refine ⟨s.translates,?_⟩
 intro x u
 have b(p:r.surface.sites.sites):∀ᶠy in 𝓝 x,y∈(r.cap p).image→q.height y=0:=by
   by_cases v : x ∈ (r.cap p).image
   case neg => filter_upwards[(r.cap p).isCompact_image.isClosed.compl_mem_nhds v] with y n w using False.elim (n w)
   have h := r.boundaryMatches e p
   apply M.read_zero_near_outlet (p,.first) ((r.cap p).boundaryModel.congrNear h.symm)
   rw[←h.framedCircle_image_eq,←r.contact e p.prop]; exact ⟨u, v⟩
 filter_upwards[eventually_all.mpr b, s.heightZero x u] with y h k i
 rcases i with i|i
 · exact k i
 obtain ⟨p, j⟩ := mem_iUnion.mp i; exact h p j
end TowerStage

lemma HeightTranslation.SameGerm.mono {q g : HeightTranslation} {K L : Set complexTwoSpace}
    (a : SameGerm q g K) (b : L ⊆ K) : SameGerm q g L :=
 fun x m => a x (b m)
lemma HeightTranslation.SameGerm.trans {q r p : HeightTranslation} {K : Set complexTwoSpace}
    (a : SameGerm q r K) (b : SameGerm r p K) : SameGerm q p K :=
 fun x m => (a x m).trans (b x m)

namespace Tower
lemma inlet_subset_sheets (x : Tower) : x.attachingBoundary.support ⊆ x.attachingCircles := by
 cases x with
 | terminal => exact .rfl
 | attach r _ => exact r.surface.attachingBoundary_subset_image.trans subset_union_left

lemma outlet_subset_sheets (x : Tower) (j : x.Terminal) :
    (x.terminalBoundary j).support ⊆ x.attachingCircles := by
 induction x with
 | terminal => exact .rfl
 | attach r h IH => exact ((IH _ j.2).trans
     ((subset_iUnion (fun i => (h i).attachingCircles) j.1).trans subset_union_right))

variable {x : Tower}
lemma Admissible.exists_adapted_translation (a : x.Admissible) :
   ∃ q : HeightTranslation, q.TranslatesNear x.attachingCircles x.support ∧ q.AdaptedCircle x.attachingBoundary ∧ ∀ i : x.Terminal, q.AdaptedCircle (x.terminalBoundary i) := by
 induction x with
 | terminal g =>
   obtain ⟨q, e, h⟩ := HeightTranslation.exists_adapted_translation g.diffeoOn isCompact_attachingCircle (by rintro _ ⟨_, rfl⟩; rfl)
   exact ⟨q, h, e, fun _ => e⟩
 | attach r h ih =>
   choose v s t b using fun i => ih i (a.sub i)
   obtain ⟨p, m, f, g⟩ := r.exists_adapted_translation
   have c i : p.SameGerm (v i) (r.support ∩ (h i).support) :=
    (a.contact i).symm ▸ ((g i).congrNear (a.entry i)).agree (t i)
   have k i : r.support ∩ (h i).support ⊆ (h i).attachingCircles := (a.contact i).symm ▸ (h i).inlet_subset_sheets
   have j i : r.support ∩ (h i).support ⊆ r.surface.image := by
      rw[a.contact i, (a.entry i).framedCircle_image_eq]; exact (r.surface.outgoingBoundary_subset_interior i.val).trans sdiff_subset
   obtain ⟨q, u, e⟩ := HeightTranslation.bundle s (fun i => compact_sheets _) (fun i => compact_support _)
      (by
        rintro i j y ⟨n, w⟩
        by_cases l : i = j
        · subst i; exact n
        exact k j ⟨a.sibling_inter_subset l ⟨(h i).attachingCircles_in n, w⟩, w⟩)
      (by
        rintro i j y ⟨n, w⟩
        by_cases l : i = j
        · subst i; exact HeightTranslation.agrees.refl ..
        have f := (h i).attachingCircles_in n
        have g := (h j).attachingCircles_in w
        have t := a.sibling_inter_subset l ⟨f, g⟩
        exact (c i y ⟨t, f⟩).symm.trans (c j y ⟨t, g⟩))
   obtain ⟨l, d, w, z⟩ := m.glue u r.surface.isCompact_image r.compact_support (isCompact_iUnion fun i => compact_sheets _)
      (isCompact_iUnion fun i => compact_support _)
      (by rintro y ⟨n, w⟩; obtain ⟨i, w⟩ := mem_iUnion.mp w; exact mem_iUnion.mpr ⟨i, k i ⟨r.body n, w⟩⟩)
      (by rintro y ⟨w, n⟩; obtain ⟨i, w⟩ := mem_iUnion.mp w; exact j i ⟨n, (h i).attachingCircles_in w⟩)
      (by
        rintro y ⟨n, w⟩; obtain ⟨i, w⟩ := mem_iUnion.mp w
        exact (c i y ⟨r.body n, (h i).attachingCircles_in w⟩).trans (e i y w).symm)
   refine ⟨l, d, f.replace (w.mono r.surface.attachingBoundary_subset_image), fun ⟨i, u⟩ =>?_⟩
   exact (b i u).replace (((z.mono (subset_iUnion _ i)).trans (e i)).mono (outlet_subset_sheets _ _))
end Tower

end DifferentialTopology.Handles

end

end

end OAI
