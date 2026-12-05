module

public import OAI.DifferentialTopology.Handles.ShiftDisks

namespace OAI

@[expose] public section

/-! Restricting or extending a tower along an exterior collar. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- Short, outer end removed. -/
def halfOpenAnnulus (s : ℝ) : Set complexTwoSpace := zeroSlice (closedUnitAnnulus s) \ attachingCircle
def outerCollar (f : ambientSelfMap) (s : ℝ) := f '' halfOpenAnnulus s
variable {f : ambientSelfMap} {s : ℝ} {x : complexTwoSpace}

def openAnnulus (s : ℝ) : Set complexTwoSpace := zeroSlice {z|s<‖z‖ ∧ ‖z‖<1}
def inwardRadialMap (z : unitCircle × ℝ) : complexTwoSpace := scaledCircle (1-z.2) z.1

lemma openAnnulus_sub : openAnnulus s ⊆ zeroSlice (closedUnitAnnulus s) :=
    zeroSlice_mono fun _ i => ⟨i.1.le, i.2.le⟩
lemma halfOpenAnnulus_mem : x ∈ halfOpenAnnulus s ↔ (s ≤‖x.1‖ ∧ ‖x.1‖<1) ∧ x.2 = 0 := by
 simp only[halfOpenAnnulus, Set.mem_sdiff, attachingCircle_iff, zeroSlice, mem_prod, mem_singleton_iff, closedUnitAnnulus, mem_ofPred_eq]; grind

lemma onto_openAnnulus (h : 0<s) : openAnnulus s = inwardRadialMap '' cylinderOver (Ioo 0 (1-s)) := by
 ext x
 constructor
 · rintro ⟨⟨(i : s<‖x.1‖), (j :‖x.1‖<1)⟩, (e : x.2 = 0)⟩
   exact ⟨(radialDirection x.1, 1-‖x.1‖), ⟨trivial, by simp; constructor<;>linarith⟩,
      Prod.ext (by simp[inwardRadialMap, scaledCircle, radialScaling_eq, circleInPlane, scale_radialDirection]) e.symm⟩
 rintro ⟨z, ⟨-, (m : z.2 ∈ Ioo 0 (1-s))⟩, rfl⟩
 have l := m.1
 have n := m.2
 have := abs_of_pos (show 0<1-z.2 by linarith)
 exact ⟨by
    simp only[inwardRadialMap, scaledCircle, comp_apply, radialScaling_eq, norm_smul, circleInPlane, mem_ofPred_eq]
    simp [this]; constructor<;>linarith, rfl⟩

lemma onto_halfOpenAnnulus (h : 0<s) : halfOpenAnnulus s = inwardRadialMap '' cylinderOver
    (Ioc 0 (1-s)) := by
 ext x; rw[halfOpenAnnulus_mem]
 constructor
 · rintro ⟨⟨(i : s ≤‖x.1‖), (j :‖x.1‖<1)⟩, (e : x.2 = 0)⟩
   exact ⟨(radialDirection x.1, 1-‖x.1‖), ⟨trivial, by simp; constructor<;>linarith⟩,
      Prod.ext (by simp[inwardRadialMap, scaledCircle, radialScaling_eq, circleInPlane, scale_radialDirection]) e.symm⟩
 rintro ⟨z, ⟨-, (m : z.2 ∈ Ioc 0 (1-s))⟩, rfl⟩
 have l := m.1
 have n := m.2
 have := abs_of_pos (show 0<1-z.2 by linarith)
 exact ⟨by
    simp only[inwardRadialMap, scaledCircle, comp_apply, radialScaling_eq, norm_smul, circleInPlane]
    simp [this]; constructor<;>linarith, rfl⟩

variable (a : DiffeoOn f (zeroSlice (closedUnitAnnulus s))) (d : 0<s) (l : s<1)

include d l in lemma rescale_mapsTo_annulus : MapsTo (radialScaling s) attachingCircle (halfOpenAnnulus s) := by
 intro x h; rw[halfOpenAnnulus_mem, radialScaling_eq]
 simpa [norm_smul, Real.norm_of_nonneg d.le, (attachingCircle_iff.mp h).1, l] using (attachingCircle_iff.mp h).2

include a d l in lemma image_boundaryCircle : outerCollar f s\((f ∘ radialScaling s) '' attachingCircle) = f '' openAnnulus s := by
 rw[image_comp, outerCollar,← (a.injOn.mono (show halfOpenAnnulus s ⊆ _ from sdiff_subset)).image_sdiff_subset
     (rescale_mapsTo_annulus d l |>.image_subset : radialScaling s '' attachingCircle ⊆ halfOpenAnnulus s)]
 congr 1
 ext x
 rw[Set.mem_sdiff, halfOpenAnnulus_mem]
 refine ⟨fun ⟨⟨⟨i, j⟩, e⟩, m⟩ => ⟨⟨lt_of_not_ge ?_, j⟩, e⟩,?_⟩
 · exact fun v => m <| small_line d ⟨⟨i, j.le⟩, e⟩ v
 rintro ⟨⟨i, j⟩, e⟩
 refine ⟨⟨⟨i.le, j⟩, e⟩,?_⟩
 rintro ⟨u, k, rfl⟩
 simp [radialScaling_eq, Real.norm_of_nonneg d.le, (attachingCircle_iff.mp k).1] at i

@[fun_prop] lemma continuous_inwardRadialMap : Continuous inwardRadialMap := by
 unfold inwardRadialMap scaledCircle
 simp only [circleInPlane, radialScaling_eq, comp_apply]; fun_prop

include d l a in lemma connected_openCollar : IsPreconnected (outerCollar f s\((f ∘ radialScaling s) '' attachingCircle)) := by
  rw[image_boundaryCircle a d l]
  refine IsPreconnected.image ?_ _ (a.cont.mono openAnnulus_sub)
  rw[onto_openAnnulus d]
  exact (isPreconnected_univ.prod isPreconnected_Ioo).image _ continuous_inwardRadialMap.continuousOn

include a
lemma eventually_mem_collar_iff (h : x ∈ halfOpenAnnulus s) :
     ∀ᶠy in 𝓝 x, f y∈ outerCollar f s ↔ y∈ halfOpenAnnulus s:=by
 obtain ⟨O, o, u, t⟩ := a.extends_to_open (isCompact_zeroSlice (isCompact_closedAnnulus s))
 filter_upwards[o.eventually_mem (u h.1)] with y m
 exact ⟨fun ⟨_, l, e⟩ => (t.injOn (u l.1) m e) ▸ l, mem_image_of_mem _⟩

include d l
lemma outerCollar_sheet {x}
    (h : x ∈ outerCollar f s \ ((f ∘ radialScaling s) '' attachingCircle)) : RegularSheetPoint
    (outerCollar f s) x := by
 rw[image_boundaryCircle a d l] at h
 obtain ⟨y, m, rfl⟩ := h
 have z := halfOpenAnnulus_mem.mpr ⟨⟨m.1.1.le, m.1.2⟩, m.2⟩
 refine ⟨_, _, rfl, a.localDiffeoAt _ z.1, m.2,?_⟩

 filter_upwards [eventually_mem_collar_iff a z, continuousAt_fst.norm.eventually
    (isOpen_Ioo.eventually_mem (show ‖y.1‖ ∈ Ioo s 1 from m.1))]
      with v h l
 rw[h, halfOpenAnnulus_mem]
 exact Iff.trans Iff.rfl <| and_iff_right ⟨l.1.le, l.2⟩

variable {g : FramedCircle}
lemma collar_boundaryModel (r : SameBoundaryGerm g.chart (f ∘ radialScaling s)) :
    BoundaryModel g (outerCollar f s) {z|1 ≤‖z‖} := by
 intro x m
 have k := rescale_mapsTo_annulus d l m
 filter_upwards [
    (radialScaling s).continuous.continuousAt.eventually (eventually_mem_collar_iff a k),
    (radialScaling s).continuous.continuousAt.eventually (continuousAt_fst.norm.eventually
      (eventually_lt_nhds (halfOpenAnnulus_mem.mp k).1.2)),
    r.compactOpenNhds m] with v i n j
 rw[j, comp_apply, i, halfOpenAnnulus_mem, and_iff_left n, radialScaling_eq]
 simp only[mem_prod, mem_ofPred_eq, zeroSlice, mem_singleton_iff, norm_smul, Real.norm_of_nonneg d.le]
 congr! 1
 exact Iff.of_eq (by nth_rw 1[←mul_one s]; rw[mul_le_mul_iff_right₀ d])

omit a in lemma outerCollar_entry (r : SameBoundaryGerm g.chart (f ∘ radialScaling s)) : g.support ⊆ outerCollar f s := by
 rw[FramedCircle.support, r.image_attachingCircle_eq, image_comp]
 exact image_mono (rescale_mapsTo_annulus d l |>.image_subset)
omit d l a
lemma outerCollar_cover : boundaryAnnulus f s ⊆ outerCollar f s ∪ f '' attachingCircle := by
 rintro _ ⟨y, m, rfl⟩
 by_cases h : y ∈ attachingCircle
 · exact Or.inr (mem_image_of_mem _ h)
 exact Or.inl ⟨_, ⟨m, h⟩, rfl⟩
lemma outerCollar_sub : outerCollar f s ⊆ boundaryAnnulus f s := image_mono sdiff_subset

variable {V : Set complexTwoSpace}
include a in lemma outerCollar_proper
   (o : IsOpen V) (u : Disjoint (f '' attachingCircle) V) : IsOpen (V\outerCollar f s) := by
 have c : IsClosed (boundaryAnnulus f s) :=
    ((isCompact_zeroSlice (isCompact_closedAnnulus s)).image_of_continuousOn a.cont).isClosed
 convert o.sdiff c using 1
 refine Subset.antisymm (fun x m => ⟨m.1, fun y =>?_⟩)
    (sdiff_subset_sdiff_right outerCollar_sub)
 exact Or.elim (outerCollar_cover y) m.2 (disjoint_right.mp u m.1)

/-- Records matching germs. -/
structure ExteriorStrip (V : Set complexTwoSpace) (b : Collar V) (f : ambientSelfMap) (s : ℝ) :
    Prop where
 positiveRadius : 0<s
 smallRadius : s<1
 diffeoOn : DiffeoOn f (zeroSlice (closedUnitAnnulus s))
 nullFrameLoop : HasNullFrameLoop f
 disjoint : Disjoint (f '' attachingCircle) V
 sameBoundary : SameBoundaryGerm b.boundary.chart (f ∘ radialScaling s)
 support_eq : b.support = outerCollar f s

namespace Tower.BoundaryRestriction
variable {x y : Tower}

lemma exists_collaredTower (t : x.BoundaryRestriction y f s) (l : s<1)
   (a : y.Admissible) (u : x.interiorSupport ⊆ V) (v : Disjoint x.attachingBoundary.support V) (o : IsOpen V) :
   ∃ b : CollaredTower V, b.tower = y ∧ ExteriorStrip V b.collar f s ∧ b.support = x.interiorSupport := by
 have w : Disjoint (f '' attachingCircle) V := t.initialBoundary.image_attachingCircle_eq ▸ v
 have e : x.interiorSupport = y.interiorSupport ∪ outerCollar f s := t.interiorSupport_chart
 let r : Collar V := ⟨y.attachingBoundary, _, outerCollar_entry t.pos l t.finalBoundary,
    subset_union_right.trans (e ▸ u), outerCollar_proper t.diffeoOn o w,
    collar_boundaryModel t.diffeoOn t.pos l t.finalBoundary,
    by rw[FramedCircle.support, t.finalBoundary.image_attachingCircle_eq]; exact fun _ => outerCollar_sheet t.diffeoOn t.pos l,
    by rw[FramedCircle.support, t.finalBoundary.image_attachingCircle_eq]; exact connected_openCollar t.diffeoOn t.pos l⟩
 let b : CollaredTower V := ⟨r, y, a,.refl, subset_sdiff.mpr
    ⟨subset_union_left.trans (e ▸ u), t.disjoint.mono_right outerCollar_sub⟩⟩
 refine ⟨b, rfl, ⟨t.pos, l, t.diffeoOn, t.initialBoundary.symm.left_nullFrameLoop, w, t.finalBoundary, rfl⟩,?_⟩
 rw[e, b.support_eq, union_comm]
end Tower.BoundaryRestriction

namespace Tower
lemma Admissible.exists_collaredTower_of_pattern {x : Tower}
  (m : x.Admissible) (r :¬x.IsTerminal) (t : SameBoundaryGerm x.attachingBoundary.chart f)
  (u : x.interiorSupport ⊆ V) (v : Disjoint x.attachingBoundary.support V) (o : IsOpen V) :
  ∀ᶠ δ in 𝓝[>] (0:ℝ),∃b:CollaredTower V, ExteriorStrip V b.collar f (1-δ) ∧ x.PreservesLevels b.tower ∧
     b.support = x.interiorSupport := by
 have h : Tendsto (1-·) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
   exact tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.sub continuous_id).tendsto' _ _
         (sub_zero (1 : ℝ))), Eventually.mono self_mem_nhdsWithin fun _ j => sub_lt_self _ j⟩
 filter_upwards[h.eventually (m.trim r t), self_mem_nhdsWithin]
    with δ p (d : 0<δ)
 obtain ⟨y, a, w, h'⟩ := p
 obtain ⟨b, e, g, z⟩ := w.exists_collaredTower (sub_lt_self _ d) a u v o
 exact ⟨b, g, e.symm ▸ h', z⟩
end Tower

lemma ExteriorStrip.recover_tower {b : CollaredTower V} {l : List StageType}
   (p : ExteriorStrip V b.collar f s)
   (g : b.tower.HasLevels l) (h : l ≠[]) :
   ∃ x : Tower, x.Admissible ∧ SameBoundaryGerm x.attachingBoundary.chart f ∧ x.HasLevels l ∧ x.interiorSupport = b.support := by
 have k : Disjoint b.tower.interiorSupport (boundaryAnnulus f s) := disjoint_left.mpr <|
   fun _ m y => Or.elim (outerCollar_cover y) (p.support_eq ▸ (b.occupiesExterior m).2)
      (disjoint_right.mp p.disjoint (b.occupiesExterior m).1)
 obtain ⟨x, m, q, y⟩ := Tower.Admissible.expand p.positiveRadius p.smallRadius.le p.diffeoOn p.nullFrameLoop b.admissible
      (Tower.not_leaf_of_depth g h) (b.sameBoundary.trans p.sameBoundary) k
 refine ⟨_, m, q.initialBoundary, y _ g,?_⟩
 rw[q.interiorSupport_chart, b.support_eq, p.support_eq, union_comm]; rfl
end DifferentialTopology.Handles

end

end

end OAI
