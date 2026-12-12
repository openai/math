import OAI.Geometry.DifferentialTopology.Surgery.PairedCollars

/-!
Attach paired branches along torus curves. Meridian tori and compatible collars yield disjoint
gropes with a prescribed sequence of stages.
-/

/-! Through an exterior collar. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def halfOpenCollar(s : ℝ) : Set ComplexPlanePair := zeroSection (closedAnnulus s) \ rootCircle

def collarImage(f : ChartMap) (s : ℝ) := f '' halfOpenCollar s

variable {f : ChartMap} {s : ℝ} {x : ComplexPlanePair}

def openCollar(s:ℝ):Set ComplexPlanePair:=zeroSection {z|s<‖z‖∧ ‖z‖<1}

def inwardParam(z : UnitCircle × ℝ) : ComplexPlanePair := scaledCircle (1-z.2) z.1

lemma openCollar_sub : openCollar s ⊆ zeroSection (closedAnnulus s) :=
  zeroSection_mono fun _ i => ⟨i.1.le, i.2.le⟩

lemma halfOpenCollar_mem : x ∈ halfOpenCollar s ↔ (s ≤ ‖x.1‖ ∧ ‖x.1‖ < 1) ∧ x.2 = 0 := by
 simp only[halfOpenCollar, Set.mem_sdiff, rootCircle_iff, zeroSection, mem_prod, mem_singleton_iff, closedAnnulus, mem_ofPred_eq]; grind

lemma onto_openCollar (h : 0 < s) : openCollar s = inwardParam '' band (Ioo 0 (1-s)) := by
 ext x
 constructor
 · rintro ⟨⟨(i : s < ‖x.1‖), (j : ‖x.1‖ < 1)⟩, (e : x.2 = 0)⟩
   exact ⟨(direction x.1, 1-‖x.1‖), ⟨trivial, by simp;constructor<;>linarith⟩,
      Prod.ext (by simp[inwardParam,scaledCircle,scaleBase_eq,rootParam,scale_direction]) e.symm⟩
 rintro ⟨z, ⟨-, (m : z.2 ∈ Ioo 0 (1-s))⟩, rfl⟩
 have l := m.1
 have n := m.2
 have := abs_of_pos (show 0 < 1-z.2 by linarith)
 exact ⟨by
    simp only[inwardParam, scaledCircle, comp_apply, scaleBase_eq, norm_smul, rootParam,
        mem_ofPred_eq]
    simp [this];constructor<;>linarith, rfl⟩

lemma onto_halfOpenCollar (h : 0 < s) : halfOpenCollar s = inwardParam '' band (Ioc 0 (1-s)) := by
 ext x; rw[halfOpenCollar_mem]
 constructor
 · rintro ⟨⟨(i : s ≤ ‖x.1‖), (j : ‖x.1‖ < 1)⟩, (e : x.2 = 0)⟩
   exact ⟨(direction x.1, 1-‖x.1‖), ⟨trivial, by simp;constructor<;>linarith⟩,
      Prod.ext (by simp[inwardParam,scaledCircle,scaleBase_eq,rootParam,scale_direction]) e.symm⟩
 rintro ⟨z, ⟨-, (m : z.2 ∈ Ioc 0 (1-s))⟩, rfl⟩
 have l := m.1
 have n := m.2
 have := abs_of_pos (show 0 < 1-z.2 by linarith)
 exact ⟨by
    simp only[inwardParam, scaledCircle, comp_apply, scaleBase_eq, norm_smul, rootParam]
    simp [this];constructor<;>linarith, rfl⟩

variable (a : InjectiveRegularOn f (zeroSection (closedAnnulus s))) (d : 0 < s) (l : s < 1)

include d l in lemma band_open_end : MapsTo (scaleBase s) rootCircle (halfOpenCollar s) :=by
 intro x h; rw[halfOpenCollar_mem, scaleBase_eq]
 simpa [norm_smul, Real.norm_of_nonneg d.le, (rootCircle_iff.mp h).1,
     l] using (rootCircle_iff.mp h).2

include a d l in lemma band_circle:collarImage f s\((f ∘ scaleBase s) '' rootCircle)= f '' openCollar s:= by
 rw[image_comp, collarImage, ← (a.inj.mono (show halfOpenCollar s ⊆
         _ from sdiff_subset)).image_sdiff_subset
     (band_open_end d l |>.image_subset : scaleBase s '' rootCircle ⊆ halfOpenCollar s)]
 congr 1
 ext x
 rw[Set.mem_sdiff, halfOpenCollar_mem]
 refine ⟨fun ⟨⟨⟨i, j⟩, e⟩, m⟩ => ⟨⟨lt_of_not_ge ?_, j⟩, e⟩, ?_⟩
 · exact fun v=>m <| small_line d ⟨⟨i,j.le⟩,e⟩ v
 rintro ⟨⟨i, j⟩, e⟩
 refine ⟨⟨⟨i.le, j⟩, e⟩, ?_⟩
 rintro ⟨u, k, rfl⟩
 simp [scaleBase_eq, Real.norm_of_nonneg d.le, (rootCircle_iff.mp k).1] at i

@[fun_prop] lemma continuous_inwardParam : Continuous inwardParam := by
 unfold inwardParam scaledCircle
 simp only [rootParam, scaleBase_eq, comp_apply]; fun_prop

include d l a in lemma isPreconnected_openCollar :IsPreconnected (collarImage f s\((f ∘ scaleBase s) '' rootCircle)):= by
  rw[band_circle a d l]
  refine IsPreconnected.image ?_ _ (a.cont.mono openCollar_sub)
  rw[onto_openCollar d]
  exact (isPreconnected_univ.prod isPreconnected_Ioo).image _ continuous_inwardParam.continuousOn

include a
lemma eventually_mem_collarImage_iff (h : x ∈ halfOpenCollar s) :
     ∀ᶠy in 𝓝 x, f y ∈ collarImage f s ↔ y ∈ halfOpenCollar s := by
 obtain ⟨O, o, u, t⟩ := a.exists_open_extension (isCompact_zeroSection (isCompact_closedAnnulus s))
 filter_upwards[o.eventually_mem (u h.1)] with y m
 exact ⟨fun ⟨_, l, e⟩ => (t.inj (u l.1) m e) ▸ l, mem_image_of_mem _⟩

include d l
lemma regularSheetAt_collar {x} (h : x ∈ collarImage f s \ ((f∘scaleBase s) '' rootCircle)) :
    RegularSheetAt (collarImage f s) x := by
 rw[band_circle a d l] at h
 obtain ⟨y, m, rfl⟩ := h
 have z := halfOpenCollar_mem.mpr ⟨⟨m.1.1.le, m.1.2⟩, m.2⟩
 refine ⟨_, _, rfl, a.regularAt _ z.1, m.2, ?_⟩

 filter_upwards [eventually_mem_collarImage_iff a z, continuousAt_fst.norm.eventually
    (isOpen_Ioo.eventually_mem (show ‖y.1‖ ∈ Ioo s 1 from m.1))]
      with v h l
 rw[h, halfOpenCollar_mem]
 exact Iff.trans Iff.rfl <| and_iff_right ⟨l.1.le,l.2⟩

variable {g : FramedLoop}

lemma collarImage_boundaryInclusion (r:AgreesNearCircle g.chart (f ∘ scaleBase s)): CollarGerm g (collarImage f s) {z|1≤‖z‖}:= by
 intro x m
 have k := band_open_end d l m
 filter_upwards [
    (scaleBase s).continuous.continuousAt.eventually (eventually_mem_collarImage_iff a k),
    (scaleBase s).continuous.continuousAt.eventually (continuousAt_fst.norm.eventually
      (eventually_lt_nhds (halfOpenCollar_mem.mp k).1.2)),
    r.eventuallyEq_at m] with v i n j
 rw[j, comp_apply, i, halfOpenCollar_mem, and_iff_left n, scaleBase_eq]
 simp only[mem_prod, mem_ofPred_eq, zeroSection, mem_singleton_iff, norm_smul,
     Real.norm_of_nonneg d.le]
 congr! 1
 exact Iff.of_eq (by nth_rw 1[←mul_one s];rw[mul_le_mul_iff_right₀ d])

omit a in lemma collarImage_entry (r:AgreesNearCircle g.chart (f ∘ scaleBase s)):g.image⊆collarImage f s:=by
 rw[FramedLoop.image, r.image_eq, image_comp]
 exact image_mono (band_open_end d l |>.image_subset)
omit d l a
lemma collarImage_cover : collarAnnulus f s ⊆ collarImage f s∪f '' rootCircle := by
 rintro _ ⟨y, m, rfl⟩
 by_cases h : y ∈ rootCircle
 · exact Or.inr (mem_image_of_mem _ h)
 exact Or.inl ⟨_, ⟨m, h⟩, rfl⟩

lemma collarImage_sub : collarImage f s ⊆ collarAnnulus f s := image_mono sdiff_subset

variable {V : Set ComplexPlanePair}
include a in lemma collarImage_proper
   (o : IsOpen V)(u : Disjoint (f '' rootCircle) V) : IsOpen (V\collarImage f s) := by
 have c : IsClosed (collarAnnulus f s) :=
    ((isCompact_zeroSection (isCompact_closedAnnulus s)).image_of_continuousOn a.cont).isClosed
 convert o.sdiff c using 1
 refine Subset.antisymm (fun x m => ⟨m.1, fun y => ?_⟩)
    (sdiff_subset_sdiff_right collarImage_sub)
 exact Or.elim (collarImage_cover y) m.2 (disjoint_right.mp u m.1)

/-- Records matching germs. -/
structure CollarParam (V : Set ComplexPlanePair) (b : ExteriorCollar V) (f : ChartMap) (s : ℝ) :
    Prop where
 pos : 0 < s
 lt_one : s < 1
 regular : InjectiveRegularOn f (zeroSection (closedAnnulus s))
 untwisted : Untwisted f
 avoids : Disjoint (f '' rootCircle) V
 root_eq : AgreesNearCircle b.root.chart (f∘scaleBase s)
 collar_eq : b.collar = collarImage f s

namespace Grope.TrimsRoot
variable {x y : Grope}

lemma to_collaredGrope (t : x.TrimsRoot y f s) (l : s < 1)
   (a : y.Embedded)(u : x.offRoot ⊆ V)(v : Disjoint x.root.image V)(o : IsOpen V) :
   ∃b : CollaredGrope V, b.grope = y ∧ CollarParam V b.collar f s ∧ b.support = x.offRoot := by
 have w : Disjoint (f '' rootCircle) V := t.initial.image_eq ▸ v
 have e : x.offRoot = y.offRoot∪collarImage f s := t.offRoot_chart
 let r : ExteriorCollar V := ⟨y.root, _, collarImage_entry t.pos l t.final_eq,
    subset_union_right.trans (e ▸ u), collarImage_proper t.regular o w,
    collarImage_boundaryInclusion t.regular t.pos l t.final_eq,
    by rw[FramedLoop.image,t.final_eq.image_eq];exact fun _=> regularSheetAt_collar t.regular t.pos l,
    by rw[FramedLoop.image,t.final_eq.image_eq];exact isPreconnected_openCollar t.regular t.pos l⟩
 let b : CollaredGrope V := ⟨r, y, a, .rfl, subset_sdiff.mpr
    ⟨subset_union_left.trans (e ▸ u), t.disjoint.mono_right collarImage_sub⟩⟩
 refine ⟨b, rfl, ⟨t.pos, l, t.regular, t.initial.sym.left_untwisted, w, t.final_eq, rfl⟩, ?_⟩
 rw[e, b.support_eq, union_comm]

end Grope.TrimsRoot

namespace Grope

lemma Embedded.exists_collaredGrope {x : Grope}
  (m : x.Embedded)(r:¬x.IsLeaf)(t : AgreesNearCircle x.root.chart f)
  (u : x.offRoot ⊆ V)(v : Disjoint x.root.image V)(o : IsOpen V) :
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃b : CollaredGrope V, CollarParam V b.collar f (1-δ) ∧
    x.PreservesStages b.grope ∧
     b.support = x.offRoot := by
 have h : Tendsto (1-·) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
   exact tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.sub continuous_id).tendsto' _ _
         (sub_zero (1 : ℝ))), Eventually.mono self_mem_nhdsWithin fun _ j => sub_lt_self _ j⟩
 filter_upwards[h.eventually (m.trimsRoot r t), self_mem_nhdsWithin]
    with δ p (d : 0 < δ)
 obtain ⟨y, a, w, h'⟩ := p
 obtain ⟨b, e, g, z⟩ := w.to_collaredGrope (sub_lt_self _ d) a u v o
 exact ⟨b, g, e.symm ▸ h', z⟩

end Grope

lemma CollarParam.exists_grope {b : CollaredGrope V} {l : List StageKind}
   (p : CollarParam V b.collar f s)
   (g : b.grope.HasStages l)(h : l≠[]) :
   ∃x : Grope, x.Embedded ∧ AgreesNearCircle x.root.chart f ∧ x.HasStages l ∧ x.offRoot =
     b.support := by
 have k:Disjoint b.grope.offRoot (collarAnnulus f s):= disjoint_left.mpr <|
   fun _ m y => Or.elim (collarImage_cover y) (p.collar_eq ▸ (b.offRoot_subset m).2)
      (disjoint_right.mp p.avoids (b.offRoot_subset m).1)
 obtain ⟨x, m, q, y⟩ :=
   Grope.Embedded.extend_root p.pos p.lt_one.le p.regular p.untwisted b.embedded
      (Grope.hasStages_neIsLeaf g h) (b.root_agrees.chain p.root_eq) k
 refine ⟨_, m, q.initial, y _ g, ?_⟩
 rw[q.offRoot_chart, b.support_eq, p.collar_eq, union_comm];rfl

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace FramedSurface
variable (t : FramedSurface) (p : t.base.patches)

def torusInclusion : ThickTorus →t.base.Surface× ℂ := Prod.map (t.base.torusChart p) id

def thickTorusChart : ThickTorus → ComplexPlanePair := t.chart ∘ t.torusInclusion p

def pairedCurves : Set ComplexPlanePair:=⋃u : TorusAxis, (t.exit (p, u)).image

lemma torusInclusion_injectiveRegularOn :
    InjectiveRegularOn (t.torusInclusion p) (axes ×ˢ (univ : Set ℂ)) :=
  ((t.base.regular_torusChart p.property).mono (axes_sub.trans puncturedTorus_sub)).prodMap <| InjectiveRegularOn.id _

lemma torusInclusion_maps {x : TwoTorus} (m : x ∈ axes) :
    t.torusInclusion p (x, 0) ∈ t.base.zeroSection :=
  ⟨t.base.collar_mem p.prop _ (axes_sub m), rfl⟩

lemma thickTorusChart_pairedCurves {x} (m : x ∈ axes) :
    t.thickTorusChart p (x, 0) ∈ t.pairedCurves p := by
 obtain ⟨r, y, rfl⟩ := mem_axes.mp m
 refine mem_iUnion.mpr ⟨r, ?_⟩
 have z := (t.exit (p, r)).circle_mem y
 rw[t.circle_exit] at z
 exact z

lemma exterior_near_axes {N : Set ComplexPlanePair} (o : IsOpen N) (u : t.pairedCurves p ⊆ N) :
   ∀ᶠδ in 𝓝 (0 : ℝ),
    InjectiveRegularOn (t.thickTorusChart p) (thickAxes δ) ∧
     ∀x ∈ thickAxes δ, t.thickTorusChart p x ∈ N\t.support ↔ x.2 ≠ 0 := by
 obtain ⟨O, a, g, b⟩ := t.regular.exists_open_extension t.base.isCompact_zeroSection
 have e :
     ∀ᶠδ in 𝓝 (0 : ℝ), ∀x ∈ thickAxes δ, t.torusInclusion p x ∈ O ∧ t.thickTorusChart p x ∈ N := by
   apply eventually_on_small_square isCompact_axes
   intro x m
   have h :=
     ((t.torusInclusion_injectiveRegularOn p).regularAt _ (show (x, 0) ∈ _ from ⟨m, trivial⟩))
   exact (h.smoothAt.cont.eventually (a.eventually_mem <| g (t.torusInclusion_maps p m))).and
        ((h.compWith (t.regular.regularAt _ (t.torusInclusion_maps p m))).smoothAt.cont.eventually
          (o.eventually_mem (u (t.thickTorusChart_pairedCurves p m))))
 filter_upwards[e] with δ k
 refine ⟨((t.torusInclusion_injectiveRegularOn p).mono <| prod_mono Subset.rfl (subset_univ _)).compWith b
    (fun _ j => (k _ j).1), fun x i => ?_⟩

 rw[Set.mem_sdiff, and_iff_right (k _ i).2, t.support_eq]
 refine not_iff_not.mpr ⟨fun ⟨_, w, e⟩ => ?_, fun z => ⟨t.torusInclusion p x,
       ⟨(t.torusInclusion_maps p i.1).1, z⟩, rfl⟩⟩
 exact (show t.torusInclusion p x ∈ t.base.zeroSection from b.inj (g w) (k _ i).1 e ▸ w).2

end FramedSurface

lemma collarImage_eq {δ : ℝ} (l : δ < 1) (r : TorusAxis) (χ : ThickTorus→ComplexPlanePair) :
   collarImage (χ∘r.collarChart) (1-δ) = (χ∘r.offsetLoop) '' band (Ioc 0 δ) := by
 rw[collarImage, onto_halfOpenCollar (sub_pos.mpr l), sub_sub_cancel, ←image_comp]
 apply EqOn.image_eq
 exact fun ⟨x,t⟩ m=>congr_arg χ <| r.collarChart_scaleBase (m.2.2.trans_lt l) x

def GropeStage.exitIndex(r : GropeStage .plain) (p : r.surface.base.patches) (u : TorusAxis) :
    r.FreeTip :=
    ⟨(p, u), Or.inl rfl⟩

namespace GropeStage
variable (r : GropeStage .plain) (p : r.surface.base.patches)

lemma simple_boundaryAt(u : TorusAxis) :
    (r.boundaryAt (r.exitIndex p u)).chart = r.surface.thickTorusChart p ∘ u.collarChart := by
 rw[boundaryAt, FramedSurface.exit_eq, r.untwisted_tip _ (Or.inl rfl)]
 simp [exitIndex, FramedSurface.thickTorusChart, PuncturedDisk.exitChart,
     FramedSurface.torusInclusion, comp_assoc]

end GropeStage

namespace Grope
variable {r : GropeStage .plain} {h : r.FreeTip→Grope} {g : FramedLoop}

def pairedBranches (h : r.FreeTip→Grope) (p : r.surface.base.patches) : Set ComplexPlanePair :=
    ⋃u : TorusAxis, (h (r.exitIndex p u)).support

namespace Embedded
variable (t : (Grope.attach r h).Embedded) (p : r.surface.base.patches)
include t
lemma pairedCurves_subset : r.surface.pairedCurves p ⊆ pairedBranches h p := iUnion_mono fun i =>
    (show AgreesNearCircle _ (r.surface.exit (p, i)).chart from t.root_agrees
        (r.exitIndex p i)).Z_eq ▸ (h _).root_subset

lemma pairedBranches_inside : pairedBranches h p ⊆ (Grope.attach r h).offRoot :=
  iUnion_subset fun i => t.inside (r.exitIndex p i)

variable {N : Set ComplexPlanePair}

def RealizesStages(g : FramedLoop) (y : Grope) (V : Set ComplexPlanePair) (l : List StageKind) :
    Prop :=
   y.Embedded ∧ AgreesNearCircle y.root.chart g.chart ∧ y.offRoot ⊆ V ∧ y.HasStages l

lemma exists_disjoint_pair {ps : List StageKind}
    (o : IsOpen N)(u : pairedBranches h p ⊆ N)
    (g : ∀i, (h i).HasStages ((.plain::ps++[.capped])++[.capped]))
    (l : List StageKind) :
   ∃d : TorusAxis→Grope, (∀i, RealizesStages (r.surface.exit (p, i)) (d i) (N\r.support)
       (.plain::l)) ∧
        Disjoint (d .first).offRoot (d .second).offRoot:=by
 let V := N\r.support
 have eo : IsOpen V := o.sdiff r.isCompact_support.isClosed

 have m i : (h (r.exitIndex p i)).offRoot ⊆ V := subset_sdiff.mpr
    ⟨(h _).offRoot_subset.trans ((subset_iUnion (fun j => (h (r.exitIndex p j)).support) i).trans u), t.avoids_stage _⟩
 have d i : Disjoint (h (r.exitIndex p i)).root.image V := disjoint_left.mpr
    fun _ k l => l.2 (r.offRoot_subset (t.entry_offRoot _ k))
 have b i := (t.sub _).exists_collaredGrope (hasStages_neIsLeaf (g _) (by simp)) (t.root_agrees _)
    (m i) (d i) eo
 have z := r.surface.exterior_near_axes p o ((t.pairedCurves_subset p).trans u)
 rw[←r.support_of_plain (by simp)] at z

 obtain ⟨δ, ⟨a, j, k, e⟩, ⟨c, w, n, f⟩, (s : 0 < δ), (h : δ < 1), y, q⟩ :=
   ((b TorusAxis.first).and <| (b TorusAxis.second).and <|
       (show ∀ᶠx in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and
       (Eventually.filter_mono nhdsWithin_le_nhds ((eventually_lt_nhds zero_lt_one).and z))).exists

 have mkt : CollarPair a.collar c.collar (r.surface.thickTorusChart p) δ :=
    ⟨eo,s,h,y,q,by rw[j.collar_eq,r.simple_boundaryAt,collarImage_eq h],
      by rw[w.collar_eq,r.simple_boundaryAt,collarImage_eq h],
      by rw[←comp_assoc, ← r.simple_boundaryAt]; exact j.root_eq,
      by rw[←comp_assoc, ← r.simple_boundaryAt]; exact w.root_eq⟩

 obtain ⟨A, B, lA, lB, gA, gB, free, -, _⟩ :=
   mkt.fillableCollars.exists_compatible_pair mkt.flip.fillableCollars rfl rfl
    (k _ (g _)) (n _ (g _))
    (by rw[e, f];exact t.disjoint_siblings (by intro eq; have := congrArg (fun x => x.val.2) eq; cases this)) l
 obtain ⟨x, u, z, v, e₁⟩ :=
   (show CollarParam _ A.collar _ _ from lA.symm ▸ j).exists_grope gA (by simp)
 obtain ⟨y, u', z', v', e₂⟩ :=
   (show CollarParam _ B.collar _ _ from lB.symm ▸ w).exists_grope gB (by simp)
 refine ⟨(fun i=>match i with | .first=>x | .second=>y),fun i=>?_,e₁.symm ▸ e₂.symm ▸ free⟩
 cases i
 · exact ⟨u, z, e₁.symm ▸ A.support_subset, v⟩
 exact ⟨u', z', e₂.symm ▸ B.support_subset, v'⟩

lemma disjoint_pairedBranches : Pairwise (Disjoint on pairedBranches h) := by
 intro p q u
 refine disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun j => ?_
 have e : r.exitIndex p i ≠ r.exitIndex q j := fun eq => u (congrArg (fun x => x.val.1) eq)
 rw[(h _).support_eq_union, disjoint_union_left]
 refine ⟨t.avoids_sibling e, ?_⟩
 rw[(h _).support_eq_union, disjoint_union_right]
 refine ⟨((t.avoids_sibling e.symm).symm.mono_left (h _).root_subset), ?_⟩
 rw[(t.root_agrees _).Z_eq, (t.root_agrees (r.exitIndex q j)).Z_eq, GropeStage.boundaryAt,
     GropeStage.boundaryAt,
    FramedLoop.image_eq_range, FramedLoop.image_eq_range]
 apply disjoint_left.mpr
 rintro _ ⟨v, rfl⟩ ⟨w, b⟩
 exact u (FramedSurface.exit_eq_iff b.symm).1

omit t in
lemma pairedBranches_closed : IsClosed (pairedBranches h p) :=
  (isCompact_iUnion fun _ => (h _).isCompact_support).isClosed

end Embedded

lemma disjoint_open_neighborhoods {I X : Type}[Finite I][TopologicalSpace X][NormalSpace X]
  {K : I→Set X}{U : Set X}
  (o : IsOpen U)(k : ∀i, IsClosed (K i))
  (m : ∀i, K i ⊆ U)
  (d : Pairwise (Disjoint on K)) :
  ∃N : I→Set X, (∀i, IsOpen (N i) ∧ K i ⊆ N i ∧ N i ⊆ U) ∧ Pairwise (Disjoint on N) := by
 set B : I → Set X:= fun i=>⋃j∈{j|i≠j},K j
 have h i : IsClosed (B i) := (finite_univ.subset (subset_univ _)).isClosed_biUnion (fun j _ => k j)

 choose Y y n g using fun i=>normal_exists_closure_subset (k i) (o.sdiff <| h i)
    (subset_sdiff.mpr ⟨m i, disjoint_iUnion₂_right.mpr fun _ w => d w⟩)
 set T :I→ Set X:=fun i=>⋃j∈{j|i≠j},closure (Y j)
 have u i : IsClosed (T i) :=
   (finite_univ.subset (subset_univ _)).isClosed_biUnion (fun _ _ => isClosed_closure)
 refine ⟨fun i => Y i \ T i, fun i => ⟨(y i).sdiff (u i), ?_,
    sdiff_subset.trans (subset_closure.trans ((g i).trans sdiff_subset))⟩,
    fun i j (e : i ≠ j) => disjoint_left.mpr ?_⟩
 · exact subset_sdiff.mpr ⟨n i, disjoint_iUnion₂_right.mpr fun j (q : i ≠ j) =>
     disjoint_right.mpr fun _ v t => (g j v).2 (mem_iUnion₂.mpr ⟨i, q.symm, t⟩)⟩
 intro x t w
 exact t.2 (mem_iUnion₂.mpr ⟨j, e, subset_closure w.1⟩)

abbrev standardStages : List StageKind := [.plain, .plain, .capped, .capped]

variable {x : Grope} {U : Set ComplexPlanePair}

theorem Embedded.add_plain_stages {ps : List StageKind}
    (o : IsOpen U)(t : x.Embedded)(sub : x.offRoot ⊆ U)
    (g : x.HasStages (.plain:: ((.plain::ps++[.capped])++[.capped])))
    (l : List StageKind) :
    ∃y : Grope, y.Embedded ∧ y.offRoot ⊆ U ∧ AgreesNearCircle y.root.chart x.root.chart ∧
       y.HasStages (.plain::.plain::l) := by
 obtain ⟨r, h, rfl, v⟩ := exists_firstStage g
 obtain ⟨N, k, w⟩ := disjoint_open_neighborhoods o (Embedded.pairedBranches_closed (h := h))
     (fun p => (t.pairedBranches_inside p).trans sub) t.disjoint_pairedBranches
 choose Y s d using fun p => t.exists_disjoint_pair p (k p).1 (k p).2.1 v l
 let B : r.FreeTip→Grope := fun i => Y i.1.1 i.1.2
 have y : Pairwise (fun i j : r.FreeTip => Disjoint (B i).offRoot (B j).offRoot) := by
   intro i j n
   by_cases h : i.1.1 = j.1.1
   · have e : i.1.2 ≠ j.1.2 := fun a => n (Subtype.ext (Prod.ext h a))
     change Disjoint (Y i.1.1 i.1.2).offRoot (Y j.1.1 j.1.2).offRoot
     rw[h]
     generalize i.val.2 = u at e ⊢
     generalize j.val.2 = v at e ⊢
     cases u <;> cases v;exact (e rfl).elim;exact d _;exact (d _).symm;exact (e rfl).elim
   exact (w h).mono ((s _ _).2.2.1.trans sdiff_subset) ((s _ _).2.2.1.trans sdiff_subset)

 have b : (Grope.attach r B).Embedded := Embedded.attach (fun _ => (s _ _).1) (fun _ => (s _ _).2.1)
    (fun _ => (subset_sdiff.mp (s _ _).2.2.1).2) y
 refine ⟨_, b, ?_, .rfl, hasStages_attach.mpr ⟨rfl, fun _ => (s _ _).2.2.2⟩⟩
 rw[b.offRoot_attach]
 exact union_subset ((offRoot_stage_subset h).trans sub) (iUnion_subset
    fun _ => (s _ _).2.2.1.trans (sdiff_subset.trans (k _).2.2))

end Grope

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def torusChart(c : TwoTorus→ComplexPlanePair) (z : RealPlane) : ComplexPlanePair :=
  c (centeredCircleParam z.1, centeredCircleParam z.2)

def torusCenter(c : TwoTorus→ComplexPlanePair) : ComplexPlanePair := torusChart c 0

def torusImage(c : TwoTorus→ComplexPlanePair) : Set ComplexPlanePair :=
  torusChart c '' centeredSquare

def coordinateLoops(c : TwoTorus→ComplexPlanePair) : Finset CircleMap := by
 classical
 exact Finset.univ.image (fun i : TorusAxis => c∘i.loop)

lemma coordinateLoops_mem{c : TwoTorus→ComplexPlanePair} {f : CircleMap} :
    f ∈ coordinateLoops c ↔ ∃i : TorusAxis, c∘i.loop = f := by
 simp [coordinateLoops]

structure TorusWitness(V W : Set ComplexPlanePair) (c : TwoTorus→ComplexPlanePair) : Prop where
 image_subset : torusImage c ⊆ V
 smoothAt : ∀x ∈ centeredSquare, SmoothAt (torusChart c) x
 punctured_chart : PuncturedSquare W (torusCenter c) (torusChart c)
 regularSheet : RegularSheetAt W (torusCenter c)

lemma TorusWitness.isCompact_image {V W : Set ComplexPlanePair} {c : TwoTorus→ComplexPlanePair}
    (r : TorusWitness V W c) : IsCompact (torusImage c) :=
 isCompact_centeredSquare.image_of_continuousOn r.punctured_chart.continuousOn

lemma TorusWitness.dim_le {V W : Set ComplexPlanePair} {c : TwoTorus→ComplexPlanePair}
    (r : TorusWitness V W c) : SmoothDimLE 2 (torusImage c) := smoothDimLE_source _ r.smoothAt (by
   intro x m; cases x; simp [localDim_low])

variable {V W O R U : Set ComplexPlanePair} {c : TwoTorus→ComplexPlanePair}
namespace TorusWitness
variable (r : TorusWitness V W c)
include r
lemma puncture : MapsTo (torusChart c) (puncturedPlane centeredSquare) ((V\W)∩torusImage c) :=
 fun _ m => let u := mem_image_of_mem _ m.1; ⟨⟨r.image_subset u, r.punctured_chart.avoids m⟩, u⟩

lemma supported_contour :
    ContinuousInto (torusChart c ∘contour halfRange halfRange) ((V\W)∩torusImage c) :=
   ⟨r.punctured_chart.continuousOn.comp_continuous (contour_rect ..).continuous
       (contour_rect ..).mem,
   fun t => r.puncture (centeredSquare_interiorPunctures.supported_boundary.supported_boundary.mem t)⟩

lemma commutatorsKillLoop : ∃t, circleLoop t = torusChart c ∘contour halfRange halfRange ∧
    ContinuousInto t ((V\W)∩torusImage c) ∧ CommutatorsKillLoop ((V\W)∩torusImage c) t
      (coordinateLoops c) := by
 obtain ⟨z, h, n⟩ := factor_loop_through_circle r.supported_contour.continuous (by simp)
 have u : circleLoop (z ∘ sphereIsometry realCircleIsometry) = _ := n.symm
 refine ⟨_, u, ⟨h.comp (continuous_iff_continuousAt.mpr fun x => (smoothAt_sphereIsometry
         realCircleIsometry _).cont), ?_⟩,
    fun H G a => ?_⟩
 · intro v;obtain ⟨s, rfl⟩ := paramLoop_surj v
   exact show circleLoop (z ∘ sphereIsometry realCircleIsometry) s ∈
     _ from u.symm ▸ r.supported_contour.mem s
 rw[u]
 have k :=
   contour_val (G.pullback (r.punctured_chart.continuousOn.mono sdiff_subset) r.puncture)
     centeredSquare_interiorPunctures.supported_boundary
 refine k.trans (PuncturedSquare.trivial_circuit (c := c) (fun _ => rfl) ?_)
 exact a _ (coordinateLoops_mem.mpr ⟨.first,rfl⟩) _ (coordinateLoops_mem.mpr ⟨.second,rfl⟩) rfl

omit r in lemma axis_mem(i:TorusAxis)(v): c (i.loop v)∈torusImage c:=by
 obtain ⟨t, rfl⟩ := paramLoop_surj v
 cases i
 · exact ⟨horizontalPath halfRange halfRange.left t,
     ⟨halfRange.interval_param _,left_mem_Icc.mpr halfRange.lt.le⟩,by simp [torusChart,horizontalPath]⟩
 exact ⟨verticalPath halfRange halfRange.left t, ⟨left_mem_Icc.mpr halfRange.lt.le,
       halfRange.interval_param _⟩,
      by simp [torusChart,verticalPath]⟩

lemma meridianFilling {t : CircleMap}
  (o : IsOpen V)(w : IsOpen (V\W))(v : KillsLoops V V)
  (e : circleLoop t = torusChart c∘contour halfRange halfRange)
  {K : Set ComplexPlanePair}
  (m : torusImage c ⊆ K)(k : IsCompact K)(n : K ⊆ torusImage c∪(V\W))
  (h : BoundsIn (K∩(V\W)) t) :
    MeridianFilling V W (torusCenter c) K := by
 have u : MapsTo (torusChart c) centeredSquare K := (mapsTo_image ..).mono_right m
 refine r.punctured_chart.meridianFilling r.regularSheet o w u k
    ⟨_, o, n.trans (union_subset r.image_subset sdiff_subset), Subset.rfl, v⟩
    (fun _ x=> Or.resolve_right (n x.1) (fun y=>y.2 x.2)) <|
      r.punctured_chart.fillable_of_trivialTransport u (by
        rw[←e]; exact (h.mono (by grind:K ∩ (V \ W) ⊆ K \ W)).trivialTransport)

end TorusWitness

variable {J : Type}

structure TorusSystem (V W : Set ComplexPlanePair) (D : J→TwoTorus→ComplexPlanePair) : Prop where
 isOpen : IsOpen V
 isOpen_diff : IsOpen (V\W)
 killsLoops : KillsLoops V V
 tori : ∀j, TorusWitness V W (D j)
 disjoint : Pairwise (Disjoint on fun j => torusImage (D j))
 bounds : ∀j (i : TorusAxis), BoundsIn (fillingRegion (V\W) (fun k => torusImage (D k)) j) (D j ∘ i.loop)

namespace TorusSystem
variable {D : J→TwoTorus→ComplexPlanePair} {I : Type} {d : I→ChartMap}
variable [Finite J][Finite I]

lemma exists_disjoint_fillings
   (x : TorusSystem V W D)
   (b : GenericDisks d univ (V\W))
   (e : InteriorIn d univ (V\W))
   (w : ∀j, Disjoint (torusImage (D j)) (diskUnion d univ)) :
   ∃g K, GenericDisks g univ (V\W) ∧ RelativeReplacement d g univ (V\W) ∧
      Pairwise (Disjoint on K) ∧
        (∀j, MeridianFilling V W (torusCenter (D j)) (K j) ∧ Disjoint (K j)
            (diskUnion g univ)) := by
 choose t s i m using fun j => (x.tori j).commutatorsKillLoop
 have a : LoopRequests (V\W) (fun j => torusImage (D j)) t (fun j => coordinateLoops (D j)) :=
   ⟨x.isOpen_diff, fun j => (x.tori _).isCompact_image, fun j => (x.tori _).dim_le, x.disjoint, i,
      ?_, ?_, m⟩

 · obtain ⟨g, K, y, _, z, l, n⟩ := a.solve_all b e w
   refine ⟨_, _, y, z, l, fun j => ?_⟩
   obtain ⟨m, o, f, c, p⟩ := n j
   exact ⟨(x.tori _).meridianFilling x.isOpen x.isOpen_diff x.killsLoops (s _) m c o p, f⟩
 · intro j f h
   obtain ⟨r, rfl⟩ := coordinateLoops_mem.mp h
   exact ⟨(x.bounds j r).continuous, fun t => ⟨((x.bounds j r).mem t).1, TorusWitness.axis_mem r _⟩⟩
 intro j f h
 obtain ⟨r, rfl⟩ := coordinateLoops_mem.mp h
 exact x.bounds j r

lemma meridianFillings(x : TorusSystem V W D) :
   ∃K, Pairwise (Disjoint on K) ∧ ∀j, MeridianFilling V W (torusCenter (D j)) (K j) :=
 by
 obtain ⟨_, k, -, -, p, q⟩ := x.exists_disjoint_fillings (I := Empty) (d := Empty.elim)
     ⟨fun x => x.1.elim, fun {x _} => x.1.elim⟩ (fun x => x.1.elim)
      (fun _=>disjoint_right.mpr <| by rintro _ ⟨x,_,_⟩;exact x.1.elim)
 exact ⟨k, p, fun j => (q j).1⟩

end TorusSystem

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {V : Set ComplexPlanePair} {I : Type}[Finite I]

def collarUnion (a : I→ExteriorCollar V) : Set ComplexPlanePair:=⋃i, (a i).collar

structure HasMeridianTori (a : I→ExteriorCollar V) : Prop where
 isOpen : IsOpen V
 killsLoops : KillsLoops V V
 disjoint : Pairwise (Disjoint on fun i => (a i).collar)
 tori : ∀W, collarUnion a ⊆ W→(∃K ⊆ V, IsCompact K ∧ W ⊆ collarUnion a∪K)→
     IsOpen (V\W)→PreservesFillings (V\W) V →
     (∀i, (a i).openCollar ⊆ regularSheetLocus W) →
   ∀{L}, IsCompact L→L ⊆ V→∀{J : Type}[Finite J], ∀m : J→I,
    ∃D : J→TwoTorus→ComplexPlanePair, TorusSystem V W D ∧
       ∀j, torusCenter (D j) ∈ (a (m j)).openCollar ∧ Disjoint (torusImage (D j)) L

variable {a : I→ExteriorCollar V}

namespace GropeFamily
variable {G : GropeFamily I V}

def HasCollars(G : GropeFamily I V) (a : I→ExteriorCollar V) : Prop := ∀i, (G i).collar = a i
omit [Finite I] in lemma HasCollars.sub (u:G.HasCollars a): collarUnion a⊆ G.support:=iUnion_mono fun i=> u i ▸ (G i).collar_subset

lemma HasCollars.compact_off_collars (u : G.HasCollars a) :
    ∃K ⊆ V, IsCompact K ∧ G.support ⊆ collarUnion a∪K := by
 refine ⟨⋃i, (G i).grope.support, iUnion_subset fun i => (G i).grope_subset.trans
     (G i).support_subset,
     isCompact_iUnion (fun _ => Grope.isCompact_support _), iUnion_subset ?_⟩
 intro i
 refine union_subset_union ?_ (subset_iUnion (fun i => (G i).grope.support) i)
 rw[u i];exact subset_iUnion (fun i => (a i).collar) i

variable {d : G.TipIndex→ChartMap}

lemma HasCollars.exists_caps_preserving_fillings (u : G.HasCollars a) (p : HasMeridianTori a)
    (b : G.GenericCaps d)
   (y : PreservesFillings (V\G.support) V) :
   ∃g, G.GenericCaps g ∧ PreservesFillings (V\G.cappedSupport g) V := by
 obtain ⟨D, x, w⟩ := p.tori G.support u.sub u.compact_off_collars (G.isOpen_diff p.isOpen) y
   (fun i => u i ▸ b.disjoint.propagation.collars_regular i) b.isCompact_caps b.sub id

 obtain ⟨g, K, c, t, _, k⟩ := x.exists_disjoint_fillings b.generic b.interior (fun i => (w i).2)
 have m := b.update t Subset.rfl c
 refine ⟨g, m, m.propagation.preservesFillings p.isOpen (m.isOpen_diff p.isOpen) m.support_subset
     fun i =>
   ⟨_, ?_, (u i).symm ▸ show torusCenter (D i) ∈ (a i).openCollar from (w i).1⟩⟩
 have a:= (k i).1.congrOn (U:=G.cappedSupport g) <| show AgreeNear (K i) G.support _ from
   fun _ x => (m.isCompact_caps.isClosed.isOpen_compl.eventually_mem (disjoint_left.mp (k i).2 x)).mono
      fun _ n => or_iff_left n
 exact a.trivialMeridiansAt p.isOpen a.killsNearbyLoops.subset

def emptyRegion : Set (Set ComplexPlanePair) := {∅}

lemma GenericCaps.fillingRegions (p : G.GenericCaps d) (o : IsOpen V) :
    FillingRegions V (G.cappedSupport d) emptyRegion :=
   ⟨o, p.support_subset, p.isOpen_diff o, by simpa [emptyRegion], by simp [emptyRegion]⟩

lemma HasCollars.finitelyFillable (u : G.HasCollars a) (p : HasMeridianTori a) (b : G.GenericCaps d)
   (y : PreservesFillings (V\G.cappedSupport d) V) :
   FinitelyFillable V (G.cappedSupport d) emptyRegion (regularSheetLocus (G.cappedSupport d)) := by
 apply b.propagation.fillable_of_choices (b.fillingRegions p.isOpen)
 intro J j i
 obtain ⟨L, k, n, r⟩ := u.compact_off_collars
 obtain ⟨D, x, m⟩ := p.tori (G.cappedSupport d) (u.sub.trans subset_union_left)
   ⟨_, union_subset k b.sub, n.union b.isCompact_caps, union_assoc .. ▸ union_subset_union r Subset.rfl⟩
   (b.isOpen_diff p.isOpen) y (fun i => u i ▸ b.propagation.collars_regular i)
      isCompact_empty (empty_subset _) i
 obtain ⟨K, b, t⟩ := x.meridianFillings
 obtain ⟨l, g⟩ :=
   exists_disjoint_fillings t b (show ∅∈emptyRegion from rfl) (fun _ => disjoint_empty _)
 exact ⟨_, l, fun j => u _ ▸ (m j).1, g⟩

lemma extend_stages
    (k : List StageKind)(u : G.HasCollars a)(p : HasMeridianTori a)
    (g : ExteriorCondition G ∅)
    (y : ∀i, (G i).grope.HasStages k)
    (l : List StageKind) :
   ∃R : GropeFamily I V, R.HasCollars a ∧ R.ExteriorCondition ∅ ∧ ∀i, (R i).grope.HasStages
     (k++l) := by
 induction l generalizing G k with
 | nil=>exact ⟨_,u,g,by simpa⟩
 | cons j l ih=>
   obtain ⟨_, b, _⟩ := g.start p.isOpen
   obtain ⟨_, b, v⟩ := u.exists_caps_preserving_fillings p b (by simpa using g.preservesFillings)
   obtain ⟨Y, z, d, c, f, h⟩ :=
     b.exists_one_stage_extensions g.killsCompactLoops (b.fillingRegions p.isOpen)
       (u.finitelyFillable p b v)
     (fun _ e => (mem_singleton_iff.mp e).symm ▸ by
       rw [sdiff_empty]; exact ⟨Subset.rfl, fun _ _ => id⟩) j
   simpa [List.append_assoc] using ih (G := c.grow) (k := k++[j]) u (mem_singleton_iff.mp z ▸ h)
      (fun i => c.hasStages_append i (y i) f)

end GropeFamily

theorem HasMeridianTori.exists_gropes (p : HasMeridianTori a) (l : List StageKind) :
    ∃R : GropeFamily I V, R.HasCollars a ∧ R.Disjoint ∧ ∀i, (R i).grope.HasStages l := by
 let G : GropeFamily I V := fun i => (a i).trivialGrope
 have m i:(G i).grope.HasStages []:= by simp [G,ExteriorCollar.trivialGrope]

 have w i:(G i).support=(a i).collar:=by rw[CollaredGrope.support_eq];simp [G,ExteriorCollar.trivialGrope]
 have b:G.Disjoint:=fun i j n=>by dsimp only; rw[w,w];exact p.disjoint n
 have s:G.ExteriorCondition ∅:=⟨b,by simpa using p.isOpen,
      disjoint_empty _, fun _ y _ => ⟨_, p.isOpen, y.trans G.support_subset, Subset.rfl, p.killsLoops⟩, by
        simpa using b.preservesFillings_of_leaves p.isOpen (G.isOpen_diff p.isOpen) G.support_subset m⟩
 obtain ⟨R, k, v, f⟩ := GropeFamily.extend_stages _ (fun _ => rfl) p s m l
 exact ⟨_, k, v.disjoint, f⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
