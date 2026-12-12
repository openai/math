import OAI.Geometry.DifferentialTopology.Surgery.GropeStages

/-!
Glue compatible framed surfaces and caps along their common collars. Describe the support and
remaining free tips of the resulting stage.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace GropeStage
variable {m : StageKind}

abbrev bases (q : DiskPatch→GropeStage m) (p : DiskPatch) : PuncturedDisk := (q p).surface.base

abbrev compositeBase (T : PuncturedDisk) (q : DiskPatch→GropeStage m) := T.assemble (bases q)

abbrev ChartFamily (T : PuncturedDisk) (q : DiskPatch→GropeStage m) :=
  (compositeBase T q).Surface × ℂ→ComplexPlanePair

structure CompatibleCharts (T : PuncturedDisk) (q : DiskPatch→GropeStage m) (f : ChartMap) :
    Prop where
    regular : InjectiveRegularOn f (zeroSection T.planarRegion)
    untwisted : Untwisted f
    root_agrees : ∀p ∈ T.patches, AgreesNearCircle (f ∘ p.thickMap) (q p).surface.root.chart
    disjoint_base : ∀p ∈ T.patches, Disjoint (f '' zeroSection T.planarRegion) (q p).offRoot
    disjoint : T.patches.PairwiseDisjoint (fun p => (q p).offRoot)

namespace CompatibleCharts
variable {T : PuncturedDisk} {q : DiskPatch→GropeStage m} {p : DiskPatch} {f : ChartMap}
   {w : ChartFamily T q}

def AgreesOnOuter (f : ChartMap) (w : ChartFamily T q) : Prop :=
    IntertwinesNear (compositeBase T q).entrance (zeroSection T.planarRegion) f w

def AgreesOnInner (w : ChartFamily T q) (p : DiskPatch) : Prop :=
    IntertwinesNear (T.thickInclusion (bases q) p) (q p).surface.base.zeroSection
      (q p).surface.chart w

lemma agreesOnInner_in (u : AgreesOnInner w p) (i : p ∈ T.patches) :
   AgreesNearCircle (w ∘ (compositeBase T q).entrance ∘ p.thickMap) (q p).surface.root.chart := by
 apply eventually_nhdsSet_iff_forall.mpr
 intro x k
 have h := (u _ ((q p).surface.base.entrance_on k)).comp_tendsto
   (((q p).surface.base.entrance_rootCircle.regularAt x k).smoothAt.cont)
 have t :=
   T.thickInclusion_entry (bases q) i ((zeroSection_mono ((q p).surface.base).planarRegion_side)
   (zeroSection_unitCircleSet.symm ▸ k))
 exact (t.symm.fun_comp w).trans h

lemma agreesOnOuter_in (b : CompatibleCharts T q f) (u : AgreesOnOuter f w) (i : p ∈ T.patches) :
   AgreesNearCircle (w ∘ (compositeBase T q).entrance ∘ p.thickMap) (q p).surface.root.chart := by
 apply AgreesNearCircle.chain _ (b.root_agrees p i)
 apply eventually_nhdsSet_iff_forall.mpr
 intro x k
 exact (u _ (DiskPatch.maps_thickMap i k)).comp_tendsto
   (((p.injectiveRegularOn_thickMap rootCircle).regularAt x k).smoothAt.cont)

lemma compatible
  {g : ChartFamily T q}
  (b : CompatibleCharts T q f)(u : AgreesOnOuter f w)(i : p ∈ T.patches)
  (v : AgreesOnInner g p)
  {y}(h : y ∈ T.thickBase (bases q))(d : y ∈ T.thickBranches (bases q) p) :
   w =ᶠ[𝓝 y]g := by
 obtain ⟨x, k, rfl⟩ := T.on_thickBase _ i h d

 exact (((p.injectiveRegularOn_thickMap rootCircle).regularAt x k).compWith
     ((T.regularOn_base (bases q)).regularAt _
    (DiskPatch.maps_thickMap i k))).eventuallyEq_of_comp (((b.agreesOnOuter_in u i).chain (agreesOnInner_in v i).sym).eventuallyEq_at k)

lemma extend_finite
   (b : CompatibleCharts T q f) {J : Set DiskPatch}(k : J.Finite)(d : J ⊆ T.patches) :
    ∃w : ChartFamily T q, AgreesOnOuter f w ∧ ∀p ∈ J, AgreesOnInner w p := by
 let a := bases q
 induction J, k using Finite.induction_on with
 | empty =>
   obtain ⟨w, u⟩ := IntertwinesNear.start (T.regularOn_base a)
           (T.isCompact_planarRegion.prod (isCompact_singleton (x := (0 : ℂ)))) f
   exact ⟨w, u, fun _ i => i.elim⟩
 | @insert p J x fin ih =>
   have r : p ∈ T.patches := d (mem_insert ..)
   have l : J ⊆ T.patches := (subset_insert p _).trans d
   obtain ⟨w, u, t⟩ := ih l
   let A := T.thickBase a ∪ ⋃q ∈ J, T.thickBranches a q
   have K : IsCompact A := (T.isCompact_thickBase a).union
    (fin.isCompact_biUnion (fun _ j => T.isCompact_thickBranches a (l j)))
   obtain ⟨g, v⟩ :=
     IntertwinesNear.start (T.thickInclusion_injectiveRegularOn a r) (a p).isCompact_zeroSection
       (q p).surface.chart
   have h {y}(i : y ∈ A)(j : y ∈ T.thickBranches a p) : w=ᶠ[𝓝 y]g := by
     rcases i with e|e
     · exact b.compatible u r v e j
     obtain ⟨m, z, c⟩ := mem_iUnion₂.mp e
     exact (disjoint_left.mp (T.thickBranches_pair a r (l z) (fun e => x (e.symm ▸ z))) j c).elim
   obtain ⟨s, e₁, e₂⟩ := glue_germs K (T.isCompact_thickBranches a r) (fun _ y => h y.1 y.2)

   refine ⟨s, IntertwinesNear.shift u (T.regularOn_base a)
      (e₁.filter_mono (nhdsSet_mono subset_union_left)), ?_⟩
   intro y i
   rcases i with e|z
   · subst y;exact v.shift (T.thickInclusion_injectiveRegularOn a r) e₂
   refine IntertwinesNear.shift (t _ z) (T.thickInclusion_injectiveRegularOn a (l z)) ?_
   exact e₁.filter_mono (nhdsSet_mono
     (fun _ h => Or.inr (mem_iUnion₂.mpr ⟨_, z, h⟩)))

structure AgreesOnOverlap (T : PuncturedDisk) (q : DiskPatch→GropeStage m) (f : ChartMap)
    (w : ChartFamily T q) :
    Prop where
   outer : AgreesOnOuter f w
   inner : ∀p ∈ T.patches, AgreesOnInner w p

lemma exists_glued_chart (b : CompatibleCharts T q f) : ∃w, AgreesOnOverlap T q f w :=
   let ⟨w, a, h⟩ := b.extend_finite T.finite Subset.rfl; ⟨w, a, h⟩

lemma AgreesOnOverlap.injectiveRegularOn
    (c : AgreesOnOverlap T q f w)(b : CompatibleCharts T q f) :
   InjectiveRegularOn w (compositeBase T q).zeroSection := by
 rw [T.assemble_ZeroSection _]
 apply injectiveRegularOn_clusters
    (IntertwinesNear.injectiveRegularOn c.outer (T.regularOn_base _) b.regular)
    (fun p i => IntertwinesNear.injectiveRegularOn (c.inner p i) (T.thickInclusion_injectiveRegularOn _ i) (q p).surface.regular)
    _ b.disjoint (by rw[IntertwinesNear.image c.outer];exact b.disjoint_base)
 intro p i y j
 obtain ⟨⟨z, h, rfl⟩, e⟩ := j
 have v := c.inner p i
 left
 have k := show w (T.thickInclusion (bases q) p z) = _ from (v _ h).eq_of_nhds
 rw[k]
 constructor
 · rw[(q p).surface.support_eq]; exact mem_image_of_mem _ h
 rintro ⟨x, d, t⟩
 have g :=
   T.thickInclusion_entry (bases q) i ((zeroSection_mono ((q p).surface.base).planarRegion_side)
    (zeroSection_unitCircleSet.symm ▸ d))
 rw [←(q p).surface.regular.inj ((q p).surface.base.entrance_on d) h t] at e
 exact e ⟨_, DiskPatch.maps_thickMap i d, g.eq_of_nhds.symm⟩

lemma AgreesOnOverlap.entrance (c : AgreesOnOverlap T q f w) :
    AgreesNearCircle (w ∘ (compositeBase T q).entrance) f := by
 apply eventually_nhdsSet_iff_forall.mpr
 intro x d
 exact c.outer x ((zeroSection_mono T.planarRegion_side) (zeroSection_unitCircleSet.symm ▸ d))

lemma AgreesOnOverlap.exit (c : AgreesOnOverlap T q f w) (i : p ∈ T.patches)
    (h : (q p).surface.AxisIndex) :
    AgreesNearCircle (( (q p).surface.exit h).chart)
      (w ∘ (compositeBase T q).exitChart (p.comp h.1.val) h.2 ((q p).surface.twist h)) := by
 apply eventually_nhdsSet_iff_forall.mpr
 let C := (q p).surface.base
 intro x d
 have n := C.injectiveRegularOn_exitChart h.2 h.1.prop ((q p).surface.smooth_twists _ h.1.prop h.2)
 have e :=
   (c.inner _ i _ (C.outlet_mapsTo h.2 (a := (q p).surface.twist h) h.1.prop d)).comp_tendsto
    ((n.regularAt x d).smoothAt.cont)
 have k :=
   C.inclusion_exitChart (T.nested_assemble (bases q) i) h.1.prop h.2
     ((q p).surface.smooth_twists _ h.1.prop h.2)
 exact e.symm.trans ((k.fun_comp w).filter_mono (nhds_le_nhdsSet d))

lemma boundary_subset (b : CompatibleCharts T q f) (i : p ∈ T.patches) :
   (q p).surface.root.image ⊆ f '' zeroSection T.planarRegion := by
 rw[FramedLoop.image, ←(b.root_agrees _ i).image_eq, image_comp]
 exact image_mono (image_subset_iff.mpr (DiskPatch.maps_thickMap i))

lemma AgreesOnOverlap.support_eq (c : AgreesOnOverlap T q f w) (b : CompatibleCharts T q f) :
  w '' (compositeBase T q).zeroSection = f '' zeroSection T.planarRegion ∪ ⋃p ∈ T.patches,
    (q p).surface.offRoot := by
 rw [T.assemble_ZeroSection _, image_union, PuncturedDisk.thickBase, IntertwinesNear.image c.outer]
 apply Subset.antisymm
 · apply union_subset subset_union_left
   simp only [image_iUnion]
   refine iUnion₂_subset fun p i => ?_
   rw [PuncturedDisk.thickBranches, IntertwinesNear.image (c.inner _ i), ←(q p).surface.support_eq,
       (q p).surface.support_eq_union]
   exact union_subset (fun _ h=>Or.inr <| mem_iUnion₂.mpr ⟨_,i,h⟩)
      ((b.boundary_subset i).trans subset_union_left)
 apply union_subset subset_union_left
 simp only [image_iUnion]
 refine subset_union_of_subset_right (iUnion₂_mono fun p i => ?_) _
 rw[PuncturedDisk.thickBranches, IntertwinesNear.image (c.inner _ i), ←(q p).surface.support_eq]
 exact sdiff_subset

lemma AgreesOnOverlap.offRoot_eq
 (c : AgreesOnOverlap T q f w)(b : CompatibleCharts T q f) :
  w '' (compositeBase T q).zeroSection \ f '' rootCircle = f '' zeroSection
    (T.planarRegion\unitCircleSet) ∪ ⋃p ∈ T.patches, (q p).surface.offRoot := by
 have h : rootCircle ⊆ zeroSection T.planarRegion :=
   zeroSection_unitCircleSet ▸ zeroSection_mono T.planarRegion_side
 have r : zeroSection T.planarRegion \ rootCircle = zeroSection (T.planarRegion\unitCircleSet) := by
   rw [←zeroSection_unitCircleSet]; ext; simp [zeroSection];tauto
 have d : Disjoint (⋃p ∈ T.patches, (q p).surface.offRoot) (f '' rootCircle) := by
   apply disjoint_left.mpr;intro z i
   obtain ⟨p, j, u⟩ := mem_iUnion₂.mp i
   exact fun s => disjoint_left.mp (b.disjoint_base p j) (image_mono h s) (Or.inl u)
 rw [c.support_eq b, union_sdiff_distrib, ←b.regular.inj.image_sdiff_subset h, r,
     sdiff_eq_left.mpr d]

end CompatibleCharts

end GropeStage

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace GropeStage
variable {m : StageKind}
variable {T : PuncturedDisk} {q : DiskPatch→GropeStage m} {p l : DiskPatch} {f : ChartMap}
  {w : ChartFamily T q}

private abbrev TwistFamily := DiskPatch→TorusAxis→UnitCircle→UnitCircle

variable {y : TwistFamily} {g : DiskPatch→FramedSurface}

private structure GluedFramings (T : PuncturedDisk) (q : DiskPatch→GropeStage m) (y : TwistFamily)
    (g : DiskPatch→FramedSurface) :
    Prop where
   twist_eq : ∀p ∈ T.patches, ∀l ∈ (q p).surface.base.patches, y (p.comp l) = (q p).surface.twists l
   cap_eq : ∀p ∈ T.patches, ∀l ∈ (q p).surface.base.patches, g (p.comp l) = (q p).cap l

private lemma exists_gluedFramings (T : PuncturedDisk) (q : DiskPatch→GropeStage m) :
    ∃y g, GluedFramings T q y g := by
 have r (x : DiskPatch) : ∃ y g, ∀p ∈ T.patches, ∀l ∈ (q p).surface.base.patches, p.comp l = x →
    y = (q p).surface.twists l ∧ g = (q p).cap l := by
    by_cases e : x ∈ (compositeBase T q).patches
    · obtain ⟨u, i, v, h, rfl⟩ := (T.mem_assembled (bases q)).mp e
      refine ⟨(q u).surface.twists v, (q u).cap v, fun p k l m t => ?_⟩
      have := T.nested_unique (bases q) k i m h t
      subst p
      obtain rfl := u.comp_inj t
      exact ⟨rfl, rfl⟩
    exact ⟨fun _ => id, Classical.ofNonempty, fun _ i _ j t =>
     (e (t ▸ T.nested_mem (bases q) i j)).elim⟩
 choose y g a using r
 exact ⟨y, g, fun _ i _ j => (a _ _ i _ j rfl).1,
   fun _ i _ j => (a _ _ i _ j rfl).2⟩

private def gluedSurface (c : CompatibleCharts.AgreesOnOverlap T q f w) (b : CompatibleCharts T q f)
    (h : GluedFramings T q y g) :
    FramedSurface where
  base := compositeBase T q
  chart := w
  regular := c.injectiveRegularOn b
  untwisted_root := b.untwisted.congr c.entrance.sym
  twists := y
  smooth_twists := by
    intro x v
    obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled (bases q)).mp v
    rw [h.twist_eq _ i _ j]
    exact (q p).surface.smooth_twists _ j
  untwisted_exits := by
    intro x v r
    obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled (bases q)).mp v
    rw [h.twist_eq _ i _ j]
    exact (c.exit i (⟨_, j⟩, r)).sym.left_untwisted

private lemma root_agrees_glue
   (c : CompatibleCharts.AgreesOnOverlap T q f w) (b : CompatibleCharts T q f)(h :
       GluedFramings T q y g)
   (e : m=.capped)(x : (gluedSurface c b h).base.patches) :
   AgreesNearCircle (g x).root.chart ((gluedSurface c b h).exit (x,.first)).chart := by
 rcases x with ⟨v, z⟩
 obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled (bases q)).mp z
 change AgreesNearCircle _ (w ∘ (compositeBase T q).exitChart (p.comp l) .first (y (p.comp l) .first))
 rw[h.twist_eq _ i _ j, show g ↑(⟨p.comp l, z⟩ : (gluedSurface c b h).base.patches) =
     (q p).cap l from h.cap_eq _ i _ j]
 exact ((q p).root_agrees e ⟨l,j⟩).chain (c.exit i (⟨_,j⟩,TorusAxis.first))

lemma cap_offRoot_subset(d : GropeStage m) (e : m=.capped) (i : p ∈ d.surface.base.patches) :
    (d.cap p).offRoot ⊆ d.offRoot := fun _ h => Or.inr ⟨e, _, i, h⟩

lemma surface_subset_offRoot(d : GropeStage m) : d.surface.offRoot ⊆ d.offRoot := subset_union_left

private lemma disjoint_new_caps
   (c : CompatibleCharts.AgreesOnOverlap T q f w) (b : CompatibleCharts T q f)(h :
       GluedFramings T q y g)
   (e : m=.capped) {x}(a : x ∈ (gluedSurface c b h).base.patches) :
   Disjoint (gluedSurface c b h).support (g x).offRoot := by
 obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled (bases q)).mp a
 rw[h.cap_eq _ i _ j, FramedSurface.support_eq]
 change Disjoint (w '' (compositeBase T q).zeroSection) _
 rw[c.support_eq b, disjoint_union_left]
 refine ⟨(b.disjoint_base p i).mono_right ((q p).cap_offRoot_subset e j), ?_⟩
 apply disjoint_left.mpr; intros z k
 obtain ⟨u, v, d⟩ := mem_iUnion₂.mp k
 by_cases t : u = p
 · subst u;exact disjoint_left.mp ((q p).disjoint_surface e l j) d.1
 exact disjoint_left.mp ((b.disjoint v i t).mono_right ((q p).cap_offRoot_subset e j)) (Or.inl d)

private def glue
   (c : CompatibleCharts.AgreesOnOverlap T q f w) (b : CompatibleCharts T q f)(h :
       GluedFramings T q y g) : GropeStage m where
   surface := gluedSurface c b h
   cap := g
   untwisted_tip := by
      rintro ⟨⟨x, r⟩, s⟩ k
      obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled (bases q)).mp r
      change y (p.comp l) s = 1
      rw[h.twist_eq _ i _ j]
      exact (q p).untwisted_tip (⟨l, j⟩, s) k
   empty_caps := by
      intro e x r
      obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled (bases q)).mp r
      rw[h.cap_eq _ i _ j]
      exact (q p).empty_caps e l j
   root_agrees := root_agrees_glue c b h
   disjoint_caps := by
      intro e x r z a k
      obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled (bases q)).mp r
      obtain ⟨u, v, d, z, rfl⟩ := (T.mem_assembled (bases q)).mp a
      rw[Function.onFun, h.cap_eq _ i _ j, h.cap_eq _ v _ z]
      by_cases l : p = u
      · subst u;exact (q p).disjoint_caps e j z (mt (congrArg _) k)
      exact (b.disjoint i v l).mono ((q p).cap_offRoot_subset e j) ((q u).cap_offRoot_subset e z)
   disjoint_surface e _ := disjoint_new_caps c b h e

private lemma offRoot_glue
   (c : CompatibleCharts.AgreesOnOverlap T q f w) (b : CompatibleCharts T q f)(h :
       GluedFramings T q y g) :
   (glue c b h).offRoot = f '' zeroSection (T.planarRegion \ unitCircleSet) ∪ ⋃p ∈ T.patches,
     (q p).offRoot := by
 have n :
     (glue c b h).surface.offRoot = f '' zeroSection (T.planarRegion \ unitCircleSet) ∪ ⋃p ∈
       T.patches, (q p).surface.offRoot := by
   rw[FramedSurface.offRoot, FramedSurface.support_eq, FramedLoop.image,
     (show AgreesNearCircle (glue c b h).surface.root.chart f from c.entrance).image_eq]
   exact c.offRoot_eq b

 rw [offRoot, n, union_assoc]
 simp only [offRoot, iUnion_union_distrib, ←union_assoc]
 congr 1
 ext x
 simp only [mem_iUnion]
 constructor
 · rintro ⟨e, t, a, u⟩
   obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled (bases q)).mp a
   exact ⟨p, i, e, _, j, h.cap_eq _ i _ j ▸ show x ∈ (g (p.comp l)).offRoot from u⟩
 rintro ⟨p, i, e, l, j, u⟩
 exact ⟨e, _, T.nested_mem (bases q) i j, show x ∈ (g _).offRoot from (h.cap_eq _ i _ j).symm ▸ u⟩

theorem CompatibleCharts.exists_glued_stage (b : CompatibleCharts T q f) :
   ∃r : GropeStage m, AgreesNearCircle r.surface.root.chart f ∧
    r.offRoot = f '' zeroSection (T.planarRegion \ unitCircleSet) ∪ ⋃p ∈ T.patches, (q p).offRoot ∧
    ∀i : r.surface.AxisIndex, ∃p ∈ T.patches, (r.surface.exit i).image ⊆ (q p).offRoot := by
 obtain ⟨y, g, h⟩ := exists_gluedFramings T q
 obtain ⟨w, c⟩ := b.exists_glued_chart
 refine ⟨glue c b h, c.entrance, offRoot_glue c b h, ?_⟩
 rintro ⟨⟨x, z⟩, s⟩
 obtain ⟨p, i, l, j, rfl⟩ := (T.mem_assembled (bases q)).mp z
 refine ⟨p, i, ?_⟩
 have a : AgreesNearCircle ((((q p).surface).exit (⟨l, j⟩, s)).chart)
    (((glue c b h).surface).exit (⟨_, z⟩, s)).chart := by
    change AgreesNearCircle _ (w ∘ (compositeBase T q).exitChart (p.comp l) s (y (p.comp l) s))
    rw[h.twist_eq _ i _ j];exact c.exit i (⟨_, j⟩, s)
 rw[←AgreesNearCircle.Z_eq a]
 exact ((q p).surface.exit_subset _).trans (q p).surface_subset_offRoot

end GropeStage

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma KillsNearbyLoops.many {X I : Type}[TopologicalSpace X]
   [LocallyPathConnectedSpace X][T2Space X]
   {V K : Set X}{a : I→Set X}{S : Set I}
   (k : IsCompact K)(h : S.Finite)(c : ∀i ∈ S, IsCompact (a i))
   (p : ∀i ∈ S, IsPreconnected (K∩a i))
   (g : ∀i ∈ S, ∀j ∈ S, i ≠ j→a i∩a j ⊆ K)
   (w : KillsNearbyLoops V K)(t : ∀i ∈ S, KillsNearbyLoops V (a i)) :
   KillsNearbyLoops V (K ∪ ⋃i ∈ S, a i) := by
 induction S, h using Finite.induction_on with
 | empty =>simpa using w
 | @insert i S n f ih =>
   have s := subset_insert i S
   have u := ih (fun _ x => c _ (s x)) (fun _ x => p _ (s x))
     (fun _ x _ y => g _ (s x) _ (s y)) (fun _ x => t _ (s x))
   rw[biUnion_insert, union_left_comm, union_comm]
   refine KillsNearbyLoops.union (k.union (f.isCompact_biUnion (fun j x => c _ (s x))))
     (c _ (mem_insert ..))
     ?_ u (t _ (mem_insert ..))
   convert p i (mem_insert ..) using 1
   apply Subset.antisymm _ (inter_subset_inter_left _ subset_union_left)
   rintro x ⟨(y|z),e⟩
   · exact ⟨y, e⟩
   obtain ⟨j, m, z⟩ := mem_iUnion₂.mp z
   exact ⟨g _ (mem_insert ..) _ (s m) (fun v => n (v.symm ▸ m)) ⟨e, z⟩, e⟩

namespace FramedSurface
variable {t : FramedSurface} {U : Set ComplexPlanePair}

lemma levelTrace_by (r : TorusAxis)
   (u : t.support ⊆ U)
   (g : ∀p : t.base.patches, BoundsIn U (t.exit (p, r)).circle) :
   BoundsIn U t.root.circle :=
   t.circle_root.symm ▸ t.base.cycle_boundsIn t.cont (t.maps.mono_right u)
     (fun _ h => ⟨r, t.circle_exit (⟨_, h⟩, r) ▸ g ⟨_, h⟩⟩)

lemma killsNearbyLoops (o : IsOpen U) (u : t.support ⊆ U)
   (g : ∀i : t.AxisIndex, BoundsIn U (t.exit i).circle) :
   KillsNearbyLoops U t.support := by
 apply t.base.killsNearbyLoops t.cont t.injectiveImmersion.inj (t.maps.mono_right u) o
 intro p i r
 rw[← t.circle_exit (⟨p, i⟩, r)];exact g _

lemma no_axes (e : t.base.patches=∅) : IsEmpty t.AxisIndex :=
 ⟨fun i => Set.notMem_empty _ (Set.mem_of_subset_of_mem (le_of_eq e) i.1.prop)⟩

lemma empty_levelTrace (e : t.base.patches=∅) (u : t.support ⊆ U) : BoundsIn U t.root.circle :=
 t.levelTrace_by .second u fun p => ((t.no_axes e).false (p, .second)).elim

end FramedSurface

namespace GropeStage
variable {m : StageKind} (r : GropeStage m) {p q : DiskPatch} {V : Set ComplexPlanePair}

abbrev FreeTip := {i : r.surface.AxisIndex // IsFreeTip m i.2}

def boundaryAt(i : r.FreeTip) : FramedLoop := r.surface.exit i.1

def support := r.surface.support ∪ r.capSupport

lemma surface_subset : r.surface.support ⊆ r.support := subset_union_left

lemma root_subset : r.surface.root.image ⊆ r.support := r.surface.root_subset.trans r.surface_subset

lemma offRoot_eq : r.offRoot = r.support\r.surface.root.image := by
   have d : Disjoint r.capSupport r.surface.support := by
     refine disjoint_left.mpr ?_
     rintro x ⟨u, p, y, h⟩
     exact disjoint_right.mp (r.disjoint_surface u p y) h
   rw[support, union_sdiff_distrib,
      sdiff_eq_left.mpr (d.mono_right r.surface.root_subset)]
   rfl

lemma offRoot_subset : r.offRoot ⊆ r.support := by rw [r.offRoot_eq];exact sdiff_subset

lemma support_eq_union : r.support = r.offRoot∪r.surface.root.image := by
   rw[r.offRoot_eq, sdiff_union_of_subset r.root_subset]

lemma exit_subset(i : r.surface.AxisIndex) : (r.surface.exit i).image ⊆ r.offRoot :=
  (r.surface.exit_subset _).trans r.surface_subset_offRoot

lemma tip_subset(i : r.FreeTip) : (r.boundaryAt i).image ⊆ r.offRoot := r.exit_subset i.1

lemma cap_root_subset (e : m=.capped) (i : p ∈ r.surface.base.patches) :
   (r.cap p).root.image ⊆ r.surface.offRoot := by
 rw[(show AgreesNearCircle (r.cap p).root.chart _ from r.root_agrees e ⟨_, i⟩).Z_eq]
 exact r.surface.exit_subset _

lemma cap_subset (e : m=.capped) (i : p ∈ r.surface.base.patches) :
    (r.cap p).support ⊆ r.offRoot := by
  rw[(r.cap p).support_eq_union]
  exact union_subset (r.cap_offRoot_subset e i)
    ((r.cap_root_subset e i).trans r.surface_subset_offRoot)

lemma meets_cap (e : m=.capped) (i : p ∈ r.surface.base.patches) :
  r.surface.support ∩ (r.cap p).support = (r.cap p).root.image := by
  apply Subset.antisymm _ (subset_inter ((r.cap_root_subset e i).trans sdiff_subset)
      (r.cap p).root_subset)
  rintro x ⟨y, z⟩
  by_contra d
  exact disjoint_left.mp (r.disjoint_surface e p i) y ⟨z, d⟩

lemma inter_caps_subset (e : m=.capped) (i : p ∈ r.surface.base.patches)
    (j : q ∈ r.surface.base.patches) (d : p ≠ q) :
  (r.cap p).support ∩ (r.cap q).support ⊆ r.surface.support := by
  rintro x ⟨y, z⟩
  by_contra n
  exact disjoint_left.mp (r.disjoint_caps e i j d)
    ⟨y, fun x => n (r.cap_root_subset e i x).1⟩ ⟨z, fun x => n (r.cap_root_subset e j x).1⟩

lemma support_of_capped (e : m=.capped) :
    r.support = r.surface.support ∪ ⋃p ∈ r.surface.base.patches, (r.cap p).support := by
 apply Subset.antisymm _ (union_subset r.surface_subset (iUnion₂_subset
      fun _ i => (r.cap_subset e i).trans r.offRoot_subset))
 rintro x (i|⟨_,p,j,w⟩)
 · exact Or.inl i
 exact Or.inr (mem_iUnion₂.mpr ⟨_, j, w.1⟩)

lemma support_of_plain(n : m≠.capped) : r.support = r.surface.support := by
  simp [support, capSupport, n]

lemma isCompact_support : IsCompact r.support := by
  by_cases e : m=.capped
  · rw[r.support_of_capped e]
    exact r.surface.isCompact_support.union (r.surface.base.finite.isCompact_biUnion fun p
        _ => (r.cap p).isCompact_support)
  rw[r.support_of_plain e]; exact r.surface.isCompact_support

lemma a_boundsIn (e : m=.capped) (p : r.surface.base.patches)
  (v : r.support ⊆ V) :
  BoundsIn V (r.surface.exit (p,.first)).circle:=
 (r.root_agrees e p).circle_eq ▸ FramedSurface.empty_levelTrace (r.empty_caps e p p.prop)
     (((r.cap_subset e p.prop).trans r.offRoot_subset).trans v)

lemma root_bounds_of_capped (e : m=.capped) (v : r.support ⊆ V) :
  BoundsIn V r.surface.root.circle :=
 r.surface.levelTrace_by .first (r.surface_subset.trans v) fun p=>r.a_boundsIn e p v

lemma root_bounds_of_tips
    (v : r.surface.support ⊆ V)(c : ∀i : r.FreeTip, BoundsIn V (r.boundaryAt i).circle) :
    BoundsIn V r.surface.root.circle :=
  r.surface.levelTrace_by .second v fun p => c ⟨(p, .second), Or.inr rfl⟩

lemma killsNearbyLoops (o : IsOpen V)
    (v : r.support ⊆ V)
    (g : ∀i : r.FreeTip, BoundsIn V (r.boundaryAt i).circle) :
   KillsNearbyLoops V r.support := by
 have h : KillsNearbyLoops V r.surface.support := by
   apply FramedSurface.killsNearbyLoops o (r.surface_subset.trans v)
   intro i
   by_cases d : IsFreeTip m i.2
   · exact g ⟨i, d⟩
   obtain ⟨p, u⟩ := i
   obtain ⟨e, rfl⟩ := fail_isFreeTip d
   exact r.a_boundsIn e p v

 by_cases e : m=.capped
 · rw[r.support_of_capped e]
   exact KillsNearbyLoops.many r.surface.isCompact_support r.surface.base.finite
     (fun p _ => (r.cap p).isCompact_support)
     (fun p i => by rw[r.meets_cap e i];exact FramedLoop.pre _)
     (fun _ i _ j => r.inter_caps_subset e i j)
     h (fun p i => FramedSurface.killsNearbyLoops o
       (((r.cap_subset e i).trans r.offRoot_subset).trans v)
       (fun k => ((FramedSurface.no_axes (r.empty_caps e p i)).false k).elim))
 rwa[r.support_of_plain e]

end GropeStage

end

end OAI.Geometry.DifferentialTopology.Surgery
