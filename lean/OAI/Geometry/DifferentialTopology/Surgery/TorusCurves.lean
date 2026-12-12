import OAI.Geometry.DifferentialTopology.Surgery.SurfaceCharts

/-!
Compare nested surface patches and describe the two coordinate circles and their collars in each
punctured torus.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable (T : PuncturedDisk) (a : DiskPatch→PuncturedDisk)

private def PuncturedDisk.nestedPatches := ⋃p ∈ T.patches, p.comp '' (a p).patches

private lemma PuncturedDisk.nested_subset {p q} (i : q ∈ (a p).patches) :
   (p.comp q).doubleDisk ⊆ p.openDisk := by
 rw[DiskPatch.doubleDisk_comp]
 exact image_mono ((a p).inside q i)

lemma DiskPatch.openDisk_subset_closedDisk (p : DiskPatch) : p.openDisk ⊆ p.closedDisk := by
 rw[DiskPatch.closedDisk_coreExterior]
 exact subset_union_left

def PuncturedDisk.assemble : PuncturedDisk where
   patches := T.nestedPatches a
   finite := T.finite.biUnion <| fun p _=> (a p).finite.image _
   disjoint := by
      intro u i v j n
      obtain ⟨p, w, q, m, rfl⟩ := mem_iUnion₂.mp i
      obtain ⟨r, t, s, d, rfl⟩ := mem_iUnion₂.mp j

      change Disjoint _ _
      by_cases k : p = r
      · subst r
        rw[DiskPatch.doubleDisk_comp, DiskPatch.doubleDisk_comp]
        exact Disjoint.image ((a p).disjoint m d (mt (congrArg _) n)) p.inj.injOn (subset_univ _)
          (subset_univ _)
      exact Disjoint.mono ((nested_subset a m).trans (p.openDisk_subset_closedDisk.trans
            p.closedDisk_doubleDisk))
          ((nested_subset a d).trans (r.openDisk_subset_closedDisk.trans r.closedDisk_doubleDisk))
          (T.disjoint w t k)
   inside := by
     intro x d
     obtain ⟨p, w, q, m, rfl⟩ := mem_iUnion₂.mp d
     exact (nested_subset a m).trans ((p.openDisk_subset_closedDisk.trans
           p.closedDisk_doubleDisk).trans (T.inside _ w))

variable {p q r : DiskPatch}

lemma PuncturedDisk.mem_assembled :
    r ∈ (T.assemble a).patches ↔ ∃p ∈ T.patches, ∃q ∈ (a p).patches, p.comp q = r := by
  simp [assemble, nestedPatches]

lemma PuncturedDisk.nested_mem (i : p ∈ T.patches) (j : q ∈ (a p).patches) :
    p.comp q ∈ (T.assemble a).patches :=
   (T.mem_assembled a).mpr ⟨_, i, _, j, rfl⟩

lemma PuncturedDisk.ClosedPlane_sub : T.closedPlane ⊆ (T.assemble a).closedPlane := by
 refine compl_subset_compl.mpr (iUnion₂_subset ?_)
 intro r k
 obtain ⟨p, i, q, m, rfl⟩ := (T.mem_assembled a).mp k
 exact (((p.comp q).openDisk_subset_closedDisk.trans (p.comp q).closedDisk_doubleDisk).trans
     (nested_subset a m)).trans
         (fun _ h => mem_iUnion₂.mpr ⟨_, i, h⟩)

lemma PuncturedDisk.nested_closedPlane_iff (i : p ∈ T.patches) {x : ℂ} (h : x ∈ closedUnitDisk) :
  p.chart x ∈ (T.assemble a).closedPlane ↔ x ∈ (a p).closedPlane := by
 rw[closedPlane, closedPlane, omitPatches_iff, omitPatches_iff]
 constructor
 · intro w q j n
   refine w _ (T.nested_mem a i j) ?_
   rw [show (p.comp q).inverse.chart (p.chart x) = q.inverse.chart x by apply (p.comp q).inj; simp]
   exact n
 intro w r j z
 obtain ⟨t, m, q, d, rfl⟩ := (T.mem_assembled a).mp j
 have y:=nested_subset a d (DiskPatch.mem_image.mpr <| ball_subset_closedBall.trans
       (closedBall_subset_closedBall one_le_two) z)
 obtain rfl := T.eq_of_mem_doubleDisk i m (p.closedDisk_doubleDisk (mem_image_of_mem _ h))
        (t.closedDisk_doubleDisk (t.openDisk_subset_closedDisk y))
 rw [show (p.comp q).inverse.chart (p.chart x) = q.inverse.chart x by apply (p.comp q).inj; simp] at z
 exact w _ d z

lemma PuncturedDisk.nested_assemble (i : p ∈ T.patches) : (a p).NestedPatches (T.assemble a) p where
 maps_patches _ := T.nested_mem a i
 maps_base _ w := (T.nested_closedPlane_iff a i w.1).mpr w.2

def PuncturedDisk.baseImage : Set (T.assemble a).Surface :=
  (T.assemble a).planarChart '' T.planarRegion

def PuncturedDisk.branchMap (p : DiskPatch) : (a p).Surface → (T.assemble a).Surface :=
  (a p).inclusion (T.assemble a) p

def PuncturedDisk.branchImage (p : DiskPatch) : Set (T.assemble a).Surface :=
  T.branchMap a p '' (a p).surfaceRegion

lemma PuncturedDisk.base_subset : T.planarRegion ⊆ (T.assemble a).planarRegion :=
  fun _ w => ⟨w.1, T.ClosedPlane_sub a w.2⟩

lemma PuncturedDisk.region_assemble :
    (T.assemble a).surfaceRegion = T.baseImage a ∪ ⋃p ∈ T.patches, T.branchImage a p := by
 apply Subset.antisymm
 · intro z i
   rcases (T.assemble a).mem_region.mp i with ⟨x,w,rfl⟩|⟨r,k,t,m,rfl⟩
   · by_cases h : x ∈ T.closedPlane
     · exact Or.inl ⟨_, ⟨w.1, h⟩, rfl⟩
     obtain ⟨p, j, y, n, rfl⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp h)
     have u := mem_closedUnitDisk.mpr (mem_ball_zero_iff.mp n).le
     have b : y ∈ (a p).planarRegion := ⟨u, (T.nested_closedPlane_iff a j u).mp w.2⟩

     exact Or.inr (mem_iUnion₂.mpr ⟨p, j, _, (a p).maps_planarRegion b,
           ((T.nested_assemble a j).near_planarChart b).eq_of_nhds⟩)
   obtain ⟨p, j, q, d, rfl⟩ := (T.mem_assembled a).mp k
   exact Or.inr (mem_iUnion₂.mpr ⟨p, j, _, (a p).collar_mem d _ m,
         (T.nested_assemble a j).agrees_on_torus d (puncturedTorus_sub m)⟩)
 refine union_subset (image_subset_iff.mpr fun _ i =>
      (T.assemble a).maps_planarRegion (T.base_subset a i)) (iUnion₂_subset fun p j => ?_ )
 exact image_subset_iff.mpr ((T.nested_assemble a j).maps (fun _ w => mem_closedUnitDisk.mpr
    (T.norm_lt_one j (p.closedDisk_doubleDisk ⟨_, w, rfl⟩)).le))

lemma PuncturedDisk.branch_overlap
  (i : p ∈ T.patches) {x : ℂ}
  (k : x ∈ (T.assemble a).closedPlane)
  {y} (w : y ∈ (a p).surfaceRegion)
  (e : (T.assemble a).planarChart x = T.branchMap a p y) :
    ∃u ∈ (a p).planarRegion, x = p.chart u ∧ (a p).planarChart u = y := by
 rcases (a p).mem_region.mp w with ⟨z,h,rfl⟩|⟨q,d,t,m,rfl⟩
 · exact ⟨_, h, (T.assemble a).regular_planarChart.inj ((T.assemble a).closedPlane_subset k)
       ((T.assemble a).closedPlane_subset ((T.nested_assemble a i).maps_base h))
       (e.trans ((T.nested_assemble a i).near_planarChart h).eq_of_nhds), rfl⟩
 obtain ⟨u, n, rfl, rfl⟩ := (T.assemble a).overlap_circle (T.nested_mem a i d) k m
     (e.trans ((T.nested_assemble a i).agrees_on_torus d (puncturedTorus_sub m)))
 exact ⟨_, (a p).patch_circle_mem d n, by rw[DiskPatch.comp_chart];rfl, (a p).agrees_on_circle d n⟩

lemma PuncturedDisk.overlap_base (i : p ∈ T.patches)
   {x : ℂ}(k : x ∈ T.planarRegion){y}(w : y ∈ (a p).surfaceRegion)
   (e : (T.assemble a).planarChart x = T.branchMap a p y) :
   ∃u ∈ unitCircleSet, x = p.chart u ∧ (a p).planarChart u = y := by
 obtain ⟨z, h, rfl, u⟩ := T.branch_overlap a i (T.ClosedPlane_sub a k.2) w e

 have r := mem_closedUnitDisk.mp h.1
 exact ⟨_, mem_unitCircleSet.mpr (r.antisymm ((T.near_patch_iff i (r.trans one_le_two)).mp k.2)),
     rfl, u⟩

lemma PuncturedDisk.nested_unique (i : p ∈ T.patches) (j : q ∈ T.patches) {s}
    (k : r ∈ (a p).patches)(h : s ∈ (a q).patches)
    (e : p.comp r = q.comp s) : p = q :=
 have w := (p.comp r).center_mem
 T.eq_of_mem_doubleDisk i j (p.closedDisk_doubleDisk (p.openDisk_subset_closedDisk
       (nested_subset a k w)))
    (q.closedDisk_doubleDisk (q.openDisk_subset_closedDisk (nested_subset a h (e ▸ w))))

private lemma PuncturedDisk.branch_unique (i : p ∈ T.patches) (j : q ∈ T.patches)
    {z}(m : z ∈ (a p).planarRegion) {y}(r : y ∈ (a q).surfaceRegion)
    (e : T.branchMap a p ((a p).planarChart z) = T.branchMap a q y) : p = q := by
 obtain ⟨w, t, h, _⟩ := T.branch_overlap a j ((T.nested_assemble a i).maps_base m) r
     (((T.nested_assemble a i).near_planarChart m).eq_of_nhds.symm.trans e)
 exact T.eq_of_mem_doubleDisk i j (p.closedDisk_doubleDisk ⟨_, m.1, rfl⟩)
   (q.closedDisk_doubleDisk ⟨_, t.1, h.symm⟩)

lemma PuncturedDisk.branchImage_pair : T.patches.PairwiseDisjoint (T.branchImage a) := by
 intro p i q j n;rw[Function.onFun, disjoint_left]
 rintro _ ⟨x, v, rfl⟩ ⟨y, w, e⟩
 apply n
 rcases (a p).mem_region.mp v with ⟨z,m,rfl⟩|⟨r,k,t,o,rfl⟩
 · exact T.branch_unique a i j m w e.symm
 rcases (a q).mem_region.mp w with ⟨z,m,rfl⟩|⟨s,h,u,g,rfl⟩
 · exact (T.branch_unique a j i m v e).symm

 dsimp only [branchMap] at e
 rw[(T.nested_assemble a i).agrees_on_torus k (puncturedTorus_sub o),
     (T.nested_assemble a j).agrees_on_torus h (puncturedTorus_sub g)] at e
 exact T.nested_unique a i j k h ((T.assemble a).torusChart_eq (T.nested_mem a i k)
            (T.nested_mem a j h) (puncturedTorus_sub o) (puncturedTorus_sub g) e.symm).1

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Move the disk patches simultaneously. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace PuncturedDisk

variable (C : PuncturedDisk) (z : DiskPatch)

def ContainsPatches := ∀p ∈ C.patches, p.doubleDisk ⊆ z.openDisk

lemma rescale_patches (h : C.ContainsPatches z) :
    ∃T : PuncturedDisk, z.comp '' T.patches = C.patches := by
 let T : PuncturedDisk := {
    patches := z.inverse.comp '' C.patches
    finite := C.finite.image _
    disjoint := by
       rintro _ ⟨p, i, rfl⟩ _ ⟨q, j, rfl⟩ n
       rw [Function.onFun, DiskPatch.doubleDisk_comp, DiskPatch.doubleDisk_comp]
       exact Disjoint.image (C.disjoint i j (mt (congrArg _) n))
           z.inverse.inj.injOn (subset_univ _) (subset_univ _)
    inside := by
       rintro _ ⟨p, i, rfl⟩
       rw[DiskPatch.doubleDisk_comp]
       exact image_subset_iff.mpr fun _ m => DiskPatch.mem_image.mp (h p i m)
 }
 refine ⟨T, ?_⟩
 change z.comp '' z.inverse.comp '' C.patches = _
 rw [←image_comp, show z.comp ∘ z.inverse.comp = id from funext (z.comp_inverse), image_id]

lemma isCompact_patchUnion : IsCompact (⋃p ∈ C.patches, p.doubleDisk) :=
  C.finite.isCompact_biUnion fun p _ => p.isCompact_doubleDisk

lemma containsPatches_near :
    ∀ᶠr : ℝ in 𝓝 1, 0 < r ∧ ∀h : 0 < r, C.ContainsPatches ⟨0, r, h⟩ := by
 filter_upwards [lt_mem_nhds (zero_lt_one' ℝ),
    _root_.OAI.Topology.Compactness.eventually_forall_of_prod_nhds C.isCompact_patchUnion
      (q := fun r : ℝ => fun x : ℂ => ‖x‖ < r)
      (y := 1) (fun _ k => (continuousAt_snd.norm.eventually_lt continuousAt_fst) (mem_ball_zero_iff.mp (iUnion₂_subset C.inside k)))] with r i j
 refine ⟨i, fun h p m x n => DiskPatch.mem_image.mpr (mem_ball_zero_iff.mpr ?_)⟩
 simp only [DiskPatch.inverse, DiskPatch.chart, smul_zero, zero_add, norm_smul,
     Real.norm_of_nonneg (inv_pos.mpr i).le]
 rw [inv_mul_lt_iff₀ i, mul_one]
 exact j x (mem_iUnion₂.mpr ⟨_, m, n⟩)

variable {C z}

lemma closedPlane_bij {T : PuncturedDisk} (b : z.comp '' T.patches = C.patches) {x : ℂ} :
    z.chart x ∈ C.closedPlane ↔ x ∈ T.closedPlane := by
  rw [C.mem_closedPlane, T.mem_closedPlane, ←b, forall_mem_image]
  have h (p) : (z.comp p).inverse.chart (z.chart x) = p.inverse.chart x := by
     apply (z.comp p).inj; simp
  simp_rw[h]

variable (C)

def regionOver (K : Set ℂ) : Set C.Surface := C.planarChart '' (K∩C.closedPlane) ∪ C.torusRegion

variable {C}

lemma inclusion_image {T : PuncturedDisk} (b : z.comp '' T.patches = C.patches) :
    T.inclusion C z '' T.surfaceRegion = C.regionOver z.closedDisk := by
 rw[(NestedPatches.of_bij b).support_eq, regionOver, torusRegion, ←b, biUnion_image]

 have h : z.chart '' T.planarRegion = z.closedDisk∩C.closedPlane := by
   ext; rw[DiskPatch.mem_image, mem_inter_iff, DiskPatch.closedDisk, DiskPatch.mem_image, planarRegion,
      mem_inter_iff, ←closedPlane_bij b, DiskPatch.chart_inverse]
 rw[h]

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! The two circles. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

inductive TorusAxis
| first -- Goes in first coordinate.
| second
deriving DecidableEq

instance : Fintype TorusAxis := ⟨{TorusAxis.first, TorusAxis.second}, by intro r; cases r <;> simp⟩

namespace TorusAxis
variable {u : TwoTorus} {v w : UnitCircle}

def permute (r:TorusAxis):TwoTorus→TwoTorus:=match r with
  | first=> id
  | second=> Prod.swap

@[simp] lemma permute_a: permute first=id:=rfl

@[simp] lemma permute_b : permute second = Prod.swap := rfl

lemma smoothInverseAt (r : TorusAxis) (u : TwoTorus) : SmoothInverseAt r.permute r.permute u := by
 cases r
 · exact SmoothInverseAt.id _
 exact ⟨⟨(SmoothAt.snd _).mk (.fst _), (SmoothAt.snd _).mk (.fst _),
       Eventually.of_forall fun _ => rfl⟩,
      Eventually.of_forall fun _ => rfl⟩

@[fun_prop] lemma smoothAt_permute (r : TorusAxis) (u : TwoTorus) : SmoothAt r.permute u :=
  (r.smoothInverseAt u).smoothAt

@[simp] lemma permute_permute (r : TorusAxis) (u : TwoTorus) : r.permute (r.permute u) = u :=
  (r.smoothInverseAt u).left_apply

lemma inj (r : TorusAxis) : Injective r.permute :=
  (show LeftInverse r.permute r.permute from r.permute_permute).injective

def loop (r : TorusAxis) (v : UnitCircle) : TwoTorus := r.permute (v, 1)

@[simp] lemma loop_a(v):first.loop v=(v,1):=rfl

@[simp] lemma loop_b(v) : second.loop v = (1, v) := rfl

lemma loop_injective(r : TorusAxis) : Injective r.loop := fun _ _ e => congrArg Prod.fst (r.inj e)

@[fun_prop] lemma smoothAt_loop(r : TorusAxis) (x) : SmoothAt r.loop x := by unfold loop; fun_prop

lemma injectiveImmersionOn_loop(r : TorusAxis) : InjectiveImmersionOn r.loop univ := by
 refine ⟨fun x _ => ImmersionAt.compWith (f := fun v : UnitCircle => (v, (1 : UnitCircle))) ?_
     ((r.smoothInverseAt (x, 1)).immersionAt),
      r.loop_injective.injOn⟩
 have h : SmoothLeftInverseAt (fun v : UnitCircle => (v, (1 : UnitCircle))) Prod.fst x :=
     ⟨(SmoothAt.id _).mk (SmoothAt.away ..), SmoothAt.fst _, Eventually.of_forall fun _ => rfl⟩
 exact h.immersionAt

lemma meets_at_endpoint {r s : TorusAxis} {x y} (n : r ≠ s) (e : r.loop x = s.loop y) :
    x = 1 ∧ y = 1 := by
 cases r <;> cases s <;> simp_all

end TorusAxis

def axes : Set TwoTorus:= {x|x.1=1 ∨ x.2=1}

lemma isCompact_axes : IsCompact axes :=
  ((isClosed_eq continuous_fst continuous_const).union
   (isClosed_eq continuous_snd continuous_const)).isCompact

lemma arc_axes (r : TorusAxis) (x) : r.loop x ∈ axes := by cases r<;>simp[axes]

lemma cut_avoids_axes {x} (m : ‖x‖ ≤ 2) : torusPatch x ∉ axes :=
  not_or.mpr (axes_avoid m)

lemma axes_sub : axes ⊆ PuncturedTorus := by
 rintro _ h ⟨x, p, rfl⟩
 exact cut_avoids_axes ((mem_ball_zero_iff.mp p).le.trans one_le_two) h

lemma mem_axes {x : TwoTorus} : x ∈ axes ↔ ∃r : TorusAxis, x ∈ range r.loop := by
 constructor
 · rcases x with ⟨_, _⟩
   rintro (h|h) <;>cases h
   · exact ⟨.second, _, rfl⟩
   exact ⟨.first,_,rfl⟩
 rintro ⟨_, _, rfl⟩;exact arc_axes ..

namespace PuncturedDisk
variable (C : PuncturedDisk) {x : Surface C} {p : DiskPatch} {z : ℂ} {t : TwoTorus}

def axisLoop (p : DiskPatch) (r : TorusAxis) : UnitCircle → C.Surface := C.torusChart p ∘ r.loop

def axes : Set C.Surface := ⋃p ∈ C.patches, C.torusChart p '' Surgery.axes

lemma axisLoop_injectiveImmersionOn {p} (i : p ∈ C.patches) (r) :
   InjectiveImmersionOn (C.axisLoop p r) univ :=
  (r.injectiveImmersionOn_loop).compWith (C.regular_torusChart i |>.toInjectiveImmersionOn)
     (fun _ _ => puncturedTorus_sub (axes_sub (arc_axes r _)))

lemma axisLoop_axes {p} (i : p ∈ C.patches) (r) (u) : C.axisLoop p r u ∈ C.axes :=
   mem_iUnion₂.mpr ⟨_, i, _, arc_axes _ u, rfl⟩

lemma axes_iff : x ∈ C.axes ↔ ∃p ∈ C.patches, ∃r, x ∈ range (C.axisLoop p r) := by
 refine ⟨?_, by rintro ⟨p, i, r, u, rfl⟩;exact C.axisLoop_axes i r u⟩
 intro d
 obtain ⟨p, i, t, k, rfl⟩ := mem_iUnion₂.mp d
 obtain ⟨r, u, rfl⟩ := mem_axes.mp k
 exact ⟨_, i, _, u, rfl⟩

lemma axes_in : C.axes ⊆ C.interior := iUnion₂_subset fun _ i => image_subset_iff.mpr
   (fun _ j => C.torusChart_in i (puncturedTorus_sub (axes_sub j)))

lemma isCompact_axes : IsCompact C.axes := C.finite.isCompact_biUnion (fun _ i =>
 Surgery.isCompact_axes.image_of_continuousOn ((C.regular_torusChart i).cont.mono (axes_sub.trans puncturedTorus_sub)))

lemma torusChart_axes (i : p ∈ C.patches) (k : t ∈ OpenPuncturedTorus) :
    C.torusChart p t ∈ C.axes ↔ t ∈ Surgery.axes := by
 refine ⟨fun a => ?_, fun m => mem_iUnion₂.mpr ⟨_, i, _, m, rfl⟩⟩
 obtain ⟨q, j, u, b, s⟩ := mem_iUnion₂.mp a
 rw [← (C.torusChart_eq j i (puncturedTorus_sub (axes_sub b)) k s).2];exact b

lemma planarChart_off (m : z ∈ C.openPlane) : C.planarChart z ∉ C.axes := by
 intro h
 obtain ⟨p, i, k, d, e⟩ := mem_iUnion₂.mp h
 obtain ⟨x, w, rfl, rfl⟩ := C.overlap_annulus i m (puncturedTorus_sub (axes_sub d)) e.symm
 exact cut_avoids_axes (openOverlapAnnulus_inversion w).2.le d

def regularInterior := C.interior \ C.axes

lemma planarChart_regularInterior (a : z ∈ C.openPlane) :
    C.planarChart z ∈ C.regularInterior ↔ ‖z‖ < 1 := by
  simp [regularInterior, C.planarChart_off a, C.planarChart_Interior a]

lemma torusChart_regularInterior (i : p ∈ C.patches) (k : t ∈ OpenPuncturedTorus) :
    C.torusChart p t ∈ C.regularInterior ↔ t ∉ Surgery.axes := by
 simp[regularInterior, C.torusChart_in i k, C.torusChart_axes i k]

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery
