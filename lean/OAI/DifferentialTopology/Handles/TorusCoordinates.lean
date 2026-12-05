module

public import OAI.DifferentialTopology.Handles.CornerTori

namespace OAI

@[expose] public section

/-! Tori on the punctured square. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- The open bidisk with both coordinate axes deleted. -/
def puncturedBidisk (r : ℝ) : Set complexTwoSpace := {x|‖x.1‖ ∈ Ioo 0 r ∧ ‖x.2‖ ∈ Ioo 0 r}

lemma puncturedBidisk_mono {r s : ℝ} (h : r ≤ s) : puncturedBidisk r ⊆ puncturedBidisk s :=
 fun _ m => ⟨Ioo_subset_Ioo_right h m.1, Ioo_subset_Ioo_right h m.2⟩
lemma puncturedBidisk_open (r) : IsOpen (puncturedBidisk r) :=
 (isOpen_Ioo.preimage continuous_fst.norm).inter (isOpen_Ioo.preimage continuous_snd.norm)

def antipode := circleParam (-(1/2))
def PositiveRays (z : complexTwoSpace) : Prop := radialDirection z.1 = 1 ∧ radialDirection z.2 = 1

namespace TorusSquare
def torusParam (r s : ℝ) (u : twoTorus) : complexTwoSpace :=
 (r • (antipode*u.1 : unitCircle).val, s • (antipode*u.2 : unitCircle).val)

def equalRadiusParam (r : ℝ) (u : coordinatePlane) : complexTwoSpace :=
    (r • (circleParam u.1).val, r • (circleParam u.2).val)
def torusMap (χ : ambientSelfMap) (r s : ℝ) := χ ∘ torusParam r s
def angularCoordinates (z : complexTwoSpace) : coordinatePlane :=
 (argumentLift (-(1/2)) (radialDirection z.1), argumentLift (-(1/2)) (radialDirection z.2))

lemma antipode_ne_one : antipode ≠ 1 :=
 fun e => by
   have := (circleParam_eq_of_close (show |-((1 : ℝ)/2)-0|<1 by norm_num)).mp (e.trans circleParam_zero.symm)
   norm_num at this

lemma angularCoordinates_eq_zero_iff (z) :
    angularCoordinates z = 0 ↔ PositiveRays z := by simp [PositiveRays, angularCoordinates,←argumentLift_num _]

variable {r s h : ℝ} {u : coordinatePlane} {χ : ambientSelfMap}
lemma antipode_mul_centeredCircle (t) : antipode * shiftedCircleParam t = circleParam t := by
 rw[antipode, shiftedCircleParam,←circleParam_add]; congr 1; ring

@[simp] lemma centeredTorusChart_torusMap :
    centeredTorusChart (torusMap χ r r) = χ ∘ equalRadiusParam r := by
 funext x; simp [centeredTorusChart, torusMap, equalRadiusParam, torusParam, antipode_mul_centeredCircle]
lemma torusCenter_eq : torusCenter (torusMap χ r r) = χ
    (equalRadiusParam r 0) := by simp [torusCenter]

@[fun_prop] lemma smoothAt_equalRadiusParam (r z) : SmoothAt (equalRadiusParam r) z := by
 have t (x) : SmoothAt (fun v => (circleParam v).val) x := (smoothAt_circleParam x).thenComp (SmoothAt.sphere_inclusion _)
 exact (SmoothAt.smul (SmoothAt.const ..) ((SmoothAt.fst _).thenComp (t _))).mk (SmoothAt.smul (SmoothAt.const ..) ((SmoothAt.snd _).thenComp (t _)))

lemma equalRadiusParam_radii (d : 0<r) (x) :
    ‖(equalRadiusParam r x).1‖= r ∧ ‖(equalRadiusParam r x).2‖= r := by
 simp only[equalRadiusParam, norm_smul, Real.norm_of_nonneg d.le]
 simp
lemma equalRadiusParam_puncturedBidisk (d : r ∈ Ioo 0 h) (x) :
    equalRadiusParam r x ∈ puncturedBidisk h := by
 simp only [puncturedBidisk, mem_ofPred_eq, (equalRadiusParam_radii d.1 x).1, (equalRadiusParam_radii d.1 x).2]; exact ⟨d, d⟩

lemma positiveRays_equalRadiusParam (d : 0<r) (x) : PositiveRays
    (equalRadiusParam r x) ↔ circleParam x.1 = 1 ∧ circleParam x.2 = 1 := by
 simp only[PositiveRays, equalRadiusParam, radialDirection_smul d, radialDirection_at]

lemma localDiffeoAt_angularCoordinates (d : 0<r) : LocalDiffeoAt
    (angularCoordinates ∘ equalRadiusParam r) 0 := by
 refine (LocalDiffeoAt.id (_ : coordinatePlane)).congrNear ?_
 have m : Ico (-(1/2 : ℝ)) (-(1/2)+1) ∈ 𝓝 0 := Ico_mem_nhds (by norm_num) (by norm_num)
 filter_upwards[continuous_fst.continuousAt.preimage_mem_nhds m,
    continuous_snd.continuousAt.preimage_mem_nhds m]
   with t x y
 change t.1 ∈ Ico (-(1/2 : ℝ)) (-(1/2)+1) at x; change t.2 ∈ Ico (-(1/2 : ℝ)) (-(1/2)+1) at y
 simp only[comp_apply, id_eq, angularCoordinates, equalRadiusParam, radialDirection_smul d, radialDirection_at, argumentLift_circleParam x, argumentLift_circleParam y]

lemma smoothAt_angularCoordinates (d : 0<r) : SmoothAt angularCoordinates (equalRadiusParam r 0) := by
 let z := equalRadiusParam r 0
 obtain ⟨x, y⟩ : PositiveRays z := (positiveRays_equalRadiusParam d 0).mpr (by simp)
 have m := smoothAt_argumentLift (show radialDirection z.1 ≠ circleParam (-(1/2)) from x ▸ antipode_ne_one.symm)
 have n := smoothAt_argumentLift (show radialDirection z.2 ≠ circleParam (-(1/2)) from y ▸ antipode_ne_one.symm)
 have a := (equalRadiusParam_radii d 0).1; have b := (equalRadiusParam_radii d 0).2
 have x : z.1 ≠ 0 := norm_ne_zero_iff.mp (a.trans_ne d.ne')
 have y : z.2 ≠ 0 := norm_ne_zero_iff.mp (b.trans_ne d.ne')
 change SmoothAt angularCoordinates z
 unfold angularCoordinates
 fun_prop (disch := assumption)

/-- The torus chart sends the positive radial segments into the specified part of the sheet. -/
structure TorusChart (V W R : Set complexTwoSpace) (χ : ambientSelfMap) (h : ℝ) : Prop where
 chart : DiffeoOn χ (puncturedBidisk h)
 mapsTo : MapsTo χ (puncturedBidisk h) V
 modelNear :∀ x ∈ puncturedBidisk h, χ x ∈ W ↔ PositiveRays x
 incidence :∀ x ∈ puncturedBidisk h, PositiveRays x → χ x ∈ R
 regularSheets : R ⊆ regularLocus W

variable {V W R : Set complexTwoSpace} (p : TorusChart V W R χ h) (d : r ∈ Ioo 0 h)

include p d
lemma torusCenter_mem : torusCenter (torusMap χ r r) ∈ R := by
 rw[torusCenter_eq]
 exact p.incidence _ (equalRadiusParam_puncturedBidisk d _) ((positiveRays_equalRadiusParam d.1 0).mpr (by simp))
lemma mapsTo_compl_of_ne_zero : MapsTo (χ ∘ equalRadiusParam r)
    (punctureOrigin centeredSquare) Wᶜ := by
 intro z m e
 have ⟨a, b⟩ := (positiveRays_equalRadiusParam d.1 z).mp ((p.modelNear _ (equalRadiusParam_puncturedBidisk d _)).mp e)
 exact m.2 <| Prod.ext (parameter_eq_zero m.1 a) (parameter_eq_zero (z := (z.2, z.1))
    ⟨m.1.2, m.1.1⟩ b)

omit p in lemma torusImage_subset_chartImage : torusImage (torusMap χ r r) ⊆ χ '' puncturedBidisk h := by
 rw[torusImage, centeredTorusChart_torusMap, image_comp]
 exact image_mono (image_subset_iff.mpr (fun _ _ => equalRadiusParam_puncturedBidisk d _))

lemma puncturedSquareData : PuncturedSquareData V W (torusMap χ r r) := by
 have s :∀ z, SmoothAt (χ ∘ equalRadiusParam r) z := fun _ =>
   (smoothAt_equalRadiusParam ..).thenComp (p.chart.localDiffeoAt _ (equalRadiusParam_puncturedBidisk d _)).smoothAt
 have m : angularCoordinates (equalRadiusParam r 0) = 0 := (angularCoordinates_eq_zero_iff _).mpr <| (positiveRays_equalRadiusParam d.1 _).mpr (by simp)
 refine ⟨(torusImage_subset_chartImage d).trans p.mapsTo.image_subset, centeredTorusChart_torusMap.symm ▸ fun _ _ => s _,?_, p.regularSheets (torusCenter_mem p d)⟩
 rw[torusCenter_eq, centeredTorusChart_torusMap]
 exact ⟨continuousOn_of_forall_continuousAt fun _ _ => (s _).continuousAt, rfl, mapsTo_compl_of_ne_zero p d, s _,
    TransverseSquare.exists_composition_chart (p.chart.localDiffeoAt _ (equalRadiusParam_puncturedBidisk d _))
       (((puncturedBidisk_open _).eventually_mem (equalRadiusParam_puncturedBidisk d _)).mono fun y t =>
          (p.modelNear _ t).trans (angularCoordinates_eq_zero_iff y).symm) (smoothAt_equalRadiusParam _ _) (smoothAt_angularCoordinates d.1)
       m (localDiffeoAt_angularCoordinates d.1)⟩
lemma disjoint_tori_of_distinct_radii
     (e : s ∈ Ioo 0 h)
     (m : r ≠ s) :
    Disjoint (torusImage (torusMap χ r r)) (torusImage (torusMap χ s s)) := by
 rw[torusImage, torusImage, centeredTorusChart_torusMap, centeredTorusChart_torusMap]
 refine disjoint_left.mpr ?_
 rintro _ ⟨z, _, rfl⟩ ⟨w, _, g⟩
 have a : equalRadiusParam s w = equalRadiusParam r z := p.chart.injOn (equalRadiusParam_puncturedBidisk e _) (equalRadiusParam_puncturedBidisk d _) g
 exact m ((equalRadiusParam_radii d.1 z).1.symm.trans (a ▸ (equalRadiusParam_radii e.1 w).1))

/-- A punctured shell with the positive rays removed. -/
def puncturedShell (h r : ℝ) : Set complexTwoSpace :=
    puncturedBidisk h ∩ {z|¬PositiveRays z ∧ (‖z.1‖ ≠‖z.2‖ ∨ ‖z.1‖= r)}
def shellImage (χ : ambientSelfMap) (h r : ℝ) : Set complexTwoSpace := χ '' puncturedShell h r

omit d
lemma shellImage_subset_complement : shellImage χ h r ⊆ V\W := by
 rintro _ ⟨z, m, rfl⟩
 exact ⟨p.mapsTo m.1, fun n => m.2.1 ((p.modelNear _ m.1).mp n)⟩

omit p in lemma shellImage_image : shellImage χ h r ⊆ χ '' puncturedBidisk h := image_mono inter_subset_left

lemma shellImage_disjoint_torus (e : s ∈ Ioo 0 h) (n : r ≠ s) : Disjoint (shellImage χ h r)
    (torusImage (torusMap χ s s)) := by
 rw[torusImage, centeredTorusChart_torusMap]
 apply disjoint_right.mpr
 rintro _ ⟨z, _, rfl⟩ ⟨w, ⟨m, l, o⟩, v⟩
 rw[p.chart.injOn m (equalRadiusParam_puncturedBidisk e z) v, (equalRadiusParam_radii e.1 z).1, (equalRadiusParam_radii e.1 z).2] at o
 exact n (Or.resolve_left o (not_not.mpr rfl)).symm

omit p
@[fun_prop] lemma continuous_torusParam {X : Type}[TopologicalSpace X]
   {f g : X → ℝ} {c : X → twoTorus}
   (u : Continuous f) (v : Continuous g) (w : Continuous c) :
      Continuous (fun x => torusParam (f x) (g x) (c x)) := by
 unfold torusParam; fun_prop
lemma torusParam_puncturedBidisk (a : r ∈ Ioo 0 h) (b : s ∈ Ioo 0 h) (x) :
 torusParam r s x ∈ puncturedBidisk h ∧ ‖(torusParam r s x).1‖= r ∧ ‖(torusParam r s x).2‖= s := by
 simp only[torusParam, puncturedBidisk, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg a.1.le, Real.norm_of_nonneg b.1.le]
 simp; exact ⟨a, b⟩

lemma coordinateCircle_avoids_positiveRays (a : r ∈ Ioo 0 h) (b : s ∈ Ioo 0 h) (i : TorusFactor) (v) :
    ¬PositiveRays (torusParam r s (i.coordinateCircle v)) := by
 cases i <;> simp only [torusParam, PositiveRays, radialDirection_smul a.1, radialDirection_smul b.1, radialDirection_at, TorusFactor.coordinateCircle_a, TorusFactor.coordinateCircle_b, mul_one, antipode_ne_one]
   <;> simp

include p d
lemma homotopy_in_shell (j : TorusFactor)
   {a b : ℝ} (i : a ∈ Ioo 0 h) (e : b ∈ Ioo 0 h) (u : a<b) :
   HomotopicOn (torusMap χ r r ∘ j.coordinateCircle) (torusMap χ a b ∘ j.coordinateCircle) univ (shellImage χ h r) := by
 let f : ℝ×unitCircle → complexTwoSpace := fun z => torusParam (r+z.1*(a-r)) (r+z.1*(b-r)) (j.coordinateCircle z.2)
 have c : Continuous f := by unfold f TorusFactor.coordinateCircle; cases j<;>simp only [TorusFactor.permute]; all_goals fun_prop

 have w : MapsTo f (timeInterval ×ˢ univ) (puncturedShell h r) := by
   intro x t
   have y := convex_Ioo 0 h (𝕜 := ℝ)
   have z : r+x.1*(a-r) ∈ Ioo 0 h := y.add_smul_sub_mem d i t.1
   have v : r+x.1*(b-r) ∈ Ioo 0 h := y.add_smul_sub_mem d e t.1
   exact ⟨(torusParam_puncturedBidisk z v _).1, coordinateCircle_avoids_positiveRays z v _ _, by

     unfold f
     rw [(torusParam_puncturedBidisk z v _).2.1, (torusParam_puncturedBidisk z v _).2.2]
     rcases (show 0 ≤ x.1 from t.1.1).eq_or_lt with h|h
     · right; rw[←h]; simp
     exact Or.inl (ne_of_lt (by nlinarith))⟩
 refine HomotopicOn.intro (χ ∘ f)
     (p.chart.cont.comp c.continuousOn (w.mono_right inter_subset_left))
     (mapsTo_image .. |>.comp w) ?_ ?_
 · simp [f, torusMap, comp_def]
 simp [f, torusMap, comp_def]

omit d
/--
A compact support for transport around the outer torus, disjoint from all sufficiently small
inner tori.
-/
lemma transport_on_outer_torus (q : InessentialIn V V) (g : LiftsMeridians (V\W) V) (a : 0<h) :
    ∃ K ⊆ V\W, IsCompact K ∧∀ r ∈ Ioo 0 h,∀ i : TorusFactor,
     TrivialBoundaryTransport (K ∪ shellImage χ h r) (torusMap χ r r ∘ i.coordinateCircle) := by
 have z : h/3 ∈ Ioo 0 h := ⟨by linarith, by linarith⟩
 have y r b i := homotopy_in_shell p (r := r) b i z (show h/2 ∈ Ioo 0 h from ⟨by linarith, by linarith⟩)
    (by linarith)
 have u (i : TorusFactor) : ContinuousInto (torusMap χ (h/3) (h/2) ∘ i.coordinateCircle) (V\W) :=
   ⟨continuousOn_univ.mp (y _ z i).swap.cont,
    fun t => shellImage_subset_complement p <| (y _ z i).swap.maps (mem_univ t)⟩
 choose K c m t using fun i => (g.transport _ (u i)
    ⟨(u i).mono sdiff_subset, q.trivialTransport ((u i).continuousInto_circlePath.mono sdiff_subset) (by simp [circlePath])⟩).exists_compact_support
 refine ⟨_, iUnion_subset m, isCompact_iUnion c, fun r e i =>
    TrivialBoundaryTransport.of_homotopic ((y _ e i).weaken Subset.rfl subset_union_right Subset.rfl)
    ((t i).mono ((subset_iUnion K i).trans subset_union_left))⟩

end TorusSquare
end DifferentialTopology.Handles

end

end

end OAI
