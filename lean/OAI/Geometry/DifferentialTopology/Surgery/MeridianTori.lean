import OAI.Geometry.DifferentialTopology.Surgery.GropeConstruction

/-!
Construct meridian tori at transverse corners and relate a filling of a grope root to a disk with
prescribed boundary framing.
-/

/-! Tori on the punctured square. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def puncturedBidisk(r:ℝ):Set ComplexPlanePair:= {x|‖x.1‖∈Ioo 0 r ∧ ‖x.2‖∈Ioo 0 r}

lemma puncturedBidisk_open(r) : IsOpen (puncturedBidisk r) :=
 (isOpen_Ioo.preimage continuous_fst.norm).inter (isOpen_Ioo.preimage continuous_snd.norm)

def oppositePoint := circleParam (-(1/2))

def positiveRays (z : ComplexPlanePair) : Prop := direction z.1 = 1 ∧ direction z.2 = 1

namespace MeridianTorus

def embeddedTorus(r s : ℝ) (u : TwoTorus) : ComplexPlanePair :=
 (r • (oppositePoint*u.1 : UnitCircle).val, s • (oppositePoint*u.2 : UnitCircle).val)

def param(r : ℝ) (u : RealPlane) : ComplexPlanePair :=
  (r•(circleParam u.1).val, r•(circleParam u.2).val)

def meridianTorus(χ : ChartMap) (r s : ℝ) := χ∘embeddedTorus r s

def angles(z : ComplexPlanePair) : RealPlane :=
 (angle (-(1/2)) (direction z.1), angle (-(1/2)) (direction z.2))

lemma south_diff : oppositePoint ≠ 1 :=
 fun e => by
   have := (circleParam_eq_of_close (show |-((1:ℝ)/2)-0|<1 by norm_num)).mp (e.trans circleParam_zero.symm)
   norm_num at this

lemma normal_eq_zero_iff(z) : angles z = 0 ↔ positiveRays z := by
  simp [positiveRays, angles, ←angle_eq_zero_iff _]

variable {r s h : ℝ} {u : RealPlane} {χ : ChartMap}

lemma halfTurn_shift(t) : oppositePoint * centeredCircleParam t = circleParam t := by
 rw[oppositePoint, centeredCircleParam, ←circleParam_add];congr 1;ring

@[simp] lemma torusChart_meridianTorus :
    torusChart (meridianTorus χ r r) = χ ∘ param r := by
 funext x; simp [torusChart, meridianTorus, param, embeddedTorus, halfTurn_shift]

lemma center_eq : torusCenter (meridianTorus χ r r) = χ (param r 0) := by simp [torusCenter]

@[fun_prop] lemma smoothAt_param(r z) : SmoothAt (param r) z := by
 have t(x) : SmoothAt (fun v => (circleParam v).val) x :=
   (smoothAt_circleParam x).compWith (SmoothAt.sphere_val _)
 exact (SmoothAt.smul (SmoothAt.away ..) ((SmoothAt.fst _).compWith (t _))).mk
   (SmoothAt.smul (SmoothAt.away ..) ((SmoothAt.snd _).compWith (t _)))

lemma param_radii(d : 0 < r) (x) : ‖(param r x).1‖ = r ∧ ‖(param r x).2‖ = r := by
 simp only[param, norm_smul, Real.norm_of_nonneg d.le]
 simp

lemma param_puncturedBidisk(d : r ∈ Ioo 0 h) (x) : param r x ∈ puncturedBidisk h := by
 simp only [puncturedBidisk, mem_ofPred_eq, (param_radii d.1 x).1, (param_radii d.1 x).2];exact ⟨d, d⟩

lemma positiveRays_param (d : 0 < r) (x) :
    positiveRays (param r x) ↔ circleParam x.1 = 1 ∧ circleParam x.2 = 1 := by
 simp only[positiveRays, param, direction_smul d, direction_at]

lemma regularAt_angles (d : 0 < r) : RegularAt (angles∘param r) 0 := by
 refine (RegularAt.id (_ : RealPlane)).congr ?_
 have m : Ico (-(1/2 : ℝ)) (-(1/2)+1)∈𝓝 0 := Ico_mem_nhds (by norm_num) (by norm_num)
 filter_upwards[continuous_fst.continuousAt.preimage_mem_nhds m,
    continuous_snd.continuousAt.preimage_mem_nhds m]
   with t x y
 change t.1 ∈ Ico (-(1/2 : ℝ)) (-(1/2)+1) at x; change t.2 ∈ Ico (-(1/2 : ℝ)) (-(1/2)+1) at y
 simp only[comp_apply, id_eq, angles, param, direction_smul d, direction_at, angle_circleParam x,
     angle_circleParam y]

lemma smoothAt_angles (d : 0 < r) : SmoothAt angles (param r 0) := by
 let z := param r 0
 obtain ⟨x, y⟩ : positiveRays z := (positiveRays_param d 0).mpr (by simp)
 have m := smoothAt_angle (show direction z.1 ≠ circleParam (-(1/2)) from x ▸ south_diff.symm)
 have n := smoothAt_angle (show direction z.2 ≠ circleParam (-(1/2)) from y ▸ south_diff.symm)
 have a := (param_radii d 0).1; have b := (param_radii d 0).2
 have x : z.1 ≠ 0 := norm_ne_zero_iff.mp (a.trans_ne d.ne')
 have y : z.2 ≠ 0 := norm_ne_zero_iff.mp (b.trans_ne d.ne')
 change SmoothAt angles z
 unfold angles
 fun_prop (disch := assumption)

/-- The positive half-sheets lie in the prescribed region. -/
structure MeridianChart(V W R : Set ComplexPlanePair) (χ : ChartMap) (h : ℝ) : Prop where
 regular : InjectiveRegularOn χ (puncturedBidisk h)
 mapsTo : MapsTo χ (puncturedBidisk h) V
 mem_iff : ∀x ∈ puncturedBidisk h, χ x ∈ W ↔ positiveRays x
 maps_axis : ∀x ∈ puncturedBidisk h, positiveRays x→χ x ∈ R
 subset_regular : R ⊆ regularSheetLocus W

variable {V W R : Set ComplexPlanePair} (p : MeridianChart V W R χ h) (d : r ∈ Ioo 0 h)

include p d
lemma center_mem : torusCenter (meridianTorus χ r r) ∈ R := by
 rw[center_eq]
 exact p.maps_axis _ (param_puncturedBidisk d _) ((positiveRays_param d.1 0).mpr (by simp))

lemma avoids_surface : MapsTo (χ∘param r) (puncturedPlane centeredSquare) Wᶜ := by
 intro z m e
 have ⟨a, b⟩ := (positiveRays_param d.1 z).mp ((p.mem_iff _ (param_puncturedBidisk d _)).mp e)
 exact m.2 <| Prod.ext (turn_eq_zero m.1 a) (turn_eq_zero (z:=(z.2,z.1))
    ⟨m.1.2, m.1.1⟩ b)

omit p in lemma torusImage_sub:torusImage (meridianTorus χ r r) ⊆ χ '' puncturedBidisk h:= by
 rw[torusImage, torusChart_meridianTorus, image_comp]
 exact image_mono (image_subset_iff.mpr (fun _ _ => param_puncturedBidisk d _))

lemma meridianDisks : TorusWitness V W (meridianTorus χ r r) := by
 have s : ∀z, SmoothAt (χ∘param r) z := fun _ =>
   (smoothAt_param ..).compWith (p.regular.regularAt _ (param_puncturedBidisk d _)).smoothAt
 have m: angles (param r 0)=0:= (normal_eq_zero_iff _).mpr <| (positiveRays_param d.1 _).mpr (by simp)
 refine ⟨(torusImage_sub d).trans p.mapsTo.image_subset, torusChart_meridianTorus.symm ▸ fun _
     _ => s _, ?_, p.subset_regular (center_mem p d)⟩
 rw[center_eq, torusChart_meridianTorus]
 exact ⟨continuousOn_of_forall_continuousAt fun _ _ => (s _).cont, rfl, avoids_surface p d, s _,
    PuncturedSquare.attachingMap_on (p.regular.regularAt _ (param_puncturedBidisk d _))
       (((puncturedBidisk_open _).eventually_mem (param_puncturedBidisk d _)).mono fun y t =>
          (p.mem_iff _ t).trans (normal_eq_zero_iff y).symm) (smoothAt_param _ _) (smoothAt_angles d.1)
       m (regularAt_angles d.1)⟩

lemma separated
     (e : s ∈ Ioo 0 h)
     (m : r ≠ s) :
    Disjoint (torusImage (meridianTorus χ r r)) (torusImage (meridianTorus χ s s)) := by
 rw[torusImage, torusImage, torusChart_meridianTorus, torusChart_meridianTorus]
 refine disjoint_left.mpr ?_
 rintro _ ⟨z, _, rfl⟩ ⟨w, _, g⟩
 have a : param s w = param r z :=
   p.regular.inj (param_puncturedBidisk e _) (param_puncturedBidisk d _) g
 exact m ((param_radii d.1 z).1.symm.trans (a ▸ (param_radii e.1 w).1))

def exterior(h r:ℝ):Set ComplexPlanePair:=puncturedBidisk h ∩ {z|¬positiveRays z ∧ (‖z.1‖≠‖z.2‖ ∨ ‖z.1‖=r)}

def exteriorImage(χ : ChartMap) (h r : ℝ) : Set ComplexPlanePair := χ '' exterior h r

omit d
lemma exteriorImage_sub : exteriorImage χ h r ⊆ V\W := by
 rintro _ ⟨z, m, rfl⟩
 exact ⟨p.mapsTo m.1, fun n => m.2.1 ((p.mem_iff _ m.1).mp n)⟩

omit p in lemma exteriorImage_image: exteriorImage χ h r ⊆ χ '' puncturedBidisk h:=image_mono inter_subset_left

lemma disjoint_torus(e : s ∈ Ioo 0 h) (n : r ≠ s) :
    Disjoint (exteriorImage χ h r) (torusImage (meridianTorus χ s s)) := by
 rw[torusImage, torusChart_meridianTorus]
 apply disjoint_right.mpr
 rintro _ ⟨z, _, rfl⟩ ⟨w, ⟨m, l, o⟩, v⟩
 rw[p.regular.inj m (param_puncturedBidisk e z) v, (param_radii e.1 z).1,
     (param_radii e.1 z).2] at o
 exact n (Or.resolve_left o (not_not.mpr rfl)).symm

omit p
@[fun_prop] lemma continuous_embeddedTorus {X : Type}[TopologicalSpace X]
   {f g : X→ℝ}{c : X→TwoTorus}
   (u : Continuous f)(v : Continuous g)(w : Continuous c) :
      Continuous (fun x => embeddedTorus (f x) (g x) (c x)) := by
 unfold embeddedTorus;fun_prop

lemma embeddedTorus_puncturedBidisk (a : r ∈ Ioo 0 h) (b : s ∈ Ioo 0 h) (x) :
 embeddedTorus r s x ∈ puncturedBidisk h ∧ ‖(embeddedTorus r s x).1‖ = r ∧
   ‖(embeddedTorus r s x).2‖ = s := by
 simp only[embeddedTorus, puncturedBidisk, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg a.1.le,
     Real.norm_of_nonneg b.1.le]
 simp;exact ⟨a, b⟩

lemma meridian_avoids_plane(a : r ∈ Ioo 0 h) (b : s ∈ Ioo 0 h) (i : TorusAxis) (v) :
    ¬positiveRays (embeddedTorus r s (i.loop v)) := by
 cases i <;> simp only [embeddedTorus, positiveRays, direction_smul a.1, direction_smul b.1, direction_at, TorusAxis.loop_a, TorusAxis.loop_b, mul_one, south_diff]
   <;> simp

include p d
lemma meridian_mapsTo (j : TorusAxis)
   {a b : ℝ}(i : a ∈ Ioo 0 h)(e : b ∈ Ioo 0 h)(u : a < b) :
   DifferentialTopology.HomotopicOn (meridianTorus χ r r ∘ j.loop) (meridianTorus χ a b ∘
       j.loop) univ (exteriorImage χ h r) := by
 let f : ℝ×UnitCircle→ComplexPlanePair :=
   fun z => embeddedTorus (r+z.1*(a-r)) (r+z.1*(b-r)) (j.loop z.2)
 have c:Continuous f:=by unfold f TorusAxis.loop;cases j<;>simp only [TorusAxis.permute]; all_goals fun_prop

 have w : MapsTo f (timeInterval×ˢuniv) (exterior h r) := by
   intro x t
   have y := convex_Ioo 0 h (𝕜 := ℝ)
   have z : r+x.1*(a-r) ∈ Ioo 0 h := y.add_smul_sub_mem d i t.1
   have v : r+x.1*(b-r) ∈ Ioo 0 h := y.add_smul_sub_mem d e t.1
   exact ⟨(embeddedTorus_puncturedBidisk z v _).1, meridian_avoids_plane z v _ _, by

     unfold f
     rw [(embeddedTorus_puncturedBidisk z v _).2.1, (embeddedTorus_puncturedBidisk z v _).2.2]
     rcases (show 0≤x.1 from t.1.1).eq_or_lt with h|h
     · right;rw[←h];simp
     exact Or.inl (ne_of_lt (by nlinarith))⟩
 refine HomotopicOn.intro (χ ∘ f)
     (p.regular.cont.comp c.continuousOn (w.mono_right inter_subset_left))
     (mapsTo_image .. |>.comp w) ?_ ?_
 · simp [f, meridianTorus, comp_def]
 simp [f, meridianTorus, comp_def]

omit d

lemma meridian_fillable (q : KillsLoops V V) (g : PreservesFillings (V\W) V) (a : 0 < h) :
    ∃K ⊆ V\W, IsCompact K ∧ ∀r ∈ Ioo 0 h, ∀i : TorusAxis,
     BoundsIn (K∪exteriorImage χ h r) (meridianTorus χ r r ∘ i.loop) := by
 have z : h/3 ∈ Ioo 0 h := ⟨by linarith, by linarith⟩
 have y r b i :=
   meridian_mapsTo p (r := r) b i z (show h/2 ∈ Ioo 0 h from ⟨by linarith, by linarith⟩)
    (by linarith)
 have u (i : TorusAxis) : ContinuousInto (meridianTorus χ (h/3) (h/2) ∘ i.loop) (V\W) :=
   ⟨continuousOn_univ.mp (y _ z i).swap.cont,
    fun t=>exteriorImage_sub p <| (y _ z i).swap.maps (mem_univ t)⟩
 choose K c m t using fun i => (g.lift _ (u i)
    ⟨(u i).mono sdiff_subset,q.trivialTransport ((u i).circleParam.mono sdiff_subset) (by simp [circleLoop])⟩).compact
 refine ⟨_, iUnion_subset m, isCompact_iUnion c, fun r e i =>
    BoundsIn.from ((y _ e i).weaken Subset.rfl subset_union_right Subset.rfl)
    ((t i).mono ((subset_iUnion K i).trans subset_union_left))⟩

end MeridianTorus

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Meridian charts at the corners. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {I : Type} {V W : Set ComplexPlanePair}

/-- The germs needed by `HasMeridianTori`. -/
structure CornerCharts {V : Set ComplexPlanePair} (a : I→ExteriorCollar V) (χ : I→ChartMap) :
    Prop where
 eventually_charts : ∀ᶠr in 𝓝[>] 0,
   ∀i, InjectiveRegularOn (χ i) (puncturedBidisk r) ∧
    ∀x ∈ puncturedBidisk r, χ i x ∈ V ∧
       (χ i x ∈ collarUnion a ↔ positiveRays x) ∧
       (positiveRays x→χ i x ∈ (a i).openCollar)
 eventually_disjoint : ∀ᶠr in 𝓝[>] 0, Pairwise (Disjoint on fun i => χ i '' puncturedBidisk r)
 avoids_compact : ∀K ⊆ V, IsCompact K→
    ∀ᶠr in 𝓝[>] 0, ∀i, Disjoint (χ i '' puncturedBidisk r) K

variable {a : I→ExteriorCollar V} {χ : I→ChartMap}
open MeridianTorus

namespace CornerCharts
variable (c : CornerCharts a χ)
include c
lemma exists_meridianCharts
   (e : collarUnion a ⊆ W)(l : ∃K ⊆ V, IsCompact K ∧ W ⊆ collarUnion a∪K)
   (b : ∀i, (a i).openCollar ⊆ regularSheetLocus W) :
    ∃h : ℝ, 0 < h ∧ Pairwise (Disjoint on fun i => χ i '' puncturedBidisk h) ∧
        ∀i, MeridianChart V W (a i).openCollar (χ i) h := by

 obtain ⟨K, u, k, m⟩ := l
 obtain ⟨h, v, d, q, s⟩ := (c.eventually_charts.and (c.eventually_disjoint.and
    ((c.avoids_compact K u k).and (self_mem_nhdsWithin (s := _) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)))).exists
 refine ⟨h, s, d, fun i =>
    ⟨(v i).1, fun _ z => ((v i).2 _ z).1,
     fun x t => Iff.trans ?_ ((v i).2 _ t).2.1,
     fun _ z => ((v i).2 _ z).2.2, b _⟩⟩
 exact ⟨fun y => Or.resolve_right (m y)
      (disjoint_left.mp (q i) <| mem_image_of_mem _ t),
    fun j => e j⟩

variable {J : Type}[Finite I][Finite J]

lemma exists_torusSystem (o : IsOpen V) (y : KillsLoops V V)
   (e : collarUnion a ⊆ W)(l : ∃K ⊆ V, IsCompact K ∧ W ⊆ collarUnion a∪K)
   (r : IsOpen (V\W))(z : PreservesFillings (V\W) V)
   (b : ∀i, (a i).openCollar ⊆ regularSheetLocus W)
   {L : Set ComplexPlanePair}(d : IsCompact L)(g : L ⊆ V)
   (m : J→I) :
    ∃D : J→TwoTorus→ComplexPlanePair, TorusSystem V W D ∧
       ∀j, torusCenter (D j) ∈ (a (m j)).openCollar ∧ Disjoint (torusImage (D j)) L := by
 obtain ⟨h, h0, f, s⟩ := c.exists_meridianCharts e l b

 choose K a' q t using fun i => meridian_fillable (s i) y z h0
 obtain ⟨u, x, (i : 0 < u), j⟩ :=
     ((c.avoids_compact _ (union_subset ((iUnion_subset a').trans sdiff_subset) g)
        ((isCompact_iUnion q).union d)).and
       ((show ∀ᶠr : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
       (Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds h0)))).exists
 obtain ⟨δ, n, v⟩ := choose_distinct_avoiding finite_univ (s := (univ : Set J))
   (fun _ _ => Ioo_infinite i) finite_empty
 have k j := (v j trivial).1
 have p j := Ioo_subset_Ioo_right (show u ≤ h from by linarith) (k j)
 let D(j : J) := meridianTorus (χ (m j)) (δ j) (δ j)
 have R(j) : torusImage (D j) ⊆ χ (m j) '' puncturedBidisk h := torusImage_sub (p j)
 have eD(j) : Disjoint (torusImage (D j)) ((⋃i, K i)∪L) := (x _).mono_left (torusImage_sub (k j))
 refine ⟨D, ⟨o, r, y, fun j => meridianDisks (s _) (p j), ?_, ?_⟩,
      fun j => ⟨center_mem (s _) (p j), (eD j).mono_right subset_union_right⟩⟩

 · intro p' q' w
   by_cases e : m p' = m q'
   · dsimp [onFun, D]
     rw[e];exact separated (s _) (p p') (p q') (mt (n trivial trivial) w)
   exact (f e).mono (R _) (R _)
 intro j i
 refine (t _ _ (p j) i).mono <| subset_sdiff.mpr ⟨union_subset (a' _) (exteriorImage_sub (s _)),
    disjoint_iUnion₂_right.mpr fun k (w : j ≠ k) => disjoint_union_left.mpr
      ⟨(eD k).symm.mono_left ((subset_iUnion K _).trans subset_union_left), ?_⟩⟩
 by_cases e : m j = m k
 · rw[e];exact disjoint_torus (s _) (p k) (mt (n trivial trivial) w)
 exact (f e).mono exteriorImage_image (R _)

lemma hasMeridianTori
     (o : IsOpen V)(y : KillsLoops V V)
     (a1 : Pairwise (Disjoint on fun i => (a i).collar)) : HasMeridianTori a :=
 ⟨o, y, a1, fun _ h w r u a _ b t _ _ => c.exists_torusSystem o y h w r u a b t⟩

end CornerCharts

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def Entrance (g : FramedLoop) (U : Set ComplexPlanePair) : Prop :=
 ∀z ∈ rootCircle, ∀ᶠx in 𝓝 z, g.chart x ∈ U ↔ ‖x.1‖ < 1

def GropeDiskEmbedding : Prop :=
 ∀x : Grope, x.Embedded→x.HasStages Grope.standardStages→
  ∀U : Set ComplexPlanePair, IsOpen U→Entrance x.root U→x.offRoot ⊆ U→
   ∃d : ComplexPlanePair ≃ₜ ComplexPlanePair, AgreesNearCircle d x.root.chart ∧
     MapsTo (coreDisk d) (ball 0 1) U

variable {V U : Set ComplexPlanePair}
namespace CollaredGrope

/-- Choose a neighborhood with the prescribed entrance at the root. -/
lemma exists_root_neighborhood {t : CollaredGrope V} (o : IsOpen U) (v : U ⊆ V)
    (a : t.grope.support ⊆ U) :
   ∃N ⊆ U\t.collar.collar, IsOpen N ∧ t.grope.offRoot ⊆ N ∧ Entrance t.grope.root N := by
 obtain ⟨H, h, c, p⟩ := t.grope.root.regular.exists_open_extension isCompact_rootCircle
 let R:Set ComplexPlanePair:={z|1≤‖z.1‖}
 obtain ⟨J, u, l, w⟩ := mem_nhdsSet_iff_exists.mp
   (mem_nhdsSet_iff_forall.mpr t.embedded.root_germ)
 obtain ⟨M, x, y, z, k⟩ := exists_open_between_and_isCompact_closure isCompact_rootCircle
   (u.inter h) (subset_inter l c)

 set F := t.grope.root.chart '' (closure M ∩ R)
 have m : IsClosed F :=
   ((k.inter_right (isClosed_le continuous_const continuous_fst.norm)).image_of_continuousOn
    (p.cont.mono (inter_subset_left.trans (z.trans inter_subset_right)))).isClosed
 refine ⟨_, sdiff_subset, (isOpen_diff_of_subset t.collar.isOpen_diff o v).sdiff m, ?_, ?_⟩
 · exact fun q g => ⟨⟨a g.1, (t.offRoot_subset g).2⟩, by
     rintro ⟨r, ⟨i, e⟩, f⟩
     apply g.2
     have b := (w (z i).1).mp (show _ ∈ t.grope.support from f.symm ▸ g.1)
     exact ⟨_, rootCircle_iff.mpr ⟨antisymm (mem_closedUnitDisk.mp (t.grope.rootDomain_sub b.1)) e, b.2⟩, f⟩⟩
 intro g i
 have b : t.grope.root.chart g ∈ U := a (t.grope.root_subset (mem_image_of_mem _ i))
 filter_upwards[x.eventually_mem (y i),
     (t.grope.root.regular.smoothAt _ i).cont.eventually <| o.eventually_mem b,
     (t.collar.agrees.congr t.root_agrees) g i]
   with q g m' n
 have f : t.grope.root.chart q ∈ F ↔ q ∈ R :=
    ⟨fun ⟨_, ⟨k, l⟩, r⟩ =>
        p.inj (z k).2 (z (subset_closure g)).2 r ▸ l,
     fun j => ⟨_, ⟨subset_closure g, j⟩, rfl⟩⟩
 simp only [Set.mem_sdiff, f, n, m', true_and, R, mem_ofPred_eq, not_le]

 exact ⟨And.right, fun h => ⟨fun w => h.not_ge w.1, h⟩⟩

end CollaredGrope

variable {I : Type}[Finite I]

lemma GropeFamily.Disjoint.exists_separated_neighborhoods {G : GropeFamily I V}
   (p : G.Disjoint)(o : IsOpen V) :
   ∃ N : I→Set ComplexPlanePair,
     Pairwise (_root_.Disjoint on N) ∧
      ∀i, IsOpen (N i) ∧ N i ⊆ V ∧ (G i).grope.support ⊆ N i ∧
        ∀j, i ≠ j→ _root_.Disjoint (N i) (G j).collar.collar := by
 obtain ⟨M, m, a⟩ :=
   Grope.disjoint_open_neighborhoods o (fun i => (G i).grope.isCompact_support.isClosed)
    (fun i => (G i).grope_subset.trans (G i).support_subset)
    (fun i j d => (p d).mono (G i).grope_subset (G j).grope_subset)
 let y i:= V ∩ ⋂j∈{j|i≠j},V\(G j).collar.collar
 refine ⟨fun i => M i ∩ y i,
   fun _ _ n => (a n).mono inter_subset_left inter_subset_left, fun i =>
    ⟨(m i).1.inter (o.inter <| isOpen_iInter_of_finite fun _=> isOpen_iInter_of_finite fun _=>
        (G _).collar.isOpen_diff), inter_subset_right.trans inter_subset_left,
     subset_inter (m i).2.1 (subset_inter ((m i).2.1.trans (m i).2.2)
       <|subset_iInter₂ fun j w=> subset_sdiff.mpr
          ⟨(m i).2.1.trans (m i).2.2, (p w).mono (G i).grope_subset (G j).collar_subset⟩), ?_⟩⟩

 exact fun j d => disjoint_left.mpr fun _ e => (mem_iInter₂.mp e.2.2 j d).2

variable {a : I→ExteriorCollar V}

theorem HasMeridianTori.fill
   (goal : GropeDiskEmbedding)
   (p : HasMeridianTori a) :
   ∃d : I→ ComplexPlanePair ≃ₜ ComplexPlanePair,
    (∀i, AgreesNearCircle (d i) (a i).root.chart ∧
       MapsTo (coreDisk (d i)) (ball 0 1) (V \ collarUnion a)) ∧
     Pairwise (Disjoint on fun i => coreDisk (d i) '' ball (0 : ℂ) 1) := by
 obtain ⟨G, s, w, h⟩ := p.exists_gropes Grope.standardStages
 obtain ⟨U, q, r⟩ := w.exists_separated_neighborhoods p.isOpen
 choose N e o u b using fun i =>
    CollaredGrope.exists_root_neighborhood (r i).1 (r i).2.1 (r i).2.2.1
 choose d t g using fun i =>
    goal _ (G i).embedded (h i) _ (o i) (b i) (u i)

 have l i : N i ⊆ U i := (e i).trans sdiff_subset
 refine ⟨d, fun i => ⟨(t i).chain (s i ▸ (G i).root_agrees), (g i).mono_right ?_⟩,
   fun i j n => (q n).mono ((g _).image_subset.trans (l i)) ((g _).image_subset.trans (l j))⟩
 apply subset_sdiff.mpr
 refine ⟨(l i).trans (r i).2.1, disjoint_iUnion_right.mpr fun j => ?_⟩
 rw [←s j]
 by_cases v : i = j
 · subst j;exact (subset_sdiff.mp (e i)).2
 exact ((r i).2.2.2 _ v).mono_left (l i)

end

end OAI.Geometry.DifferentialTopology.Surgery
