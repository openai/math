import OAI.Geometry.ExoticSphere.SeamTori
import OAI.Geometry.Skein.ChartIsotopy
import OAI.Geometry.Skein.RelativePhase

/-!
The framed tori incident to a seam or slot carry a phase defined in normal coordinates. Sliding the
tori in height identifies the stacks of seam factors and slot factors up to ambient isotopy.
-/

/-! Choose push-off inside the actual pipe interval. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open scoped ContDiff _root_.Topology _root_.Manifold Function Classical
open Skein Skein.SeparatingCut
open Function Set Filter Manifold.PartialDiffeomorph
open ExoticSphere Manifold.Gluing Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions CapGluing
open WesternCollar Cap
open Incidence
namespace SeamTori

abbrev CorridorEnd := AttachingRegions.Slot × Bool

namespace CorridorEnd

abbrev corridor (f : CorridorEnd) := f.1

abbrev isTarget (f : CorridorEnd) := f.2

abbrev source (i : AttachingRegions.Slot) : CorridorEnd := (i, false)

abbrev target (i : AttachingRegions.Slot) : CorridorEnd := (i, true)

def seam (f : CorridorEnd) := if f.isTarget then targetSeam f.corridor else sourceSeam f.corridor

def slot (f : CorridorEnd) := slotEquivCorridor.symm f.corridor

end CorridorEnd
open CorridorEnd

local notation "B'"=> (Manifold.Gluing.Band:Type)
inductive TorusFactor where
| seam (i : Seam)
| slot (i : Incidence.Slot)
namespace TorusFactor

def Incident : TorusFactor → CorridorEnd→ Prop | seam i,f=>f.seam=i | slot i,f=>f.slot=i

def ends (a : TorusFactor) := Finset.univ.filter (fun f => a.Incident f)

@[simp] lemma mem_ends (a : TorusFactor) (f) : f ∈ a.ends ↔ a.Incident f := by
  simp [TorusFactor.ends]

private def seamValue : TorusFactor → Seam→ℝ | seam i,j=> if i=j then -(1/2) else 1/2 | slot _,_=> -(1/2)

private def corridorValue : TorusFactor→AttachingRegions.Slot→ℝ→ℝ
 | seam i,t,s => if i=sourceSeam t then min (1/2) (1/2+s) else if i=targetSeam t then min (1/2) (1/2-s) else 1/2
 | slot i,t,s => if slotEquivCorridor i = t then 1/2 - |s| else -(1/2)

private lemma continuous_corridorValue (a : TorusFactor) (i) : Continuous (corridorValue a i) := by
 change Continuous (fun x => corridorValue a i x)
 cases a with
 | seam j => by_cases h:j = sourceSeam i <;> by_cases g:j=targetSeam i <;> simp only [corridorValue,h,g,sourceSeam_ne_targetSeam i|>.symm,↓reduceIte] <;> fun_prop
 | slot j => by_cases h:slotEquivCorridor j=i <;> simp only [corridorValue,h,↓reduceIte] <;> fun_prop

private abbrev Corridors := Cylinder.Space (tori AttachingRegions.Slot)

private def seamFunction (a : TorusFactor) : C(Unfilled.FilledSpace, ℝ) :=
  ⟨a.seamValue ∘ seamOfPoint, continuous_of_discreteTopology.comp continuous_seamOfPoint⟩

private def corridorFunction (a : TorusFactor) : C(Corridors, ℝ) := by
  refine ⟨fun p => a.corridorValue p.1.1 p.2.val, continuous_iff_continuousAt.mpr (fun x => ?_ )⟩
  apply (((continuous_corridorValue a x.1.1).comp (continuous_subtype_val.comp
          continuous_snd)).continuousAt (x := x)).congr
  filter_upwards [(continuous_fst (X := AttachingRegions.Slot)|>.comp continuous_fst|>.continuousAt
        (isOpen_discrete _|>.mem_nhds (mem_singleton x.1.1)))] with y k
  exact congrArg (fun i => a.corridorValue i y.2.val) k.symm

local notation "D"=> (WestCorner.split West.attachment)
set_option synthInstance.maxSize 8192
private lemma agree_on_rim (a : TorusFactor) x :
    a.seamFunction (body.collar.boundary x) = a.corridorFunction (corridors.collar.boundary x) := by
  have p := fun x y => PairedCylinder.left_collar gluing x y; have q := fun x y => PairedCylinder.right_collar gluing x y
  rcases gluing.covers x with ⟨⟨i,v⟩,rfl⟩|⟨⟨i,v⟩,rfl⟩|⟨x,rfl⟩
  · change a.seamValue (seamOfPoint (sourcePoint i v)) = a.corridorFunction (corridors.collar.map (gluing.left (i, v), 0)); erw[seamOfPoint_sourcePoint, p]; change _ = a.corridorValue i (ClosedBand.left 0).val
    rw [ClosedBand.left_val]; cases a <;> simp only [seamValue, corridorValue] <;> split_ifs <;> norm_num
  · change a.seamValue (seamOfPoint (targetPoint i v)) = a.corridorFunction (corridors.collar.map (gluing.right (i, v), 0)); erw [seamOfPoint_targetPoint, q]; change _ = a.corridorValue i (ClosedBand.right 0).val
    rw [ClosedBand.right_val]; cases a <;> simp only [seamValue, corridorValue] <;> split_ifs <;> norm_num; grind [sourceSeam_ne_targetSeam i]
  exact x.elim

variable (a : TorusFactor)

def definingFunction : C(WesternCollar.Boundary, ℝ) :=
  (D).pushout.lift a.seamFunction a.corridorFunction a.agree_on_rim

private lemma definingFunction_corridor (i z t) :
    a.definingFunction (SeamTori.corridor i (z, t)) = a.corridorValue i t.val :=
  (D).pushout.lift_right ..

private lemma definingFunction_front (i) :
    a.definingFunction (includeFront i) = a.seamValue (seamOfPoint i) :=
  (D).pushout.lift_left ..

def offset : Bool → B'
 | true => ⟨1/2,by constructor <;> norm_num⟩
 | false => ⟨-(1/2),by constructor <;> norm_num⟩

def endTorus (f : CorridorEnd) (z : Torus) :=
  SeamTori.corridor f.corridor (z, ClosedBand.into (offset f.isTarget))

private lemma offset_injective (i j : Bool) (p : (offset i).val=(offset j).val) : i=j := by cases i <;> cases j <;> first | rfl | norm_num [offset] at p

private lemma min_half_eq_zero (k : ℝ) : min (1/2) k = 0 ↔ k = 0 := by
 rw [min_def]; split_ifs <;> constructor <;> intro q <;> linarith

lemma zeroSet_definingFunction :
    a.definingFunction ⁻¹' {(0 : ℝ)} = ⋃ f ∈ a.ends, range (endTorus f) := by
  ext x; constructor
  · intro h; change a.definingFunction x=0 at h; rcases (D).pushout.onto x with ⟨i,rfl⟩|⟨⟨⟨i,z⟩,s⟩,rfl⟩
    · rw [definingFunction_front] at h; cases a with
      | seam j=> simp only [seamValue] at h; split at h<;> norm_num at h
      | slot j=> norm_num [seamValue] at h
    change a.definingFunction (SeamTori.corridor i (z, s)) = 0 at h; erw [definingFunction_corridor] at h
    apply mem_iUnion₂.mpr
    cases a with
    | seam j =>
        simp only [corridorValue] at h; split_ifs at h with t v
        · subst j; rw [min_half_eq_zero] at h; exact ⟨CorridorEnd.source i, (mem_ends _ _).2 rfl, z, congrArg (fun u => SeamTori.corridor i (z, u)) (Subtype.ext (by change -(1/2 : ℝ) = s.val; linarith))⟩
        · subst j; rw [min_half_eq_zero] at h; exact ⟨CorridorEnd.target i, (mem_ends _ _).2 rfl, z, congrArg (fun u => SeamTori.corridor i (z, u)) (Subtype.ext (sub_eq_zero.mp h))⟩
        norm_num at h
    | slot j =>
        simp only [corridorValue] at h; split_ifs at h with t; swap; norm_num at h
        rcases le_total 0 s.val with p|p
        · rw [abs_of_nonneg p] at h; exact ⟨CorridorEnd.target i, (mem_ends _ _).2 (t ▸ slotEquivCorridor.symm_apply_apply j), z, congrArg (fun u => SeamTori.corridor i (z, u)) (Subtype.ext (sub_eq_zero.mp h))⟩
        rw [abs_of_nonpos p] at h; exact ⟨CorridorEnd.source i, (mem_ends _ _).2 (t ▸ slotEquivCorridor.symm_apply_apply j), z, congrArg (fun u => SeamTori.corridor i (z, u)) (Subtype.ext (by change -(1/2 : ℝ) = s.val; linarith))⟩
  intro h; obtain ⟨⟨i, b⟩, p, z, rfl⟩ := mem_iUnion₂.mp h
  rw [mem_ends] at p; change a.definingFunction (SeamTori.corridor i _) = 0; rw [definingFunction_corridor]
  cases a with
  | seam j =>
      cases b
      · rw [← show sourceSeam i = j from p, corridorValue, ite_eq_left rfl, min_half_eq_zero]; change 1/2+(-(1/2 : ℝ)) = 0; ring
      rw [← show targetSeam i = j from p, corridorValue, ite_eq_right (sourceSeam_ne_targetSeam i|>.symm), ite_eq_left rfl, min_half_eq_zero]; change 1/2-(1/2 : ℝ) = 0; ring
  | slot j =>
      rw [← show slotEquivCorridor.symm i=j from p, corridorValue, ite_eq_left (slotEquivCorridor.apply_symm_apply i)]; cases b <;> norm_num [offset, ClosedBand.into,CorridorEnd.isTarget]

def signedDistance (f : CorridorEnd) (x : ℝ) := if f.isTarget then 1/2-x else 1/2+x

lemma definingFunction_near_end (f : CorridorEnd) (z : Torus) (p : f ∈ a.ends) (v : B')
    (d : if f.isTarget then 0 ≤ v.val else v.val ≤ 0) :
    a.definingFunction (SeamTori.corridor f.corridor (z, ClosedBand.into v)) =
      signedDistance f v.val := by
  obtain m := (mem_ends ..).1 p
  rw [definingFunction_corridor]; rcases f with ⟨i, b⟩
  cases a with
  | seam j =>
      cases b
      · rw [corridorValue, ite_eq_left (show j = sourceSeam (CorridorEnd.source i).corridor from (show sourceSeam i = j from m).symm)]; apply min_eq_right (by have h : v.val ≤ 0 := d; change 1/2 + v.val ≤ 1/2; linarith)
      rw [corridorValue, ← show targetSeam i = j from m, ite_eq_right (Ne.symm (sourceSeam_ne_targetSeam i)), ite_eq_left rfl]; exact min_eq_right (by have h : 0 ≤ v.val := d; change 1/2-v.val ≤ 1/2; linarith)
  | slot j =>
      rw [corridorValue, ← show slotEquivCorridor.symm i=j from m, ite_eq_left (slotEquivCorridor.apply_symm_apply i)]; cases b
      · change 1/2-|v.val|=1/2+v.val; rw [abs_of_nonpos (show v.val≤0 from d),sub_neg_eq_add]
      change 1/2-|v.val|=1/2-v.val; rw [abs_of_nonneg (show 0≤v.val from d)]

lemma endTorus_injective {f g : CorridorEnd} (z w : Torus) (i : endTorus f z = endTorus g w) :
    f = g ∧ z = w := by
  obtain ⟨a, b⟩ := corridor_injective i; obtain ⟨d, k⟩ := Prod.mk.inj b; exact ⟨Prod.ext a (offset_injective _ _ (congrArg Subtype.val (ClosedBand.isOpenEmbedding_into.injective k))), d⟩

end TorusFactor
end SeamTori

end

end OAI.Geometry.ExoticSphere

/-! ## Representation as an actual sheet -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped Function _root_.Topology _root_.Manifold ContDiff Classical
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph _root_.Manifold
open Skein Skein.SeparatingCut
open Skein.Isotopy Skein.Isotopy.ParallelTori
namespace SeamTori

variable {S : Ambient}

variable {a b : Boundary S}

def ofClosedSheet (e : a.link = S.nilLink) (w : b.link = S.nilLink) (v : a.time < b.time)
    (p : FramedSubmanifold AmbientSpace S.X 2) (k : IsCompact p.support) (h : p.support ⊆
        S.gap a.time b.time) : RelativeFilling a b :=
  let f {x : S.X} (d : x ∉ S.gap a.time b.time) : p.frame =ᶠ[𝓝 x] 0 :=
    (k.isClosed.isOpen_compl.eventually_mem (mt (fun i => h i) d)).mono fun y
      z => p.frame_zero_off_support y z
  ⟨[], p, {
     lt := v
     apart := List.Pairwise.nil
     fits:=by simp
     matchSlots:=by simp
     floor := fun x y => (by rw [face_empty _ e]; exact f (fun t => t.1.ne y.symm))
     ceiling := fun x y => (by rw[face_empty _ w]; exact f (fun t => t.2.ne y))
     bounded := k.inter_right (exterior_closed ..) }⟩

private lemma euler_torus {T : ParallelTori.TubeChart S.X} (p : FramedSlice T) (Q : GradingRule S) :
    Q.admissible p.sheet.support ∧ Q.surfaceInvariant p.sheet.support = 0 := by
  rw [p.support_eq_range]; apply Q.torus
  apply Topology.IsEmbedding.toHomeomorph
  exact (Continuous.isClosedEmbedding (f := p.param) (continuous_iff_continuousAt.mpr
        fun z => ((T.continuousAt (p.mem_source z)).comp (f := fun z => (z, p.center))
          (continuousAt_id.prodMk continuousAt_const))) (fun x y e => congrArg Prod.fst
        (T.injOn_source (p.mem_source x) (p.mem_source y) e))).isEmbedding

variable {I : Type} (c : I→ParallelTori.TubeChart S.X)

private theorem euler_union_tori (K : Finset I) (p : ∀ i, FramedSlice (c i))
    (d : ∀ i ∈ K, ∀ j ∈ K, i ≠ j→ Disjoint (p i).sheet.support (p j).sheet.support)
    (Q : GradingRule S) : Q.admissible (⋃i ∈ K, (p i).sheet.support) ∧ Q.surfaceInvariant
      (↥(⋃i ∈ K, (p i).sheet.support)) = 0 := by
  induction K using Finset.induction with
  | empty=> rw [show (⋃i∈(∅:Finset I),(p i).sheet.support)=∅ from by simp]; exact Q.void
  | insert i T a h=>
    rw [show (⋃j ∈ insert i T, (p j).sheet.support) = (p i).sheet.support ∪
        (⋃i ∈ T,
          (p i).sheet.support) from by simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]]
    let e := euler_torus (p i) Q; have ⟨v, t⟩ := h (fun i m j n => d i (Finset.mem_insert_of_mem m) j (Finset.mem_insert_of_mem n))
    have g := Q.union e.1 v (by
       apply cast ?_ (@LinkSet.void S)
       congr 1; symm; apply Disjoint.inter_eq; rw [Set.disjoint_left]
       intro x hx y; obtain ⟨j,k,g⟩:= mem_iUnion₂.mp y; exact Set.disjoint_left.mp (d i (by simp) j (Finset.mem_insert_of_mem k) (fun h=> a (h.symm ▸ k))) hx g)
    exact ⟨g.1, g.2.trans (by rw [e.2, t, zero_add])⟩

theorem degree_union_tori (K : Finset I) (p : ∀ i, FramedSlice (c i))
    (d : ∀ i ∈ K, ∀ j ∈ K, i ≠ j→ Disjoint (p i).sheet.support (p j).sheet.support)
    (R : RelativeFilling a b) (n : R.slots=[])
    (l : R.sheet.support=⋃i ∈ K, (p i).sheet.support) (e : R.sheet.support ⊆ S.gap a.time b.time)
      (Q : GradingRule S) : Q.deg R = 0 := by
  unfold GradingRule.deg GradingRule.shift; rw [show R.exteriorSurface = R.sheet.support from inter_eq_left.mpr (by rw[n, exterior, holes_nil, sdiff_empty]; exact e.trans S.gap_subset_slab), l, (euler_union_tori c K p d Q).2, n, List.map_nil, List.sum_nil, map_zero, zero_add]; rfl

open Manifold.SupportedIsotopy (axes)
open ExoticSphere Manifold.Gluing Lattice.AttachingRegions
open WesternCollar Cap
open ExoticSphere
variable (f : CorridorEnd) (q : ↥SeparatingCut.levels)

-- Reflection exactly changes the s-axis.
def reflectNormal : SeamTori.NormalPlane≃L[ℝ]NormalPlane :=
  axes.trans (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ
          (M := ℝ))).trans axes.symm)

lemma reflectNormal_apply (x : SeamTori.NormalPlane) :
    reflectNormal x = axes.symm (x 0, -x 1) := rfl

lemma reflectNormal_symm : reflectNormal.symm = reflectNormal := by
  ext z i; change (axes.symm (z 0, -z 1)) i = _; rw [reflectNormal_apply]

lemma det_reflectNormal_neg : reflectNormal.toContinuousLinearMap.det < 0 := by
  let f : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ))

  change (axes.symm.toContinuousLinearMap.comp (f.toContinuousLinearMap.comp
        axes.symm.symm.toContinuousLinearMap)).det < 0
  rw [Manifold.SupportedIsotopy.det_conj axes.symm (s := f.toContinuousLinearMap)]
  change (((ContinuousLinearMap.id ℝ ℝ).prodMap (-(ContinuousLinearMap.id ℝ ℝ))).det < (0 : ℝ))
  rw [Manifold.SupportedIsotopy.det_prod]
  change LinearMap.det (LinearMap.id : ℝ→ₗ[ℝ]ℝ)*LinearMap.det (-(LinearMap.id : ℝ→ₗ[ℝ]ℝ)) < _
  simp

def normalFrame : SeamTori.NormalPlane≃L[ℝ] NormalPlane :=
  if f.isTarget then reflectNormal else (ContinuousLinearEquiv.refl ℝ SeamTori.NormalPlane)

lemma normalFrame_symm : (normalFrame f).symm = normalFrame f := by
  unfold normalFrame; split; exact reflectNormal_symm; rfl

def position : NormalPlane := axes.symm (q.val, (TorusFactor.offset f.isTarget).val)

lemma position_mem_chartDomain : position f q ∈ chartDomain :=
  pair_mem_chartDomain.2 ⟨levels_subset_collarInterval q.prop, (TorusFactor.offset f.isTarget).2⟩

def framedTorus : FramedSlice (corridorChart f.corridor) :=
  ⟨position f q, normalFrame f, fun _ => ⟨trivial, position_mem_chartDomain f q⟩⟩

lemma framedTorus_apply (z : Torus) :
    (framedTorus f q).param z = collar (q.val, TorusFactor.endTorus f z) :=
  corridorChart_pair f.corridor (TorusFactor.offset f.isTarget) _ z

local instance : ChartedSpace (ℝ×Skein.Euclidean 3) (ℝ×WesternCollar.Boundary) := prodChartedSpace _ _ _ _
lemma disjoint_framedTori (P : CorridorEnd → ↥SeparatingCut.levels) :
    Pairwise (Disjoint on fun i => (framedTorus i (P i)).sheet.support) := by
  intro i j t; apply Set.disjoint_left.mpr; intro x hx y
  change x ∈ (framedTorus i (P i)).sheet.support at hx
  change x ∈ (framedTorus j (P j)).sheet.support at y
  obtain ⟨z, g⟩ := (framedTorus i (P i)).support_eq_range ▸ hx; obtain ⟨w, v⟩ := (framedTorus j (P j)).support_eq_range ▸ y
  rw [framedTorus_apply] at g v; exact t ((TorusFactor.endTorus_injective z w (congrArg Prod.snd (collar.injOn_source (levels_subset_collarInterval (P i).prop) (levels_subset_collarInterval (P j).prop) (g.trans v.symm)))).1)

lemma height_of_mem_framedTorus (x) (g : x ∈ (framedTorus f q).sheet.support) :
    height x = q.val := by
  obtain ⟨z, rfl⟩ := (framedTorus f q).support_eq_range ▸ g
  rw [framedTorus_apply]; exact height_parametrize _ (levels_subset_collarInterval q.2)

-- Frame union exact. all needed compare.
def torusUnion (A : Finset CorridorEnd) (P : CorridorEnd → ↥SeparatingCut.levels) :
    FramedSubmanifold AmbientSpace CappedManifold 2 :=
  .union (fun j : A => (framedTorus j.val (P j.val)).sheet)
    (fun j => (framedTorus j.val (P j.val)).isCompact_support.isClosed)
    (fun _ _ h => disjoint_framedTori P (Subtype.val_injective.ne h))

lemma support_torusUnion (A : Finset CorridorEnd) (P) :
    (torusUnion A P).support = ⋃ f ∈ A, (framedTorus f (P f)).sheet.support := by
  erw [torusUnion, FramedSubmanifold.union_support, iUnion_subtype]

lemma isCompact_support_torusUnion (A : Finset CorridorEnd) (P) :
    IsCompact (torusUnion A P).support := by
  erw [torusUnion, FramedSubmanifold.union_support]; exact isCompact_iUnion fun j => (framedTorus j.val _).isCompact_support

lemma frame_torusUnion (A : Finset CorridorEnd) (P) {f : CorridorEnd} (a : f ∈ A) {x}
    (e : x ∈ (framedTorus f (P f)).sheet.support) :
    (torusUnion A P).frame x = (framedTorus f (P f)).sheet.frame x := by
  unfold torusUnion; exact FramedSubmanifold.union_frame _ _ _ (i := (⟨f, a⟩ : A)) (show x ∈ (framedTorus f _).sheet.support from e)

lemma torusUnion_congr (A : Finset CorridorEnd) (P P') (p : ∀ f ∈ A, P f = P' f) :
    torusUnion A P = torusUnion A P' := by
  apply FramedSubmanifold.ext
  · rw [support_torusUnion, support_torusUnion]; refine iUnion₂_congr (fun i g => ?_ ); rw [p i g]
  intro x a; rw [support_torusUnion] at a; obtain ⟨f, k, r⟩ := mem_iUnion₂.mp a; rw [frame_torusUnion A _ k r, p f k]; exact (frame_torusUnion A P' k (p f k ▸ r)).symm

-- Stage notation caps.
variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H) (J : SeparatingCut.Band)
    (A : TorusFactor) (k : q.val ∈ Ioo J.lo J.hi)

include k
lemma support_torusUnion_subset : (torusUnion A.ends (fun _=>q)).support ⊆ (cut o e).gap J.lo J.hi := by rw [support_torusUnion]; rintro x h; obtain ⟨f,_,l⟩:= mem_iUnion₂.mp h; exact ((height_of_mem_framedTorus f q x l).symm ▸ k : WesternCollar.height x∈_)

-- Shape and degree of every insertion, incl unit.
variable {q J}

def unphasedFactor : RelativeFilling (J.early (cut o e)).face (J.late (cut o e)).face :=
  ofClosedSheet rfl rfl J.lt (torusUnion A.ends (fun _ => q)) (isCompact_support_torusUnion ..)
    (support_torusUnion_subset q o e J A k)

lemma degree_unphasedFactor (Q : GradingRule (cut o e)) : Q.deg (unphasedFactor o e A k) = 0 :=
  degree_union_tori (S := cut o e) (fun i : CorridorEnd => corridorChart i.corridor) A.ends
    (fun i => framedTorus i q) (fun _ _ _ _ w => disjoint_framedTori (fun _ => q) w) _ rfl
    (support_torusUnion A.ends (fun _ => q)) (support_torusUnion_subset q o e J A k) Q

end SeamTori

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped Function _root_.Topology _root_.Manifold ContDiff Classical
open Filter Function Set _root_.Topology _root_.Manifold Manifold.PartialDiffeomorph
open Skein Skein.SeparatingCut Skein.SeparatingCut.Phases
open Manifold.SupportedIsotopy (axes)
namespace SeamTori

open ExoticSphere Manifold.Gluing Lattice.AttachingRegions
open WesternCollar Cap
open Skein.Isotopy Skein.Isotopy.ParallelTori
local instance : ChartedSpace (ℝ×Skein.Euclidean 3) (ℝ×WesternCollar.Boundary) := prodChartedSpace _ _ _ _
open CorridorEnd
local notation "Y"=>WesternCollar.Boundary
local notation "H"=>height
local notation "Γ"=>collar
local notation "LL"=> (levels:Type)
local notation "BB"=>SeparatingCut.Band

namespace TorusFactor

abbrev sign (a : TorusFactor) : ℝ := match a with | seam _ => 1 | slot _ => -1

lemma sign_mul_self (a : TorusFactor) : sign a * sign a = 1 := by cases a <;> simp [sign]

variable (a : TorusFactor) {J : BB} {t : LL} (p : t.val ∈ Ioo J.lo J.hi)

def halfWidth (J : BB) (t : ℝ) := min (t-J.lo) (J.hi-t) / 2
local notation "R"=> halfWidth J t.val
include p
lemma halfWidth_pos : 0 < halfWidth J t.val :=
  div_pos (lt_min (sub_pos.mpr p.1) (sub_pos.mpr p.2)) (by norm_num)

private lemma mem_band_of_le_halfWidth (x : ℝ) (e : |x-t.val| ≤ R) : x ∈ Ioo J.lo J.hi := by
  rw [abs_le] at e; let r : ℝ := R
  have a : R ≤ (t.val-J.lo)/2 := by unfold halfWidth; gcongr; exact min_le_left ..
  have b : R ≤ (J.hi-t.val)/2 := by unfold halfWidth; gcongr; exact min_le_right ..
  obtain ⟨m, k⟩ := p; constructor<;>linarith [e.1, e.2]

omit p
def cutoff (r u v : ℝ) := fade (r/2) r |u| * fade (1/8) (1/4) (sign a*v)

private lemma cutoff_mem (r u v : ℝ) : a.cutoff r u v ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg fade.mem.1 fade.mem.1, (mul_le_of_le_one_left fade.mem.1 fade.mem.2).trans fade.mem.2⟩

def interpolateNormal (r u v : ℝ) : NormalPlane := let g := cutoff a r u v; axes.symm (g*u, g*v+(1-g)*sign a)

private lemma continuous_interpolateNormal (r : ℝ) :
    Continuous (uncurry (a.interpolateNormal r)) := by
  let g (x : ℝ × ℝ) := cutoff a r x.1 x.2
  have d : Continuous g :=
    ((fade.smooth ..).continuous.comp continuous_fst.abs).mul ((fade.smooth ..).continuous.comp
        (continuous_const.mul continuous_snd))
  exact axes.symm.continuous.comp ((d.mul continuous_fst).prodMk ((d.mul continuous_snd).add
        ((continuous_const.sub d).mul continuous_const)))

private def constantNormal := axes.symm (0, sign a)

private lemma interpolateNormal_eq_constant (r u v : ℝ) (h : 0<r) (e : r≤ |u| ∨ 1/4 ≤ sign a*v) : a.interpolateNormal r u v=a.constantNormal := by
  have l : cutoff a r u v=0 := by unfold cutoff; obtain e|e:=e; rw [fade.upper (by linarith : r/2<r) e,zero_mul]; rw [fade.upper (by norm_num : (1/8:ℝ)<1/4) e, mul_zero]
  unfold interpolateNormal; simp only [l, zero_mul, sub_zero, one_mul, zero_add]; rfl

private lemma interpolateNormal_eq_pair (r u v : ℝ) (h : 0<r) (p : |u|≤r/2) (e : sign a*v ≤ 1/8) : a.interpolateNormal r u v=axes.symm (u,v) := by
  have l : cutoff a r u v=1 := by rw [cutoff,fade.lower (by linarith : r/2<r) p,fade.lower (by norm_num : (1/8:ℝ)<1/4) e,one_mul]
  simp [interpolateNormal, l]

private theorem interpolateNormal_eq_zero (r u v : ℝ) (h : 0 < r) :
    a.interpolateNormal r u v = 0 ↔ u = 0 ∧ v = 0 := by
  have z (p q : ℝ) : axes.symm (p, q) = 0 ↔ p = 0 ∧ q = 0 :=
    (map_eq_zero_iff axes.symm axes.symm.injective).trans (Prod.mk.injEq .. |>.to_iff)
  constructor
  · intro e
    let g := cutoff a r u v; have ⟨L, U⟩ := a.cutoff_mem r u v
    have b := sign_mul_self a
    obtain ⟨W, E⟩ := (z (g*u) (g*v+(1-g)*sign a)).1 e
    rw [mul_eq_zero] at W; unfold g at *
    rcases W with W | W
    · rw [W, zero_mul, sub_zero, one_mul, zero_add] at E; rw [E, zero_mul] at b; linarith
    subst u
    refine ⟨rfl, ?_⟩
    by_contra i
    by_cases d : sign a*v ≤ 1/8
    · exact i (((z 0 v).1 ((a.interpolateNormal_eq_pair r 0 v h (by rw [abs_zero]; linarith) d).symm.trans e)).2)
    have f : 0 < sign a*v := by linarith
    have m : a.cutoff r 0 v ≠ 0 := fun h=> by rw [h,zero_mul,sub_zero,one_mul,zero_add] at E; rw [E,zero_mul] at b; linarith
    have F := mul_pos (show 0 < a.cutoff r 0 v from lt_of_le_of_ne L (Ne.symm m)) f

    nlinarith [F, congrArg (fun x : ℝ => sign a * x) E, congrArg (fun x : ℝ => (1-a.cutoff r 0 v)*x) b]
  rintro ⟨rfl, rfl⟩; rw [interpolateNormal_eq_pair a r 0 0 h (by rw [abs_zero]; linarith) (by rw [mul_zero]; norm_num)]; exact (z _ _).2 ⟨rfl, rfl⟩

private abbrev transverseCoordinate (y : CappedManifold) := a.definingFunction (((Γ).symm y).2)

def normalMap (J : BB) (t : LL) (x : CappedManifold) : NormalPlane :=
  a.interpolateNormal (halfWidth J t.val) ((H) x-t.val) (transverseCoordinate a x)
include p
set_option backward.isDefEq.respectTransparency false
omit p in
private lemma continuousAt_normalMap (x : CappedManifold) (h : x ∈ (Γ).target) :
    ContinuousAt (a.normalMap J t) x :=
  ((a.continuous_interpolateNormal (R)).continuousAt.comp (f := fun x => (H x - t.val,
          transverseCoordinate a x)) ((continuous_height.sub continuous_const).continuousAt.prodMk
        (a.definingFunction.continuous.continuousAt.comp (f := fun x => ((Γ).symm x).2)
          ((Γ).symm.continuousAt h).snd)))

private lemma eventually_normalMap_eq_constant (x : CappedManifold) (h : height x ∉ Ioo J.lo J.hi) :
    (a.normalMap J t)=ᶠ[𝓝 x] fun _ => a.constantNormal := by
  filter_upwards [(continuous_height.sub continuous_const).abs.continuousAt (x:=x)|>.eventually (lt_mem_nhds (show R < |H x-t.val| from lt_of_not_ge fun e=> h (mem_band_of_le_halfWidth p _ e)))] with y g
  exact a.interpolateNormal_eq_constant _ _ _ (halfWidth_pos p) (Or.inl g.le)

lemma continuous_normalMap : Continuous (a.normalMap J t) := by
 apply continuous_iff_continuousAt.mpr; intro x
 by_cases h : x ∈ (Γ).target; exact a.continuousAt_normalMap x h
 apply ContinuousAt.congr_of_eventuallyEq (f := fun _ => _) continuousAt_const; apply eventually_normalMap_eq_constant a p x
 exact fun i => h (levels_subset_collarInterval (J.levels (Ioo_subset_Icc_self i)))

-- Zero exactly sheet support via slice at t.
local notation "Q"=> torusUnion a.ends fun _=>t
lemma normalMap_eq_zero (x : CappedManifold) : normalMap a J t x = 0 ↔ x ∈ (Q).support := by
  constructor
  · intro h; obtain ⟨u, v⟩ := (a.interpolateNormal_eq_zero _ _ _ (halfWidth_pos p)).1 h
    have k := sub_eq_zero.mp u
    have c : x ∈ (Γ).target := (k.symm ▸ levels_subset_collarInterval t.prop : (H) x ∈ _)
    obtain ⟨f, e, z, g⟩ :=
      mem_iUnion₂.mp ((zeroSet_definingFunction a) ▸ (show ((Γ).symm x).2 ∈
            a.definingFunction ⁻¹' {(0 : ℝ)} from v))
    have b : t.val = ((Γ).symm x).1 := by
      let s := (Γ).symm x
      have m :=
        height_parametrize ((Γ).symm x) (show ((Γ).symm x).1 ∈ collarInterval from (Γ).mem_source c)
      rw [(show parametrize s = x from (Γ).apply_symm_apply c), k] at m; exact m
    rw [support_torusUnion]; apply mem_iUnion₂.mpr; exact ⟨f, e, (framedTorus f t).support_eq_range.symm ▸ (show x ∈ range (framedTorus f t).param from ⟨z, (framedTorus_apply ..).trans ((congrArg (fun y => Γ y) (Prod.ext b g)).trans ((Γ).apply_symm_apply c))⟩)⟩
  intro m; rw [support_torusUnion] at m; obtain ⟨f, k, e⟩ := mem_iUnion₂.mp m; obtain ⟨z, y⟩ := (framedTorus f t).support_eq_range ▸ (show x ∈ _ from (e : x ∈ (framedTorus f t).sheet.support))
  apply (a.interpolateNormal_eq_zero _ _ _ (halfWidth_pos p)).2; refine ⟨sub_eq_zero.mpr (height_of_mem_framedTorus f t _ e), ?_⟩
  unfold transverseCoordinate; rw [← y, framedTorus_apply, (Γ).symm_apply_apply (show (_, _) ∈ (Γ).source from levels_subset_collarInterval t.prop)]
  exact (show endTorus f z ∈ a.definingFunction ⁻¹'{(0 : ℝ)} from a.zeroSet_definingFunction ▸
      mem_iUnion₂.mpr ⟨f, k, mem_range_self z⟩)

private def centeredFrame (f : CorridorEnd) (t : LL) (x : SeamTori.NormalPlane) :=
  normalFrame f (x-position f t)

private def normalCoordinates (f : CorridorEnd) (t : LL) : CappedManifold→ NormalPlane :=
  centeredFrame f t ∘ Prod.snd ∘ (corridorChart f.corridor).symm

omit p in
private lemma centeredFrame_apply (f : CorridorEnd) (u : SeamTori.NormalPlane) :
    centeredFrame f t u = axes.symm (u 0-t.val, signedDistance f (u 1)) := by
  obtain ⟨i, b⟩ := f; cases b
  · apply axes.injective; change axes (u - position _ t) = _; rw [axes.apply_symm_apply, map_sub, position, axes.apply_symm_apply]; refine Prod.ext rfl ?_; change u 1 - (-(1/2 : ℝ)) = 1/2+u 1; ring
  rw [centeredFrame, normalFrame, ite_eq_left (by rfl), reflectNormal_apply]; apply congrArg axes.symm; simp only [PiLp.sub_apply, position, Manifold.SupportedIsotopy.axes_symm_zero, Manifold.SupportedIsotopy.axes_symm_one]; refine Prod.ext rfl ?_; change -(u 1-1/2) = 1/2-u 1; ring

set_option maxHeartbeats 400000 in
private lemma normalMap_germ (f : CorridorEnd) (i : f ∈ a.ends) (z : Torus) :
    a.normalMap J t =ᶠ[𝓝 ((framedTorus f t).param z)] normalCoordinates f t := by
  let q : TorusTube := (z, position f t); let c := corridorChart f.corridor
  have v : q ∈ c.source := (framedTorus f t).mem_source z
  let y := c q
  have m : ∀ᶠ x in 𝓝 q, normalMap a J t (c x) = normalCoordinates f t (c x) := by
    have funψ (x) (m : x ∈ c.source) :
        transverseCoordinate a (c x) = a.definingFunction (SeamTori.corridor f.corridor
            (x.1, ClosedBand.into (toOpenInterval (x.2 1)))) :=
      congrArg (fun y : ℝ×WesternCollar.Boundary => a.definingFunction y.2)
        ((Γ).symm_apply_apply (show _ ∈ (Γ).source from (mem_chartDomain _|>.1
              (show x.2 ∈ chartDomain from m.2)).1))
    let ψ (x : TorusTube) := signedDistance f (x.2 1)
    have l : Continuous ψ := by unfold ψ signedDistance; rcases f with ⟨i,b⟩; cases b <;> simp only [CorridorEnd.isTarget, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have k : ψ q=0 := by rcases f with ⟨iQ,bQ⟩; cases bQ <;> simp [ψ,signedDistance,q,position,CorridorEnd.isTarget,offset]
    let r := fun x:TorusTube=> |x.2 0 - t.val|
    have m : Continuous r := by unfold r; fun_prop
    have l' : r q=0 := by simp [r,q,position]
    have W : ContMDiffAt 𝓘(ℝ, TubeModel) (𝓡 4) ∞ c q := c.contMDiffAt v
    have Z : ∀ᶠ x : TorusTube in 𝓝 q, if f.isTarget then 0 ≤ x.2 1 else x.2 1 ≤ 0 := by
      have k : ContinuousAt (fun x : TorusTube=> x.2 1) q := by fun_prop
      simp_rw [q, position] at k ⊢; rcases f with ⟨iQ, bQ⟩; cases bQ
      · exact k.eventually (ge_mem_nhds
            (by norm_num [position, offset, CorridorEnd.isTarget] : (position (iQ, false) t) 1 < 0))
      exact k.eventually (le_mem_nhds
          (by norm_num [position, offset, CorridorEnd.isTarget] : 0 < (position (iQ, true) t) 1))
    filter_upwards [m.continuousAt.eventually (gt_mem_nhds (show r q < R/2 from by rw[l']; linarith [halfWidth_pos p])),
      (continuous_const.mul l).continuousAt.eventually (gt_mem_nhds (show sign a * ψ q < 1/8 from by rw[k,mul_zero]; norm_num)), c.open_source.mem_nhds v,Z] with x a' b e y
    have m := coe_toOpenInterval ((mem_chartDomain _|>.1 (show x.2 ∈ chartDomain from e.2)).2); rw [normalMap, height_corridorChart f.corridor x e, funψ x e, normalCoordinates, comp_apply, comp_apply, c.symm_apply_apply e, centeredFrame_apply, definingFunction_near_end .., m]
    · exact a.interpolateNormal_eq_pair (R) _ _ (halfWidth_pos p) a'.le b.le
    · exact i
    rw [m]; exact y
  filter_upwards [(c.symm.continuousAt (c.mem_target v)).eventually
      (show _ from c.symm_apply_apply v|>.symm ▸ m), c.open_target.mem_nhds (c.mem_target v)] with x
    p k
  change a.normalMap J t (c (c.symm x)) = normalCoordinates f t (c (c.symm x)) at p; rwa [c.apply_symm_apply k] at p

omit p in
private lemma deriv_chart_normal {X : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X]
    {c : ParallelTori.TubeChart X} (q : TorusTube) (x : X)
    (g : SeamTori.NormalPlane→SeamTori.NormalPlane) (u : x = c q) (v : q ∈ c.source)
    {f : AmbientSpace→L[ℝ] SeamTori.NormalPlane} {D : SeamTori.NormalPlane→L[ℝ]
        SeamTori.NormalPlane} (d : HasFDerivAt g D q.2)
    (h : ContMDiffAt (𝓡 4) (𝓡 2) ∞ (g ∘ Prod.snd ∘ c.symm) x) (p : ∀ w : TubeModel,
        f (c.tangent q w) = D w.2) : mfderiv (𝓡 4) (𝓡 2) (g ∘ Prod.snd ∘ c.symm) x = f := by
  subst x; ext z : 1; obtain ⟨z, rfl⟩ := (c.tangentIso v).surjective z; rw [tangentIso_apply]
  have e : (g ∘ Prod.snd ∘ c.symm) ∘ c =ᶠ[𝓝 q] g ∘ Prod.snd :=
    (c.symm_comp_eventuallyEq_id v).mono fun y l => congrArg (g ∘ Prod.snd) l
  have k := e.mfderiv_eq (I := 𝓘(ℝ, TubeModel)) (I' := 𝓡 2)
  rw [mfderiv_comp _ (h.mdifferentiableAt (by simp)) (c.mdifferentiableAt (by simp) v),
      mfderiv_comp q d.differentiableAt.mdifferentiableAt
      (ParallelTori.projection_sm.mdifferentiable (by simp) _), ParallelTori.projection_tangent,
      mfderiv_eq_fderiv, d.fderiv] at k
  exact (DFunLike.congr_fun k z).trans (p z).symm

set_option maxHeartbeats 300000 in
private lemma normal_normalMap (x : CappedManifold) (h : x ∈ (Q).support) :
    Normal (Q) x (a.normalMap J t) := by
  obtain ⟨f, w, l⟩ := mem_iUnion₂.mp ((support_torusUnion a.ends (fun _ => t)) ▸ h)
  obtain ⟨z, rfl⟩ :=
    (framedTorus f t).support_eq_range ▸ (show x ∈ (framedTorus f t).sheet.support from l)
  let g := a.normalMap_germ p f w z; let q := (z, position f t); let c := corridorChart f.corridor; let x := c q
  have v : q ∈ c.source := (framedTorus f t).mem_source z
  have Yl : ContMDiffAt (𝓡 4) (𝓡 2) ∞ (normalCoordinates f t) x := ((normalFrame f).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp x <|
      ParallelTori.projection_sm.contMDiffAt.comp _ (c.symm.contMDiffAt (c.mem_target v))
  refine ⟨Yl.congr_of_eventuallyEq g, ?_, Eventually.of_forall fun _ => (a.normalMap_eq_zero p
        _|>.2)⟩
  refine g.mfderiv_eq.trans (Eq.trans ?_ (frame_torusUnion a.ends (fun _ => t) w
        (show x ∈ (framedTorus f t).sheet.support from l)).symm)
  refine deriv_chart_normal (c := c) q x (centeredFrame f t) rfl v
    (((normalFrame f).hasFDerivAt.comp q.2 ((hasFDerivAt_id q.2).sub_const _)) :
      HasFDerivAt (centeredFrame f t) (normalFrame f).toContinuousLinearMap q.2) ?_ ?_
  · exact Yl
  · intro v; exact ((framedTorus f t).frame_apply z v).trans (congrArg (fun q : SeamTori.NormalPlane≃L[ℝ]SeamTori.NormalPlane => q v.2) (normalFrame_symm f))

-- Actual phase, values in collar away from corners.
def phase (a : TorusFactor) (J : BB) (t : LL) : CappedManifold→Circle :=
  fun x => unitDirection (a.normalMap J t x)/ unitDirection a.constantNormal

lemma eventually_phase_eq_one {x : CappedManifold} (h : (H) x ∉ Ioo J.lo J.hi) :
    (a.phase J t)=ᶠ[𝓝 x] fun _ => 1 :=
  (a.eventually_normalMap_eq_constant p x h).mono fun _ e => (congrArg
      (fun y => unitDirection y / unitDirection a.constantNormal) e).trans (div_self' _)

lemma phase_eq_one (x : ℝ) (y : WesternCollar.Boundary) (w : x ∈ collarInterval)
    (g : 1/4 ≤ sign a*a.definingFunction y) :
    phase a J t (collar (x, y)) = 1 := by
  unfold phase normalMap transverseCoordinate
  rw [(Γ).symm_apply_apply (show (x, y) ∈ (Γ).source from w), interpolateNormal_eq_constant _ _ _ _
      (halfWidth_pos p) (Or.inr g), div_self']

lemma phaseOn : PhaseOn (Q) univ (a.phase J t) := by
  intro x _; by_cases h : x ∈ (Q).support
  · refine PhaseAt.carried h (a.normal_normalMap p x h) ?_
    rw [show _ / (unitDirection ∘ _) = _ from (show a.phase J t / (unitDirection ∘
            normalMap a J t) = fun _ => 1 / unitDirection a.constantNormal from funext
          fun y => by simp [comp_apply, phase])]
    exact continuousWithinAt_const
  exact .bare h (((contAt_unitDirection (mt (a.normalMap_eq_zero p x|>.1) h)).comp
        (a.continuous_normalMap p|>.continuousAt)).div' continuousAt_const|>.continuousWithinAt)

variable {H₀ : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (i : Reparametrization.PreservesIdentity H₀)

def filling : PhasedFilling (J.α (cut o i)) (J.β (cut o i)) :=
  ⟨unphasedFactor o i a p, a.phase J t, (a.phaseOn p).mono (subset_univ _),
      fun x y => a.eventually_phase_eq_one p (x := x) (fun h => h.1.ne y.symm),
      fun x y => a.eventually_phase_eq_one p (x := x) (fun h => h.2.ne y)⟩

lemma degree_filling (Q₀ : GradingRule (cut o i)) : Q₀.deg (a.filling p o i).rep = 0 :=
  degree_unphasedFactor o i a p Q₀

end TorusFactor
end SeamTori

end

end OAI.Geometry.ExoticSphere

/-! ## Stacked cylinders -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open scoped Function _root_.Topology _root_.Manifold ContDiff Classical
open Skein Skein.SeparatingCut
open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
namespace SeamTori

section comp
variable {S : Ambient} {a b c : Boundary S} (F : RelativeFilling b c) (G : RelativeFilling a b)

lemma support_glue (p : F.sheet.support ⊆ S.gap b.time c.time) (q : G.sheet.support ⊆
      S.gap a.time b.time) :
    (F.glue G).sheet.support = F.sheet.support∪G.sheet.support := by
  ext x; constructor
  · intro h; rw [← FramedSubmanifold.frame_ne] at h
    rcases le_total b.time (S.height x) with v|v
    · exact Or.inl (F.frame_ne.mp ((F.glue_left G v).symm ▸ (show (F.glue G).frame x ≠ 0 from h)))
    exact Or.inr (G.frame_ne.mp ((F.glue_right G v).symm ▸ (show (F.glue G).frame x ≠ 0 from h)))
  rintro (h|h); exact (F.glue G).frame_ne.mp ((F.glue_left G (p h).1.le).symm ▸ F.frame_ne.mpr h)
  exact (F.glue G).frame_ne.mp ((F.glue_right G (q h).2.le).symm ▸ G.frame_ne.mpr h)
-- Blank mark matches.
abbrev BandFilling (S : Ambient) (J : Band) := PhasedFilling (J.α S) (J.β S)

end comp
namespace BandMidpoint

variable (J : Band)

def middle := (J.lo+J.hi)/2

lemma middle_mem : middle J ∈ Ioo J.lo J.hi := by unfold middle; constructor<;> linarith [J.lt]

lemma interval_subset {J' : Band} (u : J.lo ≤ J'.lo) (v : J'.hi ≤ J.hi) :
    Ioo J'.lo J'.hi ⊆ Ioo J.lo J.hi :=
  Ioo_subset_Ioo u v

def lower : Band :=
  ⟨J.lo, middle J, (middle_mem J).1, (Icc_subset_Icc_right (middle_mem J).2.le).trans J.levels⟩

def upper : Band :=
  ⟨middle J, J.hi, (middle_mem J).2, (Icc_subset_Icc_left (middle_mem J).1.le).trans J.levels⟩

def level : ↥levels := ⟨middle J, J.levels (Ioo_subset_Icc_self (middle_mem J))⟩

lemma level_mem : (level J).val ∈ Ioo J.lo J.hi := middle_mem J

end BandMidpoint
namespace TorusFactor
open OAI.Algebra.BigradedComplex Incidence

open Cap
open WesternCollar
open ExoticSphere (CappedManifold)
open BandMidpoint Skein.Isotopy Skein.Isotopy.ParallelTori
local notation "BB" => SeparatingCut.Band
local notation "U"=> Reparametrization.PreservesIdentity
local notation "CT"=> CappedManifold
local notation "ll"=> (SeparatingCut.levels:Type)

variable {H : BallOperations} {o : Manifold.ChartOrientation AmbientSpace CT} {i : U H}
local notation "S"=>cut o i

structure PhaseChoices {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CT)
    (i : U H) where
  filling (a : TorusFactor)(J : BB) : BandFilling (cut o i) J
  underlying_eq (a J) : (filling a J).rep = unphasedFactor o i a (level_mem J)

def canonicalPhases (o : Manifold.ChartOrientation AmbientSpace CT) (i : U H) : PhaseChoices o i :=
  ⟨fun a J => a.filling (level_mem J) o i, fun _ _ => rfl⟩

variable (T : PhaseChoices o i)

def stack (J : BB) : List TorusFactor → BandFilling S J
  | []=> J.betweenVacuum S
  | a::l=> (T.filling a (upper J)).glue (stack (lower J) l)

def incidentEnds : List TorusFactor → Finset CorridorEnd | []=>∅ | a::l=> a.ends ∪ incidentEnds l

def stackHeights (J : BB) : List TorusFactor→CorridorEnd →ll
  | []=> fun _=>level J
  | a::l=>fun i=>if i∈a.ends then level (upper J) else stackHeights (lower J) l i

lemma stackHeights_mem (J : BB)(L : List TorusFactor) (g : CorridorEnd) : (stackHeights J L g).val∈ Ioo J.lo J.hi := by induction L generalizing J with
  | nil=> exact middle_mem J
  | cons a l h=> simp only [stackHeights]; split; exact interval_subset J (middle_mem J).1.le (le_refl _) (J':=upper J) (middle_mem (upper J)); exact interval_subset (J':=lower J) J le_rfl (middle_mem J).2.le (h _)

lemma stack_slots (J : BB) (l : List TorusFactor) : (stack T J l).rep.slots=[] := by induction l generalizing J with
  | nil=>rfl
  | cons a l h=> erw [stack,PhasedFilling.glue_rep,RelativeFilling.glue_slots,T.underlying_eq,h]; rfl

lemma support_stack_subset (J : BB) (L : List TorusFactor) :
    (torusUnion (incidentEnds L) (stackHeights J L)).support ⊆ (S).gap J.lo J.hi := by
  rw [support_torusUnion]; intro x hx; obtain ⟨p, _, w⟩ := mem_iUnion₂.mp hx
  have v := stackHeights_mem J L p
  rw [← height_of_mem_framedTorus p _ x w] at v; exact v

private lemma disjoint_incidentEnds (u : TorusFactor) {l}
    (h : (u::l).Pairwise (fun u v => Disjoint u.ends v.ends)) :
    Disjoint u.ends (incidentEnds l) := by
  induction l with
  | nil=> exact Finset.disjoint_empty_right u.ends
  | cons b l i=>
    apply Finset.disjoint_union_right.mpr; constructor
    · exact List.pairwise_cons.mp h |>.1 b (by simp)
    apply i (List.Pairwise.sublist ?_ h)
    exact .cons_cons _ (.cons _ (List.Sublist.refl _))

private lemma iUnion_union {X U₁ : Type} [DecidableEq U₁] (A B : Finset U₁) (S₁ : U₁ → Set X) : ((⋃ i∈A,S₁ i) ∪ ⋃ i∈B,S₁ i) = ⋃ i∈ A∪B,S₁ i := by ext; simp_rw [mem_union,mem_iUnion,Finset.mem_union]; grind

-- Whole-support and frame calculation.
set_option maxHeartbeats 600000 in
lemma sheet_stack (J : BB) (L : List TorusFactor)
    (h : L.Pairwise (fun u v => Disjoint u.ends v.ends)) :
    (stack T J L).rep.sheet = torusUnion (incidentEnds L) (stackHeights J L) := by
  induction L generalizing J with
  | nil => apply FramedSubmanifold.ext
           · change (∅ : Set CT) = (torusUnion ∅ (stackHeights J [])).support
             rw [support_torusUnion]; simp
           rintro x (a : x ∈ (∅:Set CT)); exact a.elim
  | cons a l ih=>
    let K := a.ends; let D := incidentEnds l; let g := T.filling a (upper J); let f := stack T (lower J) l
    let q := stackHeights J (a::l)
    have l' : f.rep.sheet = torusUnion D (stackHeights (lower J) l) :=
      ih _ (List.pairwise_cons.mp h).2
    have k' : g.rep.sheet = torusUnion K (fun _ => level (upper J)) :=
      congrArg (fun r : RelativeFilling _ _ => r.sheet) (T.underlying_eq a (upper J))
    have u₁ : g.rep.sheet.support ⊆ (S).gap _ _ :=
      k' ▸ support_torusUnion_subset (level (upper J)) o i (upper J) a (level_mem _)
    have u₂ := support_stack_subset (o := o) (i := i) (lower J) l
    have t₁ : g.rep.sheet = torusUnion K q :=
      k'.trans (torusUnion_congr K _ q (fun f p => Eq.symm (ite_eq_left p)))
    have t₂ : f.rep.sheet = torusUnion D q :=
      l'.trans (torusUnion_congr D _ q (fun f p => Eq.symm
            (ite_eq_right (fun h' => Finset.disjoint_left.mp (disjoint_incidentEnds a h) h' p))))
    have u₁ : g.rep.sheet.support ⊆ (S).gap (upper J).lo (upper J).hi := u₁
    have u₂ : f.rep.sheet.support ⊆ (S).gap (lower J).lo (lower J).hi := l' ▸ u₂
    have e : (g.rep.glue f.rep).sheet.support = (torusUnion (K∪D) q).support := by
      rw [support_glue g.rep f.rep u₁ u₂, t₁, t₂, support_torusUnion, support_torusUnion, support_torusUnion];
      exact iUnion_union K D _
    change (g.rep.glue f.rep).sheet = torusUnion (K∪D) q
    apply FramedSubmanifold.ext e; intro x a'; rw [support_glue g.rep f.rep u₁ u₂] at a'
    rcases a' with g'|f'
    · have m : x ∈ (torusUnion K q).support := t₁ ▸ g'; rw [support_torusUnion] at m; obtain ⟨b, gp, v⟩ := mem_iUnion₂.mp m
      calc
        _ = g.rep.sheet.frame x := g.rep.glue_left f.rep (u₁ g').1.le
        _ = _ := (congrArg (fun p : FramedSubmanifold AmbientSpace CT 2 => p.frame x) t₁).trans ((frame_torusUnion K q gp v).trans (frame_torusUnion (K∪D) q (Finset.mem_union_left D gp) v).symm)
    have m : x ∈ (torusUnion D q).support := t₂ ▸ f'; rw [support_torusUnion] at m; obtain ⟨b, gp, v⟩ := mem_iUnion₂.mp m
    calc
      _ = f.rep.sheet.frame x := g.rep.glue_right f.rep (u₂ f').2.le
      _ = _ := (congrArg (fun p : FramedSubmanifold AmbientSpace CT 2 => p.frame x) t₂).trans ((frame_torusUnion D q gp v).trans (frame_torusUnion (K∪D) q (Finset.mem_union_right K gp) v).symm)

namespace HeightMotion
variable {J : BB}

def interpolate (p q : ll) (t : ℝ) : ll :=
  ⟨SeparatingCut.smoothInterpolate p.val q.val t, towards.mem p.2 q.2 (transition_mem _)⟩

lemma interpolate_eq_start (p q : ll) (t) (h : t ≤ 0) : interpolate p q t = p :=
  Subtype.ext (by rw [interpolate]; simp [smoothInterpolate, towards, h])

lemma interpolate_eq_end (p q : ll) (t) (h : 1 ≤ t) : interpolate p q t = q :=
  Subtype.ext
    (by rw [interpolate]; simp [smoothInterpolate, towards, Real.smoothTransition.one_of_one_le h])

private lemma interpolate_mem (p q : ll) {t} (h : p.val ∈ Ioo J.lo J.hi)
    (k : q.val ∈ Ioo J.lo J.hi) :
    (interpolate p q t).val ∈ Ioo J.lo J.hi :=
  towards.mem h k (transition_mem _)

private lemma smoothMotion (f : CorridorEnd) (p q : ll) :
    ChartIsotopy.SmoothMotion (fun t => framedTorus f (interpolate p q t)) where
  smooth_center := by
    apply (Manifold.SupportedIsotopy.axes.symm.contDiff.comp
      (show ContDiff ℝ ∞ (fun t : ℝ => (SeparatingCut.smoothInterpolate p.val q.val t, (TorusFactor.offset f.isTarget).val)) from (smoothInterpolate_smooth ..).prodMk contDiff_const))
  smooth_frame := contDiff_const (c := (normalFrame f).toContinuousLinearMap)
  eq_start _ h := congrArg (framedTorus f) ((interpolate_eq_start p q _ h).trans (interpolate_eq_start p q _ le_rfl).symm)
  eq_end _ h := congrArg (framedTorus f) ((interpolate_eq_end p q _ h).trans (interpolate_eq_end p q _ le_rfl).symm)

end HeightMotion

lemma move_union {S' : Ambient} {I : Type} [Fintype I]
    {p q : I→FramedSubmanifold AmbientSpace S'.X 2} (m : PositiveDiffeomorph S')
    {P Q : FramedSubmanifold AmbientSpace S'.X 2} (h : P.support=⋃i, (p i).support)
    (f : ∀ i x, x ∈ (p i).support → P.frame x = (p i).frame x) (e : Q.support=⋃i, (q i).support)
    (k : ∀ i x, x ∈ (q i).support→ Q.frame x = (q i).frame x) (d : ∀ i, (p i).pushforward m.chart =
      q i) :
    P.pushforward m.chart = Q := by
  apply FramedSubmanifold.ext
  · rw [FramedSubmanifold.pushforward_diff_support _ m.f, h, image_iUnion, e]; apply iUnion_congr; intro i; rw [← FramedSubmanifold.pushforward_diff_support, d i]
  intro x v
  let y := m.chart.symm x
  have t : y ∈ P.support := P.mem_pushforward m.chart trivial|>.1 v
  obtain ⟨i, i'⟩ := mem_iUnion.mp (h ▸ t)
  have w : x ∈ ((p i).pushforward m.chart).support := (p i).mem_pushforward m.chart trivial |>.2 i'
  trans ((p i).pushforward m.chart).frame x
  · rw [FramedSubmanifold.pushforward_frame P m.chart trivial, f i _ i',
        FramedSubmanifold.pushforward_frame _ m.chart trivial]
  rw [d i]; exact (k i _ (d i ▸ w)).symm

private theorem exists_ambient_isotopy {M : Type} [Finite M]
    (A : Set CT) (c : M→ ParallelTori.TubeChart CT) (p : (m : M) → ℝ → FramedSlice (c m))
    (h : IsOpen A) (f : ∀ m, ChartIsotopy.SmoothMotion (p m)) (d : ∀ m u,(p m u).sheet.support⊆ A) (t : ∀ u, Pairwise (Disjoint on fun m=> (p m u).sheet.support)) : ∃ r : PositiveDiffeomorph S, r.IsotopicIn A ∧ ∀ m, (p m 0).sheet.pushforward r.chart= (p m 1).sheet := ChartIsotopy.exists_isotopy_tori («S»:=S) (p:=p) (c:=c) h f d t 0 1

set_option maxHeartbeats 600000 in
theorem isotopic_of_heights (J : BB) (A : Finset CorridorEnd) (p q : CorridorEnd→ll)
    (s : ∀ f ∈ A, (p f).val ∈ Ioo J.lo J.hi) (t : ∀ f ∈ A, (q f).val ∈ Ioo J.lo J.hi) :
    ∃ m : PositiveDiffeomorph (cut o i), m.IsotopicIn ((S).gap J.lo J.hi) ∧
      (torusUnion A p).pushforward m.chart = torusUnion A q := by
  let P (j:↥A) : ℝ→FramedSlice (corridorChart j.val.corridor) :=
    fun t => framedTorus j.val (HeightMotion.interpolate (p j.val) (q j.val) t)
  have pA (j:↥A) (w : ℝ) : (P j w).sheet.support ⊆ (S).gap J.lo J.hi := by
    intro x m; change height x ∈ Ioo J.lo J.hi
    rw [height_of_mem_framedTorus j.val (HeightMotion.interpolate (p j.val) (q j.val) w) x (show x ∈ (P j w).sheet.support from m)]; exact HeightMotion.interpolate_mem _ _ (s _ j.prop) (t _ j.prop)
  have hh (x : ℝ) : Pairwise (Disjoint on fun j:↥A => (P j x).sheet.support) :=
    fun i j h => (show Disjoint (framedTorus i.val (HeightMotion.interpolate (p i.val)
            (q i.val) x)).sheet.support _ from disjoint_framedTori
        (fun v => HeightMotion.interpolate (p v) (q v) x) (i := i.val) (j := j.val)
        (Subtype.val_injective.ne h))
  have hu : ∀ j:↥A, ChartIsotopy.SmoothMotion (P j) :=
    fun i => HeightMotion.smoothMotion i.val (p i.val) (q i.val)
  obtain ⟨m, a, d⟩ :=
    exists_ambient_isotopy (o := o) (i := i) ((cut o i).gap J.lo J.hi)
      (fun j:↥A => corridorChart j.val.corridor) P ((S).gap_open (u := J.lo) (v := J.hi)) hu pA hh
  refine ⟨m, a, move_union m (p := fun i:↥A => (framedTorus i.val (p i.val)).sheet)
      (q := fun i:↥A => (framedTorus i.val (q i.val)).sheet) ?_ ?_ ?_ ?_ ?_⟩
  · rw [support_torusUnion, iUnion_subtype]; rfl
  · exact fun i _ h => frame_torusUnion A p i.prop h
  · rw [support_torusUnion, iUnion_subtype]; rfl
  · exact fun i _ h => frame_torusUnion A q i.prop h
  intro i; specialize d i; unfold P at d; rwa [HeightMotion.interpolate_eq_start _ _ _ le_rfl, HeightMotion.interpolate_eq_end _ _ _ le_rfl] at d

abbrev seamFactors : List TorusFactor := seams.map seam

abbrev slotFactors : List TorusFactor := slots.map slot

lemma seamFactors_disjoint : seamFactors.Pairwise (fun u v => Disjoint u.ends v.ends) :=
  List.pairwise_map.mpr ((by decide+kernel : seams.Nodup).imp
  (fun a => Finset.disjoint_left.mpr fun _ x y => a ((((mem_ends _ _).1 x) : CorridorEnd.seam _ = _).symm.trans ((mem_ends _ _).1 y))))

lemma slotFactors_disjoint : slotFactors.Pairwise (fun u v => Disjoint u.ends v.ends) :=
  List.pairwise_map.mpr ((by decide+kernel : slots.Nodup).imp
  (fun a => Finset.disjoint_left.mpr fun _ x y => a ((((mem_ends _ _).1 x) : CorridorEnd.slot _ = _).symm.trans ((mem_ends _ _).1 y))))

private lemma incidentEnds_eq_univ (L : List TorusFactor) (p : ∀ f : CorridorEnd, ∃ a ∈ L,
      a.Incident f) :
    incidentEnds L = Finset.univ := by
  ext f; constructor
  · exact fun _ => Finset.mem_univ _
  intro _; obtain ⟨a, k, e⟩ := p f
  have h (L : List TorusFactor) (k : a ∈ L) : f ∈ incidentEnds L := by
    induction L with
    | nil=> contradiction
    | cons i l t=>
      rw [incidentEnds,Finset.mem_union]; rcases List.mem_cons.mp k with rfl|k
      · exact Or.inl ((mem_ends _ _).2 e)
      exact Or.inr (t k)
  exact h L k

lemma ends_seamFactors : incidentEnds seamFactors = Finset.univ :=
  incidentEnds_eq_univ _ fun f => ⟨seam f.seam, List.mem_map_of_mem (mem_seams _), rfl⟩

lemma ends_slotFactors : incidentEnds slotFactors = Finset.univ :=
  incidentEnds_eq_univ _ fun f => ⟨slot f.slot, List.mem_map_of_mem (mem_slots _), rfl⟩

theorem seamStack_isotopic_slotStack (J : BB) :
    ∃ (m : PositiveDiffeomorph S) (u : m.IsotopicIn ((S).gap J.lo J.hi)),
    ((stack T J seamFactors).push m u.within).rep = (stack T J slotFactors).rep := by
  let A := stack T J seamFactors; let B := stack T J slotFactors
  obtain ⟨m, t, d⟩ :=
    isotopic_of_heights (o := o) (i := i) J Finset.univ (stackHeights J seamFactors)
      (stackHeights J slotFactors) (fun f _ => stackHeights_mem _ _ f)
      (fun f _ => stackHeights_mem _ _ f)
  exact ⟨m, t, RelativeFilling.ext (by erw [PhasedFilling.push_rep, RelativeFilling.push_slots, stack_slots, stack_slots, List.map_nil]) (by erw [PhasedFilling.push_rep, RelativeFilling.push_sheet, sheet_stack T J _ seamFactors_disjoint, sheet_stack T J _ slotFactors_disjoint, ends_seamFactors, ends_slotFactors]; exact d)⟩

end TorusFactor
end SeamTori

end

end OAI.Geometry.ExoticSphere
