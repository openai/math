import OAI.Geometry.Skein.ParallelTori

/-!
A change of tube chart transports two framed parallel tori without changing their skein class. On a
connected domain, opposite determinant signs are preserved.
-/

namespace OAI.Geometry.Skein.TorusPairClass

open scoped _root_.Manifold _root_.Topology ContDiff Function
open Set Filter Function _root_.Topology Manifold.PartialDiffeomorph Skein SeparatingCut
open Isotopy Isotopy.ParallelTori
noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X]
variable [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X]
  (o : Manifold.ChartOrientation AmbientSpace X) (H : BallOperations)
variable {c d : ParallelTori.TubeChart X}

structure ChartChange (c d : ParallelTori.TubeChart X)
    (V : Manifold.SmoothPartialEquiv NormalPlane NormalPlane NormalPlane NormalPlane)
    (ss : Set NormalPlane) :
    Prop where
  subset_source : ss ⊆ V.source
  source_defined : univ ×ˢ ss ⊆ c.source
  target_defined (z : Torus) {p} (h : p ∈ ss) : (z, V p) ∈ d.source
  germ (z : Torus) {p} (h : p ∈ ss) :
    c =ᶠ[𝓝 (z, p)] ((d : TorusTube→X) ∘ Prod.map id V)

namespace ChartChange
variable {V : Manifold.SmoothPartialEquiv NormalPlane NormalPlane NormalPlane NormalPlane}
  {ss : Set NormalPlane} (O : ChartChange c d V ss)
include O
omit [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
private theorem mdifferentiableAt (z : Torus) {p} (h : p ∈ ss) :
    MDifferentiableAt 𝓘(ℝ, TubeModel) 𝓘(ℝ, TubeModel) (Prod.map (id (α := Torus)) V) (z, p) := by
  have e := (V.contMDiffAt (O.subset_source h))
  have a :
      ContMDiffAt ((𝓘(ℝ, TorusModel)).prod (𝓡 2)) ((𝓘(ℝ, TorusModel)).prod (𝓡 2)) ∞
        (Prod.map (id (α := Torus)) (V : NormalPlane→NormalPlane)) (z, p) :=
    contMDiffAt_fst.prodMk (e.comp _ contMDiffAt_snd)
  rw [←modelWithCornersSelf_prod] at a; exact a.mdifferentiableAt (by simp)

def transport (p : FramedPair c) (h : CentersIn ss p) : FramedPair d where
  slice i := {
    center := V (p.slice i).center
    frame := (p.slice i).frame.trans (V.tangentIso (O.subset_source (h i)))
    mem_source z := O.target_defined z (h i) }
  centers_ne k := p.centers_ne (V.injOn_source (O.subset_source (h false)) (O.subset_source (h true)) k)

omit [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma combined_transport (p : FramedPair c) (h : CentersIn ss p) :
    p.sheet = (O.transport p h).sheet := by
  let q := O.transport p h
  have e (s z) : (p.slice s).param z = (q.slice s).param z := (O.germ z (h s)).self_of_nhds
  apply FramedSubmanifold.ext
  · rw [p.support_eq_iUnion, q.support_eq_iUnion]; refine iUnion_congr fun i => ?_
    rw [(p.slice i).support_eq_range, (q.slice i).support_eq_range]
    exact congrArg Set.range (funext (e i))
  intro x l
  rw [p.support_eq_iUnion] at l
  obtain ⟨k, l⟩ := mem_iUnion.mp l
  rw[(p.slice k).support_eq_range] at l
  obtain ⟨z, rfl⟩ := l
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := (c.tangentIso ((p.slice k).mem_source z)).surjective v
  rw[tangentIso_apply, p.frame_apply, e]

  let f := Prod.map (id (α := Torus)) (V : NormalPlane→NormalPlane)
  let x := (z, (p.slice k).center)
  have i := O.mdifferentiableAt z (h k)
  have m := (O.germ z (h k)).mfderiv_eq (I := 𝓘(ℝ, TubeModel)) (I' := 𝓡 4)
  rw [mfderiv_comp (f := Prod.map (id (α := Torus)) (V : NormalPlane→NormalPlane))
      (z, (p.slice k).center) (d.mdifferentiableAt (by simp) (O.target_defined z (h k))) i] at m
  change _ = q.sheet.frame ((q.slice k).param z) (mfderiv _ _ _ x v)
  rw [m]; change _ = q.sheet.frame ((q.slice k).param z) (d.tangent (z, (q.slice k).center) (mfderiv _ _ f x v))
  have D := contMDiffAt_iff_contDiffAt.mp (V.contMDiffAt (O.subset_source (h k)))
  erw[q.frame_apply, normal_component (f := V) i D EventuallyEq.rfl v,
    show fderiv ℝ (V:NormalPlane→NormalPlane) _ _= V.tangent (p.slice k).center v.2 by rw[tangent,mfderiv_eq_fderiv]]
  change _ = (((V.tangentIso (O.subset_source (h k))).symm.trans (p.slice k).frame.symm)
      (V.tangent (p.slice k).center v.2))
  exact Eq.symm (congrArg (p.slice k).frame.symm
      ((V.tangentIso (O.subset_source (h k))).symm_apply_apply v.2))

omit [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma class_transport (p : FramedPair c) (h : CentersIn ss p) :
    p.skeinClass o H = (O.transport p h).skeinClass o H := by
  suffices p.sheet=(O.transport p h).sheet from by simp [FramedPair.skeinClass, FramedPair.diagram,this]
  exact O.combined_transport p h

end ChartChange

def OppositeSigns (p : FramedPair c) :=
  (p.slice false).frame.toContinuousLinearMap.det*(p.slice true).frame.toContinuousLinearMap.det < 0

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma oppositeSigns_transport (p : FramedPair c)
    {V : Manifold.SmoothPartialEquiv NormalPlane NormalPlane NormalPlane NormalPlane}
    {ss : Set NormalPlane} (O : ChartChange c d V ss)
    (h : CentersIn ss p) (w : OppositeSigns p) (K : IsPreconnected ss) : OppositeSigns
      (O.transport p h) := by
  let a := (p.slice false).center; let b := (p.slice true).center
  let L := fun x : NormalPlane => (V.tangent x).det
  have v(x) (H : x ∈ ss) : L x ≠ 0 := Manifold.tangent_det_ne_zero V (O.subset_source H)
  have i : 0 < L a*L b := by
    rcases lt_or_gt_of_ne (v a (h false)) with la|la <;>
      rcases lt_or_gt_of_ne (v b (h true)) with lb|lb
    exact mul_pos_of_neg_of_neg la lb
    · obtain ⟨j, t, g⟩ := K.intermediate_value (f := L) (h false) (h true) ((Manifold.continuousOn_tangent_det V).mono O.subset_source) ⟨la.le, lb.le⟩; exact ((v j t) g).elim
    · obtain ⟨j, t, g⟩ := K.intermediate_value (f := L) (h true) (h false) ((Manifold.continuousOn_tangent_det V).mono O.subset_source) ⟨lb.le, la.le⟩; exact ((v j t) g).elim
    exact mul_pos la lb
  have A(j : Bool) :
      ((O.transport p h).slice j).frame.toContinuousLinearMap.det = L (p.slice j).center*
        (p.slice j).frame.toContinuousLinearMap.det :=
    LinearMap.det_comp ..
  unfold OppositeSigns; rw[A, A]
  have :
      (p.slice false).frame.toContinuousLinearMap.det *
        (p.slice true).frame.toContinuousLinearMap.det < 0 := w
  linarith only [mul_neg_of_pos_of_neg i this]

def swap (p : FramedPair c) : FramedPair c := ⟨(fun s => p.slice (!s)), Ne.symm p.centers_ne⟩

omit [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma class_swap (p : FramedPair c) : (swap p).skeinClass o H = p.skeinClass o H := by
 suffices m:(swap p).sheet=p.sheet from by simp [FramedPair.skeinClass,FramedPair.diagram,m]
 refine FramedSubmanifold.ext ?_ ?_
 · rw[(swap p).support_eq_iUnion, p.support_eq_iUnion]; ext x; simp only [mem_iUnion, swap]; constructor
   · rintro ⟨i, k⟩; exact ⟨_, k⟩
   rintro ⟨(_|_),k⟩; exacts [⟨true,k⟩,⟨false,k⟩]
 intro z h
 rw[(swap p).support_eq_iUnion] at h
 obtain ⟨j, w⟩ := mem_iUnion.mp h
 have hr := ((swap p).slice j).support_eq_range
 obtain ⟨y, rfl⟩ := Eq.subset hr w
 apply ContinuousLinearMap.ext;intro v
 obtain ⟨v, rfl⟩ := (c.tangentIso ((p.slice (!j)).mem_source y)).surjective v
 exact ((swap p).frame_apply j y v).trans (p.frame_apply (!j) y v).symm

lemma class_eq_of_oppositeSigns (p t : FramedPair c) (P : OppositeSigns p) (T : OppositeSigns t)
    {R : Set NormalPlane} (S : Convex ℝ R) (N : R ∈ 𝓝 0) (U : univ ×ˢ R ⊆ c.source)
    (i : CentersIn R p) (j : CentersIn R t) :
    p.skeinClass o H = t.skeinClass o H := by
  obtain ⟨a,b⟩|⟨a,b⟩:=mul_neg_iff.mp P <;> obtain ⟨l,m⟩|⟨l,m⟩:=mul_neg_iff.mp T
  · apply skeinClass_eq_of_same_orientation o H S N U p t i j
    rintro (_|_)
    exact mul_pos a l
    exact mul_pos_of_neg_of_neg b m
  · rw[←class_swap o H t]; apply skeinClass_eq_of_same_orientation o H S N U p (swap t) i (fun s => j _)
    rintro (_|_)
    exact mul_pos a m
    exact mul_pos_of_neg_of_neg b l
  · rw[←class_swap o H t]; apply skeinClass_eq_of_same_orientation o H S N U p (swap t) i (fun s => j _)
    rintro (_|_)
    exact mul_pos_of_neg_of_neg a m
    exact mul_pos b l
  apply skeinClass_eq_of_same_orientation o H S N U p t i j
  rintro (_|_)
  exact mul_pos_of_neg_of_neg a l
  exact mul_pos b m

lemma class_eq_of_chartChange (p : FramedPair c) (P : OppositeSigns p)
    {V : Manifold.SmoothPartialEquiv NormalPlane NormalPlane NormalPlane NormalPlane}
    {ss B : Set NormalPlane} (f : ChartChange c d V ss) (i : CentersIn ss p) (K : IsPreconnected ss)
  (b : FramedPair d) (e : OppositeSigns b) (U : Convex ℝ B) (N : B∈𝓝 0) (sub : univ×ˢ B ⊆ d.source)
    (j : CentersIn B b)
  (k : ∀ x, V (p.slice x).center ∈ B) : p.skeinClass o H = b.skeinClass o H := by
 rw [f.class_transport o H _ i]
 exact class_eq_of_oppositeSigns o H (f.transport p i) b (oppositeSigns_transport p f i P K) e U N
   sub k j

-- Canonical `FramedPair` for standard tube.
def standardPair (T : FramedTube X) : FramedPair T.chart where
 slice i := ⟨parallelPoint i, (basisOn i).symm, fun _x => T.mem_source _ _⟩
 centers_ne := parallelPoint_sep.symm

omit [T2Space X] [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma oppositeSigns_standardPair (T : FramedTube X) : OppositeSigns (standardPair T) := by
 change _ * (LinearMap.det (LinearMap.id : NormalPlane→ₗ[ℝ]NormalPlane)) < _
 rw[LinearMap.det_id, mul_one]
 let f := (basisOn false).toLinearEquiv
 change LinearMap.det (f.symm : NormalPlane→ₗ[ℝ]NormalPlane) < 0
 have a := basisOn_det
 change LinearMap.det (f : NormalPlane→ₗ[ℝ]NormalPlane) < _ at a
 rw [←LinearEquiv.coe_det f] at a
 rw[←LinearEquiv.coe_det f.symm, LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val]; exact inv_lt_zero.mpr a

def filling (T : FramedTube X) (o : Manifold.ChartOrientation AmbientSpace X) (H : BallOperations) :
    Filling o H :=
  { count := 0, link := Diagram.vacuumLinks, degree := 0, diagram := ((standardPair T).diagram o H).skein, labels := Diagram.vacuumVal H }

omit [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma class_standardPair (T : FramedTube X) :
    (standardPair T).skeinClass o H = LasagnaModule.mk (filling T o H) := rfl

omit [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma support_standardPair (T : FramedTube X) :
    (standardPair T).sheet.support = ⋃ s, Set.range (T.sliceMap (parallelPoint s)) := by
  rw [(standardPair T).support_eq_iUnion]
  exact iUnion_congr (fun s => ((standardPair T).slice s).support_eq_range)

omit [IsManifold (𝓡 4) ∞ X] [SigmaCompactSpace X] in
lemma frame_standardPair (T : FramedTube X) (z : Torus) (s : Bool) (v : TubeModel) :
    ((standardPair T).sheet).frame (T.sliceMap (parallelPoint s) z)
      (T.chart.tangent (z, (parallelPoint s).val) v) = basisOn s v.2 :=
        (standardPair T).frame_apply s z v

variable {S : Ambient} (T : FramedTube S.X)

lemma parallelTori_filling : SeparatingCut.ParallelTori (filling T S.orientation S.ballData) T where
  slots := by simp[filling,record]
  range := support_standardPair T
  frame i z v := frame_standardPair T z i v

end

end OAI.Geometry.Skein.TorusPairClass
