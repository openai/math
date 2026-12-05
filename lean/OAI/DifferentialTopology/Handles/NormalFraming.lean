module

public import OAI.DifferentialTopology.Handles.OrientedPlaneMaps

namespace OAI

@[expose] public section

/-! Globalize a two-plane projection. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

abbrev stabilizedSpace := complexTwoSpace × ℂ
abbrev stabilizedOperators:= stabilizedSpace →L[ℝ] stabilizedSpace
abbrev ambientOperators := complexTwoSpace →L[ℝ] complexTwoSpace
open ContinuousLinearMap (fst snd inl inr)
def liftedProjection (m:ambientOperators):stabilizedOperators:= inl .. ∘L m ∘L fst ..
def extraPlaneProjection : stabilizedOperators:= inr .. ∘L snd ..

def frameColumn (c s:ℝ) (n:ProjectedFrame): ℂ →L[ℝ] stabilizedSpace:= c • (inl .. ∘L n) + s • inr ..
def frameRow (c s:ℝ) (d:normalCovectors): stabilizedSpace →L[ℝ] ℂ:= c • (d ∘L fst ..) + s • snd ..

def interpolatedProjection (c s : ℝ) (p : ambientOperators) (d : normalCovectors)
    (n : ProjectedFrame) : stabilizedOperators :=
 frameColumn c s n ∘L frameRow c s d + c • liftedProjection (p - n ∘L d)

lemma interpolatedProjection_one (p : ambientOperators) (d : normalCovectors)
    (n : ProjectedFrame) : interpolatedProjection 0 1 p d n = extraPlaneProjection := by
 unfold interpolatedProjection frameColumn frameRow;erw[zero_smul ℝ (liftedProjection _),zero_smul ℝ ((inl ℝ complexTwoSpace ℂ) ∘L n),zero_smul ℝ (d ∘L fst ℝ complexTwoSpace ℂ),add_zero,one_smul,one_smul,zero_add,zero_add];rfl
lemma interpolatedProjection_zero (p : ambientOperators) (d : normalCovectors)
    (n : ProjectedFrame) : interpolatedProjection 1 0 p d n = liftedProjection p := by
 unfold interpolatedProjection frameColumn frameRow
 erw[one_smul, one_smul, one_smul, zero_smul ℝ (inr ℝ complexTwoSpace ℂ), zero_smul ℝ (snd ℝ complexTwoSpace ℂ), add_zero, add_zero]
 refine ContinuousLinearMap.ext fun v =>?_
 change (n (d v.1), (0:ℂ)) + ((p-n ∘L d) v.1,0)=(p v.1,0)
 rw[sub_apply]
 exact Prod.ext (add_sub_cancel ..) (zero_add _)

variable {p : ambientOperators}
lemma liftedProjection_projection (a : IsProjection p) : IsProjection (liftedProjection p) := fun _ => Prod.ext (a _) rfl
lemma extraPlaneProjection_projection : IsProjection extraPlaneProjection := fun _ => rfl

lemma interpolatedProjection_normalFrame {p : ambientOperators} {d : normalCovectors}
    {n : ProjectedFrame}
    (a : NormalFrame p d n) (c s : ℝ) (e : c*c+s*s = 1) :
    IsProjection (interpolatedProjection c s p d n) := by
 rw [interpolatedProjection,show n ∘L d=p from ContinuousLinearMap.ext a.projection_eq,sub_self]
 have r (z : ℂ) : frameColumn c s n z = (c • n z, s • z) := by ext <;>simp [frameColumn]
 have t (z : ℂ) : frameRow c s d (frameColumn c s n z) = z := by
   rw [r, frameRow, add_apply]
   change c • d (c • n z) + s • (s • z) = z
   rw[map_smul, a.leftInverse, smul_smul, smul_smul,←add_smul, e, one_smul]
 have w : liftedProjection 0 = 0 := ContinuousLinearMap.ext fun _ => rfl
 erw [w, show c • (0 : stabilizedOperators) = 0 from smul_zero (A := stabilizedOperators) c, add_zero]
 exact fun _ => congrArg (frameColumn c s n) (t _)

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

open scoped Real
variable {f : X → complexTwoSpace} {M : X → ambientOperators} {R : complexTwoSpace → X}

lemma extend_projection_field
   (b : Orientation X ℂ) (e : ∀ x, SmoothAt M x) (m :∀ x, NormalProjection (M x) f x)
   {U : Set complexTwoSpace} {T : complexTwoSpace → complexTwoSpace}
   (a :∀ y ∈ U, SmoothAt R y) (s :∀ y ∈ U, SmoothAt T y)
   (u :∀ y ∈ U, y ∉ range f → M (R y) (T y) ≠ 0)
   [CompactSpace X]
   (r : LeftInverse R f) (o : U ∈ 𝓝ˢ (range f)) :
   ∃ P : complexTwoSpace → stabilizedOperators, Continuous P ∧ (∀ y, IsProjection (P y)) ∧ (∀ x, P (f x) = liftedProjection (M x)) := by
 have c := isCompact_range (show Continuous f from
   continuous_iff_continuousAt.mpr fun _ => (m _).immersionAt.smoothAt.continuousAt)
 obtain ⟨B, h, z, w⟩ := exists_smooth_cutoff c (p := fun y => y ∈ U) (mem_nhdsSet_iff_forall.mp o)

 let Z := {y|B y = 1}
 have z': range f ⊆ interior Z := subset_interior_iff_mem_nhdsSet.mpr z
 let K := tsupport B \ interior Z
 have l : K ⊆ U := fun _ p => w _ p.1
 have k : IsCompact K := h.compactSupport.diff isOpen_interior
 obtain ⟨d, n, d₁, n₁, q⟩ := exists_smooth_normal_frame b m k e
    (fun y i => a y (l i)) (fun y i => s y (l i))
    (fun y i => u y (l i) (fun v => i.2 (z' v)))
 let t (y) := (1-B y) * (π/2)
 let P := fun y => interpolatedProjection (Real.cos (t y)) (Real.sin (t y)) (M (R y)) (d y) (n y)
 have cn : Continuous n := continuous_iff_continuousAt.mpr fun x => (n₁ x).continuousAt
 have cd : Continuous d := continuous_iff_continuousAt.mpr fun x => (d₁ x).continuousAt
 have ct : Continuous t := by unfold t; have cb := continuous_iff_continuousAt.mpr fun y => (h.smoothAt y).continuousAt; fun_prop
 have h0 (y) (i : B y = 1) : P y = liftedProjection (M (R y)) := by simp [P, t, i, interpolatedProjection_zero]
 have h1 (y) (i : y ∉ tsupport B) : P y = extraPlaneProjection := by
    have g : B y = 0 := image_eq_zero_of_notMem_tsupport i
    simp [P, t, g, interpolatedProjection_one]

 refine ⟨P, continuous_iff_continuousAt.mpr ?_,?_, fun x =>?_⟩
 · intro y
   by_cases i : y ∈ tsupport B
   · have : ContinuousAt (M ∘ R) y := (e _).continuousAt.comp (a y (w y i)).continuousAt
     unfold P interpolatedProjection frameRow frameColumn liftedProjection
     have t0 := ct.continuousAt (x := y)
     have d0 : ContinuousAt (fun x => Real.sin (t x)) y := Real.continuous_sin.continuousAt.comp t0
     have d1 : ContinuousAt (fun x => Real.cos (t x)) y := Real.continuous_cos.continuousAt.comp t0
     refine ContinuousAt.add (ContinuousAt.clm_comp ?_ ?_) (d1.smul (continuousAt_const.clm_comp <| (this.sub (cn.continuousAt.clm_comp cd.continuousAt)).clm_comp continuousAt_const)) <;> fun_prop
   exact continuousAt_const.congr <|
      ((isClosed_tsupport B).isOpen_compl.eventually_mem i).mono fun y j => (h1 y j).symm
 · intro y
   by_cases v : y ∈ interior Z
   · rw[h0 y (interior_subset (s := Z) v)]
     exact liftedProjection_projection (m _).projection
   by_cases i : y ∈ tsupport B
   · exact interpolatedProjection_normalFrame (q y ⟨i, v⟩) _ _ (by nlinarith [Real.sin_sq_add_cos_sq (t y)])
   rw[h1 y i]
   exact extraPlaneProjection_projection
 rw[h0 _ (interior_subset (s := Z) (z' <| mem_range_self _)), r x]

def tubularExtension (R : complexTwoSpace → X) (f : X → complexTwoSpace)
    (M : X → ambientOperators) (v : complexTwoSpace) : complexTwoSpace :=
 f (R v) + M (R v) (v-f (R v))

lemma tubularExtension_localDiffeoAt {x : X} (s : LeftInverseGerm f R x) (m : SmoothAt M x)
   (u : M x = normalProjection f x (differential R (f x))) :
   LocalDiffeoAt (tubularExtension R f M) (f x) := by
 have g := s.smoothAt
 have h := s.inverseSmoothAt
 have d : SmoothAt f (R (f x)) := by rwa[s.leftInverse_apply]
 have e : SmoothAt M (R (f x)) := by rwa[s.leftInverse_apply]
 refine LocalDiffeoAt.of_iso (by unfold tubularExtension; fun_prop) ?_
 have q : differential (tubularExtension R f M) (f x) = 1 := by
   refine ContinuousLinearMap.ext fun v =>?_
   unfold tubularExtension
   simp only [differentialProc, tangentProjection_apply_vector, s.leftInverse_apply, sub_self, map_zero, u]
   rw [map_sub]
   have i := normalProjection_leftInverses s.immersionAt s.differential_comp_eq
   erw[i.annihilatesDifferential, sub_zero, add_zero]
   -- unfold only lhs M
   show _ + (tangentProjection (f x) v - differential f x (differential R (f x) (tangentProjection (f x) v))) = v
   erw[tangentProjection_apply_vector (f x) v]; exact add_sub_cancel ..
 erw[q]; exact iso_one _

/-- A compact oriented closed surface smoothly embedded in complexTwoSpace
has trivializable normal. -/
lemma exists_thickening [CompactSpace X] (b : Orientation X ℂ) (c : EmbeddingOn f univ) :
   ∃ j : X × ℂ → complexTwoSpace, ∀ x, ThickeningAt j f x := by
 cases isEmpty_or_nonempty X
 · exact ⟨f ∘ Prod.fst, fun x => isEmptyElim x⟩
 obtain ⟨R, j⟩ := c.exists_leftInverseGerms isCompact_univ
 let M x := normalProjection f x (differential R (f x))
 have snap x := j x (mem_univ _)
 have m x : NormalProjection (M x) f x := normalProjection_leftInverses (snap x).immersionAt (snap x).differential_comp_eq
 have u (x) : SmoothAt M x := by
   have i := (snap x).smoothAt
   have h := (snap x).inverseSmoothAt.differential_smooth
   unfold M normalProjection tangentProjection; fun_prop
 have t x := tubularExtension_localDiffeoAt (snap x) (u x) (M := M) rfl
 have rf : LeftInverse R f := fun _ => (snap _).leftInverse_apply
 have r x : tubularExtension R f M (f x) = f x := by simp [tubularExtension, rf x]
 let T (y : complexTwoSpace) := y-f (R y)
 let U := {y| SmoothAt R y ∧ SmoothAt T y ∧ (y ∉ range f → M (R y) (T y) ≠ 0)}

 have w : U ∈ 𝓝ˢ (range f) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro _ ⟨x, rfl⟩
    have h := (snap x).inverseSmoothAt
    have := (snap x).smoothAt
    obtain ⟨g, z⟩ := (t x).inverseGerms
    have s : ContinuousAt (f ∘ R) (f x) := (c.smoothAt _ trivial).continuousAt.comp h.continuousAt
    filter_upwards[h.eventually, z.leftInverseNear, s.eventually (by rw[Function.comp_apply, rf x]; exact z.leftInverseNear)]
      with y p q j'
    refine ⟨p, (SmoothAt.id _).sub (p.thenComp (c.smoothAt _ trivial)), fun a v =>?_⟩
    have i : tubularExtension R f M y = f (R y) := add_eq_left.mpr v
    apply a
    exact ⟨R y, j'.symm.trans <| Eq.trans
      (congrArg g ((r _).trans i.symm)) q⟩
 obtain ⟨P, pc, pk, eq⟩ := extend_projection_field b u m (U := U) (R := R) (T := T)
    (fun _ i => i.1) (fun _ i => i.2.1) (fun _ i => i.2.2) rf w

 classical
 let x : X := Classical.arbitrary _
 have d (y) : localDim y+finrank ℝ ℂ = localDim (f y) := by simp [b.height y]
 obtain ⟨n, v⟩ := (m x).injectiveProjection ℂ (d x)
 let N:ℂ →L[ℝ] stabilizedSpace:=inl .. ∘L n
 have p : HasProjectedFrame P ℂ univ (fun _ : X => f x) := by
    refine ⟨fun _ => N, continuousOn_const, fun _ _ =>?_⟩
    rw[eq]
    exact fun t s e => v (Prod.mk.inj e).1
 obtain ⟨D, cD, z⟩ := HasProjectedFrame.slide isCompact_univ (fun _ _ => pk _) pc.continuousOn
   (HomotopicOn.linspace continuousOn_const c.cont (fun _ _ _ _ => mem_univ _)) p

 have j : HasProjectedFrame M ℂ univ id := by
    refine ⟨fun y=>fst ℝ complexTwoSpace ℂ ∘L D y,continuousOn_const.clm_comp cD,?_⟩
    intro y i s t e
    apply z y i
    change P (f y) _ = P (f y) _
    rw[eq]
    exact Prod.ext e rfl
 obtain ⟨n, d⟩ := HasProjectedFrame.smoothAt isCompact_univ (fun x _ => (u x).continuousAt.continuousWithinAt) j
 exact ⟨_, fun y => (m y).thickening_normalExtension (d y trivial).1 (by simp [b.height y]) (d y trivial).2⟩

end DifferentialTopology.Handles

end

end

end OAI
