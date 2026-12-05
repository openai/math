module

public import OAI.DifferentialTopology.Handles.FramedCaps

/-! Smooth plane maps with positive orientation. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma determinant_real_plane (A:ℂ→L[ℝ] ℂ):
    A.det=(A 1).re*(A Complex.I).im-(A Complex.I).re*(A 1).im:=by
 change LinearMap.det A.toLinearMap = _
 rw[←LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
 simp [LinearMap.toMatrix_apply]

lemma det_inv_mul_pos {x : ℂ} (v : x ≠ 0) : 0< (ContinuousLinearMap.mul ℝ ℂ x⁻¹).det := by
 rw[determinant_real_plane]
 set y := x⁻¹
 have z : y ≠ 0 := inv_ne_zero v
 have := Complex.normSq_pos.mpr z
 simp [Complex.normSq_apply] at *
 nlinarith

section
variable {a b:ℝ} {A B:ℂ→L[ℝ] ℂ}
lemma det_convex_combination_pos (u : 0 < A.det) (v : 0 < B.det)
   (x : ℂ) (s : A x = 1) (t : B x = 1) (r : 0 ≤ a) (q : 0 ≤ b) (h : a+b = 1) :
   0 < (a • A + b • B).det := by
 have m := iso_det.mpr u.ne'
 have n := iso_det.mpr v.ne'
 let d:= B ∘L A.inverse
 have p : 0<d.det := by
   rw[← detSign_one_iff_det_pos (n.comp m.inverse), detSign_comp n m.inverse, detSign_inv m,
      (detSign_one_iff_det_pos m).mpr u, (detSign_one_iff_det_pos n).mpr v, mul_one]
 have i : d 1 = 1 := by
   change B (A.inverse 1) = 1
   rw[←s, m.inverse_apply_self, s, t]
 have j:0 < ((a • (1:ℂ→L[ℝ] ℂ)) + b•d).det:=by
   rw[determinant_real_plane]
   have e : 0<(d Complex.I).im := by simpa [determinant_real_plane, i] using p
   simp [i, h]
   by_cases w : b = 0
   · nlinarith
   nlinarith [mul_pos (q.lt_of_ne' w) e]
 have e:a•A+b•B= ((a • (1:ℂ→L[ℝ] ℂ)) + b•d) ∘L A:=ContinuousLinearMap.ext fun _=>by
    simp [d, m.inverse_apply_self]
 have l := iso_det.mpr j.ne'
 rw[e,←detSign_one_iff_det_pos (l.comp m), detSign_comp l m, (detSign_one_iff_det_pos l).mpr j, (detSign_one_iff_det_pos m).mpr u, mul_one]

end

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

def PositiveThickening (b : Orientation X ℂ) (f : X → complexTwoSpace)
    (j : X× ℂ → complexTwoSpace) (x : X) :=
 ThickeningAt j f x ∧ orientationSign (b.prod (.std _)) (.std _) j (x, 0) = 1
variable {bX : Orientation X ℂ} {f : X → complexTwoSpace} {j k : X× ℂ → complexTwoSpace} {x : X}

lemma PositiveThickening.positiveThickening_near
    (h:PositiveThickening bX f j x):∀ᶠu in 𝓝 x, PositiveThickening bX f j u:=by
 filter_upwards [h.1.near,
  (continuousAt_id.prodMk continuousAt_const).eventually <| h.1.localDiffeoAt.orientationSign_near
    (bX.prod (.std _)) (.std _)] with y i p using ⟨i, p.trans h.2⟩

lemma positiveThickening_exists (bX : Orientation X ℂ)
    (a : ImmersionAt f x) :∃ j, PositiveThickening bX f j x := by
 obtain ⟨j, h⟩ := immersionAt_thickening a ℂ (by simp [bX.height x])
 obtain ⟨m, r, s⟩ := exists_plane_isomorphism_of_sign (orientationSign (bX.prod (.std _)) (.std _) j (x, 0))
 have p := h.tilt (SmoothAt.const x m) r
 refine ⟨_, p,?_⟩
 erw [orientationSign_frameTransition _ _ p h, h.frameTransition_changeNormalFrame, s, Int.units_mul_self]

lemma PositiveThickening.transition_sign_eq_one (h : PositiveThickening bX f j x)
    (t : PositiveThickening bX f k x) : detSign (frameTransition j k x) = 1 := by
 have v := (orientationSign_frameTransition (bX.prod (.std _)) (.std _) h.1 t.1).symm
 rw[h.2, t.2, one_mul] at v; exact v

abbrev normalCovectors := complexTwoSpace→L[ℝ] ℂ
def positiveCoframes (u : Orientation X ℂ) (f : X → complexTwoSpace) (x : X)
    (v : complexTwoSpace) : Set normalCovectors :=
  {d| d v = 1 ∧ (∀ z, d (differential f x z) = 0) ∧
                ∀j, PositiveThickening u f j x → 0 < (d ∘L verticalDifferential j x).det}

lemma positiveCoframes_agree {v : complexTwoSpace} {d : normalCovectors}
    (a : d ∈ positiveCoframes bX f x v)
   (t : ThickeningAt j f x) (w : complexTwoSpace) :
     d (verticalDifferential j x (normalCoordinate j x w)) = d w := by
 obtain ⟨u, z, e⟩ := t.span w
 erw [tangentProjection_apply_vector (f x) w] at e
 rw[e, map_add, map_add d, t.normalCoordinate_base, a.2.1 u, t.normalCoordinate_verticalDifferential, zero_add, zero_add]

lemma positiveCoframes_convex {v : complexTwoSpace} : Convex ℝ (positiveCoframes bX f x v) := by
 intro d m e n α β a w i
 refine ⟨by rw[add_apply, smul_apply, smul_apply, m.1, n.1,←add_smul, i, one_smul],?_,
          fun j t =>?_⟩
 · intro z; rw[add_apply, smul_apply, smul_apply, m.2.1, n.2.1, smul_zero, smul_zero, add_zero]
 exact det_convex_combination_pos (m.2.2 _ t) (n.2.2 _ t) (normalCoordinate j x v)
       ((positiveCoframes_agree m t.1 v).trans m.1) ((positiveCoframes_agree n t.1 v).trans n.1) a w i

def coframeCorrection (j : X× ℂ → complexTwoSpace) (x : X) (v : complexTwoSpace) : normalCovectors :=
   ContinuousLinearMap.mul ℝ ℂ (normalCoordinate j x v)⁻¹ ∘L normalCoordinate j x
lemma coframeCorrection_mem_positiveCoframes {v : complexTwoSpace} (a : PositiveThickening bX f j x)
    (m : normalCoordinate j x v ≠ 0) : coframeCorrection j x v ∈ positiveCoframes bX f x v := by
 refine ⟨inv_mul_cancel₀ m,?_,?_⟩
 · intro z; rw [coframeCorrection, ContinuousLinearMap.comp_apply, a.1.normalCoordinate_base, map_zero]
 intro k t
 let p := det_inv_mul_pos m
 let i := iso_det.mpr p.ne'
 have h := t.1.invert a.1
 change 0< (((ContinuousLinearMap.mul ℝ ℂ (normalCoordinate j x v)⁻¹) ∘L frameTransition k j x).det)
 erw [←detSign_one_iff_det_pos (i.comp h), detSign_comp i h, (detSign_one_iff_det_pos i).mpr p, t.transition_sign_eq_one a, one_mul]

variable (b:Orientation X ℂ) {K:Set complexTwoSpace}{M:X→complexTwoSpace→L[ℝ] complexTwoSpace}
    (m :∀ x, NormalProjection (M x) f x)
include m

lemma exists_positive_coframe (k : IsCompact K)
    {R : complexTwoSpace → X} {T : complexTwoSpace → complexTwoSpace}
    (a :∀ y ∈ K, SmoothAt R y) (s :∀ y ∈ K, SmoothAt T y)
    (u :∀ y ∈ K, M (R y) (T y) ≠ 0) :
    ∃ d : complexTwoSpace → normalCovectors, (∀ y, SmoothAt d y) ∧ ∀ y ∈ K, d y ∈ positiveCoframes b f (R y) (T y) := by
 refine exists_smooth_selection k (fun _ _ => positiveCoframes_convex) fun y i =>?_
 obtain ⟨j, t⟩ := positiveThickening_exists b (m (R y)).immersionAt
 let v z := normalCoordinate j (R z) (T z)
 have g := t.1.normalCoordinate_smoothAt
 have a := a _ i; have s := s _ i
 have h : v y ≠ 0 := by
    obtain ⟨x, z, e⟩ := t.1.span (T y)
    erw[tangentProjection_apply_vector (f (R y)) (T y)] at e
    unfold v; erw[e, map_add, t.1.normalCoordinate_base, t.1.normalCoordinate_verticalDifferential, zero_add]
    intro d
    apply u y i
    erw[e, d, map_zero, add_zero, (m _).annihilatesDifferential]
 have l : SmoothAt v y := by unfold v; fun_prop

 refine ⟨fun z => coframeCorrection j (R z) (T z),?_, Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
 · unfold coframeCorrection; change SmoothAt (fun z=>ContinuousLinearMap.mul ℝ ℂ (v z)⁻¹ ∘L normalCoordinate j (R z)) y; fun_prop
 filter_upwards[a.continuousAt.eventually t.positiveThickening_near, l.continuousAt.eventually_ne h] with z i j using coframeCorrection_mem_positiveCoframes i j

abbrev ProjectedFrame := ℂ→L[ℝ] complexTwoSpace
structure NormalFrame (m:complexTwoSpace→L[ℝ] complexTwoSpace)(d:normalCovectors)(n:ProjectedFrame) :Prop where
 leftInverse :∀ z, d (n z) = z
 projection_eq :∀ w, n (d w) = m w

omit m in
lemma normalFrame_convex {p:complexTwoSpace→L[ℝ] complexTwoSpace}{d:normalCovectors}:
    Convex ℝ {n|NormalFrame p d n} := by
 intro u i v j l r _ _ h
 exact ⟨fun y => by
   rw [add_apply, smul_apply, smul_apply, map_add, map_smul, map_smul, i.leftInverse, j.leftInverse,
       ←add_smul, h, one_smul],
        fun y => by rw [add_apply, smul_apply, smul_apply, i.projection_eq, j.projection_eq,←add_smul, h, one_smul]⟩

def correctedVerticalFrame (p:complexTwoSpace→L[ℝ] complexTwoSpace) (d:normalCovectors)
    (j:X× ℂ→complexTwoSpace) (x:X):ProjectedFrame:=
 p ∘L verticalDifferential j x ∘L (d ∘L verticalDifferential j x).inverse

lemma positiveCoframes_correctedVerticalFrame {d : normalCovectors} {v : complexTwoSpace}
    (s : d ∈ positiveCoframes b f x v) (t : PositiveThickening b f j x) :
    NormalFrame (M x) d (correctedVerticalFrame (M x) d j x) := by
 have h := (iso_det.mpr (s.2.2 _ t).ne')
 refine ⟨?_,?_⟩
 · intro z
   have e (y : complexTwoSpace) : d (M x y) = d y := by
     obtain ⟨u, e⟩ := (m x).decomposition y
     erw [tangentProjection_apply_vector (f x) y] at e
     exact ((congrArg d e).trans ((map_add d ..).trans (by rw [s.2.1, zero_add]))).symm
   rw[correctedVerticalFrame, ContinuousLinearMap.comp_apply, e]
   exact h.self_apply_inverse _
 intro z
 obtain ⟨u, w, e⟩ := t.1.span z
 erw [tangentProjection_apply_vector (f x) z] at e
 rw[e, map_add d, s.2.1]
 erw [map_add (M x), (m x).annihilatesDifferential, zero_add, zero_add, correctedVerticalFrame]
 erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      show d (verticalDifferential j x w)=(d ∘L verticalDifferential j x) w from rfl]
 exact congrArg (fun t => (M x) ((verticalDifferential j x) t)) (h.inverse_apply_self w)

include b in
lemma exists_smooth_normal_frame (k : IsCompact K)
    (e :∀ x, SmoothAt M x)
    {R : complexTwoSpace → X} {T : complexTwoSpace → complexTwoSpace}
    (a :∀ y ∈ K, SmoothAt R y) (s :∀ y ∈ K, SmoothAt T y)
    (u :∀ y ∈ K, M (R y) (T y) ≠ 0) :
    ∃ d : complexTwoSpace → normalCovectors,∃ n : complexTwoSpace → ProjectedFrame, (∀ y, SmoothAt d y) ∧ (∀ y, SmoothAt n y) ∧
       ∀ y ∈ K, NormalFrame (M (R y)) (d y) (n y) := by
 obtain ⟨d, p, q⟩ := exists_positive_coframe b m k a s u
 suffices h :∀ y ∈ K,∃ g : complexTwoSpace → ProjectedFrame, SmoothAt g y ∧
       ∀ᶠz in 𝓝[K] y,NormalFrame (M (R z)) (d z) (g z) by
   obtain ⟨g, c, a⟩ := exists_smooth_selection k (fun _ _ => normalFrame_convex) h
   exact ⟨d, g, p, c, a⟩
 intro y i
 obtain ⟨j, t⟩ := positiveThickening_exists b (m (R y)).immersionAt
 refine ⟨fun y => correctedVerticalFrame (M (R y)) (d y) j (R y),?_,?_⟩

 · have := smoothAt_inv_iso (iso_det.mpr ((q _ i).2.2 _ t).ne')
   have := t.1.smoothAt.verticalDifferential_smoothAt
   have := a _ i
   unfold correctedVerticalFrame; fun_prop
 filter_upwards [self_mem_nhdsWithin, (a y i).continuousAt.continuousWithinAt.eventually t.positiveThickening_near]
    with z k l using positiveCoframes_correctedVerticalFrame b m (q z k) l

end DifferentialTopology.Handles

end

end

end OAI
