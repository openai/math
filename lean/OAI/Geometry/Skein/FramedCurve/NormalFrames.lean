import OAI.Geometry.Skein.FramedCurve.Orientation
import OAI.Geometry.Skein.FramedCurve.ProductHeight
import OAI.Topology.HermitianLine.Degree

/-!
Endomorphisms of the plane act on normal framings. The determinant detects preservation of the
normal orientation.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Skein TangleCategory Module

variable {A : OpenManifold 1} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma wedge_det (N : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2) (x y) :
    wedge (N x) (N y) = N.det * wedge x y := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have e (v) : b.det v = wedge (v 0) (v 1) := by
    simp [b, wedge, Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, mul_comm]
  have d := b.det_comp N.toLinearMap ![x, y]
  rw [e, e] at d
  exact d

lemma wedge_flip (x y) :
    wedge (flipUnit x) (flipUnit y) = - wedge x y := by
  rw [wedge, wedge, flip_fst, flip_snd, flip_snd, flip_fst]
  ring

lemma wedge_one : wedge (zip2 (1, 0)) (zip2 (0, 1)) = 1 := by
  show (1 : ℝ)*1 - 0*0 = 1; norm_num

lemma flip_det : flipUnit.toContinuousLinearMap.det = -1 := by
  have h := wedge_det flipUnit.toContinuousLinearMap (zip2 (1, 0)) (zip2 (0, 1))
  rw [wedge_one, mul_one] at h
  rw [← h]
  exact (wedge_flip ..).trans (congrArg _ wedge_one)

def SameNormalOrientation (x y : E →L[ℝ] Skein.Euclidean 2) : Prop :=
  ∀ v u, 0 < wedge (x v) (x u) ↔ 0 < wedge (y v) (y u)

variable {x y z : E →L[ℝ] Skein.Euclidean 2}

lemma SameNormalOrientation.refl (x : E →L[ℝ] Skein.Euclidean 2) : SameNormalOrientation x x :=
  fun _ _ => Iff.rfl

lemma SameNormalOrientation.symm (e : SameNormalOrientation x y) : SameNormalOrientation y x :=
  fun _ _ => (e _ _).symm

lemma SameNormalOrientation.trans (e : SameNormalOrientation x y) (f : SameNormalOrientation y z) :
    SameNormalOrientation x z :=
  fun _ _ => (e _ _).trans (f _ _)

lemma SameNormalOrientation.adjust (x : E →L[ℝ] Skein.Euclidean 2)
    {N : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2}
    (i : 0 < N.det) : SameNormalOrientation x (N.comp x) := by
  intro v u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    wedge_det, mul_pos_iff_of_pos_left i]

lemma sameNormalOrientation_adjust (i : Surjective x)
    {N : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2} :
    SameNormalOrientation x (N.comp x) ↔ 0 < N.det := by
  refine ⟨fun h => ?_, SameNormalOrientation.adjust x⟩
  obtain ⟨v, e⟩ := i (zip2 (1, 0))
  obtain ⟨u, f⟩ := i (zip2 (0, 1))
  specialize h v u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    wedge_det, e, f, wedge_one, mul_one] at h
  exact h.mp zero_lt_one

open Manifold.Cutting
variable {u : Orientation.Field A} {t : A.X} {p : Manifold.TangentOrientation.ModelOrientation E 3}
  {L : ModelSpace A →L[ℝ] E}

lemma PositiveNormalForm.kernel (h : PositiveNormalForm u t p L x) {v} (e : x v = 0) :
    v ∈ range L := by
  obtain ⟨c, i, j⟩ := h.some
  exact ⟨c v, j.bij.1 (Prod.ext (i _) ((h.kill _).trans e.symm))⟩

lemma PositiveNormalForm.factor (h : PositiveNormalForm u t p L x) (kill : ∀ v, y (L v) = 0) :
    ∃ N : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2, y = N.comp x := by
  obtain ⟨r, e⟩ := x.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h.surj)
  refine ⟨y.comp r.toContinuousLinearMap, ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨a, k⟩ := h.kernel (v := v-r (x v))
    ((map_sub ..).trans (sub_eq_zero.mpr (DFunLike.congr_fun e _).symm))
  have z := kill a
  rw [k, map_sub, sub_eq_zero] at z
  exact z

lemma det_two_ne {N : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2}
    (i : Surjective N) : N.det ≠ 0 := by
  obtain ⟨v, e⟩ := i (zip2 (1, 0))
  obtain ⟨u, f⟩ := i (zip2 (0, 1))
  intro h
  have := wedge_det N v u
  rw [e, f, wedge_one, h, zero_mul] at this
  exact one_ne_zero this

lemma PositiveNormalForm.look (h : PositiveNormalForm u t p L x)
    (e : SameNormalOrientation x y) (kill : ∀ v, y (L v) = 0) :
    PositiveNormalForm u t p L y := by
  obtain ⟨N, rfl⟩ := h.factor kill
  exact h.adjust ((sameNormalOrientation_adjust h.surj).mp e)

lemma PositiveNormalForm.sameNormalOrientation [FiniteDimensional ℝ E] (dim : finrank ℝ E = 3)
    (h : PositiveNormalForm u t p L x) (k : PositiveNormalForm u t p L y) :
    SameNormalOrientation x y := by
  obtain ⟨N, rfl⟩ := h.factor k.kill
  rcases (det_two_ne (N:=N) (Surjective.of_comp k.surj)).lt_or_gt with d|d
  · exact (k.excl dim (h.adjust_neg d)).elim
  exact .adjust x d

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Skein TangleCategory

abbrev PlaneEnd := Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2

abbrev planeEndSpace := vec PlaneEnd

def secondAxis : Skein.Euclidean 2 := zip2 (0, 1)

def planeEnd (a b : Skein.Euclidean 2) : PlaneEnd :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    zip2.symm.toContinuousLinearMap).smulRight a +
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    zip2.symm.toContinuousLinearMap).smulRight b

lemma planeEnd_apply (a b x) :
    planeEnd a b x = x 0 • a + x 1 • b := rfl

lemma planeEnd_firstAxis (a b) : planeEnd a b firstUnit = a := by
  show (1 : ℝ) • a + (0 : ℝ) • b = a; simp

lemma planeEnd_secondAxis (a b) : planeEnd a b secondAxis = b := by
  show (0 : ℝ) • a + (1 : ℝ) • b = b; simp

lemma firstAxis_secondAxis (x : Skein.Euclidean 2) : x 0 • firstUnit + x 1 • secondAxis = x := by
  ext i; fin_cases i <;> simp [firstUnit, secondAxis, zip2_fst, zip2_snd]

lemma planeEnd_eq (N : PlaneEnd) : planeEnd (N firstUnit) (N secondAxis) = N :=
  DFunLike.ext _ _ fun x => by
    rw [planeEnd_apply, ← map_smul, ← map_smul, ← map_add, firstAxis_secondAxis]

lemma planeEnd_ext {N M : PlaneEnd} (a : N firstUnit = M firstUnit)
    (b : N secondAxis = M secondAxis) : N = M := by
  nth_rw 1 [← planeEnd_eq N]
  rw [a, b, planeEnd_eq]

def planeEndL : (Skein.Euclidean 2 × Skein.Euclidean 2) →L[ℝ] PlaneEnd :=
  let cl := ContinuousLinearMap.smulRightL ℝ (Skein.Euclidean 2) (Skein.Euclidean 2)
  let q := zip2.symm.toContinuousLinearMap
  (cl ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp q)).comp (.fst ..) +
  (cl ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp q)).comp (.snd ..)

variable {k : ℕ} {P : OpenManifold k} {p : P.X} {s : Set P.X}
    {a b : P.X → Skein.Euclidean 2} {N M : P.X → PlaneEnd}

lemma smoothAt_planeEnd (h : SmoothAt P (TangleCategory.Euclidean 2) a p)
    (i : SmoothAt P (TangleCategory.Euclidean 2) b p) :
    SmoothAt P planeEndSpace (fun x => planeEnd (a x) (b x)) p :=
  (h.prodVec i).post _ planeEndL.contDiff rfl

lemma smooth_planeEnd (h : SmoothGermWithin P (TangleCategory.Euclidean 2) a s p)
    (i : SmoothGermWithin P (TangleCategory.Euclidean 2) b s p) :
    SmoothGermWithin P planeEndSpace (fun x => planeEnd (a x) (b x)) s p :=
  (h.prodVec i).post _ planeEndL.contDiff rfl

lemma smoothAt_action (h : SmoothAt P planeEndSpace N p)
    (i : SmoothAt P (TangleCategory.Euclidean 2) a p) :
    SmoothAt P (TangleCategory.Euclidean 2) (fun x => N x (a x)) p :=
  (h.prodVec i).post _ (contDiff_fst.clm_apply contDiff_snd) _

lemma bij_planeEnd {Q : PlaneEnd} (e : Q.det ≠ 0) : Bijective Q :=
  (Q.toContinuousLinearEquivOfDetNeZero e).bijective

lemma inverse_planeEnd {Q : PlaneEnd} (i : Bijective Q) :
    LeftInverse Q.inverse Q ∧ RightInverse Q.inverse Q := by
  let e := Q.toContinuousLinearEquivOfDetNeZero (det_two_ne i.2)
  have d : Q.inverse = e.symm := ContinuousLinearMap.inverse_equiv e
  rw [d]
  exact ⟨e.symm_apply_apply, e.apply_symm_apply⟩

lemma bij_near {Q : PlaneEnd} (i : Bijective Q) :
    ∀ᶠ N : PlaneEnd in 𝓝 Q, Bijective N :=
  (ContinuousLinearMap.continuous_det.continuousAt.eventually_ne
    (det_two_ne i.2)).mono fun _ => bij_planeEnd

lemma smoothAt_inverse {Q : PlaneEnd} (i : Bijective Q) :
    SmoothAt planeEndSpace planeEndSpace ContinuousLinearMap.inverse Q :=
  (smoothAt_self_iff rfl rfl _ _).mpr ((bij_near i).mono fun N j =>
    contDiffAt_map_inverse
      (N.toContinuousLinearEquivOfDetNeZero (det_two_ne j.2)))

lemma smooth_inverse (h : SmoothGermWithin P planeEndSpace N s p)
    (m : p ∈ s) (i : Bijective (N p)) :
    SmoothGermWithin P planeEndSpace (fun x => (N x).inverse) s p :=
  (smoothAt_inverse i).compOn h m

lemma d_action (h : SmoothAt P planeEndSpace N p) (i : SmoothAt P (TangleCategory.Euclidean 2) a p)
    (z : a p = 0) :
    derivAt P (TangleCategory.Euclidean 2) (fun x => N x (a x)) p =
      (N p).comp (derivAt P (TangleCategory.Euclidean 2) a p) := by
  let f : P.X × P.X → Skein.Euclidean 2 := fun y => N y.1 (a y.2)
  have sf : SmoothAt (P.prod P) (TangleCategory.Euclidean 2) f (p, p) :=
    smoothAt_action (smoothAt_fst.comp_smoothMap h) (smoothAt_snd.comp_smoothMap i)
  refine (sf.d_comp (A := P) (B := P.prod P) (x := p) (f := fun y => (id y, id y))
    (smoothAt_id.pair smoothAt_id)).trans ?_
  rw [smoothAt_id.d_pair smoothAt_id, d_id]
  apply ContinuousLinearMap.ext
  intro v
  show derivAt (P.prod P) _ _ _ (v, v) = _
  have e : (v,v) = (v,0) + (0,v) := by simp
  have b : (fun y => f (y, p)) = fun _ => 0 :=
    funext fun _ => by dsimp [f]; rw [z,map_zero]
  erw [e, map_add, ← sf.d_slice_left, ← sf.d_slice, b, d_const,
    zero_apply, zero_add]
  exact DFunLike.congr_fun (i.d_post (N p) (TangleCategory.Euclidean 2).atlas.dim) v

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases

variable {m k : ℕ} {M : OpenManifold m} {P : OpenManifold k}

def adjust (w : Frame M) (L : M.X → PlaneEnd) : Frame M :=
  fun x => (L x).comp (w x)

lemma adjust_one (w : Frame M) : adjust w (fun _ => 1) = w := rfl

lemma supp_adjust {w : Frame M} {L : M.X → PlaneEnd}
    (i : ∀ x ∈ TangleCategory.support w, Bijective (L x)) :
    TangleCategory.support (adjust w L) = TangleCategory.support w := by
  ext x
  change (L x).comp (w x) ≠ 0 ↔ _
  refine ⟨fun h e => h (by rw [e, ContinuousLinearMap.comp_zero]), fun m e => ?_⟩
  apply m
  refine DFunLike.ext _ _ fun v => (i x m).1 ?_
  exact (DFunLike.congr_fun e v).trans (map_zero (L x)).symm

variable {s : Set P.X} {w : P.X → Frame M} {L : P.X × M.X → PlaneEnd}

abbrev adjustBy (w : P.X → Frame M) (L : P.X × M.X → PlaneEnd) : P.X → Frame M :=
  fun p => adjust (w p) (fun x => L (p, x))

abbrev sheaf (s : Set P.X) (w : P.X → Frame M) :=
  {z : P.X × M.X | z.1 ∈ s ∧ z.2 ∈ TangleCategory.support (w z.1)}

lemma adjust_frameRegularityAt
    (i : ∀ z ∈ sheaf s w, Bijective (L z))
    {z} (m : z.1 ∈ s) (h : RegularFamilyAt P M s w z)
    (sl : z.2 ∈ TangleCategory.support (w z.1) → SmoothGermWithin (P.prod M) planeEndSpace L (sheaf s w) z) :
    RegularFamilyAt P M s (adjustBy w L) z := by
  have ss (p) (k : p ∈ s) : TangleCategory.support (adjustBy w L p) = TangleCategory.support (w p) :=
    supp_adjust (fun x n => i _ ⟨k, n⟩)
  by_cases n : z.2 ∈ TangleCategory.support (w z.1)
  · obtain ⟨N, d, e⟩ := sl n
    have j : Bijective ((show PlaneEnd from N z)) :=
      (mem_of_mem_nhdsWithin (show z ∈ sheaf s w from ⟨m, n⟩) e).symm ▸ i z ⟨m, n⟩
    obtain ⟨f, c, u⟩ := h
    refine ⟨_, smoothAt_action d c, ?_⟩
    filter_upwards [c.near, d.near, d.continuous.eventually (bij_near j),
        eventually_nhdsWithin_iff.mp e, u]
      with y c d j e u my
    rw [show adjustBy w L y.1 y.2 ≠ 0 ↔ _ from Set.ext_iff.mp (ss _ my) y.2]
    refine ⟨(map_eq_zero_iff _ j.1).trans (u my).1, fun ny => ?_⟩
    obtain ⟨k, r⟩ := (u my).2 ny

    refine ⟨(i y ⟨my, ny⟩).2.comp k, ?_⟩
    exact (d_action d.slice c.slice ((u my).1.mpr ny)).trans
      (congrArg₂ ContinuousLinearMap.comp (e ⟨my, ny⟩) r)
  apply h.congr
  filter_upwards [self_mem_nhdsWithin, h.off m n] with y my ny
  exact (zero_of_off ny).trans (zero_of_off ((ss _ my).symm ▸ ny)).symm

lemma adjust_family (h : CompactFamily P M s w)
    (i : ∀ z ∈ sheaf s w, Bijective (L z))
    (sl : ∀ z ∈ sheaf s w, SmoothGermWithin (P.prod M) planeEndSpace L (sheaf s w) z) :
    CompactFamily P M s (adjustBy w L) := by
  obtain ⟨K, c, k⟩ := h.2
  refine ⟨fun z m => adjust_frameRegularityAt i m (h.1 _ m) (fun n => sl z ⟨m, n⟩), K, c, ?_⟩
  intro p m
  rw [adjustBy, supp_adjust (fun x n => i (p, x) ⟨m, n⟩)]
  exact k p m

lemma adjust_frameRegularity {w : Frame M} {L : M.X → PlaneEnd}
    (i : ∀ x ∈ TangleCategory.support w, Bijective (L x)) {x} (h : RegularFrameAt M w x)
    (sl : x ∈ TangleCategory.support w → SmoothGermWithin M planeEndSpace L (TangleCategory.support w) x) :
    RegularFrameAt M (adjust w L) x := by
  have n : RegularFamilyAt M M univ
      (adjustBy (fun _ : M.X => w) (P := M) (L ∘ Prod.snd)) (x, x) := by
    refine adjust_frameRegularityAt (fun _ m => i _ m.2) trivial h.family (fun m => ?_)
    exact (sl m).comp (A := M.prod M) (B := M) (x := (x, x)) (f := Prod.snd) ⟨_, smoothAt_snd, .rfl⟩
      ⟨trivial, m⟩
      (mem_of_superset self_mem_nhdsWithin fun _ => And.right)
  exact n.slice trivial

lemma CompactFraming.adjusted {w : Frame M} {L : M.X → PlaneEnd}
    (t : CompactFraming M w)
    (i : ∀ x ∈ TangleCategory.support w, Bijective (L x))
    (sl : ∀ x ∈ TangleCategory.support w, SmoothGermWithin M planeEndSpace L (TangleCategory.support w) x) :
    CompactFraming M (adjust w L) :=
  ⟨fun _ => adjust_frameRegularity i (t.frameRegularity _) (sl _), by rw [supp_adjust i]; exact t.compact⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Skein Manifold.Surface
open Manifold.TangentOrientation Manifold.Cutting SeparatingCut.Phases OAI.Topology.HermitianLine
  OAI.Topology.HermitianLine.Hc
open TangleCategory

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
 ⟨Complex.finrank_real_complex⟩

lemma smoothAt_of_coe {m : ℕ} {M : OpenManifold m} {f : M.X → Circle} {x}
    (h : SmoothAt M (vec ℂ) (fun x => (f x : ℂ)) x) : SmoothAt M smoothCircle f x := by
  obtain ⟨s, e, o, t⟩ := mem_nhds_iff.mp h.near
  let u : TopologicalSpace.Opens M.X := ⟨s, o⟩
  have coe : (M.restrict u).atlas.SmoothMap (vec ℂ).atlas (fun x : u => (f x.val : ℂ)) :=
    fun x => ((localDiffeoAt_val u x).smoothAt.comp_smoothMap (e x.property)).atPoint
  have sm : (M.restrict u).atlas.SmoothMap smoothCircle.atlas (f ∘ Subtype.val) :=
    ContMDiff.codRestrict_sphere (n := 1) (E := ℂ) coe (fun x => (f x.val).property)
  let k := localDiffeoAt_val u ⟨x, t⟩
  apply (k.localDiffeoAt_inv.smoothAt.comp_smoothMap
    (smoothAt_of_global (A := M.restrict u) (B := smoothCircle) sm _)).congr
  filter_upwards [k.right] with y hy using congrArg f hy

lemma smoothAt_direction {v} (e : v ≠ 0) :
    SmoothAt (TangleCategory.Euclidean 2) smoothCircle unitDirection v := by
  apply smoothAt_of_coe
  refine (smoothAt_self_iff ..).mpr ?_
  filter_upwards [eventually_ne_nhds e] with x ex
  have h := (contDiffAt_id.norm ℝ ex).inv (n:=↑(⊤:ℕ∞)) (norm_ne_zero_iff.mpr ex)
  refine (h.smul inPlane.contDiff.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds ex] with y ey using coe_unitDirection ey

def rotationMatrix (z : Circle) : PlaneEnd :=
  inPlane.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.mul ℝ ℂ) z).comp
      inPlane.toContinuousLinearEquiv.toContinuousLinearMap)

lemma rotationMatrix_plane (z) (v) : inPlane (rotationMatrix z v) = (z : ℂ) * inPlane v :=
  inPlane.apply_symm_apply _

lemma rotationMatrix_norm (z) (v) : ‖rotationMatrix z v‖ = ‖v‖ := by
  rw [← inPlane.norm_map, rotationMatrix_plane, norm_mul, Circle.norm_coe, one_mul,
      inPlane.norm_map]

lemma rotationMatrix_direction (z) {v} (n : v ≠ 0) :
    unitDirection (rotationMatrix z v) = z * unitDirection v := by
  have h := norm_ne_zero_iff.mpr n
  apply Subtype.ext
  rw [coe_unitDirection (norm_ne_zero_iff.mp (by rwa [rotationMatrix_norm])), rotationMatrix_norm,
      rotationMatrix_plane,
    Circle.coe_mul, coe_unitDirection n, mul_smul_comm]

lemma rotationMatrix_one : rotationMatrix 1 = 1 := by
  refine DFunLike.ext _ _ fun v => inPlane.injective ?_
  rw [rotationMatrix_plane, Circle.coe_one, one_mul]; rfl

lemma rotationMatrix_mul (z y) :
    rotationMatrix (z*y) = (rotationMatrix z).comp (rotationMatrix y) := by
  refine DFunLike.ext _ _ fun v => inPlane.injective ?_
  rw [ContinuousLinearMap.comp_apply, rotationMatrix_plane, rotationMatrix_plane,
      rotationMatrix_plane,
    Circle.coe_mul, mul_assoc]

lemma det_wedge (N : PlaneEnd) : N.det = wedge (N firstUnit) (N secondAxis) :=
  ((wedge_det N firstUnit secondAxis).trans (by erw [wedge_one, mul_one])).symm

lemma firstAxis_plane : inPlane firstUnit = 1 := by
  apply Complex.ext <;> simp [inPlane, firstUnit, zip2_fst, zip2_snd]

lemma secondAxis_plane : inPlane secondAxis = Complex.I := by
  apply Complex.ext <;> simp [inPlane, secondAxis, zip2_fst, zip2_snd]

lemma rotationMatrix_det (z) : (rotationMatrix z).det = 1 := by
  have w (x y) : wedge x y = (inPlane x).re * (inPlane y).im -
      (inPlane x).im * (inPlane y).re := by
    simp [wedge, inPlane, mul_comm]
  rw [det_wedge, w, rotationMatrix_plane, rotationMatrix_plane, firstAxis_plane, secondAxis_plane,
      mul_one,
    Complex.mul_I_re, Complex.mul_I_im, mul_neg, sub_neg_eq_add,
    ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]

lemma firstAxis_norm : ‖firstUnit‖ = 1 := by
  rw [← inPlane.norm_map, firstAxis_plane, norm_one]

lemma firstAxis_ne : firstUnit ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [firstAxis_norm]; exact one_ne_zero)

lemma direction_firstAxis : unitDirection firstUnit = 1 := by
  apply Subtype.ext
  rw [coe_unitDirection firstAxis_ne, firstAxis_norm, firstAxis_plane, inv_one, one_smul,
      Circle.coe_one]

lemma rotationMatrix_pull (v) : ‖v‖ • (rotationMatrix (unitDirection v)) firstUnit = v := by
  apply inPlane.injective
  rw [map_smul, rotationMatrix_plane, firstAxis_plane, mul_one, unitDirection_pull]

lemma direction_posSMul {c : ℝ} (p : 0 < c) (v) : unitDirection (c • v) = unitDirection v := by
  by_cases h : v = 0
  · rw [h, smul_zero]
  apply Subtype.ext
  rw [coe_unitDirection (smul_ne_zero p.ne' h), coe_unitDirection h, map_smul, norm_smul,
    Real.norm_of_nonneg p.le, mul_inv_rev, mul_smul, inv_smul_smul₀ p.ne']

lemma smoothAt_coef (z : Circle) :
    SmoothAt smoothCircle (vec ℂ) (fun z : Circle => (z : ℂ)) z :=
  smoothAt_of_global (A := smoothCircle) (B := vec ℂ) (contMDiff_coe_sphere (E := ℂ) (n := 1)) _

lemma smoothAt_rotationMatrix (z : Circle) :
    SmoothAt smoothCircle planeEndSpace rotationMatrix z := by
  exact (smoothAt_coef z).post _ (contDiff_const.clm_comp
    ((ContinuousLinearMap.mul ℝ ℂ).contDiff.clm_comp contDiff_const)) _

lemma cont_rotationMatrix : Continuous rotationMatrix :=
  continuous_iff_continuousAt.mpr fun _ => (smoothAt_rotationMatrix _).continuous

abbrev PositiveDet (N : PlaneEnd) : Prop := 0 < N.det

namespace PositiveDet
variable {N Q : PlaneEnd}

lemma bij (p : PositiveDet N) : Bijective N := bij_planeEnd p.ne'

lemma maps (p : PositiveDet N) {v} (h : v ≠ 0) : N v ≠ 0 :=
  (map_ne_zero_iff _ p.bij.1).mpr h

lemma spinny (z) : PositiveDet (rotationMatrix z) :=
  zero_lt_one.trans_eq (rotationMatrix_det z).symm

lemma one : PositiveDet 1 := rotationMatrix_one ▸ spinny _

lemma after (p : PositiveDet N) (h : PositiveDet Q) : PositiveDet (N.comp Q) :=
  (mul_pos p h).trans_eq (LinearMap.det_comp N.toLinearMap Q.toLinearMap).symm

lemma inv (p : PositiveDet N) : PositiveDet N.inverse := by
  rw [PositiveDet, ← mul_pos_iff_of_pos_right p]
  have e := LinearMap.det_comp N.inverse.toLinearMap N.toLinearMap
  have g : N.inverse.comp N = (1 : PlaneEnd) :=
    DFunLike.ext _ _ (inverse_planeEnd p.bij).1
  change (N.inverse.comp N).det = _ at e
  erw [← e, g]; exact one

end PositiveDet

lemma wedge_smul (c : ℝ) (x y) : wedge (c • x) y = c * wedge x y := by
  simp [wedge]; ring

lemma wedge_blend (x y z) (a b : ℝ) :
    wedge x (a • y + b • z) = a * wedge x y + b * wedge x z := by
  simp [wedge]; ring

lemma blend_pos {a b x y : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (s : 0 < a+b)
    (px : 0 < x) (py : 0 < y) : 0 < a*x + b*y := by
  rcases pa.eq_or_lt with e|h
  · rw [← e, zero_add] at s
    positivity
  positivity

lemma PositiveDet.blend {N Q} (p : PositiveDet N) (q : PositiveDet Q)
    {c : ℝ} (r : 0 < c) (e : N firstUnit = c • Q firstUnit)
    {t} (m : t ∈ seg) : PositiveDet ((1-t) • N + t • Q) := by
  have h (x y : ℝ) (a : 0 < x) (b : 0 < y) :=
    blend_pos (sub_nonneg.mpr m.2) m.1 (by rw [sub_add_cancel]; exact zero_lt_one) a b
  rw [PositiveDet, det_wedge, e, wedge_smul, mul_pos_iff_of_pos_left r] at p
  rw [PositiveDet, det_wedge] at q ⊢
  change 0 < wedge ((1-t) • N firstUnit + t • Q firstUnit) ((1-t) • N secondAxis + t • Q secondAxis)
  rw [e, smul_smul, ← add_smul, wedge_smul, wedge_blend]
  exact mul_pos (by simpa only [mul_one] using h c 1 r zero_lt_one) (h _ _ p q)

def pointDir (N : PlaneEnd) := unitDirection (N firstUnit)

lemma smoothAt_pointDir {N} (p : PositiveDet N) : SmoothAt planeEndSpace smoothCircle pointDir N :=
  (smoothAt_action (P := planeEndSpace) (p := N) (a := fun _ => firstUnit) smoothAt_id
      (smoothAt_const (B := TangleCategory.Euclidean 2) firstUnit)).comp_smoothMap
    (smoothAt_direction (p.maps firstAxis_ne))

lemma pointDir_rotationMatrix (z) : pointDir (rotationMatrix z) = z := by
  rw [pointDir, rotationMatrix_direction z firstAxis_ne, direction_firstAxis, mul_one]

def interpolate (t : ℝ) (N : PlaneEnd) : PlaneEnd :=
  (1-t) • N + t • rotationMatrix (pointDir N)

lemma interpolate_zero (N) : interpolate 0 N = N := by
  simp [interpolate]; exact zero_smul ℝ (rotationMatrix (pointDir N))

lemma interpolate_one (N) : interpolate 1 N = rotationMatrix (pointDir N) := by
  simp [interpolate]; exact zero_smul ℝ N

lemma PositiveDet.interpolatePos {N} (p : PositiveDet N) {t} (m : t ∈ seg) :
    PositiveDet (interpolate t N) :=
  p.blend (spinny _) (norm_pos_iff.mpr (p.maps firstAxis_ne)) (rotationMatrix_pull _).symm m

lemma smoothAt_interpolate {N} (p : PositiveDet N) (t) :
    SmoothAt (R.prod planeEndSpace) planeEndSpace (uncurry interpolate) (t, N) :=
  (((smoothAt_const (B := R) (1 : ℝ)).sub smoothAt_fst).smul smoothAt_snd).add
    (smoothAt_fst.smul ((smoothAt_snd (A := R) (B := planeEndSpace) (z := (t, N))).comp_smoothMap
          ((smoothAt_pointDir p).comp_smoothMap (smoothAt_rotationMatrix _))))

end

end OAI.Geometry.Skein.FramedCurve
