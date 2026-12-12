import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.Geometry.Manifold.InjectiveLocalDiffeomorph
import OAI.Geometry.Skein.FramedIsotopy

/-!
Positive coordinate changes between framed disk charts are joined by an isotopy. Small translations
of a marked point preserve the inserted label.
-/

namespace OAI.Geometry.Skein.DiskLabels.LocalIsotopy

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut CompactIsotopy

noncomputable section

abbrev Endomorphism := AmbientSpace→L[ℝ] AmbientSpace

private def triangular (S T : LinearAlgebra.PositiveDet.PlaneEnd) : SplitSpace →L[ℝ] SplitSpace :=
  ((S.comp (ContinuousLinearMap.fst ..))+(T.comp (ContinuousLinearMap.snd ..))).prod
    (ContinuousLinearMap.snd ..)

private def unsplit (G : SplitSpace→L[ℝ] SplitSpace) : Endomorphism :=
  splitCoordinates.symm.toContinuousLinearMap.comp (G.comp splitCoordinates.toContinuousLinearMap)

lemma det_triangular (p v) : (unsplit (triangular p v)).det = p.det := by
 let G := triangular p v
 rw [show (unsplit (triangular p v)).det = G.det from Manifold.SupportedIsotopy.det_conj
     splitCoordinates.symm G]
 classical
 let B := Module.Free.chooseBasis ℝ NormalPlane
 let D := LinearMap.toMatrix B B
 have e :
     LinearMap.toMatrix (B.prod B) (B.prod B) G.toLinearMap = Matrix.fromBlocks (D p.toLinearMap)
       (D v.toLinearMap) 0 (LinearMap.toMatrix B B (LinearMap.id :
           NormalPlane→ₗ[ℝ] NormalPlane)) := by
    ext (x|x) (y|y)
    all_goals simp [LinearMap.toMatrix_apply, D, G, triangular, Module.Basis.prod]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
 rw [show G.det = _ from (LinearMap.det_toMatrix (B.prod B) G.toLinearMap).symm, e, Matrix.det_fromBlocks_zero₂₁]; unfold D; rw [LinearMap.det_toMatrix, LinearMap.toMatrix_id, Matrix.det_one, mul_one]

lemma normal_triangular (p v) (x) : normal (unsplit (triangular p v) x) = normal x := by
 change normal (splitCoordinates.symm _) = _; rw [normal_split_symm]; rfl

lemma exists_blocks {L : Endomorphism} (d : normal.comp L = normal) :
    ∃ p v : LinearAlgebra.PositiveDet.PlaneEnd, unsplit (triangular p v) = L := by
 let p :=
   axial.comp (L.comp (splitCoordinates.symm.toContinuousLinearMap.comp
         (ContinuousLinearMap.inl ℝ NormalPlane NormalPlane)))
 let v :=
   axial.comp (L.comp (splitCoordinates.symm.toContinuousLinearMap.comp
         (ContinuousLinearMap.inr ℝ NormalPlane NormalPlane)))
 refine ⟨p, v, ContinuousLinearMap.ext (fun x => splitCoordinates.injective ?_)⟩
 rw [show splitCoordinates (unsplit _ x) = _ from splitCoordinates.apply_symm_apply _]; refine Prod.ext ?_ ?_; swap
 · exact (show normal x = normal (L x) from (DFunLike.congr_fun d x).symm)
 change p (axial x)+v (normal x) = axial (L x)
 unfold p v; simp only [ContinuousLinearMap.comp_apply]; rw [← map_add, ← map_add, ← map_add]; exact congrArg (axial ∘ L) (by simp [←splitCoordinates_apply])

lemma exists_linear_path {D : Endomorphism} (p : normal.comp D = normal) (t : 0 < D.det) :
    ∃ v : ℝ→Endomorphism, ContDiff ℝ ∞ v ∧ v 0 = ContinuousLinearMap.id .. ∧ v 1 = D ∧ ∀ s,
      0 < (v s).det ∧ normal.comp (v s) = normal := by
 obtain ⟨l, b, j⟩ := exists_blocks p; obtain ⟨f⟩ := LinearAlgebra.PositiveDet.toMatrix.exists_path l ((det_triangular l b) ▸ j ▸ t)
 let v := fun s : ℝ => unsplit (triangular (f.path s) (s • b)); refine ⟨v, ?_, ?_, ?_, fun x => ⟨show 0 < (unsplit (triangular _ _)).det from (det_triangular _ _).symm ▸ f.det_pos x, ContinuousLinearMap.ext fun y => normal_triangular ..⟩⟩
 · apply contDiff_clm_apply_iff.mpr; intro x
   have H : ContDiff ℝ ∞ (fun x : ℝ => x • b) := contDiff_id.smul contDiff_const; exact splitCoordinates.symm.contDiff.comp (((f.smooth.clm_apply (g := fun y => axial x) contDiff_const).add (H.clm_apply (g := fun y => normal x) contDiff_const)).prodMk (contDiff_const (c := normal x)))
 · unfold v; rw [f.at_zero]; apply ContinuousLinearMap.ext; intro x
   change splitCoordinates.symm ((1 : LinearAlgebra.PositiveDet.PlaneEnd) (axial x)+( (0 : ℝ) • b :
         LinearAlgebra.PositiveDet.PlaneEnd) (normal x), normal x) = x
   simp [← splitCoordinates_apply]
 unfold v; rw [f.at_one, one_smul]; exact j
-- Orthogonal collapse distance.
private def projectPlane (x : AmbientSpace) : AmbientSpace := splitCoordinates.symm (axial x, 0)

private lemma norm_projection (x : AmbientSpace) :
    ‖projectPlane x‖ ≤ ‖x‖ ∧ ‖x-projectPlane x‖ = ‖normal x‖ := by
 have j : normal (projectPlane x) = 0 := normal_split_symm _
 have k : axial (projectPlane x) = axial x := axial_split_symm _
 constructor
 · rw [norm_axial _ j, k]; nlinarith [norm_sq x, norm_nonneg x, norm_nonneg (normal x)]
 have r := norm_sq (x-projectPlane x); rw [map_sub, map_sub, j, k, sub_self, sub_zero, norm_zero] at r; nlinarith [norm_nonneg (x-projectPlane x), norm_nonneg (normal x)]

-- Framing condition on transition germs near zero. retain view neighborhood V.
open ChartPath

abbrev PreservesPlaneFrame (A : LocalChart) := PullsFrame A framedPlane

lemma preserves_plane_near {A : LocalChart} (a : 0 ∈ A.source) (d : A 0 = 0)
    (p : ∀ᶠ x in 𝓝 0, PreservesPlaneFrame A x) :
    ∀ᶠ x in 𝓝 0, x ∈ A.source ∧ (normal x = 0 ↔ normal (A x) = 0) ∧
      (normal x = 0→ normal.comp (fderiv ℝ A x) = normal) := by
 have f : ∀ᶠ x in 𝓝 (0 : AmbientSpace), normalFactor (axial x) = 4 :=
   axial.continuous.continuousAt.eventually
     (((map_zero axial).symm ▸ normalFactor_eventually_constant) : _)
 filter_upwards [p, A.open_source.mem_nhds a, f, A.continuousAt a|>.eventually
     ((d.symm ▸ f) : _)] with x m i l k
 have v : x ∈ framedPlane.support ↔ A x ∈ framedPlane.support := by
   rw [← framedPlane.frame_ne, ← framedPlane.frame_ne, ← m]; refine ⟨fun h => ?_, fun h e => ?_⟩
   · intro t; exact h (by rw [t, ContinuousLinearMap.zero_comp])
   refine h (ContinuousLinearMap.ext fun y => ?_); obtain ⟨w, rfl⟩ := (A.tangentIso i).surjective y; exact DFunLike.congr_fun e w
 have u := v; rw [framedPlane_on, framedPlane_on] at v; refine ⟨i, v, fun h => ?_⟩
 change (framedPlane.frame (A x)).comp _ = _ at m; rw [framedPlane_frame h, framedPlane_frame (v.mp h), l, k, ContinuousLinearMap.smul_comp] at m
 have t := smul_right_injective (AmbientSpace→L[ℝ] NormalPlane) (show (4 : ℝ) ≠ 0 by norm_num) m
 rwa [tangent, mfderiv_eq_fderiv] at t

section
variable (A : LocalChart) (a : 0 ∈ A.source) (d : A 0 = 0) (p : ∀ᶠ x in 𝓝 0,
    PreservesPlaneFrame A x)

private def deviation (x : AmbientSpace) := normal (A x)-normal x
include a d p

private lemma norm_deviation_le : ∀ᶠ x in 𝓝 0, ‖deviation A x‖ ≤ (1/2)*‖normal x‖ := by
  have g := preserves_plane_near a d p
  have w : fderiv ℝ (deviation A) 0 = 0 := by
    let f := mdifferentiableAt_iff_differentiableAt.mp (A.mdifferentiableAt (by simp) a)
    have z := ( (normal.hasFDerivAt.comp _ f.hasFDerivAt).sub normal.hasFDerivAt).fderiv
    exact z.trans (sub_eq_zero.mpr (g.self_of_nhds.2.2 (map_zero _)))
  have t (x : AmbientSpace) (h : x ∈ A.source) : ContDiffAt ℝ ∞ (deviation A) x :=
    ((normal.contDiff.contDiffAt).comp _ (contMDiffAt_iff_contDiffAt.mp (A.contMDiffAt h))).sub
      normal.contDiff.contDiffAt
  obtain ⟨L, s, H⟩ := Metric.mem_nhds_iff.mp (g.and (((t 0 a).continuousAt_fderiv (by simp)).norm.eventually (gt_mem_nhds (show ‖fderiv ℝ (deviation A) 0‖ < 1/2 by rw [w]; norm_num))))
  filter_upwards [Metric.ball_mem_nhds (0 : AmbientSpace) s] with x i
  have j : projectPlane x ∈ Metric.ball 0 L :=
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (norm_projection x).1 (mem_ball_zero_iff.mp i))
  have R :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (C := 1/2) (f := deviation A) (𝕜 := ℝ)
      (fun x p => (t x (H p).1.1).differentiableAt (by simp)) (fun x p => (H p).2.le)
      (convex_ball _ _) j i
  rwa [show deviation A (projectPlane x) = 0 from sub_eq_zero.mpr
      (( (H j).1.2.1.mp (normal_split_symm _)).trans (show normal (projectPlane x) =
          0 from normal_split_symm _).symm), sub_zero, (norm_projection x).2] at R

end

-- Common open size via box neighborhoods.
variable (W : Set AmbientSpace) (M : ℝ → Endomorphism) (ms : ContDiff ℝ ∞ M)
  (Mp : ∀ t : ℝ, 0 < (M t).det ∧ normal.comp (M t) = normal)
variable {A : LocalChart} (a : 0 ∈ A.source) (d : A 0 = 0) (p : ∀ᶠ x in 𝓝 0,
    PreservesPlaneFrame A x)

private def deform (M : ℝ→Endomorphism) (A : LocalChart) (t : ℝ) (x : AmbientSpace) :=
  M t x+ t • (A x - fderiv ℝ A 0 x)

section analysis
include ms Mp a d p
omit ms Mp a d p in
private lemma smoothAt_deform {x} (i : x ∈ A.source) (t : ℝ) : ContDiffAt ℝ ∞ (deform M A t) x :=
  (M t).contDiff.contDiffAt.add ((contDiffAt_const (c := t)).smul
      ((contMDiffAt_iff_contDiffAt.mp (A.contMDiffAt i)).sub ((fderiv ℝ A 0).contDiff.contDiffAt)))

omit Mp a d p in
private lemma smoothAt_deform_family {t : ℝ × AmbientSpace} (i : t.2 ∈ A.source) :
    ContDiffAt ℝ ∞ (uncurry (deform M A)) t := by
  let d : ContDiffAt ℝ ∞ (fun w : ℝ × AmbientSpace => M w.1) t :=
    ms.contDiffAt.comp t contDiffAt_fst
  exact (d.clm_apply contDiffAt_snd).add (contDiffAt_fst.smul
      ((((contMDiffAt_iff_contDiffAt.mp (A.contMDiffAt i)).sub
          ((fderiv ℝ A 0).contDiff.contDiffAt))).comp t contDiffAt_snd))

omit ms Mp a d p in
private lemma fderiv_deform {t : ℝ × AmbientSpace} (i : t.2 ∈ A.source) :
    fderiv ℝ (deform M A t.1) t.2 = M t.1 + t.1 • (fderiv ℝ A t.2-fderiv ℝ A 0) :=
  ((M t.1).hasFDerivAt.add (((mdifferentiableAt_iff_differentiableAt.mp
          (A.mdifferentiableAt (by simp) i)).hasFDerivAt.sub (fderiv ℝ A 0).hasFDerivAt).const_smul
        t.1)).fderiv

omit ms in
private lemma uniform_control : ∀ᶠ x in 𝓝 0, x ∈ A.source ∧ ∀ t : ℝ, t ∈ Icc 0 1 →
  (x ∈ framedPlane.support ↔ deform M A t x ∈ framedPlane.support) ∧
  (x ∈ framedPlane.support→ normal.comp (fderiv ℝ (deform M A t) x) = normal) := by
 have h := preserves_plane_near a d p
 have d0 (x : AmbientSpace) : normal (fderiv ℝ A 0 x) = normal x :=
   DFunLike.congr_fun (h.self_of_nhds.2.2 (map_zero _)) x
 filter_upwards [norm_deviation_le A a d p, h] with x q e
 have i : x ∈ A.source := e.1; refine ⟨i, fun t w => ?_⟩
 have Q (b : AmbientSpace→L[ℝ] AmbientSpace) (u : AmbientSpace) (h : normal.comp b = normal) :
     normal (b u) = normal u :=
   DFunLike.congr_fun h u
 have j : normal (deform M A t x)=normal x+t • deviation A x := by rw [deform,map_add,map_smul,map_sub,d0,Q _ _ (Mp t).2]; rfl
 simp only [framedPlane_on, j]
 refine ⟨⟨fun r => ?_, fun k => ?_⟩, fun k => ?_⟩
 · rw [show deviation A x = 0 from sub_eq_zero.mpr ((e.2.1.mp r).trans r.symm), smul_zero, r,
       zero_add]
 · have i : ‖normal x‖ ≤ ‖deviation A x‖ := by
     rw [eq_neg_of_add_eq_zero_left k, norm_neg, norm_smul_of_nonneg w.1]; exact mul_le_of_le_one_left (norm_nonneg _) w.2
   apply norm_eq_zero.mp; linarith [norm_nonneg (normal x)]
 rw [show fderiv ℝ (deform M A t) x = _ from fderiv_deform M (t := (t, x)) e.1,
     ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_sub,
     (Mp t).2, e.2.2 k, h.self_of_nhds.2.2 (map_zero _), sub_self, smul_zero, add_zero]

omit d p in
private lemma isLocalDiffeomorphAt_deform {t : ℝ} :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ×AmbientSpace) 𝓘(ℝ, ℝ×AmbientSpace) ∞ (fun x :
        ℝ×AmbientSpace => (x.1, deform M A x.1 x.2)) (t, 0) := by
 let F : ℝ × AmbientSpace→ℝ × AmbientSpace := fun x => (x.1, deform M A x.1 x.2)
 have e : ∀ᶠ z in 𝓝 (t, (0 : AmbientSpace)), ContDiffAt ℝ ∞ F z :=
   (continuousAt_snd.eventually (A.open_source.eventually_mem a)).mono fun x
     i => contDiffAt_fst.prodMk (smoothAt_deform_family M ms i)
 let L := fderiv ℝ F (t, 0)
 have s := e.self_of_nhds.differentiableAt (by simp)
 have k := fderiv_deform M (t := (t, 0)) a
 have J : HasFDerivAt (deform M A t) (M t) 0 :=
   (smoothAt_deform M a t).differentiableAt (by simp) |>.hasFDerivAt|>.congr_fderiv
     (by simpa using k)
 have j : Injective L.toLinearMap :=
   LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun y v => by
   change L y = 0 at v
   have m :=
     ((ContinuousLinearMap.fst ℝ ℝ AmbientSpace).hasFDerivAt.comp (t, (0 : AmbientSpace))
         s.hasFDerivAt).fderiv
   have d : y.1 = 0 := by
     have g :
         ContinuousLinearMap.fst ℝ ℝ AmbientSpace = (ContinuousLinearMap.fst ℝ ℝ AmbientSpace).comp
           L :=
       (ContinuousLinearMap.fst ℝ ℝ AmbientSpace|>.fderiv|>.symm).trans m
     exact (DFunLike.congr_fun g y).trans (by rw [ContinuousLinearMap.comp_apply, v]; rfl)
   let k := ContinuousLinearMap.inr ℝ ℝ AmbientSpace
   have z : HasFDerivAt (fun u : AmbientSpace => (t, u)) k 0 :=
     (hasFDerivAt_const ..).prodMk (hasFDerivAt_id (0 : AmbientSpace))
   have l :=
     HasFDerivAt.unique (((ContinuousLinearMap.snd ℝ ℝ AmbientSpace).hasFDerivAt.comp _
           (s.hasFDerivAt.comp (g := F) (f := fun u => (t, u)) 0 z))) J
   have h : Injective (M t) := fun i k h => (LinearMap.equivOfIsUnitDet (f := (M t).toLinearMap) (isUnit_iff_ne_zero.mpr (Mp t).1.ne')).injective (by simp only [LinearMap.equivOfIsUnitDet_apply]; exact h)
   apply Prod.ext d; apply h; change M t y.2 = M t 0
   rw [← show (ContinuousLinearMap.snd ℝ ℝ AmbientSpace).comp (L.comp k) = M t from l, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_zero, show k y.2 = y from Prod.ext d.symm rfl, v]; rfl))
 apply Manifold.isLocalDiffeomorphAt_of_invertible_fderiv e
 exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨j, (LinearMap.injective_iff_surjective
         (f := L.toLinearMap)).mp j⟩).toContinuousLinearEquiv, rfl⟩

end analysis
section
include a Mp ms d
private lemma locally_injective_deform (U : Set AmbientSpace) (u : U∈𝓝 0) (t : ℝ) :
    ∃ W∈𝓝 t, ∃ L∈𝓝 (0 : AmbientSpace), ∀ s ∈ W,
    InjOn (deform M A s) L ∧ L ⊆ (deform M A s ⁻¹' U) ∧ ∀ z ∈ L, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
      (deform M A s) z := by
 obtain ⟨g, f, w⟩ := isLocalDiffeomorphAt_deform M ms Mp a (t := t)
 let l : ℝ × AmbientSpace→Endomorphism := fun z => M z.1 + z.1 • (fderiv ℝ A z.2-fderiv ℝ A 0)
 have k : ContinuousAt l (t, 0) :=
   (ms.continuous.continuousAt.comp continuousAt_fst).add (continuousAt_fst.smul
       ((((contMDiffAt_iff_contDiffAt.mp (A.contMDiffAt a)).continuousAt_fderiv (by simp)).comp
           (f := Prod.snd (α := ℝ)) continuousAt_snd).sub continuousAt_const))
 have j :=
   k.eventually (p := fun z : Endomorphism => 0 < z.det)
     (ContinuousLinearMap.continuous_det.continuousAt.eventually
       (lt_mem_nhds (show 0 < (l (t, 0)).det from (show l (t, 0) = M t from (by simp [l])) ▸
           (Mp t).1)))
 have p: uncurry (deform M A) (t,0)=0 := by simp [deform,d]
 obtain ⟨W, z, L, n, i⟩ := mem_nhds_prod_iff.mp (( (smoothAt_deform_family M ms (t := (t, 0)) a).continuousAt.eventually (show ∀ᶠ y in 𝓝 (uncurry (deform M A) (t, 0)), y ∈ U from (by rw [p]; exact u))).and (((continuousAt_snd (p := (t, (0 : AmbientSpace)))).eventually (A.open_source.eventually_mem (x := (t, (0 : AmbientSpace)).2) a)).and ((g.open_source.eventually_mem f).and j)))
 refine ⟨W, z, L, n, fun s k => ⟨?_, fun b t => (i (show (s, b) ∈ _ from ⟨k, t⟩)).1, ?_⟩⟩
 · intro x m y q e
   have v : (s, x) ∈ g.source := (i ⟨k, m⟩).2.2.1
   have l : (s, y) ∈ g.source := (i ⟨k, q⟩).2.2.1
   exact congrArg Prod.snd (g.injOn_source v l ((w v).symm.trans
         ((Prod.ext (show s = s from rfl) e).trans (w l))))
 intro x m; let q := i (show (s, x) ∈ _ from ⟨k, m⟩);
 refine Manifold.isLocalDiffeomorphAt_of_invertible_fderiv
   ((A.open_source.eventually_mem q.2.1).mono fun _ t => smoothAt_deform M t _) ?_
 rw [show fderiv ℝ (deform M A s) x = l (s, x) from fderiv_deform M (t := (s, x)) q.2.1]
 let H :=
   LinearMap.equivOfIsUnitDet (f := (l (s, x)).toLinearMap) (isUnit_iff_ne_zero.mpr q.2.2.2.ne')
 exact ⟨H.toContinuousLinearEquiv, ContinuousLinearMap.ext fun z => LinearMap.equivOfIsUnitDet_apply
     (isUnit_iff_ne_zero.mpr q.2.2.2.ne') z⟩

end
include a p d
lemma exists_framed_isotopy {U : Set AmbientSpace} (u : U∈𝓝 0) (r : 0 < (A.tangent 0).det) :
    ∃ (g : ℝ→LocalChart) (V : Set AmbientSpace),
  0 ∈ V ∧ FramedPath framedPlane framedPlane g V ∧ V ⊆ U ∧ (∀ t, g t '' V ⊆ U) ∧ V ⊆ A.source ∧
    (g 0 : AmbientSpace→AmbientSpace) = _root_.id ∧ (g 1 : AmbientSpace→ AmbientSpace) = A := by
 obtain ⟨M, s, j, w, z⟩ :=
   exists_linear_path ((preserves_plane_near a d p).self_of_nhds|>.2.2 (map_zero _))
     (show 0 < (fderiv ℝ A 0).det from (by rwa [tangent, mfderiv_eq_fderiv] at r))
 let D : ℝ×AmbientSpace→AmbientSpace := uncurry (deform M A)
 have Q : ∀ᶠ x in 𝓝 (0 : AmbientSpace), normalFactor (axial x) = 4 :=
   axial.continuous.continuousAt.eventually
     ((axial.map_zero.symm ▸ normalFactor_eventually_constant) : _)
 let R := {x | x∈U ∧ normalFactor (axial x)=4}; have q:R∈𝓝 (0:AmbientSpace) := Eventually.and u Q
 choose J v L m k using locally_injective_deform M s z a d R q
 let I := Icc (0 : ℝ) 1
 obtain ⟨T, i, K⟩ := isCompact_Icc.elim_nhds_subcover J (fun x (_ : x ∈ I) => v x)
 obtain ⟨V, t, l, B⟩ :=
   mem_nhds_iff.mp (((T.eventually_all (p := fun t x => x ∈ L t)).mpr fun t _ => m t).and
       (Eventually.and (show ∀ᶠ x in 𝓝 (0 : AmbientSpace), x ∈ R from q)
         (uniform_control M z a d p)))
 have N (x) (h : x ∈ V) :
     (∀ t ∈ T, x ∈ L t) ∧ x ∈ R ∧ x ∈ A.source ∧ ∀ i : ℝ, i ∈ I→ (x ∈ framedPlane.support ↔
         deform M A i x ∈ framedPlane.support) ∧ (x ∈ framedPlane.support→ normal.comp
         (fderiv ℝ (deform M A i) x) = normal) := t h
 let S := Real.smoothTransition
 have H (v : ℝ) : S v ∈ I := transition_mem v
 have i (x) :
     InjOn (deform M A (S x)) V ∧ V ⊆ (deform M A (S x) ⁻¹' R) ∧ ∀ z' ∈ V,
       IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (deform M A (S x)) z' := by
   obtain ⟨b, q, p⟩ := mem_iUnion₂.mp (K (H x))
   have e' : V ⊆ L b := fun _ h => (t h).1 _ q
   exact ⟨((k b _ p).1.mono e'), e'.trans (k b _ p).2.1, fun x h => (k b _ p).2.2 x (e' h)⟩
 let g :=
   fun v : ℝ => Manifold.InjectiveLocalDiffeomorph.toSmoothPartialEquiv (E := AmbientSpace)
     (T := AmbientSpace) (deform M A (S v)) V l (i v).1 (i v).2.2
 refine ⟨g, V, B, ?_, (fun _ x => (t x).2.1.1),
     (fun s => image_subset_iff.mpr fun _ x => ((i s).2.1 x).1), (fun _ h => (N _ h).2.2.1),
     funext ?_, funext ?_⟩
 · refine { isOpen := l, subset_source := fun _ => Subset.rfl, smooth := ?_, frame_comp_tangent := ?_ }
   · intro s' x h
     have m : ContDiffAt ℝ ∞ (fun z : ℝ × AmbientSpace => deform M A (S z.1) z.2) (s', x) :=
       let e : ContDiff ℝ ∞ (fun z : ℝ × AmbientSpace => (S z.1, z.2)) := ((show ContDiff ℝ ∞ S from Real.smoothTransition.contDiff).comp contDiff_fst).prodMk contDiff_snd;
       ((smoothAt_deform_family M s (t := (S s', x)) (N x h).2.2.1)).comp (f := fun z : ℝ × AmbientSpace => (S z.1, z.2)) (s', x) e.contDiffAt
     convert! m.contMDiffAt using 1 <;> first|exact Eq.symm modelWithCornersSelf_prod|exact chartedSpaceSelf_prod
   intro v x h; let a := S v; have g' : normalFactor (axial (deform M A a x)) = 4 := ((i v).2.1 h).2
   have j := N _ h; obtain ⟨s', k⟩ := j.2.2.2 a (H v)
   by_cases e : x ∈ framedPlane.support; swap
   · rw [framedPlane.frame_zero_off_support x e, framedPlane.frame_zero_off_support (g v x)
         (mt s'.2 e), ContinuousLinearMap.zero_comp]
   have f := framedPlane_frame (framedPlane_on.mp e); rw [j.2.1.2] at f
   have G' : framedPlane.frame (g v x)=(4:ℝ) • normal := by rw [show g v x=deform M A a x from rfl,framedPlane_frame (framedPlane_on.mp (s'.mp e)),g']
   have s : (g v).tangent x = fderiv ℝ (deform M A a) x := mfderiv_eq_fderiv
   rw [G', s, f, ContinuousLinearMap.smul_comp, k e]
 · intro x; change deform M A (S 0) x = x; rw [show S 0 = 0 from Real.smoothTransition.zero, deform, j]; simp
 intro x; change deform M A (S 1) x = A x; rw [show S 1 = 1 from Real.smoothTransition.one, deform, w]; simp

end

end OAI.Geometry.Skein.DiskLabels.LocalIsotopy

namespace OAI.Geometry.Skein.DiskLabels.FramedBall

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut CompactIsotopy

noncomputable section

open Compression ChartPath
variable {p : Surface} {B C D : EmbeddedBall ℬ} {W : Set AmbientSpace}

lemma frame_invariant (f : AmbientSpace≃ₘ[ℝ]AmbientSpace)
    (m : p.pushforward f.toPartialDiffeomorph = p) (x : AmbientSpace) :
 (p.frame (f x)).comp (f.toPartialDiffeomorph.tangent x) = p.frame x := by
 apply ContinuousLinearMap.ext; intro v; exact (DFunLike.congr_fun (congrFun (congrArg FramedSubmanifold.frame m.symm) _) _).trans (p.pushforward_frame_apply _ (by trivial) v)

lemma place_framedBall {f : AmbientSpace≃ₘ[ℝ] AmbientSpace} (i : CompactlyIsotopic f W)
    (j : p.pushforward f.toPartialDiffeomorph = p) (h : FramedBall p W B) :
    FramedBall p W (B.place f.toPartialDiffeomorph (i.preserves_orientation _)
        (fun _ _ => trivial)) := by
 refine ⟨?_, fun x a => ?_⟩
 · erw [EmbeddedBall.place_body]; exact image_subset_iff.mpr fun x s => (i.within Subset.rfl).2 (h.body_subset s)
 filter_upwards [h.near _ a, B.chart.open_source.mem_nhds (B.disk_subset_source a)] with y k v
 let b := B.chart; let F := f.toPartialDiffeomorph
 change (p.frame (f (b y))).comp ((b.trans F).tangent y) = _
 rw [tangent_trans b F ⟨v, trivial⟩, ← ContinuousLinearMap.comp_assoc, frame_invariant f j]; exact k

abbrev Isotopic (p : Surface) (W : Set AmbientSpace) (B C : EmbeddedBall ℬ) :=
  ∃ f : AmbientSpace≃ₘ[ℝ]AmbientSpace, ∃ t : CompactlyIsotopic f W,
    p.pushforward f.toPartialDiffeomorph = p ∧ (B.place f.toPartialDiffeomorph
      (t.preserves_orientation _) (fun _ _ => trivial)).SameGerm C

lemma isotopic_trans (v : Isotopic p W B C) (k : Isotopic p W C D) : Isotopic p W B D := by
 obtain ⟨f, v, m, e⟩ := v; obtain ⟨g, w, t, n⟩ := k
 exact ⟨f.trans g,
     v.comp
     w, by rw [←Diagram.surface_move_diff_comp p f g, m, t], fun x i => ((e x i).fun_comp g).trans (n x i)⟩

lemma isotopic_symm (v : Isotopic p W B C) : Isotopic p W C B := by
 obtain ⟨f, h, i, j⟩ := v; refine ⟨f.symm, h.inv, ?_, fun x k => (j x k).mono fun y w => (congrArg f.symm w.symm).trans (f.symm_apply_apply _)⟩
 exact (congrArg (fun t : Surface => t.pushforward f.symm.toPartialDiffeomorph) i).symm.trans
   (p.pushforward_diff_symm f)

variable (u : FramedBall p W B) (v : FramedBall p W C)
include u v
private lemma isotopy_relation (e : B.center ℬ = C.center ℬ) :
  let t := C.chart.trans B.chart.symm; 0 ∈ t.source ∧ t 0 = 0 ∧ ∀ᶠ x in 𝓝 0, LocalIsotopy.PreservesPlaneFrame t x := by
 intro t
 have i : 0∈unitBall:=by simp [unitBall,closedDisk]
 have g := B.disk_subset_source i; have m : C.chart 0 = B.chart 0 := e.symm
 have y : 0 ∈ t.source := ⟨C.disk_subset_source i, show C.chart 0 ∈ _ from (show C.chart 0 ∈ B.chart.target from m.symm ▸ B.chart.mem_target g)⟩; have b : t 0 = 0 := (congrArg B.chart.symm m).trans (B.chart.symm_apply_apply g)
 refine ⟨y, b, ?_⟩
 filter_upwards [t.open_source.mem_nhds y, v.near 0 i, t.continuousAt y |>.eventually (show ∀ᶠ z in 𝓝 (t 0), PullsFrame B.chart p z from (by rw [b]; exact u.near 0 i))] with x d p' j
 change (_ : _→L[ℝ]NormalPlane) = _
 rw [←j, ←p']; unfold t; rw [trans_apply, B.chart.apply_symm_apply (show C.chart x ∈ _ from d.2), tangent_trans C.chart B.chart.symm d]
 apply ContinuousLinearMap.ext; intro v; exact congrArg (p.frame _ ) ((B.chart.symm.tangentIso (show C.chart x ∈ B.chart.target from d.2)).symm_apply_apply (C.chart.tangent x v))

omit u v in
private lemma trans_framedPath {V : Set AmbientSpace} {c : ℝ→LocalChart}
    (h : FramedPath framedPlane framedPlane c V) (N : Set AmbientSpace) (w : N ⊆ B.chart.source)
    (d : ∀s, c s '' V ⊆ N) (m : ∀x ∈ N, PullsFrame B.chart p x) :
    FramedPath framedPlane p (fun i => (c i).trans B.chart) V := {
  isOpen := h.isOpen
  subset_source t _ j := ⟨h.subset_source _ j, w (d _ (mem_image_of_mem _ j))⟩
  smooth t x j := (B.chart.contMDiffAt (w (d _ (mem_image_of_mem _ j)))).comp
    (f := fun q : ℝ×AmbientSpace => c q.1 q.2) (t, x) (h.smooth t x j)
  frame_comp_tangent t x j := by
    rw [tangent_trans _ _ (show _ from (show x ∈ ((c t).trans B.chart).source from ⟨h.subset_source _ j, w (d t (mem_image_of_mem _ j))⟩)), trans_apply, ←ContinuousLinearMap.comp_assoc, show _ = _ from m (c t x) (d _ (mem_image_of_mem _ j)), h.frame_comp_tangent _ _ j] }

lemma isotopic_of_same_center (e : B.center ℬ = C.center ℬ) (o : IsOpen W) : Isotopic p W B C := by
 obtain ⟨N, t, s, m, H⟩ := u.neighborhood
 let M := C.chart.trans B.chart.symm
 obtain ⟨a, d, h⟩ := isotopy_relation u v e
 have i : 0∈unitBall:=by simp [unitBall,closedDisk]
 have j : ℬ.PreservesOrientation ℬ M :=
   ℬ.preservesOrientation_comp C.preserves_orientation
     (ℬ.preservesOrientation_symm B.preserves_orientation)
 let U := N∩ disk 4
 obtain ⟨g, V, w, z, P, k, D, l, b⟩ :=
   LocalIsotopy.exists_framed_isotopy a d h (U := U) ((t.inter Metric.isOpen_ball).mem_nhds
       ⟨s i, by simp⟩) ((ℬ.chart_preservesOrientation_iff _).1 j 0 a)
 obtain ⟨L, f, y⟩ :=
   Compression.exists_compression (z.isOpen.mem_nhds w) (isCompact_closedBall (0 : AmbientSpace) 1)
 have r : FramedPath framedPlane p (fun i => (g i).trans B.chart) V :=
   trans_framedPath z N m (fun t => (k t).trans inter_subset_left) H
 obtain ⟨F, I, Y, G⟩ :=
   r.extendsToIsotopy 0 1 ((isCompact_closedBall ..).image (Compression.compress L f).continuous) y
     (fun t => by
    refine (image_mono y).trans ?_
    rintro _ ⟨x, s, rfl⟩; exact u.body_subset (mem_image_of_mem _ (Metric.ball_subset_closedBall (k t (mem_image_of_mem _ s) |>.2)))) o
 refine isotopic_trans (B := B) (C := shrink B L f) (u.exists_shrinking_isotopy o L f)
   (isotopic_trans (D := C) (C := shrink C L f) ⟨F, I, Y, fun x p => ?_⟩
     (isotopic_symm (v.exists_shrinking_isotopy o L f)))
 have d : (Compression.compress L f) x ∈ V := y (mem_image_of_mem _ p)
 filter_upwards [(Compression.compress L f).continuous.continuousAt.eventually
     (G _ (mem_image_of_mem _ p)), (Compression.compress L f).continuous.continuousAt.eventually
     (z.isOpen.eventually_mem d)] with x i d
 let w := Compression.compress L f x
 change F (B.chart w) = C.chart w
 change F (B.chart (g 0 w)) = B.chart (g 1 w) at i
 rw [show g 0 w = w from congrFun l w, show g 1 w = _ from congrFun b w] at i
 exact i.trans (B.chart.apply_symm_apply (show C.chart w ∈ B.chart.target from (D d).2))

omit u v
private lemma exists_local_translation {R : Set AmbientSpace} (h : R∈𝓝 0) :
    ∀ᶠ x in 𝓝 (0 : AmbientSpace), x ∈ framedPlane.support→
    ∃ c : ℝ→LocalChart, ∃ U : Set AmbientSpace, 0 ∈ U ∧ FramedPath framedPlane framedPlane c U ∧
      (∀ t, c t '' U ⊆ R) ∧ c 0 0 = 0 ∧ c 1 0 = x := by
 have q : ∀ᶠ x in 𝓝 (0 : AmbientSpace), normalFactor (axial x) = 4 :=
   axial.continuous.continuousAt.eventually
     ((axial.map_zero.symm ▸ normalFactor_eventually_constant) : _)
 obtain ⟨z, a, d⟩ := Metric.mem_nhds_iff.mp (inter_mem h q)
 let U := Metric.ball (0 : AmbientSpace) (z/2)
 have l : (0 : AmbientSpace) ∈ U := Metric.mem_ball_self (half_pos a)
 filter_upwards [Metric.ball_mem_nhds (0 : AmbientSpace) (half_pos a)] with x m i
 let g (t : ℝ) := Real.smoothTransition t • x; let c (t : ℝ) : LocalChart := (ProductCharts.translate AmbientSpace (g t)).toPartialDiffeomorph
 have e t y (i : y ∈ U) : c t y ∈ Metric.ball 0 z := by
   apply mem_ball_zero_iff.mpr; change ‖y + Real.smoothTransition t • x‖ < _
   apply lt_of_le_of_lt (norm_add_le ..); rw [norm_smul_of_nonneg (transition_mem t).1]; linarith [mem_ball_zero_iff.mp i, mem_ball_zero_iff.mp m, mul_le_of_le_one_left (norm_nonneg x) (transition_mem t).2]
 have t (s:ℝ) (y:AmbientSpace) : normal (c s y)=normal y := by change normal (y+Real.smoothTransition s • x)=_; rw [map_add,map_smul,framedPlane_on.mp i,smul_zero,add_zero]
 have s : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.smul contDiff_const
 refine ⟨c, U, l, ?_, fun t => image_subset_iff.mpr fun _ w => (d (e _ _ w)).1, show 0+g 0 =
     0 by simp [g], show 0+g 1 = x by simp [g]⟩
 refine { isOpen := Metric.isOpen_ball, subset_source := fun _ => subset_univ _, smooth := ?_, frame_comp_tangent := ?_ }
 · exact fun _ _ _ => (contMDiff_snd.add (s.contMDiff.comp contMDiff_fst)).contMDiffAt
 intro s y p; have r : (c s).tangent y = ContinuousLinearMap.id ℝ AmbientSpace := by
   rw [tangent, mfderiv_eq_fderiv]; exact ((hasFDerivAt_id y).add_const (g s)).fderiv
 rw [r, ContinuousLinearMap.comp_id]; have k := t s y
 by_cases w : y ∈ framedPlane.support; swap
 · rw [framedPlane.frame_zero_off_support _ w, framedPlane.frame_zero_off_support]
   rw [framedPlane_on, k]; exact mt framedPlane_on.mpr w
 rw [framedPlane_frame (framedPlane_on.mp w), framedPlane_frame (k.trans (framedPlane_on.mp w)),
     show normalFactor (axial y) = 4 from (show normalFactor (axial y) =
       4 from (d (Metric.ball_subset_ball (half_le_self a.le) p)).2),
     show normalFactor (axial (c s y)) = 4 from (d (e _ _ p)).2]

include u
theorem isotopic_near (o : IsOpen W) :
    ∀ᶠ x in 𝓝 (B.center ℬ), x ∈ p.support → ∀ R : EmbeddedBall ℬ, FramedBall p W R→R.center ℬ =
      x→Isotopic p W B R := by
 obtain ⟨N, i, g, t, H⟩ := u.neighborhood
 have j : (0:AmbientSpace)∈unitBall := by simp [unitBall,closedDisk]
 let R := N ∩ disk 4
 have α : 0 ∈ R := ⟨g j, by simp⟩
 apply (B.chart.eventually_iff_comp (B.disk_subset_source j)).mpr
 filter_upwards [(i.inter Metric.isOpen_ball).mem_nhds α, exists_local_translation
     ((i.inter Metric.isOpen_ball).mem_nhds α)] with x p' k w S s h
 let T := B.chart
 have a : framedPlane.frame x ≠ 0 := by
   intro e; have m := H _ p'.1
   unfold PullsFrame at m; rw [e] at m
   refine (p.frame_ne.mpr w) (ContinuousLinearMap.ext fun y => ?_); obtain ⟨y, rfl⟩ := (B.chart.tangentIso (t p'.1)).surjective y; exact DFunLike.congr_fun m y
 obtain ⟨c, U, l, v, e', m, n⟩ := k (framedPlane.frame_ne.mp a)
 let V : ℝ→LocalChart := fun t => (c t).trans B.chart
 have γ' : FramedPath framedPlane p V U :=
   trans_framedPath v N t (fun t => (e' t).trans inter_subset_left) H
 obtain ⟨F, A, J, Q⟩ :=
   γ'.extendsToIsotopy 0 1 (W := W) (isCompact_singleton (x := 0)) (singleton_subset_iff.mpr l)
     (fun t => by
   rw [image_singleton]; exact singleton_subset_iff.mpr (u.body_subset (mem_image_of_mem _ (Metric.ball_subset_closedBall (e' t (mem_image_of_mem _ l)).2)))) o
 let C := B.place F.toPartialDiffeomorph (A.preserves_orientation _) (fun _ _ => trivial)
 have y : C.center ℬ = S.center ℬ := by
    rw [h, ←n]
    refine Eq.trans (b := F (V 0 0)) (congrArg (F ∘ B.chart) m.symm) (Q 0 rfl).self_of_nhds
 exact isotopic_trans (C := C) ⟨F, A, J, EmbeddedBall.SameGerm.refl _⟩
   ((place_framedBall A J u).isotopic_of_same_center s y o)

end

end OAI.Geometry.Skein.DiskLabels.FramedBall

namespace OAI.Geometry.Skein.DiskLabels

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut CompactIsotopy

noncomputable section

open ChartPath
namespace FramedBall
variable {W : Set AmbientSpace} {p : Surface} {B : EmbeddedBall ℬ} (e : FramedBall p W B)
include e
lemma moved_frame_eq (x : AmbientSpace) (i : x ∈ B.body) :
    (framedPlane.pushforward B.chart).frame =ᶠ[𝓝 x] p.frame := by
 obtain ⟨x, j, rfl⟩ := i; apply (B.chart.eventually_iff_comp (B.disk_subset_source j)).mpr
 filter_upwards [e.near x j, B.chart.open_source.mem_nhds (B.disk_subset_source j)] with y t i
 apply ContinuousLinearMap.ext; intro v
 obtain ⟨v, rfl⟩ := (B.chart.tangentIso i).surjective v
 exact (framedPlane.pushforward_frame_apply _ i v).trans (DFunLike.congr_fun t v).symm

lemma frame_eq_cone (x) (i : x ∈ B.boundary) :
    p.frame =ᶠ[𝓝 x] (unknot.cone.pushforward B.chart).frame := by
 apply EventuallyEq.trans (e.moved_frame_eq x (B.boundary_sub i)).symm
 obtain ⟨x, t, rfl⟩ := i; have p := B.disk_subset_source (Metric.sphere_subset_closedBall t)
 apply (B.chart.eventually_iff_comp p).mpr; have j : x ∉ disk 4 := fun h => ne_of_lt (show _ < _ from h) t
 filter_upwards [framedPlane_germ x j, B.chart.open_source.mem_nhds p] with y i s
 apply ContinuousLinearMap.ext; intro v; obtain ⟨v, rfl⟩ := (B.chart.tangentIso s).surjective v
 exact (framedPlane.pushforward_frame_apply _ s v).trans ((DFunLike.congr_fun i v).trans
     (unknot.cone.pushforward_frame_apply B.chart s v).symm)

def puncturedSurface :=
  BallSplitting.SheetGluing.sheet B.inside_open B.body_closed B.inside_sub
    (fun x (i : x ∈ B.body\ B.inside) => (e.frame_eq_cone x
        ( ((B.body_eq ▸ i.1) : x ∈ B.inside∪ B.boundary).resolve_left i.2)).symm)

lemma patch_in {x} (i : x ∈ B.body) :
    e.puncturedSurface.frame =ᶠ[𝓝 x] (unknot.cone.pushforward B.chart).frame :=
  BallSplitting.SheetGluing.inside _ _ _ _ i

lemma patch_out {x} (i : x ∉ B.inside) : e.puncturedSurface.frame=ᶠ[𝓝 x] p.frame :=
  BallSplitting.SheetGluing.outside _ _ _ _ i

lemma patch_view {j} {H} (x : H.Label unknot j) :
    (Slot.mk (H := H) B unknot j x).Matches e.puncturedSurface := by
 constructor
 · have p : B.center ℬ ∈ B.body := B.center_body _
   rw [←FramedSubmanifold.frame_ne, (e.patch_in p).self_of_nhds, FramedSubmanifold.frame_ne]; exact mt ((unknot.cone.mem_pushforward_apply B.chart (B.disk_subset_source (by simp : (0 : AmbientSpace) ∈ unitBall))).mp) unknot.zero_not_mem_cone
 intro z i u
 have t :=
   (B.chart.continuousAt (B.disk_subset_source i)).eventually (e.patch_in (mem_image_of_mem _ i))
 filter_upwards [B.chart.open_source.mem_nhds (B.disk_subset_source i), t] with r a b
 rw [show e.puncturedSurface.frame _ = _ from (show e.puncturedSurface.frame (B.chart r) =
       _ from b)]
 exact ContinuousLinearMap.ext fun v => unknot.cone.pushforward_frame_apply B.chart a v

end FramedBall

section kernel
open EulerShift
variable {L : FramedLink} {H : BallOperations}

lemma script_body (A : DiskReading.Filling H L) :
    A.body = EulerShift.ballSurface A.toIndexed.ball := by
 have e {H L} (u : DiskReading.IndexedFilling H L) :
     u.list.body = EulerShift.ballSurface u.ball := by
   unfold EulerShift.ballSurface Filling.body IndexedFilling.list; dsimp only; rw [slotInteriors_ofFn]; rfl
 exact (congrArg Filling.body A.toIndexed_list.symm).trans (e A.toIndexed)

private lemma degree_ball (J : DiskReading.IndexedFilling H L) :
    J.degree = (J.list.holes.map DiskReading.Slot.deg).sum+(0, H.qShift J.ball) := by
  rw [IndexedFilling.degree, outputDegree, show J.list.holes = List.ofFn J.slot from rfl, List.map_ofFn, List.sum_ofFn]; rfl

lemma degree_surface (J : DiskReading.Filling H L) (k : HasEulerShift H) :
    J.degree = (J.holes.map DiskReading.Slot.deg).sum+(0, -Topology.AlexanderSpanier.χ J.body) := by
  unfold DiskReading.Filling.degree; rw [degree_ball J.toIndexed, J.toIndexed_list, k J.toIndexed.ball, script_body]; rfl

def diskFilling : DiskReading.Filling H unknot := { holes := [], sheet := framedPlane, valid := {
 apart := List.Pairwise.nil
 fits:= by simp
 matching:=by simp
 outerCollar := framedPlane_germ
 compact:=by simp [slotInteriors]; exact compact_planeDisk } }

lemma planeDisk_euler_eq_one :
    Topology.AlexanderSpanier.HasEuler (framedPlane.support ∩ closedDisk 4 : Set AmbientSpace)
      1 := by
 let g : NormalPlane→L[ℝ] AmbientSpace :=
   splitCoordinates.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ..)
 have e(x): ‖g x‖=‖x‖ := by rw [norm_axial (g x) (normal_split_symm _), show axial (g x)=x from axial_split_symm _]
 have p : Isometry g := AddMonoidHomClass.isometry_of_norm _ e
 have t : g '' closedDisk 2 = framedPlane.support∩ closedDisk 4 := by
    ext x; constructor
    · rintro ⟨y, m, rfl⟩; exact ⟨framedPlane_on.mpr (normal_split_symm _), mem_closedBall_zero_iff.mpr (le_of_eq_of_le (e y) (mem_closedBall_zero_iff.mp m))⟩
    rintro ⟨y, h⟩; have i := framedPlane_on.mp y; exact ⟨axial x, mem_closedBall_zero_iff.mpr ((norm_axial x i) ▸ mem_closedBall_zero_iff.mp h), splitCoordinates.injective (by simp [g, splitCoordinates_apply, i])⟩
 rw [←t]; exact Topology.AlexanderSpanier.hasEuler_image p.isEmbedding (Topology.AlexanderSpanier.hasEuler_convex (isCompact_closedBall ..) (convex_closedBall (0 : NormalPlane) 1) ⟨0, by simp⟩)

lemma diskFilling_body : (diskFilling (H := H)).body = framedPlane.support∩closedDisk 4 := by
  simp [diskFilling, Filling.body, slotInteriors]

lemma diskFilling_degree (k : HasEulerShift H) : (diskFilling (H := H)).degree = (0, -1) := by
  rw [degree_surface _ k, diskFilling_body, planeDisk_euler_eq_one.2]; change ([] : List Bidegree).sum+(0, -1) = _; simp

end kernel

namespace Puncture
variable {H : BallOperations} {L : FramedLink} (f : DiskReading.Filling H L)

def holeBodies (l : List (DiskReading.Slot H)) := ⋃ t ∈ l, t.port.body

lemma holeBodies_append (a b : List (DiskReading.Slot H)) :
    holeBodies (a++b) = holeBodies a∪ holeBodies b := by
  ext; simp [holeBodies, or_and_right, exists_or]

@[simp] lemma holeBodies_singleton (t : DiskReading.Slot H) : holeBodies [t] = t.port.body := by
  simp [holeBodies]

lemma isClosed_holeBodies (l : List (DiskReading.Slot H)) : IsClosed (holeBodies l) :=
  l.finite_toSet.isClosed_biUnion fun i _ => i.port.body_closed

lemma subset_holeBodies {l : List (DiskReading.Slot H)} {p : DiskReading.Slot H} (h : p ∈ l) :
    p.port.body ⊆ holeBodies l :=
  fun _ i => mem_iUnion₂.mpr ⟨p, h, i⟩

lemma interiors_subset_bodies (l : List (DiskReading.Slot H)) : slotInteriors l ⊆ holeBodies l :=
  iUnion₂_subset fun i s => i.port.inside_sub.trans (subset_holeBodies s)

def usable := disk 4 \ holeBodies f.holes

lemma usable_open : IsOpen (usable f) := Metric.isOpen_ball.sdiff (isClosed_holeBodies _)

variable {B : EmbeddedBall ℬ} (e : FramedBall f.sheet (usable f) B)
include e
lemma body_subset_disk : B.body ⊆ disk 4 := e.body_subset.trans sdiff_subset

lemma disjoint_body : Disjoint (holeBodies f.holes) B.body :=
  Set.disjoint_right.mpr fun _ h => (e.body_subset h).2

private lemma support_after_puncture {j} (y : H.Label unknot j) :
 ((e.puncturedSurface).support ∩ (slotInteriors (Slot.mk B unknot j y:: f.holes))ᶜ)∩ closedDisk 4 =
   f.body \ B.inside := by
 rw [show Slot.mk B unknot j y:: f.holes = [_]++f.holes from rfl, slotInteriors_append,
     slotInteriors_one]
 ext x; by_cases t : x ∈ B.inside
 · exact iff_of_false (fun v => v.1.2 (Or.inl t)) (fun v => v.2 t)
 simp only [Filling.body, mem_inter_iff, ← FramedSubmanifold.frame_ne, mem_compl_iff, Set.mem_sdiff,
     (e.patch_out t).self_of_nhds, mem_union, show x ∉ (Slot.mk B unknot j y).port.inside from t,
     not_false_iff, false_or, and_true]

def insertLabel {j} (y : H.Label unknot j) : DiskReading.Filling H L where
 holes := Slot.mk B unknot j y::f.holes
 sheet := e.puncturedSurface
 valid := {
  apart := List.pairwise_cons.mpr ⟨fun a m => ((disjoint_body f e).symm.mono_right (subset_holeBodies m)), f.valid.apart⟩
  fits:=by intro s i; rcases List.mem_cons.mp i with a|a; rw [a]; exact body_subset_disk f e; exact f.valid.fits s a
  matching := by
    intro s i; rcases List.mem_cons.mp i with t|t; rw [t]; exact e.patch_view y
    exact DiskReading.Slot.Matches.congr s (f.valid.matching s t)
      (fun _ i => (e.patch_out (mt (fun x => B.inside_sub x) (Set.disjoint_left.mp
            (disjoint_body f e) (subset_holeBodies t i)))).symm)
  outerCollar := fun x i => (e.patch_out (mt (fun u => body_subset_disk f e (B.inside_sub u)) i)).trans (f.valid.outerCollar x i)
  compact:= by rw [support_after_puncture]; exact f.body_compact.inter_right B.inside_open.isClosed_compl }

lemma body_insertLabel {j} (y : H.Label unknot j) : (insertLabel f e y).body = f.body\ B.inside :=
  support_after_puncture f e y

lemma mem_body_iff (x : AmbientSpace) (i : x ∈ B.body) :
    x ∈ f.body ↔ x ∈ (framedPlane.pushforward B.chart).support := by
 have g : x ∈ disk 4 := body_subset_disk _ e i
 have k : x ∉ slotInteriors f.holes :=
   fun h => Set.disjoint_right.mp (disjoint_body f e) i (interiors_subset_bodies _ h)
 refine ⟨fun p => ?_, fun p => ?_⟩
 · rw [←FramedSubmanifold.frame_ne, (e.moved_frame_eq _ i).self_of_nhds]; exact f.sheet.frame_ne.mpr p.1.1
 rw [←FramedSubmanifold.frame_ne, (e.moved_frame_eq _ i).self_of_nhds, f.sheet.frame_ne] at p; exact ⟨⟨p, k⟩, Metric.ball_subset_closedBall g⟩

lemma degree_insertLabel (h : EulerShift.HasEulerShift H) {j} (y : H.Label unknot j) :
    (insertLabel f e y).degree = j+f.degree+(0, 1) := by
 let t := insertLabel f e y
 open EulerShift in
 have q : -(Topology.AlexanderSpanier.χ f.body) = -(Topology.AlexanderSpanier.χ t.body) - 1 := by
    let u := diskFilling (H := H)
    have V : u.body = framedPlane.support∩closedDisk 4 := diskFilling_body
    have Q := body_insertLabel f e y
    have h0 :
        ∀ (x : AmbientSpace) (i : x ∈ closedDisk 4), B.chart x ∈ f.body ↔ x ∈ framedPlane.support :=
      fun x i => (mem_body_iff f e _ (mem_image_of_mem _ i)).trans
        (framedPlane.mem_pushforward_apply _ (B.disk_subset_source i))
    have m : Disjoint B.inside (insertLabel f e y).body :=
      Set.disjoint_right.mpr fun x i => (show x ∈ f.body\ B.inside from Q ▸ i).2
    have K :
        f.body = (insertLabel f e y).body ∪ B.chart ''
          (EulerShift.ballSurface u.toIndexed.ball) := by
      rw [←script_body, V, Q]; ext x; constructor
      · intro i; by_cases k : x ∈ B.inside; swap; exact Or.inl ⟨i, k⟩
        obtain ⟨x, v, rfl⟩ := k; let j := Metric.ball_subset_closedBall v; exact Or.inr ⟨x, ⟨(h0 _ j).1 i, j⟩, rfl⟩
      rintro (⟨i,v⟩|⟨x,j,rfl⟩); exacts [i,(h0 x j.2).mpr j.1]
    have T :=
      shift_substitution B u.toIndexed.ball t.body_compact
        (script_body t ▸ ballSurface_finiteCohomology t.toIndexed.ball) m (fun x => by
       rw [show t.body = _ from Q, Set.mem_sdiff, and_iff_left
           (Set.disjoint_right.mp B.inside_disj_boundary (show B.chart x.val ∈
               B.boundary from mem_image_of_mem _ x.prop))]
       have i := Metric.sphere_subset_closedBall x.prop
       rw [h0 _ i, ← mem_ballSurface_iff u.toIndexed.ball, ← script_body, V]; exact (and_iff_left i).symm) K
    rw [ballShift, ←script_body, V, planeDisk_euler_eq_one.2] at T
    exact T
 rw [degree_surface _ h, degree_surface _ h, q, add_assoc, _root_.add_assoc]; change (j::_).sum+ _ = _; rw [List.sum_cons, add_assoc]
 congr 2; ext <;> simp [t]

lemma isotopic_insertLabel {C : EmbeddedBall ℬ} (k : FramedBall f.sheet (usable f) C) {j}
    (y : H.Label unknot j) (u : FramedBall.Isotopic f.sheet (usable f) B C) :
    Nonempty ((insertLabel f e y).Isotopy (insertLabel f k y)) := by
 obtain ⟨d, t, n, i⟩ := u
 let p := t.preserves_orientation ℬ
 let A := B.place d.toPartialDiffeomorph p (fun _ _ => trivial)
 have v (x : AmbientSpace) : d x ∈ C.inside ↔ x ∈ B.inside := by
   erw [←i.inside, EmbeddedBall.place_inside]; exact (show Injective d from d.injective).mem_set_image
 have m : ∀ x ∈ unitBall, (d ∘ B.chart)=ᶠ[𝓝 x] C.chart := i
 obtain ⟨K, γ', a, b, j⟩ := t
 have t' : CompactlyIsotopic d (usable f) := ⟨K, γ', a, b, j⟩
 refine ⟨{ e := d, positive := p, move := γ', slots := ?_, transportsSheet := ?_, fixed_off_disk := fun x l => ((a.isClosed).isOpen_compl.eventually_mem (mt (fun p => (b p).1) l : x ∈ Kᶜ)).mono fun y i t => j t y i }⟩
 · refine List.Forall₂.cons (show (Filling.shift (Slot.mk B unknot _ y) d _).Same
       (Slot.mk C unknot _ y) from ⟨rfl, i⟩) ?_
   have r :
       ∀ u : List (DiskReading.Slot H), (∀ x ∈ u, x ∈ f.holes)→ List.Forall₂ Slot.Same
         (u.map (Filling.shift · d p)) u := by
     intro u; induction u with
     | nil=> exact fun _=> .nil
     | cons s u ih =>
       intro g; refine List.Forall₂.cons (show Slot.Same (Filling.shift s d p) s from ⟨rfl, fun x j => ?_⟩) (ih fun _ v => g _ (List.mem_cons_of_mem _ v))
       have k : s.port.chart x ∈ holeBodies f.holes :=
         subset_holeBodies (g s (List.mem_cons_self)) (mem_image_of_mem _ j)
       exact (s.port.chart.continuousAt (s.port.disk_subset_source j)).eventually
         (t'.fixedNear (U := usable f) (fun a => a.2 k))
   exact r f.holes fun _ t => t
 change e.puncturedSurface.pushforward _ = k.puncturedSurface
 apply FramedSubmanifold.ext_frame; funext z; obtain ⟨z, rfl⟩ := d.surjective z; apply ContinuousLinearMap.ext; intro r
 let D := d.toPartialDiffeomorph; obtain ⟨w, rfl⟩ := (D.tangentIso (x := z) (by trivial)).surjective r
 apply Eq.trans (FramedSubmanifold.pushforward_frame_apply _ D (x := z) (by trivial) w); change e.puncturedSurface.frame z w = k.puncturedSurface.frame (d z) (D.tangent z w)
 by_cases K : z ∈ B.inside; swap
 · rw [(e.patch_out K).self_of_nhds, (k.patch_out (mt (v z).mp K)).self_of_nhds]
   exact (DFunLike.congr_fun (FramedBall.frame_invariant d n z) w).symm
 rw [(e.patch_in (B.inside_sub K)).self_of_nhds,
     (k.patch_in (C.inside_sub (v z|>.2 K))).self_of_nhds]
 obtain ⟨z, g, rfl⟩ := K; have u0 := Metric.ball_subset_closedBall g; have s := B.disk_subset_source u0
 obtain ⟨w, rfl⟩ := (B.chart.tangentIso s).surjective w
 have t := m z u0
 have H := tangent_congr (B.chart.trans D) C.chart t
 rw [tangent_trans _ _ (show z ∈ (B.chart.trans D).source from ⟨s, trivial⟩)] at H
 rw (transparency := .default) [show d (B.chart z) = C.chart z from t.self_of_nhds,
     show D.tangent _ _ = _ from DFunLike.congr_fun H w]
 exact (unknot.cone.pushforward_frame_apply _ s w).trans (unknot.cone.pushforward_frame_apply _
     (C.disk_subset_source u0) w).symm

end Puncture

end

end OAI.Geometry.Skein.DiskLabels
