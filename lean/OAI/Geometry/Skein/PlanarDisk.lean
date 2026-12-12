import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OAI.Geometry.Skein.CompactIsotopy
import OAI.Geometry.Skein.Sector.MeridianOperators

/-!
A planar disk with a fixed normal frame models local insertions. Smooth compression and tilted
stereographic coordinates give adapted disk charts.
-/

namespace OAI.Geometry.Skein.DiskLabels

open scoped ContDiff _root_.Manifold _root_.Topology Function RealInnerProductSpace Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open RadialCoordinates DiskReading IsotopySupport

noncomputable section

abbrev NormalPlane := Euclidean 2

abbrev SplitSpace := SliceModel 2

-- Explicit order. Norm squared = sum of norm squares.
open ProductCharts (axes)

private def splitSpace : AmbientSpace ≃ₗ[ℝ] SplitSpace := by
 refine {
  toFun := fun x => (axes.symm (x 0, x 1), axes.symm (x 2, x 3))
  invFun := fun z => (EuclideanSpace.equiv _ ℝ).symm ![z.1 0, z.1 1, z.2 0, z.2 1]
  left_inv:= fun x=> by ext i; fin_cases i <;> simp
  right_inv := fun z => Prod.ext (axes.symm_apply_apply _) (axes.symm_apply_apply _)
  map_add' := fun x y => Prod.ext (axes.symm.map_add (x 0, x 1) (y 0, y 1)) (axes.symm.map_add (x 2, x 3) (y 2, y 3))
  map_smul' := fun r x => Prod.ext (axes.symm.map_smul r (x 0, x 1)) (axes.symm.map_smul r (x 2, x 3)) }

def splitCoordinates : AmbientSpace ≃L[ℝ] SplitSpace := splitSpace.toContinuousLinearEquiv

def axial : AmbientSpace →L[ℝ] NormalPlane :=
  (ContinuousLinearMap.fst ..).comp splitCoordinates.toContinuousLinearMap

def normal : AmbientSpace →L[ℝ] NormalPlane :=
  (normalProjection 2).comp splitCoordinates.toContinuousLinearMap

@[simp] lemma axial_split_symm (z : SplitSpace) : axial (splitCoordinates.symm z) = z.1 :=
  congrArg Prod.fst (splitCoordinates.apply_symm_apply z)

@[simp] lemma normal_split_symm (z : SplitSpace) : normal (splitCoordinates.symm z) = z.2 :=
  congrArg Prod.snd (splitCoordinates.apply_symm_apply z)

lemma splitCoordinates_apply (z : AmbientSpace) : splitCoordinates z = (axial z, normal z) := rfl

lemma norm_split_symm_sq (z : SplitSpace) : ‖splitCoordinates.symm z‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
 rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
 simp [Fin.sum_univ_succ, splitCoordinates, splitSpace]; ring

lemma norm_sq (x : AmbientSpace) : ‖x‖^2 = ‖axial x‖^2+‖normal x‖^2 := by
  have h := norm_split_symm_sq (splitCoordinates x); rw [splitCoordinates.symm_apply_apply, splitCoordinates_apply] at h; exact h

lemma norm_axial (x : AmbientSpace) (e : normal x = 0) : ‖x‖ = ‖axial x‖ := by
 have k := norm_sq x; rw [e, norm_zero] at k; nlinarith [norm_nonneg x, norm_nonneg (axial x)]

private lemma exists_complementary_map (d : Euclidean 3 →L[ℝ] NormalPlane) (e : Surjective d) :
    ∃ f : Euclidean 3→L[ℝ] Euclidean 1, (f.prod d).IsInvertible := by
 let K := LinearMap.ker d.toLinearMap
 have j : Module.finrank ℝ K = 1 := by
  have t := d.toLinearMap.finrank_range_add_finrank_ker
  rw [(LinearMap.range_eq_top (f := d.toLinearMap)).mpr e] at t; unfold K; simp [Euclidean, NormalPlane] at t; exact Nat.add_left_cancel t
 let A : K ≃L[ℝ] Euclidean 1 :=
   ContinuousLinearEquiv.ofFinrankEq (by rw [j, finrank_euclideanSpace_fin])
 obtain ⟨v, w⟩ := Submodule.exists_isCompl K
 let f := A.toContinuousLinearMap.comp ((Submodule.projectionOnto K v w).toContinuousLinearMap)
 have i : Injective (f.prod d) := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x e => by
   have a : x ∈ K := (show d x = 0 from congrArg Prod.snd e)
   have t : A ⟨x, a⟩ = 0 :=
     (show f x = A ⟨x, a⟩ from congrArg A (Submodule.projectionOnto_apply_left w ⟨x, a⟩)).symm.trans
       (congrArg Prod.fst e)
   exact congrArg (fun z : K => z.val) ((A.map_eq_zero_iff).1 t))
 exact ⟨f, (LinearEquiv.ofBijective (f.prod d).toLinearMap ⟨i,
         (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
         (by simp [Euclidean, NormalPlane])).mp i⟩).toContinuousLinearEquiv, rfl⟩

def latitude (x : ThreeSphere) := normal x

lemma smooth_latitude : ContMDiff (𝓡 3) (𝓡 2) ∞ latitude :=
  normal.contDiff.contMDiff.comp RadialCoordinates.coe_smooth

lemma normal_radial : normal ∘ radial = fun p : ℝ×ThreeSphere => Real.exp p.1 • latitude p.2 :=
  funext fun _ => map_smul ..

private lemma normal_tangent_radial (x : SphereCylinder) (i : latitude x.2 = 0)
    (v : CylinderModel) :
 normal ((RadialCoordinates.radial.tangent x) v) = Real.exp x.1 • mfderiv (𝓡 3)
   (𝓡 2) latitude x.2 v.2 := by
  have j :
      mfderiv 𝓘(ℝ, CylinderModel) (𝓡 2) (normal ∘ radial) x = normal.comp (radial.tangent x) := by
    rw [mfderiv_comp _ (normal.contDiff.contMDiff.mdifferentiableAt (n:=∞) (by simp)) (Manifold.PartialDiffeomorph.mdifferentiableAt radial (by trivial)), mfderiv_eq_fderiv, normal.fderiv]; rfl
  have t := smooth_latitude.mdifferentiable (by simp)
  have d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 2) (normal ∘ radial) x := by
    rw [←modelWithCornersSelf_prod]; exact (normal.contDiff.contMDiff.mdifferentiableAt (n:=∞) (by simp)).comp _ (Manifold.PartialDiffeomorph.mdifferentiableAt radial (by trivial))
  have d0 := mfderiv_prod_eq_add_apply (v := v) d
  let f : ThreeSphere→NormalPlane := fun z => Real.exp x.1 • latitude z
  have τ : mfderiv (𝓡 3) (𝓡 2) f x.2 = (Real.exp x.1 • mfderiv (𝓡 3) (𝓡 2) latitude x.2) := by
    let W := Real.exp x.1 • ContinuousLinearMap.id ℝ NormalPlane
    change mfderiv (𝓡 3) (𝓡 2) (W ∘ latitude) x.2 = _
    rw [mfderiv_comp _ (W.contMDiff.mdifferentiableAt (n:=∞) (by simp)) (t _), mfderiv_eq_fderiv, W.fderiv]; exact ContinuousLinearMap.ext fun _ => rfl

  rw [normal_radial] at d0
  rw [show (fun t : ℝ => Real.exp t • latitude x.2) = (fun _ : ℝ => (0 : NormalPlane)) from funext
      fun _ => by rw [i, smul_zero], mfderiv_const, τ, ← modelWithCornersSelf_prod] at d0
  rw [normal_radial] at j
  refine (DFunLike.congr_fun j v).symm.trans (d0.trans ?_); exact (zero_add (Real.exp x.1 • (mfderiv (𝓡 3) (𝓡 2) latitude x.2 v.2 : NormalPlane) : NormalPlane))

private lemma surjective_derivative_latitude (x : ThreeSphere) (i : latitude x = 0) :
    Surjective (mfderiv (𝓡 3) (𝓡 2) latitude x) := by
 intro y; obtain ⟨v, p⟩ := (radial.tangentIso (x := (0, x)) (by trivial)).surjective (splitCoordinates.symm (0, y))
 refine ⟨v.2, ?_⟩; have z := normal_tangent_radial (0, x) i v
 change radial.tangent (0, x) v = _ at p; rw [p, normal_split_symm, Real.exp_zero, one_smul] at z; exact z.symm

open Classical in
set_option backward.isDefEq.respectTransparency false in
def unknot : FramedLink where
 sheet := {
   support := {x | latitude x=0}
   frame x := if latitude x = 0 then mfderiv (𝓡 3) (𝓡 2) latitude x else 0
   frame_zero_off_support _ h := ite_eq_right h
   exists_flattening_chart x h := by
     let F := latitude
     let q := ofChartAt (Euclidean 3) ThreeSphere x
     have i : x ∈ q.source := mem_ofChartAt_source ..
     obtain ⟨u, v⟩ :=
       exists_complementary_map (mfderiv (𝓡 3) (𝓡 2) latitude x)
         (surjective_derivative_latitude x h)
     let w := u.comp (q.symm.tangent (q x)); let φ (x : ThreeSphere) : SliceModel 1 := (w (q x), latitude x)
     have t (y : ThreeSphere) (p : y ∈ q.source) : ContMDiffAt (𝓡 3) 𝓘(ℝ, SliceModel 1) ∞ φ y := by
       have a := (w.contMDiff.contMDiffAt.comp y (q.contMDiffAt p)).prodMk (smooth_latitude y)
       rw [←modelWithCornersSelf_prod] at a; convert! a using 1; exact chartedSpaceSelf_prod.symm
     have d :=
       mfderiv_prodMk (w.contMDiff.contMDiffAt.comp _ (q.contMDiffAt i)|>.mdifferentiableAt (n:=∞)
           (by simp)) (smooth_latitude.contMDiffAt (x := x)|>.mdifferentiableAt (by simp))
     have m : mfderiv (𝓡 3) 𝓘(ℝ, SliceModel 1) φ x = u.prod (mfderiv (𝓡 3) (𝓡 2) latitude x) := by
       have a : mfderiv (𝓡 3) (𝓡 1) (w ∘ q) x = u := by
         rw [mfderiv_comp x (w.contMDiff.mdifferentiableAt (n:=∞) (by simp)) (Manifold.PartialDiffeomorph.mdifferentiableAt q i), mfderiv_eq_fderiv, w.fderiv]; exact ContinuousLinearMap.ext fun y => congrArg u ((q.tangentIso i).symm_apply_apply y)
       rw [a, ←modelWithCornersSelf_prod] at d; convert! d using 2; exact chartedSpaceSelf_prod.symm
     obtain ⟨c, s, r⟩ :=
       Manifold.isLocalDiffeomorphAt_of_invertible_mfderiv (x := x) (f := φ)
         ((q.open_source.eventually_mem i).mono t) (m.symm ▸ v)
     refine ⟨c, s, fun y i => ?_⟩
     have f : (c y).2 = latitude y := congrArg Prod.snd (r i).symm
     refine ⟨by rw [f]; rfl, fun p => ?_⟩; erw [ite_eq_left (show latitude y = 0 from p)]
     have k : latitude =ᶠ[𝓝 y] (normalProjection 1) ∘ c :=
       (c.open_source.eventually_mem i).mono fun z t => congrArg Prod.snd (r t)
     rw [k.mfderiv_eq,mfderiv_comp y ((normalProjection 1).contMDiff.mdifferentiableAt (n:=∞) (by simp)) (Manifold.PartialDiffeomorph.mdifferentiableAt c i), mfderiv_eq_fderiv, (normalProjection 1).fderiv]; rfl }
 closed := isClosed_eq smooth_latitude.continuous continuous_const

lemma unknot_on {x : ThreeSphere} : x ∈ unknot.sheet.support ↔ normal x = 0 := Iff.rfl

protected def radialCutoff (r : ℝ) := Real.smoothTransition (4*r-1)

def radialFactor (r : ℝ) := (4 : ℝ) - DiskLabels.radialCutoff r*(4-r⁻¹)

private lemma radialFactor_eq_four {r : ℝ} (h : r ≤ 1/4) : radialFactor r = 4 := by
  rw [radialFactor, DiskLabels.radialCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul,
      sub_zero]

private lemma radialFactor_eq_inv {r : ℝ} (h : 1/2 ≤ r) : radialFactor r = r⁻¹ := by
  rw [radialFactor, DiskLabels.radialCutoff, Real.smoothTransition.one_of_one_le (by linarith)]; ring

private lemma antitone_radialFactor : Antitone radialFactor := by
 intro x y i; by_cases v : y ≤ 1/4
 · rw [radialFactor_eq_four v, radialFactor_eq_four (i.trans v)]
 have part (t : ℝ) (h : 1/4 < t) : 0 ≤ 4 - t⁻¹ := by
   have w : 0<t := by linarith
   have p := (inv_lt_inv₀ w (show 0 < (1 : ℝ)/4 by norm_num)).mpr h
   norm_num at p; linarith
 have d (t : ℝ) : 0 ≤ DiskLabels.radialCutoff t := Real.smoothTransition.nonneg _
 by_cases k : x ≤ 1/4
 · rw [radialFactor_eq_four k]; exact sub_le_self _ (mul_nonneg (d _) (part y (lt_of_not_ge v)))
 have w (r : ℝ) (h: ¬r≤1/4) : 0<r := by linarith
 exact sub_le_sub_left (mul_le_mul (Real.smoothTransition.monotone (by linarith : 4*x-1 ≤ 4*y-1))
     (sub_le_sub_left ((inv_le_inv₀ (w y v) (w x k)).mpr i) 4) (part x (lt_of_not_ge k)) (d y)) _

private lemma radialFactor_pos (r : ℝ) : 0 < radialFactor r := by
 by_cases i : 1/2 ≤ r
 · rw [radialFactor_eq_inv i]; exact inv_pos.mpr (by linarith)
 have h := antitone_radialFactor (le_of_lt (lt_of_not_ge i)); rw [radialFactor_eq_inv le_rfl] at h; linarith

def normalFactor (z : NormalPlane) := radialFactor ‖z‖

lemma normalFactor_pos (z : NormalPlane) : 0 < normalFactor z := radialFactor_pos _

lemma normalFactor_le {x y : NormalPlane} (h : ‖y‖ ≤ ‖x‖) : normalFactor x ≤ normalFactor y :=
  antitone_radialFactor h

lemma normalFactor_eq_four {z : NormalPlane} (i : ‖z‖ ≤ 1/4) : normalFactor z = 4 :=
  radialFactor_eq_four i

lemma normalFactor_eq_inv {z : NormalPlane} (i : 1/2 ≤ ‖z‖) : normalFactor z = ‖z‖⁻¹ :=
  radialFactor_eq_inv i

lemma normalFactor_eventually_constant : ∀ᶠ z : NormalPlane in 𝓝 0, normalFactor z = 4 :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖(0 : NormalPlane)‖ <
          1/4 by norm_num))).mono fun _ i => normalFactor_eq_four ((show _ < _ from i).le)

@[fun_prop] lemma smooth_normalFactor : ContDiff ℝ ∞ normalFactor := by
 rw [contDiff_iff_contDiffAt]; intro x; by_cases i : x = 0
 · subst x; exact contDiffAt_const.congr_of_eventuallyEq normalFactor_eventually_constant
 have v : ContDiffAt ℝ ∞ (fun q : NormalPlane=>‖q‖) x := contDiffAt_norm ℝ i
 unfold normalFactor radialFactor DiskLabels.radialCutoff; exact contDiffAt_const.sub ((Real.smoothTransition.contDiff.contDiffAt.comp x ((contDiffAt_const.mul v).sub contDiffAt_const)).mul (contDiffAt_const.sub (v.inv (norm_ne_zero_iff.mpr i))))

private def rescaleNormal : SplitSpace≃ₘ[ℝ]SplitSpace where
 toFun z := (z.1, normalFactor z.1 • z.2)
 invFun z := (z.1, (normalFactor z.1)⁻¹ • z.2)
 left_inv z := Prod.ext rfl (inv_smul_smul₀ (normalFactor_pos z.1).ne' _)
 right_inv z := Prod.ext rfl (smul_inv_smul₀ (normalFactor_pos z.1).ne' _)
 contMDiff_toFun := (contDiff_fst.prodMk ((smooth_normalFactor.comp contDiff_fst).smul contDiff_snd)).contMDiff
 contMDiff_invFun := (contDiff_fst.prodMk (((smooth_normalFactor.comp contDiff_fst).inv (fun x => (normalFactor_pos x.1).ne')).smul contDiff_snd)).contMDiff

def flatten : AmbientSpace≃ₘ[ℝ] SplitSpace := splitCoordinates.toDiffeomorph.trans rescaleNormal

lemma flatten_e (x : AmbientSpace) : flatten x = (axial x, normalFactor (axial x) • normal x) := rfl

@[simp] lemma flatten_0 : flatten 0 = 0 := by rw [flatten_e, map_zero, map_zero, smul_zero]; rfl

@[simp] lemma flatten_symm_0 : flatten.symm 0 = 0 :=
  flatten.injective (((flatten.apply_symm_apply 0).trans flatten_0.symm))

def framedPlane :=
  (FramedSubmanifold.slice (d := 2) 0).pushforward flatten.symm.toPartialDiffeomorph

lemma framedPlane_on {x : AmbientSpace} : x ∈ framedPlane.support ↔ normal x = 0 := by
 rw [framedPlane, (FramedSubmanifold.slice 0).mem_pushforward _ (by trivial)]
 exact smul_eq_zero.trans (or_iff_right (normalFactor_pos (axial x)).ne')

set_option backward.isDefEq.respectTransparency false in
lemma framedPlane_frame {x : AmbientSpace} (e : normal x = 0) :
    framedPlane.frame x = normalFactor (axial x) • normal := by
 rw [framedPlane, FramedSubmanifold.pushforward_frame _ _ (by trivial)]
 have t : (FramedSubmanifold.slice 0).frame (flatten x) = normalProjection 2 :=
   ite_eq_left (smul_zero _|> Eq.trans (congrArg (normalFactor (axial x) • ·) e))
 change ((FramedSubmanifold.slice 0).frame (flatten x)).comp
   (mfderiv (𝓡 4) 𝓘(ℝ, SplitSpace) flatten x) = _
 rw [t, mfderiv_eq_fderiv]
 let f : AmbientSpace→NormalPlane := (normalProjection 2) ∘ flatten
 have a : DifferentiableAt ℝ (flatten : AmbientSpace→ SplitSpace) x :=
   mdifferentiableAt_iff_differentiableAt.mp (flatten.contMDiff.mdifferentiable (by simp) x)
 have s : fderiv ℝ f x = (normalProjection 2).comp (fderiv ℝ flatten x) :=
   (fderiv_comp _ (normalProjection 2).differentiableAt a).trans
     (by rw [(normalProjection 2).fderiv])
 have d : DifferentiableAt ℝ (normalFactor ∘ axial) x :=
   ((smooth_normalFactor.comp axial.contDiff).differentiable (by simp)) _
 rw (transparency := .default) [←s, show f = fun x : AmbientSpace => normalFactor (axial x) • normal x from rfl, (d.hasFDerivAt.smul (normal.hasFDerivAt)).fderiv, e]; simp

lemma framedPlane_eq_cone {x : AmbientSpace} (h : 1/2 ≤ ‖x‖) :
    framedPlane.frame x = unknot.cone.frame x := by
 have i : x ∈ radial.target := (show x ≠ 0 from fun m => by subst x; simp at h ; linarith)
 obtain ⟨x, k, v⟩ :=
   (show ∃ y ∈ radial.source, radial y = x from ⟨radial.symm x, radial.mem_source i,
         radial.apply_symm_apply i⟩)
 subst_vars
 by_cases t : latitude x.2 = 0
 · have j : normal (radial x) = 0 := (congrFun normal_radial x).trans (by rw [t, smul_zero])
   rw [framedPlane_frame j, normalFactor_eq_inv ((norm_axial _ j) ▸ h), ← norm_axial _ j,
       norm_radial]
   ext v : 1; obtain ⟨v, rfl⟩ := (radial.tangentIso k).surjective v
   change (Real.exp x.1)⁻¹ • normal (radial.tangent x v) = _
   rw [normal_tangent_radial x t v]; apply Eq.trans (b := mfderiv (𝓡 3) (𝓡 2) latitude x.2 v.2) (inv_smul_smul₀ (Real.exp_ne_zero _) _); exact ((unknot.cone_frame x.1 x.2 v).trans (DFunLike.congr_fun (show unknot.sheet.frame x.2 = _ from (show unknot.sheet.frame x.2 = mfderiv (𝓡 3) (𝓡 2) latitude x.2 from ite_eq_left t)) _)).symm
 rw [framedPlane.frame_zero_off_support, unknot.cone.frame_zero_off_support]
 · intro v; exact t ((unknot.cone_radial ..).mp v)
 rw [framedPlane_on]; rw [show normal _ = _ from congrFun normal_radial x]; exact smul_ne_zero (Real.exp_ne_zero _) t

lemma framedPlane_germ (x : AmbientSpace) (i : x ∉ disk 4) :
    framedPlane.frame=ᶠ[𝓝 x] unknot.cone.frame := by
 have v : ‖x‖ ≥ 1 := not_lt.mp (fun v => i (mem_ball_zero_iff.mpr v))
 filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (show 1/2 <
         ‖x‖ by linarith))] with y p
 exact framedPlane_eq_cone (show _ < _ from p).le

lemma framedPlane_closed : IsClosed framedPlane.support := by
  rw [show framedPlane.support = normal ⁻¹' {0} from Set.ext fun x => framedPlane_on]; exact isClosed_singleton.preimage normal.continuous

lemma compact_planeDisk : IsCompact (framedPlane.support∩closedDisk 4) :=
  isCompact_iff_compactSpace.mpr
    (by apply isCompact_iff_compactSpace.mp; rw [inter_comm]; exact (isCompact_closedBall ..).inter_right framedPlane_closed)

end

end OAI.Geometry.Skein.DiskLabels

namespace OAI.Geometry.Skein.DiskLabels.Compression

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open DiskReading SeparatingCut IsotopySupport

noncomputable section

open ProductCharts (axes)

def rate := Ioc (0 : ℝ) 1

lemma one_rate : 1 ∈ rate := ⟨zero_lt_one, le_rfl⟩

def scalarMap (s y : ℝ) := s*y + (1-s)*s*Real.arctan (y/s)

section scale
variable (s : ℝ) (b : s ∈ rate)
attribute [local fun_prop] Real.contDiff_arctan
lemma scalarMap_zero : scalarMap s 0 = 0 := by simp [scalarMap]

lemma scalarMap_one {y} : scalarMap 1 y = y := by simp [scalarMap]
include b
omit b in
lemma smooth_scalarMap : ContDiff ℝ ∞ (scalarMap s) := by unfold scalarMap; fun_prop

omit b in
lemma deriv_scalarMap (x : ℝ) : deriv (scalarMap s) x = s + (1-s)*s *((1 + (x/s)^2)⁻¹*s⁻¹) := by
 have a := (hasDerivAt_id' x).const_mul s; have v := (hasDerivAt_id' x).div_const s
 have t := (Real.hasDerivAt_arctan' (x/s)).comp x v; exact (a.add (t.const_mul _)).deriv.trans (by simp)

lemma deriv_scalarMap_pos : ∀ x, 0 < deriv (scalarMap s) x := by
 intro x; rw [deriv_scalarMap s]; have a : 0 < s := b.1
 apply add_pos_of_pos_of_nonneg a; refine mul_nonneg (mul_nonneg (sub_nonneg.mpr b.2) a.le) ?_; positivity

lemma deriv_scalarMap_zero : deriv (scalarMap s) 0 = 1 := by
  rw [deriv_scalarMap s]; have p := b.1; simp; field_simp; ring

lemma strictMono_scalarMap : StrictMono (scalarMap s) :=
  strictMono_of_deriv_pos (deriv_scalarMap_pos s b)

lemma surjective_scalarMap : Surjective (scalarMap s) := by
 apply (smooth_scalarMap s).continuous.surjective
 · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop b.1)
   filter_upwards [eventually_ge_atTop (0 : ℝ)] with y t
   exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr b.2) b.1.le)
       (Real.arctan_nonneg.mpr (div_nonneg t b.1.le)))
 refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot b.1)
 filter_upwards [eventually_le_atBot (0 : ℝ)] with y t
 exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
     (mul_nonneg (sub_nonneg.mpr b.2) b.1.le) (Real.arctan_le_zero.mpr
       (div_nonpos_of_nonpos_of_nonneg t b.1.le)))

lemma abs_scalarMap_le (x : ℝ) : |scalarMap s x| ≤ |x| := by
  have t (x : ℝ) : deriv (scalarMap s) x ≤ 1 := by
    have p : 0 < s := b.1
    rw [deriv_scalarMap s, show (1-s)*s *((1+(x/s)^2)⁻¹*s⁻¹) = (1-s)*(1+(x/s)^2)⁻¹ by field_simp]
    have h : (1-s)*(1+(x/s)^2)⁻¹ ≤ 1-s := mul_le_of_le_one_right (sub_nonneg.mpr b.2) (by rw [inv_le_one₀ (by positivity)]; nlinarith)
    linarith
  have v : LipschitzWith 1 (scalarMap s) :=
    lipschitzWith_of_nnnorm_deriv_le (smooth_scalarMap s|>.differentiable (by simp)) fun z => by
    rw [←NNReal.coe_le_coe]; push_cast; simp only [Real.norm_eq_abs, abs_of_pos (deriv_scalarMap_pos s b z)]; exact t z
  simpa [scalarMap_zero] using v.dist_le_mul x 0

lemma abs_scalarMap_bound (x:ℝ) : |scalarMap s x| ≤ s*(|x|+π/2) := by
 have a : 0 ≤ (1-s)*s := mul_nonneg (sub_nonneg.mpr b.2) b.1.le
 calc
 _ ≤ |s*x| + |((1-s)*s)*Real.arctan (x/s)| := abs_add_le ..
 _ ≤ s * |x| + (1-s)*s*(π/2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg b.1.le, abs_of_nonneg a]; gcongr; exact (abs_lt.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (x/s)], Real.arctan_lt_pi_div_two _⟩).le
 _ ≤ s*(|x|+π/2) := by nlinarith [Real.pi_pos, mul_nonneg (sq_nonneg s) Real.pi_pos.le]

lemma invertible_derivative (x : ℝ) : (fderiv ℝ (scalarMap s) x).IsInvertible := by
 let f := fderiv ℝ (scalarMap s) x; have h : 0 < f 1 := deriv_scalarMap_pos s b x
 have p : Injective f.toLinearMap :=
   LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun y z => by
    change f y = 0 at z
    have j : y*f 1=0 := (map_smul f y 1).symm.trans (by simpa); exact (mul_eq_zero.mp j).resolve_right h.ne'))
 exact ⟨(LinearEquiv.ofBijective f.toLinearMap ⟨p, (LinearMap.injective_iff_surjective
         (f := f.toLinearMap)).mp p⟩).toContinuousLinearEquiv, rfl⟩

def scalarDiffeomorph : ℝ ≃ₘ[ℝ] ℝ :=
  (show IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (scalarMap s) from fun x => Manifold.isLocalDiffeomorphAt_of_invertible_fderiv
      (Eventually.of_forall (fun _ => (smooth_scalarMap s).contDiffAt))
      (invertible_derivative s b x)).diffeomorphOfBijective ⟨(strictMono_scalarMap s b).injective,
      surjective_scalarMap s b⟩

end scale

-- Π-mode diffeo for normal adjustment.
section shrink
variable (s : ℝ) (b : s ∈ rate)

private def pair : (ℝ×ℝ) ≃ₘ[ℝ] (ℝ×ℝ) := by
 let D := scalarDiffeomorph s b; refine { toEquiv := Equiv.prodCongr D.toEquiv D.toEquiv, contMDiff_toFun := (ContDiff.prodMap (smooth_scalarMap s) (smooth_scalarMap s) |>.contMDiff), contMDiff_invFun := ?_ }
 have k := contMDiff_iff_contDiff.mp D.symm.contMDiff; exact (ContDiff.prodMap k k).contMDiff

private def normalMap := (axes.toDiffeomorph.trans (pair s b)).trans axes.symm.toDiffeomorph

lemma normalMap_apply (x : NormalPlane) :
    normalMap s b x = axes.symm (scalarMap s (x 0), scalarMap s (x 1)) := rfl

private lemma normalMap_zero : normalMap s b 0 = 0 := by rw [normalMap_apply]; simp [scalarMap_zero]

private lemma fderiv_normalMap_zero :
    fderiv ℝ (normalMap s b) 0 = ContinuousLinearMap.id ℝ NormalPlane := by
 let A : ℝ→L[ℝ] ℝ := ContinuousLinearMap.id ..
 have k : HasFDerivAt (scalarMap s) A 0 := by
   have d := ((smooth_scalarMap s).differentiable (by simp) 0).hasDerivAt
   rw [deriv_scalarMap_zero s b] at d; exact d.hasFDerivAt.congr_fderiv (by ext; simp [A])
 have r : HasFDerivAt (pair s b) (A.prodMap A) (axes (0:NormalPlane)) := by rw [map_zero]; exact HasFDerivAt.prodMap (0,0) k k
 rw [show fderiv ℝ (normalMap s b) 0 = (axes.symm.toContinuousLinearMap.comp ((A.prodMap A).comp axes.toContinuousLinearMap)) from (axes.symm.hasFDerivAt.comp (0 : NormalPlane) (r.comp _ axes.hasFDerivAt)).fderiv]; exact ContinuousLinearMap.ext fun x => axes.symm_apply_apply x

private abbrev dilation : NormalPlane ≃L[ℝ] NormalPlane :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 s b.1.ne')

private def splitMap : SplitSpace≃ₘ[ℝ] SplitSpace := by
 let d : NormalPlane≃ₘ[ℝ]NormalPlane := (dilation s b).toDiffeomorph; let v := normalMap s b
 exact { toEquiv := Equiv.prodCongr d.toEquiv v.toEquiv
         contMDiff_toFun := ((contMDiff_iff_contDiff.mp d.contMDiff).prodMap (contMDiff_iff_contDiff.mp v.contMDiff)).contMDiff
         contMDiff_invFun := ((contMDiff_iff_contDiff.mp d.symm.contMDiff).prodMap (contMDiff_iff_contDiff.mp v.symm.contMDiff)).contMDiff }

private lemma splitMap_mem_slice {x : SplitSpace} :
    x ∈ (FramedSubmanifold.slice (d := 2) 0).support ↔ splitMap s b x ∈
      (FramedSubmanifold.slice (d := 2) 0).support := by
 change x.2 = 0 ↔ normalMap s b x.2 = 0; exact ⟨fun v => by rw [v, normalMap_zero], fun v => (normalMap s b).injective (v.trans (normalMap_zero _ _).symm)⟩

private lemma splitMap_preserves_frame :
    (FramedSubmanifold.slice (d := 2) 0).pushforward (splitMap s b).toPartialDiffeomorph =
      (FramedSubmanifold.slice (d := 2) 0) := by
 let J := splitMap s b; let V := FramedSubmanifold.slice (d := 2) 0
 change V.pushforward _ = V
 apply FramedSubmanifold.ext
 · rw [FramedSubmanifold.pushforward_diff_support]; ext x; obtain ⟨x, rfl⟩ := J.surjective x; change J x ∈ J '' V.support ↔ J x ∈ V.support; rw [(show Injective J from J.injective).mem_set_image]; exact splitMap_mem_slice s b
 intro x t; obtain ⟨x, rfl⟩ := J.surjective x; obtain hx := (V.mem_pushforward_apply J.toPartialDiffeomorph (show x ∈ _ from trivial)).1 t
 change x.2 = 0 at hx; apply ContinuousLinearMap.ext; intro v; obtain ⟨v, rfl⟩ := (J.toPartialDiffeomorph.tangentIso (x := x) (by trivial)).surjective v
 rw (transparency := .default) [tangentIso_apply, V.pushforward_frame_apply J.toPartialDiffeomorph (show x ∈ _ from Set.mem_univ x) v, show V.frame x = Skein.normalProjection 2 from ite_eq_left hx, show V.frame (J x) = Skein.normalProjection 2 from ite_eq_left ((splitMap_mem_slice s b).mp (show x ∈ V.support from hx)) ]; change v.2 = _
 let u : HasFDerivAt (normalMap s b) (ContinuousLinearMap.id ℝ NormalPlane) x.2 := by
   rw [hx, ←fderiv_normalMap_zero s b]; exact (contMDiff_iff_contDiff.mp (normalMap s b).contMDiff).differentiable (by simp) _|>.hasFDerivAt
 rw [tangent, mfderiv_eq_fderiv]
 exact congrArg (fun w : SplitSpace→L[ℝ] SplitSpace => Skein.normalProjection 2 (w v))
   ((HasFDerivAt.prodMap x (dilation s b).hasFDerivAt u).fderiv).symm

def compress := (flatten.trans (splitMap s b)).trans flatten.symm

lemma compress_e (x : AmbientSpace) :
    Compression.compress s b x = flatten.symm (s • (flatten x).1, normalMap s b (flatten x).2) :=
      rfl

lemma compress_full (x : AmbientSpace) :
    Compression.compress s b x = splitCoordinates.symm (s • axial x,
        (normalFactor (s • axial x))⁻¹ • normalMap s b (normalFactor (axial x) • normal x)) := rfl

@[simp] lemma compress_0 : Compression.compress s b 0 = 0 := by
  rw [compress_e, flatten_0]; simp [normalMap_zero]; exact flatten_symm_0

omit b s in
lemma compress_at (x : AmbientSpace) : Compression.compress 1 one_rate x = x := by
  simp only [compress_e, normalMap_apply, scalarMap_one, one_smul, ← show ∀ x : NormalPlane, axes x = (x 0, x 1) from fun _ => rfl, axes.symm_apply_apply]; exact flatten.symm_apply_apply x

lemma compress_preserves_plane :
    framedPlane.pushforward (Compression.compress s b).toPartialDiffeomorph = framedPlane := by
 let J := splitMap s b; let G := FramedSubmanifold.slice (d := 2) 0
 have m : flatten.symm.trans (Compression.compress s b) = J.trans flatten.symm := by ext x : 1; exact congrArg (flatten.symm ∘ J) (flatten.apply_symm_apply x)
 have r {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
     [NormedSpace ℝ Z] (f : SplitSpace≃ₘ[ℝ] Y) (g : Y≃ₘ[ℝ] Z) :
     (G.pushforward f.toPartialDiffeomorph).pushforward g.toPartialDiffeomorph =
       G.pushforward (f.trans g).toPartialDiffeomorph := by
   rw [FramedSubmanifold.pushforward_pushforward]; apply FramedSubmanifold.ext
   · simp only [FramedSubmanifold.pushforward, trans_source, ofDiffeomorph_source, preimage_univ,
         univ_inter]
     rfl
   intro x p; rw [FramedSubmanifold.pushforward_frame _ _ (by simp), FramedSubmanifold.pushforward_frame _ _ (by simp)]; rfl
 rw [framedPlane, r _ _, m, ←r _ _, show G.pushforward J.toPartialDiffeomorph =
     _ from splitMap_preserves_frame s b]

include b
lemma norm_normalMap_le (x : NormalPlane) : ‖normalMap s b x‖ ≤ ‖x‖ := by
 rw [normalMap_apply]; apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
 simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
 nlinarith [abs_scalarMap_le s b (x 0), abs_scalarMap_le s b (x 1), abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (scalarMap s (x 0)), abs_nonneg (scalarMap s (x 1)), sq_abs (x 0), sq_abs (x 1), sq_abs (scalarMap s (x 0)), sq_abs (scalarMap s (x 1))]

lemma norm_compress_le (x : AmbientSpace) : ‖Compression.compress s b x‖ ≤ ‖x‖ := by
 have j : ‖s • axial x‖ ≤ ‖axial x‖ := by rw [norm_smul_of_nonneg b.1.le]; exact mul_le_of_le_one_left (norm_nonneg _) b.2
 let y := (normalFactor (s • axial x))⁻¹
 have v : ‖y • normalMap s b (normalFactor (axial x) • normal x)‖ ≤ ‖normal x‖ := by
   rw [norm_smul_of_nonneg (inv_nonneg.mpr (normalFactor_pos _).le)]
   refine (mul_le_mul (le_rfl) (norm_normalMap_le s b _) (norm_nonneg _)
       (inv_nonneg.mpr (normalFactor_pos _).le)).trans ?_
   rw [norm_smul_of_nonneg (normalFactor_pos _).le, ← mul_assoc]
   apply mul_le_of_le_one_left (norm_nonneg _)
   rw [mul_comm, ←div_eq_mul_inv, div_le_one (normalFactor_pos _)]; exact normalFactor_le j
 apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity); rw [compress_full, norm_split_symm_sq, norm_sq]
 exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) j _) (pow_le_pow_left₀ (norm_nonneg _) v _)

end shrink

private lemma scalar_bound {C s x : ℝ} (b:s∈rate) (h: |x| ≤ C) : |scalarMap s x| ≤ s*(C+π) := (abs_scalarMap_bound s b x).trans (mul_le_mul_of_nonneg_left (add_le_add h (by linarith [Real.pi_pos])) b.1.le)

private lemma norm_normalMap_bound {C s} (b : s ∈ rate) (x : NormalPlane) (g : 0 < C)
    (h : ‖x‖ ≤ C) :
    ‖normalMap s b x‖ ≤ 2*s*(C+π) := by
  have r : 0 < s := b.1
  have a := scalar_bound b (x := x 0) (le_trans (PiLp.norm_apply_le x 0) h); have j := scalar_bound b (x := x 1) (le_trans (PiLp.norm_apply_le x 1) h)
  let y := s*(C+π); have k : 0≤y:= by unfold y; positivity
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [normalMap_apply, EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, ProductCharts.axes_symm_zero, ProductCharts.axes_symm_one]
  change |scalarMap s (x 0)| ^2+ |scalarMap s (x 1)| ^2 ≤ _
  rw [show 2*s*(C+π) = 2*y from by unfold y; ring]
  change _ ≤ y at a j
  nlinarith [abs_nonneg (scalarMap s (x 0)), abs_nonneg (scalarMap s (x 1))]

lemma exists_compression {U A : Set AmbientSpace} (u : U ∈ 𝓝 (0 : AmbientSpace)) (e : IsCompact A) :
    ∃ s : ℝ, ∃ b : s ∈ rate, Compression.compress s b '' A ⊆ U := by
  have g : flatten.symm ⁻¹' U∈𝓝 0 :=
    flatten.symm.continuous.continuousAt.preimage_mem_nhds (flatten_symm_0.symm ▸ u)
  obtain ⟨r, v, w⟩ := Metric.mem_nhds_iff.mp g; obtain ⟨L, B, h⟩ := (e.image flatten.continuous).isBounded.subset_ball_lt 0 (0 : SplitSpace)
  let T := 2*(L+π); have t : L<T := by unfold T; linarith [Real.pi_pos];
  obtain ⟨s, j, k⟩ :=
    exists_between (show (0 : ℝ) < min (r/T) 1 from lt_min (div_pos v (B.trans t)) zero_lt_one)
  have b : s ∈ rate := ⟨j, k.le.trans (min_le_right ..)⟩
  have ar : s*T < r := (lt_div_iff₀ (B.trans t)).mp (lt_of_lt_of_le k (min_le_left ..))
  refine ⟨s, b, ?_⟩; rintro _ ⟨x, p, rfl⟩
  obtain ⟨a, d⟩ :=
    max_lt_iff.mp (show max ‖(flatten x).1‖ ‖(flatten x).2‖ < L from mem_ball_zero_iff.mp
        (h (mem_image_of_mem _ p)))
  rw [compress_e]; refine w (mem_ball_zero_iff.mpr (max_lt_iff.mpr ⟨?_, ?_⟩))
  · rw [norm_smul_of_nonneg j.le]; exact lt_trans (mul_lt_mul_of_pos_left (lt_trans a t) j) ar
  refine lt_of_le_of_lt (norm_normalMap_bound b _ B d.le) ?_; rw [show 2*s*(L+π) = s*T from ?_]; exact ar
  unfold T; ring

variable (f : ℝ→ℝ) (b : ∀ t, f t ∈ rate) (c : ContDiff ℝ ∞ f)
include c
lemma smooth_compress :
    ContDiff ℝ ∞ (fun i : ℝ × AmbientSpace => Compression.compress (f i.1) (b i.1) i.2) := by
 simp_rw [compress_e, normalMap_apply]; have p : ContDiff ℝ ∞ (fun x : ℝ×AmbientSpace => f x.1) := c.comp contDiff_fst
 have i : ContDiff ℝ ∞ (fun x : ℝ×AmbientSpace => flatten x.2) :=
   (contMDiff_iff_contDiff.mp flatten.contMDiff).comp contDiff_snd
 have w' (z : ℝ×AmbientSpace→ℝ) (h : ContDiff ℝ ∞ z) :
     ContDiff ℝ ∞ (fun x : ℝ×AmbientSpace => scalarMap (f x.1) (z x)) :=
   (p.mul h).add (((contDiff_const.sub p).mul p).mul (Real.contDiff_arctan.comp
         (h.div p (fun x => (b x.1).1.ne'))))
 exact (contMDiff_iff_contDiff.mp flatten.symm.contMDiff).comp
   ((p.smul (contDiff_fst.comp i)).prodMk (axes.symm.contDiff.comp
       ((w' _ (contDiff_fst.comp (axes.contDiff.comp (contDiff_snd.comp i)))).prodMk
         (w' _ (contDiff_snd.comp (axes.contDiff.comp (contDiff_snd.comp i)))))))

lemma contMDiff_compress :
    ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ (fun i : ℝ ×
        AmbientSpace => Compression.compress (f i.1) (b i.1) i.2) := by
 convert! (smooth_compress f b c).contMDiff using 1
 · exact Eq.symm modelWithCornersSelf_prod
 exact chartedSpaceSelf_prod

end

end OAI.Geometry.Skein.DiskLabels.Compression

namespace OAI.Geometry.Skein.DiskLabels.SphereCharts

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open DiskReading SeparatingCut RadialCoordinates
open Sector hiding Region

noncomputable section

open ProductCharts (axes)

abbrev complexToPlane := Complex.orthonormalBasisOneI.repr

abbrev HorizontalSpace := ℂ × ℝ

abbrev planeToComplex : NormalPlane ≃ₗᵢ[ℝ] ℂ := complexToPlane.symm

def combine (z : HorizontalSpace) (v : ℝ) : AmbientSpace :=
  splitCoordinates.symm (complexToPlane z.1, axes.symm (v, z.2))

def height : AmbientSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (axes.toContinuousLinearMap.comp normal)

def transverse : AmbientSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (axes.toContinuousLinearMap.comp normal)

def horizontal : AmbientSpace→L[ℝ] HorizontalSpace :=
  (planeToComplex.toContinuousLinearEquiv.toContinuousLinearMap.comp axial).prod transverse

lemma height_apply (x : AmbientSpace) : height x = normal x 0 := rfl

lemma transverse_apply (x : AmbientSpace) : transverse x = normal x 1 := rfl

lemma horizontal_apply (x : AmbientSpace) :
    horizontal x = (planeToComplex (axial x), transverse x) := rfl

lemma height_combine (z v) : height (combine z v) = v := by
  rw [height_apply, combine, normal_split_symm]; simp

lemma transverse_combine (z v) : transverse (combine z v) = z.2 := by
  rw [transverse_apply, combine, normal_split_symm]; simp

lemma horizontal_combine (z v) : horizontal (combine z v) = z := by
  rw [horizontal_apply, transverse_combine, combine, axial_split_symm]; exact Prod.ext (planeToComplex.apply_symm_apply _) rfl

lemma combine_coords (x) : combine (horizontal x) (height x) = x := by
 apply splitCoordinates.injective; rw [combine, splitCoordinates.apply_symm_apply, splitCoordinates_apply]; exact Prod.ext (planeToComplex.symm_apply_apply _) (axes.symm_apply_apply (normal x))

lemma norm_combine_sq (z v) : ‖combine z v‖ ^ 2 = ‖z.1‖ ^ 2 + z.2 ^ 2 + v^2 := by
 rw [combine, norm_split_symm_sq]; simp only [complexToPlane.norm_map, EuclideanSpace.norm_sq_eq (x := axes.symm _), Fin.sum_univ_two]; simp; ring

@[fun_prop] lemma smooth_combine : ContDiff ℝ ∞ (uncurry combine) := by
 exact splitCoordinates.symm.contDiff.comp ((complexToPlane.contDiff.comp
       (contDiff_fst.comp contDiff_fst)).prodMk (axes.symm.contDiff.comp
       (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))))

def normSq (x : HorizontalSpace) := ‖x.1‖^2+x.2^2

@[fun_prop] lemma smooth_normSq : ContDiff ℝ ∞ normSq :=
  ((contDiff_norm_sq (𝕜 := ℝ)).comp contDiff_fst).add (contDiff_snd.pow 2)

lemma normSq_nonneg (x) : 0 ≤ normSq x := by unfold normSq; positivity

lemma normSq_smul (x : HorizontalSpace) (s : ℝ) : normSq (s • x) = s^2*normSq x := by
  simp [normSq, mul_pow, sq_abs]; ring

lemma sphere_equation (x : ThreeSphere) : normSq (horizontal x)+ (height x)^2 = 1 := by
 have i : ‖(x:AmbientSpace)‖=1 := by simp;
 calc
 _ = ‖combine (horizontal x) (height x)‖^2 := (norm_combine_sq ..).symm
 _ = _ := by rw [combine_coords,i]; simp

private def den (x : HorizontalSpace) := normSq x+1

private lemma den_pos (x : HorizontalSpace) : 0 < den x := by unfold den; linarith [normSq_nonneg x]

def inverseProject (x : HorizontalSpace) : ThreeSphere := by
 refine ⟨combine ((2/(den x)) • x) ((normSq x-1)/den x), Metric.mem_sphere.mpr ?_⟩
 rw [dist_zero_right]
 suffices ‖combine ((2/den x) • x) ((normSq x-1)/den x)‖ ^ 2 = 1 by nlinarith [norm_nonneg (combine ((2/den x) • x) ((normSq x-1)/den x))]
 rw [norm_combine_sq]; change normSq _ + _ = _; rw [normSq_smul]; have k := den_pos x
 field_simp; unfold den; ring

lemma inverseProject_apply (z) :
    (inverseProject z).val = combine ((2 / (normSq z+1)) • z) ((normSq z-1)/(normSq z+1)) := rfl

@[simp] lemma height_inverseProject (z) : height (inverseProject z) = (normSq z-1)/(normSq z+1) :=
  height_combine ..

@[simp] lemma horizontal_inverseProject (z) :
    horizontal (inverseProject z) = (2 /(normSq z+1)) • z :=
  horizontal_combine ..

private lemma height_lt_one (z) : height (inverseProject z) < 1 := by
  rw [height_inverseProject, div_lt_one (show 0 < normSq z+1 from den_pos _)]; linarith

private def project (x : ThreeSphere) := (1-height x)⁻¹ • horizontal x

private lemma one_sub_height (z) : 1-height (inverseProject z) = 2/(normSq z +1) := by
  rw [height_inverseProject]; have h : 0 < normSq z+1 := den_pos _; field_simp; ring

private lemma normSq_project (x : ThreeSphere) (e : height x < 1) :
    normSq (project x) = (1+height x)/(1-height x) := by
 rw [project, normSq_smul]; have s : 0 < 1-height x := sub_pos.mpr e; field_simp; nlinarith [sphere_equation x]

private lemma factor_project (x : ThreeSphere) (e : height x < 1) :
    2/(normSq (project x)+1) = 1-height x := by
 rw [normSq_project x e]; have s : 0 < 1-height x := sub_pos.mpr e; field_simp; ring_nf

private lemma inverseProject_project (x : ThreeSphere) (e : height x < 1) :
    inverseProject (project x) = x := by
 have m := one_sub_height (project x); rw [factor_project x e] at m; have p := sub_right_inj.mp m
 have i : horizontal (inverseProject (project x))=horizontal x := by rw [horizontal_inverseProject,factor_project x e,project,smul_inv_smul₀ (sub_pos.mpr e).ne']
 apply Subtype.ext; rw [← combine_coords (inverseProject (project x)), p, i]; exact combine_coords _

private lemma smooth_inverseProject :
    ContDiff ℝ ∞ (fun x : HorizontalSpace => (inverseProject x).val) := by
 have d : ContDiff ℝ ∞ den := smooth_normSq.add contDiff_const
 have a : ContDiff ℝ ∞ (fun x : HorizontalSpace => (2/(den x)) • x) :=
   ((contDiff_const (c := (2 : ℝ))).div d (fun x => (den_pos x).ne')).smul contDiff_id
 have b : ContDiff ℝ ∞ (fun x : HorizontalSpace => (normSq x-1)/den x) :=
   (smooth_normSq.sub contDiff_const).div d (fun x => (den_pos x).ne')
 exact smooth_combine.comp (f := fun x : HorizontalSpace => ((2/den x) • x, (normSq x-1)/den x))
   (a.prodMk b)

def stereographic :
    Manifold.SmoothPartialEquiv HorizontalSpace (Euclidean 3) HorizontalSpace ThreeSphere := {
 toFun := inverseProject
 invFun := project
 source := univ
 target:={x|height x<1}
 open_source := isOpen_univ
 open_target := isOpen_Iio.preimage (height.continuous.comp (f := ((↑) : ThreeSphere→AmbientSpace))
     continuous_subtype_val)
 map_source' := fun x _ => height_lt_one x
 map_target' := fun _ _ => trivial
 right_inv' := fun x i => inverseProject_project x i
 left_inv' := fun z _ => by
    rw [project, horizontal_inverseProject, one_sub_height]
    exact inv_smul_smul₀ ((div_pos (by norm_num) (show 0 < normSq z+1 from den_pos z)).ne') z
 contMDiffOn_toFun := fun x _ => by
   exact (RadialCoordinates.contMDiffAt_of_coe (f := inverseProject)
       smooth_inverseProject.contMDiff.contMDiffAt).contMDiffWithinAt
 contMDiffOn_invFun := fun x k => by
   let J := horizontal ∘ (Subtype.val : ThreeSphere→AmbientSpace)
   have t : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x : ThreeSphere => (1-height x)⁻¹) x :=
     (ContDiffAt.contMDiffAt (f := fun x : AmbientSpace => (1-height x)⁻¹) (x := x.val)
         ((contDiffAt_const.sub height.contDiff.contDiffAt).inv
           (sub_pos.mpr (show height x < 1 from k)).ne')).comp x coe_smooth.contMDiffAt
   exact (t.smul ( (horizontal.contMDiff.comp (f := Subtype.val) coe_smooth).contMDiffAt (x := x))).contMDiffWithinAt }

@[simp] lemma stereographic_apply (z) : stereographic z = inverseProject z := rfl

def side : Bool→ℝ|true=>1|false=>-1

lemma side_mul_self (b) : side b*side b = 1 := by cases b<;> simp [side]

lemma side_sq (b) : side b^2 = 1 := by simpa only [pow_two] using side_mul_self b

private def φ (x : HorizontalSpace) := 1 / √(1+normSq x)

private lemma φ_pos (x) : 0 < φ x := by have j := normSq_nonneg x; unfold φ; positivity

private lemma φ_s : ContDiff ℝ ∞ φ :=
  contDiff_const.div ((contDiff_const.add smooth_normSq).sqrt
      (fun x => by have p := normSq_nonneg x; linarith))
    fun x => by have j := normSq_nonneg x; exact (Real.sqrt_pos.mpr (by linarith)).ne'

private lemma φ_pair (x) : (φ x)^2*(normSq x+1) = 1 := by
 unfold φ; have j:=normSq_nonneg x; have p:=Real.sq_sqrt (show 0≤1+normSq x by linarith); have w: 0< √(1+normSq x):=by positivity
 field_simp; linarith

def parametrize (b : Bool) (x : HorizontalSpace) : ThreeSphere := by
 let t := φ x
 refine ⟨combine (t • x) (side b *t), Metric.mem_sphere.mpr ?_⟩
 rw [dist_zero_right]
 have h := norm_combine_sq (t • x) (side b *t); have j: ‖combine (t • x) (side b*t)‖^2=1 := by rw [h]; change normSq _ + _=_; rw [normSq_smul,mul_pow,side_sq,one_mul]; unfold t; linarith [φ_pair x]
 nlinarith [norm_nonneg (combine (t • x) (side b*t))]

private def hemisphereCoords (b : Bool) (x : ThreeSphere) := (side b*height x)⁻¹ • horizontal x

private lemma height_parametrize (b x) : side b*height (parametrize b x) = φ x := by
  rw [show height _ = _ from (show height (parametrize b x) = side b*φ x from height_combine ..),
      ← mul_assoc, side_mul_self, one_mul]

private lemma horizontal_parametrize (b x) : horizontal (parametrize b x) = φ x • x :=
  horizontal_combine ..

private lemma parametrize_hemisphereCoords {b} (x : ThreeSphere) (p : 0 < side b * height x) :
    parametrize b (hemisphereCoords b x) = x := by
 let y := hemisphereCoords b x
 have j := sphere_equation x
 let t := side b * height x
 have d : 0 < t := p
 have v : φ y = t := by
    have k : t^2*(normSq y+1) = 1 := by
      unfold y hemisphereCoords; rw [normSq_smul]; change t^2*(t⁻¹^2* _+_) = _; rw [mul_add, mul_one, ←mul_assoc, ←mul_pow, mul_inv_cancel₀ d.ne', one_pow, one_mul]; unfold t; rw [mul_pow, side_sq, one_mul]; exact j
    have i := φ_pair y; have q : φ y^2 = t^2 := mul_right_cancel₀ (show normSq y+1 ≠ 0 from (den_pos _).ne') (i.trans k.symm); nlinarith [φ_pos y]
 have e : horizontal (parametrize b y)=horizontal x := by rw [horizontal_parametrize,v]; exact smul_inv_smul₀ d.ne' _
 have m : height (parametrize b y) = height x := mul_left_cancel₀ (left_ne_zero_of_mul (by rw [side_mul_self b]; exact one_ne_zero)) ((height_parametrize b y).trans v)
 apply Subtype.ext; change (parametrize b y).val = _; rw [← combine_coords (parametrize _ y), m, e]; exact combine_coords _

def hemisphereChart (b : Bool) :
    Manifold.SmoothPartialEquiv HorizontalSpace (Euclidean 3) HorizontalSpace ThreeSphere := {
 toFun := parametrize b
 invFun := hemisphereCoords b
 source := univ
 target:={x| 0<side b * height x}
 open_target := by
   refine isOpen_Ioi.preimage (continuous_const.mul (height.continuous.comp
         (f := ((↑) : ThreeSphere→AmbientSpace)) continuous_subtype_val))
 open_source := isOpen_univ
 map_source' := fun x _ => show 0 < side b* height (parametrize b x) from height_parametrize b x|>.symm ▸ φ_pos _
 map_target' := fun _ _ => trivial
 left_inv':=fun x h=> by rw [hemisphereCoords,horizontal_parametrize,height_parametrize,inv_smul_smul₀ (φ_pos _).ne']
 right_inv' := fun x i => parametrize_hemisphereCoords x i
 contMDiffOn_toFun := fun x h => by
   have p : ContDiff ℝ ∞ (fun x : HorizontalSpace => (parametrize b x).val) := by
     change ContDiff ℝ ∞ (fun x : HorizontalSpace => combine (φ x • x) (side b *φ x)); exact smooth_combine.comp (f := fun x : HorizontalSpace => (φ x • x, side b * φ x)) ((φ_s.smul contDiff_id).prodMk (contDiff_const.mul φ_s))
   exact (RadialCoordinates.contMDiffAt_of_coe (f := parametrize b)
       p.contMDiff.contMDiffAt).contMDiffWithinAt
 contMDiffOn_invFun := fun x h => by
   have k : ContDiffAt ℝ ∞ (fun x : AmbientSpace => (side b*height x)⁻¹ • horizontal x) x.val := by
     exact (((contDiffAt_const (c := side b)).mul height.contDiff.contDiffAt).inv
         (LT.lt.ne' (show 0 < side b* height x from h))).smul horizontal.contDiff.contDiffAt
   exact (k.contMDiffAt.comp x (f := ((↑) : ThreeSphere→AmbientSpace))
       coe_smooth.contMDiffAt).contMDiffWithinAt
 }

lemma mem_hemisphere (b) (x : ThreeSphere) :
    x ∈ (hemisphereChart b).target ↔ 0 < side b* height x := Iff.rfl

lemma hemisphereChart_symm_apply (b : Bool) (x : ThreeSphere) :
    (hemisphereChart b).symm x = (side b*height x)⁻¹ • horizontal x := rfl

open Sector.Meridian Sector.Meridian.Arc Sector.Meridian.Transport

def arc : AxisChart where
 embedding := AxisChart.radialCoordinates.trans stereographic
 total:=by simp [stereographic, show AxisChart.radialCoordinates.source=univ from rfl]

lemma tilted_planar (a : AxisChart.OrthogonalMap) : (arc.tilt a).Planar :=
  ⟨stereographic.trans (AxisChart.sphereIso a).toPartialDiffeomorph, by simp [stereographic], rfl⟩

theorem exists_adapted_tilt {S : Ambient} (T : FramedTube S.X) :
    ∃ a : AxisChart.OrthogonalMap, (arc.tilt a).PreservesOrientation T := by
 let I := arc.tilt (LinearIsometryEquiv.refl ℝ AmbientSpace)
 by_cases j : S.orientation.PreservesOrientation ℬ (I.sectorToBall T 0); exact ⟨LinearIsometryEquiv.refl ℝ AmbientSpace, I.conforms_of T j⟩
 obtain ⟨a, p⟩ := AxisChart.reflection
 refine Exists.intro a ((arc.tilt a).conforms_of T ?_)
 have q : ¬ ∀ x ∈ (I.sectorToBall T 0).source, S.orientation.positive (I.sectorToBall T 0) x :=
   mt ((S.orientation.chart_preservesOrientation_iff _).2) j
 obtain ⟨x, v, k⟩ :=
   (show ∃ x ∈ (I.sectorToBall T 0).source, _ from Classical.not_forall.mp q |>.imp
       (fun x n => Classical.not_imp.mp n))
 let f := (arc.tilt a).sectorToBall T 0
 have h (y) : (I.sectorToBall T 0).trans (ofLinearEquiv a.toContinuousLinearEquiv) y = f y :=
   Eq.symm (congrFun (AxisChart.tilted T arc 0 a) y)
 have i:f.source= (I.sectorToBall T 0).source := by simp [f]
 have δ : IsPreconnected f.source := by rw [i,AxisChart.sectorToBall_source]; exact restrictedChart_connected T 0
 apply S.orientation.chart_preservesOrientation
 intro y z
 have w:x∈f.source:=by rw [i]; exact v
 have t :
     x ∈ ((I.sectorToBall T 0).trans (ofLinearEquiv a.toContinuousLinearEquiv)).source :=
       ⟨v, trivial⟩
 have ψ :=
   S.orientation.positive_congr (a := (I.sectorToBall T 0).trans
       (ofLinearEquiv a.toContinuousLinearEquiv)) (b := f) t w (Eventually.of_forall h)
 exact S.orientation.positive_iff_of_isPreconnected δ f (Subset.refl _) w z|>.mp
   (ψ.mp ((S.orientation.positive_trans_negative_det_iff (I.sectorToBall T 0) x v
         a.toContinuousLinearEquiv p).2 k))

end

end OAI.Geometry.Skein.DiskLabels.SphereCharts
