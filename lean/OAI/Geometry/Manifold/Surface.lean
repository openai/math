import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import OAI.Geometry.Manifold.Gluing.CollarShift
import OAI.Geometry.Manifold.Gluing.TransverseCut

/-!
Disjoint disk charts on a smooth surface give a collared surface by removing the open unit disk in
each chart. Logarithmic polar coordinates parametrize the collars.
-/

/-! ## Many copies with smooth label reindexing -/

namespace OAI.Geometry.Manifold.Gluing.DiscreteProduct

open Set Function _root_.Manifold Filter _root_.Topology TopologicalSpace
open scoped ContDiff
noncomputable section
variable {ι θ X Y : Type} [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace θ]
  [DiscreteTopology θ]
  [TopologicalSpace X] [TopologicalSpace Y] {n d : ℕ}

abbrev includeFiber (X : Type) (i : ι) : X → (ι × X) := Prod.mk i

lemma isOpenEmbedding_includeFiber (i : ι) : IsOpenEmbedding (includeFiber X i) := by
  refine ⟨isEmbedding_prodMkRight i, ?_⟩
  rw [show range _ = ({i} ×ˢ (univ : Set X)) from by
    ext ⟨k, x⟩; constructor; rintro ⟨y, h⟩; exact ⟨(congrArg Prod.fst h).symm, mem_univ _⟩
    rintro ⟨h : k = i, U⟩; exact h.symm ▸ mem_range_self x]
  exact (isOpen_discrete _).prod isOpen_univ

lemma isClosedEmbedding_includeFiber (i : ι) : IsClosedEmbedding (includeFiber X i) := by
  refine ⟨(isOpenEmbedding_includeFiber i).1, ?_⟩
  rw [show range _ = Prod.fst ⁻¹' ({i} : Set ι) from by
    ext ⟨k, x⟩; constructor; rintro ⟨y, h⟩; exact (congrArg Prod.fst h).symm
    intro (h : k = i); exact h.symm ▸ mem_range_self x]
  exact isClosed_singleton.preimage continuous_fst

variable (ι) in
def patchAtlas (A : SmoothStructure X n) : PatchAtlas (ι × X) n ι where
  patch i := { domain := ⟨X, A⟩, f := includeFiber X i, open_emb := isOpenEmbedding_includeFiber i }
  onto x := ⟨x.1, x.2, rfl⟩
  agrees i j := by
    by_cases h : i = j
    · subst j; exact Patch.compatible_self _
    · exact fun x y k => (h (congrArg Prod.fst k)).elim

variable (ι) in
def atlas (A : SmoothStructure X n) : SmoothStructure (ι × X) n := (patchAtlas ι A).atlas

variable (ι) in
def manifold (A : OpenManifold n) : OpenManifold n := ⟨ι × A.X, atlas ι A.atlas⟩

lemma includeFiber_local (A : SmoothStructure X n) (i : ι) :
    A.LocalDiffeo (atlas ι A) (includeFiber X i) :=
  (patchAtlas ι A).localDiffeo i

lemma local_of_fibers (A : SmoothStructure X n) (B : SmoothStructure Y d) {f : ι × X → Y}
    (h : ∀ i, A.LocalDiffeo B (fun x => f (i, x))) :
    (atlas ι A).LocalDiffeo B f := fun x => SmoothStructure.LocalDiffeoAt.cancel_right
      (includeFiber_local A x.1 x.2) (h x.1 x.2)

variable (ι) in
lemma snd_local (A : SmoothStructure X n) : (atlas ι A).LocalDiffeo A Prod.snd :=
  local_of_fibers A _ (fun _ => A.id_local)

lemma prod_local_of_fibers {Z : Type} [TopologicalSpace Z] {f : (ι × X) × Y → Z} {m : ℕ}
    (A : SmoothStructure X n) (B : SmoothStructure Y d) (D : SmoothStructure Z m) (h : ∀ i,
        (A.prod B).LocalDiffeo D (f ∘ Prod.map (includeFiber X i) id)) :
    ((atlas ι A).prod B).LocalDiffeo D f := fun w =>
  SmoothStructure.LocalDiffeoAt.cancel_right (SmoothStructure.LocalDiffeo.prod
      (includeFiber_local A w.1.1) B.id_local (w.1.2, w.2)) (h _ _)

lemma isOpenEmbedding_of_fibers {f : ι × X → Y} (m : ∀ i, IsOpenEmbedding (f ∘ includeFiber X i))
    (h : Injective f) :
    IsOpenEmbedding f :=
  isOpenEmbedding_of_map_nhds h fun x => map_nhds_of_comp (isOpenEmbedding_includeFiber x.1) x.2
    ((m x.1).map_nhds_eq _)

def prodCongr (A : SmoothStructure X n) (B : SmoothStructure Y d) (e : ι ≃ θ) (g : ι → A.Diffeo B) :
    (atlas ι A).Diffeo (atlas θ B) where
  toFun x := (e x.1, g x.1 x.2)
  invFun x := (e.symm x.1, (g (e.symm x.1)).symm x.2)
  left_inv x := by dsimp only; rw [Equiv.symm_apply_apply,Diffeomorph.symm_apply_apply]
  right_inv x := by dsimp only; rw [Equiv.apply_symm_apply,Diffeomorph.apply_symm_apply]
  contMDiff_toFun := IsLocalDiffeomorph.contMDiff (local_of_fibers A _ (f := fun x => (e x.1, g x.1 x.2)) (fun i => SmoothStructure.LocalDiffeo.comp (g i).isLocalDiffeomorph (includeFiber_local B (e i))))
  contMDiff_invFun := IsLocalDiffeomorph.contMDiff (local_of_fibers B _ (f := fun x => (e.symm x.1, (g (e.symm x.1)).symm x.2))
    (fun i => SmoothStructure.LocalDiffeo.comp (g (e.symm i)).symm.isLocalDiffeomorph (includeFiber_local A (e.symm i))))

end

end OAI.Geometry.Manifold.Gluing.DiscreteProduct

/-!
## Circle and surface conventions

Normal disk coordinates in the complex plane.
-/

namespace OAI.Geometry.Manifold.Surface

open Set Filter Function TopologicalSpace _root_.Topology _root_.Manifold
open Gluing
open scoped ContDiff
noncomputable section

abbrev circleStructure : SmoothStructure Circle 1 := {
 E := Euclidean 1
 dim := finrank_euclideanSpace_fin
 H := Euclidean 1
 I := modelWithCornersSelf ℝ (Euclidean 1) }

abbrev smoothCircle : OpenManifold 1 := ⟨Circle, circleStructure⟩

abbrev planeStructure : SmoothStructure ℂ 2 := SmoothStructure.self ℂ Complex.finrank_real_complex

abbrev smoothPlane : OpenManifold 2 := ⟨ℂ, planeStructure⟩

lemma real_smul_eq_mul (r : ℝ) (z : ℂ) : r • z = (r : ℂ)*z := Complex.real_smul

lemma smooth_circle_inclusion : circleStructure.SmoothMap planeStructure ((↑) : Circle → ℂ) := by

  have := finrank_real_complex_fact'
  exact contMDiff_coe_sphere (E := ℂ)

lemma smooth_of_circle_coe {M : Type} [TopologicalSpace M] {n : ℕ} (B : SmoothStructure M n)
    (f : M → Circle)
    (d : B.SmoothMap planeStructure (fun x => (f x : ℂ))) : B.SmoothMap circleStructure f := by
  have := finrank_real_complex_fact'
  exact ContMDiff.codRestrict_sphere (E := ℂ) (I := B.I) (show ContMDiff B.I
      (modelWithCornersSelf ℝ ℂ) ∞ (fun x => (f x : ℂ)) from d) (fun x => (f x).2)

def normalize (z : ℂ) (h : z ≠ 0) : Circle := ⟨(‖z‖ : ℝ)⁻¹ • z, by
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr h
  change _ ∈ Metric.sphere _ _
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne'] ⟩

lemma norm_smul_normalize (z : ℂ) (h : z ≠ 0) : (‖z‖ : ℝ) • (normalize z h : ℂ) = z :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr h) z

lemma norm_ray (x : Circle) (r : ℝ) : ‖r • (x:ℂ)‖ = |r| := by rw [norm_smul, Circle.norm_coe,Real.norm_eq_abs,mul_one]

lemma ray_ne_zero (x : Circle) (r : ℝ) (h : r ≠ 0) : r • (x : ℂ) ≠ 0 :=
  smul_ne_zero h (Circle.coe_ne_zero _)

lemma normalize_smul (x : Circle) (r : ℝ) (h : 0 < r) :
    normalize (r • (x : ℂ)) (ray_ne_zero x r h.ne') = x := by
  apply Circle.coe_injective
  change ‖r • (x : ℂ)‖⁻¹ • (r • (x : ℂ)) = (x : ℂ)
  rw [norm_ray, abs_of_pos h, inv_smul_smul₀ h.ne']

abbrev puncturedPlane : Opens ℂ := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

abbrev puncturedPlaneStructure := planeStructure.restrict puncturedPlane

lemma puncturedPlane.ne_zero (x : puncturedPlane) : (x : ℂ) ≠ 0 := x.2

abbrev Cylinder := Circle × ℝ

def logPolar (z : Cylinder) := Real.exp z.2 • (z.1 : ℂ)

def logPolarInv (z : puncturedPlane) : Cylinder :=
  (normalize z (puncturedPlane.ne_zero z), Real.log ‖(z : ℂ)‖)

lemma logPolar_ne_zero (z : Cylinder) : logPolar z ≠ 0 := ray_ne_zero _ _ (Real.exp_pos _).ne'

lemma norm_logPolar (z : Cylinder) : ‖logPolar z‖ = Real.exp z.2 :=
  (norm_ray ..).trans (abs_of_pos (Real.exp_pos _))

def logPolarMap (x : Cylinder) : puncturedPlane := ⟨logPolar x, logPolar_ne_zero x⟩

lemma logPolar_inv (z : puncturedPlane) : logPolar (logPolarInv z) = z := by
  change Real.exp (Real.log _) • _ = _
  rw [Real.exp_log (show 0 < ‖(z : ℂ)‖ from norm_pos_iff.mpr (puncturedPlane.ne_zero z))]
  exact norm_smul_normalize z (puncturedPlane.ne_zero z)

lemma logPolarInv_apply (v) : logPolarInv (logPolarMap v) = v := by
  refine Prod.ext (normalize_smul _ _ (Real.exp_pos _)) ?_; change Real.log ‖logPolar v‖ = _
  rw [norm_logPolar, Real.log_exp]

attribute [local simp] norm_logPolar

def logPolarEquiv : (circleStructure.prod realLine).Diffeo puncturedPlaneStructure where
  toFun := logPolarMap
  invFun := logPolarInv
  left_inv := logPolarInv_apply
  right_inv z := Subtype.ext (logPolar_inv z)
  contMDiff_toFun := by
    -- Lift through subtype.
    intro x; apply SmoothStructure.contMDiffAt_cancel_left (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) puncturedPlane _) Subtype.val_injective
    change ContMDiffAt ((euclideanModel 1).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ ℂ) ∞ (fun z : Circle × ℝ => Real.exp z.2 • (z.1 : ℂ)) x
    exact (ContMDiff.smul ((Real.contDiff_exp (n:=∞)).contMDiff.comp contMDiff_snd)
             ((show ContMDiff circleStructure.I (modelWithCornersSelf ℝ ℂ) ∞ (fun x : Circle => (x : ℂ)) from smooth_circle_inclusion).comp (f := Prod.fst (α := Circle) (β := ℝ)) contMDiff_fst)) x
  contMDiff_invFun := by
    have h :
        ContMDiff puncturedPlaneStructure.I (modelWithCornersSelf ℝ ℂ) ∞ (Subtype.val :
            puncturedPlane → ℂ) :=
      IsLocalDiffeomorph.contMDiff (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) puncturedPlane)
    refine (ContMDiff.prodMk (I' := circleStructure.I) (J' := realLine.I) ?_ ?_ :
        ContMDiff puncturedPlaneStructure.I (circleStructure.prod realLine).I ∞ logPolarInv)
    · apply smooth_of_circle_coe puncturedPlaneStructure; intro x; exact (show ContMDiffAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ (fun z : ℂ => ‖z‖⁻¹ • z) (x : ℂ) from
        (((contDiffAt_norm ℝ (puncturedPlane.ne_zero x)).inv (norm_ne_zero_iff.mpr (puncturedPlane.ne_zero x))).smul contDiffAt_id).contMDiffAt).comp x (h x)
    intro x
    have k :=
      ((Real.contDiffAt_log (n:=∞)).2 (norm_ne_zero_iff.mpr (puncturedPlane.ne_zero x))).comp
        (x : ℂ) (contDiffAt_norm ℝ (puncturedPlane.ne_zero x))
    exact k.contMDiffAt.comp x (h x)

lemma isLocalDiffeomorph_logPolar :
    (circleStructure.prod realLine).LocalDiffeo planeStructure logPolar :=
  SmoothStructure.LocalDiffeo.comp logPolarEquiv.isLocalDiffeomorph
  (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) puncturedPlane)

lemma isOpenEmbedding_logPolar : IsOpenEmbedding logPolar :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding isLocalDiffeomorph_logPolar
    (Subtype.val_injective.comp logPolarEquiv.injective)

lemma mem_range_logPolar (z : ℂ) (h : z ≠ 0) : z ∈ range logPolar :=
  ⟨logPolarInv ⟨z, h⟩, logPolar_inv _⟩

end

end OAI.Geometry.Manifold.Surface

/-! Smooth local angular coordinates (height direction in radians). -/

namespace OAI.Geometry.Manifold.Surface

open Filter Function Set _root_.Topology TopologicalSpace _root_.Manifold
open Gluing Real
open scoped ContDiff
noncomputable section

def rotation (x : Circle) : circleStructure.Diffeo circleStructure where
  toFun y := x*y
  invFun y := x⁻¹ * y
  left_inv _ := inv_mul_cancel_left _ _
  right_inv _ := mul_inv_cancel_left _ _
  contMDiff_toFun := (contMDiff_const (c := x)).mul contMDiff_id
  contMDiff_invFun := (contMDiff_const (c := x⁻¹)).mul contMDiff_id

def reflection : circleStructure.Diffeo circleStructure where
  toFun y := y⁻¹
  invFun y := y⁻¹
  left_inv _ := inv_inv _
  right_inv _ := inv_inv _
  contMDiff_toFun := contMDiff_inv circleStructure.I ∞
  contMDiff_invFun := contMDiff_inv circleStructure.I ∞

def slitCircle : Opens Circle := ⟨((fun x : Circle => (x : ℂ)) ⁻¹' Complex.slitPlane),
  Complex.isOpen_slitPlane.preimage (ContMDiff.continuous smooth_circle_inclusion)⟩

abbrev argumentInterval := openInterval (-π) π

def argument (x : Circle) := Complex.arg (x : ℂ)

lemma argument_exp (x : argumentInterval) : argument (Circle.exp x) = x :=
  Circle.arg_exp x.2.1 x.2.2.le

lemma argument_mem_interval (x : slitCircle) : argument x ∈ argumentInterval :=
  ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi x.2)⟩

lemma exp_mem_slitCircle (x : argumentInterval) : Circle.exp x ∈ slitCircle :=
  Complex.mem_slitPlane_iff_arg.2 ⟨fun h => x.2.2.ne ((argument_exp x).symm.trans h),
      Circle.coe_ne_zero _⟩

lemma contDiffAt_arg {z : ℂ} (h : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  rw [show Complex.arg = Complex.im ∘ Complex.log from funext fun x => (Complex.log_im x).symm]
  exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log h).restrict_scalars ℝ)

def argumentChart : (intervalAtlas (-π) π).Diffeo (circleStructure.restrict slitCircle) where
  toFun x := ⟨Circle.exp x, exp_mem_slitCircle x⟩
  invFun x := ⟨argument x, argument_mem_interval x⟩
  left_inv x := Subtype.ext (argument_exp x)
  right_inv x := Subtype.ext (Circle.exp_arg _)
  contMDiff_toFun := by
    intro x
    refine SmoothStructure.contMDiffAt_cancel_left (SmoothStructure.localDiffeoAt_inclusion
        (A := circleStructure) slitCircle _) (Subtype.val_injective) ?_
    exact (contMDiff_circleExp (m:=∞) x.val).comp x (IsLocalDiffeomorphAt.contMDiffAt
        (localDiffeo_val (-π) π x))
  contMDiff_invFun := by
    intro x
    refine SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val (-π) π _) Subtype.val_injective
      ?_
    have h := ContMDiffAt.comp (f := Subtype.val) x (smooth_circle_inclusion (show Circle from x.1))
      (IsLocalDiffeomorphAt.contMDiffAt (SmoothStructure.localDiffeoAt_inclusion (A := circleStructure) slitCircle x))

    exact (show ContMDiffAt (circleStructure.restrict slitCircle).I realLine.I ∞
        (fun x : slitCircle => Complex.arg (x.val : ℂ)) x from (contDiffAt_arg (show (x.val : ℂ) ∈
            Complex.slitPlane from x.2)).contMDiffAt.comp x h)

def expOnInterval (x : argumentInterval) := Circle.exp x.val

lemma isLocalDiffeomorph_expOnInterval :
    (intervalAtlas (-π) π).LocalDiffeo circleStructure expOnInterval :=
  SmoothStructure.LocalDiffeo.comp argumentChart.isLocalDiffeomorph
    (SmoothStructure.localDiffeoAt_inclusion (A := circleStructure) slitCircle)

lemma isLocalDiffeomorphAt_exp_of_mem_interval (x : ℝ) (h : x ∈ argumentInterval) :
    realLine.LocalDiffeoAt circleStructure Circle.exp x :=
  SmoothStructure.LocalDiffeoAt.cancel_right (localDiffeo_val (-π) π (Subtype.mk x h))
    (isLocalDiffeomorph_expOnInterval ⟨x, h⟩)

lemma isLocalDiffeomorph_circle_exp : realLine.LocalDiffeo circleStructure Circle.exp := by
  intro x
  let tr := affine 1 (-x) one_ne_zero
  have H (y) : Circle.exp y = rotation (Circle.exp x) (Circle.exp (tr y)) := by
    change _ = Circle.exp x * Circle.exp (1*y + -x)
    rw [← Circle.exp_add]; ring_nf
  have K : tr x = 0 := by change (_*_:ℝ) + _ = _; ring
  have Z : realLine.LocalDiffeoAt circleStructure Circle.exp (tr x) := isLocalDiffeomorphAt_exp_of_mem_interval _ (by rw [K]; exact (show _ ∈ Ioo _ _ from ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩))
  refine SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (SmoothStructure.LocalDiffeoAt.comp (tr.isLocalDiffeomorph x) (SmoothStructure.LocalDiffeoAt.comp Z ((rotation (Circle.exp x)).isLocalDiffeomorph (Circle.exp (tr x))))) (Eventually.of_forall fun t => ?_); exact (H t).symm

end

end OAI.Geometry.Manifold.Surface

/-! ## Collars of the seam disks -/

namespace OAI.Geometry.Manifold.Surface

open Set TopologicalSpace Function _root_.Manifold Filter _root_.Topology
open Gluing Real
open scoped ContDiff
noncomputable section
abbrev openDisk (r : ℝ) : Opens ℂ := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩

abbrev openUnitDisk := openDisk 1

abbrev unitDiskInterior := openUnitDisk.carrier

abbrev closedUnitDisk : Set ℂ := Metric.closedBall 0 1

lemma mem_openDisk {x} {r : ℝ} : x ∈ openDisk r ↔ ‖x‖ < r := by rw [← dist_zero_right]; rfl

lemma mem_closedUnitDisk (x) : x ∈ closedUnitDisk ↔ ‖x‖ ≤ 1 := by rw [← dist_zero_right]; rfl

structure CollarWidth where
  width : ℝ
  positive : 0 < width

variable (D : CollarWidth)

namespace CollarWidth

def outerRadius := exp D.width

lemma one_lt_outerRadius : 1 < D.outerRadius := Real.one_lt_exp_iff.mpr D.positive

def outward : Circle × Band → ℂ := fun z => logPolar (z.1, D.width * z.2.val)

lemma norm_outward (x) : ‖D.outward x‖ = exp (D.width * x.2.val) := norm_logPolar ..

lemma norm_outward_lt (x) : ‖D.outward x‖ < D.outerRadius := by
  rw [D.norm_outward]; apply exp_lt_exp.mpr; simpa using (mul_lt_mul_of_pos_left x.2.2.2 D.positive)

lemma outward_zero (x : Circle) : D.outward (x, 0) = x := by
  change exp (_*0) • _ = _; rw [mul_zero, exp_zero, one_smul]

lemma outward_mem_interior (x : Circle × Band) : D.outward x ∈ unitDiskInterior ↔ x.2.val < 0 := by
  rw [show D.outward x ∈ unitDiskInterior ↔ _ from mem_openDisk, D.norm_outward,
      Real.exp_lt_one_iff]
  simpa using (mul_lt_mul_iff_right₀ (b := x.2.val) (c := 0) D.positive)

lemma outward_mem_closedUnitDisk (x : Circle × Band) :
    D.outward x ∈ closedUnitDisk ↔ x.2.val ≤ 0 := by
  rw [mem_closedUnitDisk, D.norm_outward, Real.exp_le_one_iff]; simpa using (mul_le_mul_iff_right₀ (b := x.2.val) (c := 0) D.positive)

lemma injective_outward : Injective D.outward := by
  intro x y e; obtain ⟨a, b⟩ := Prod.mk.inj (isOpenEmbedding_logPolar.injective e)
  exact Prod.ext a (Subtype.ext (mul_left_cancel₀ D.positive.ne' b))

lemma localDiffeomorph_outward :
    (circleStructure.prod bandAtlas).LocalDiffeo planeStructure D.outward := by
  rw [show D.outward = logPolar ∘ Prod.map id ((affine D.width 0 D.positive.ne') ∘
        Subtype.val) from funext
      fun x => congrArg (fun a => logPolar (x.1, a)) (add_zero _).symm]
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod circleStructure.id_local
      (SmoothStructure.LocalDiffeo.comp (localDiffeo_val (-1) 1)
    (affine D.width 0 D.positive.ne').isLocalDiffeomorph)) isLocalDiffeomorph_logPolar

lemma isOpenEmbedding_outward : IsOpenEmbedding D.outward :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding D.localDiffeomorph_outward D.injective_outward

def inward : Circle × Band → ℂ := D.outward ∘ Prod.map id Band.reflect

lemma localDiffeomorph_inward :
    (circleStructure.prod bandAtlas).LocalDiffeo planeStructure D.inward :=
  SmoothStructure.LocalDiffeo.comp
  (SmoothStructure.LocalDiffeo.prod circleStructure.id_local Gluing.reflection.isLocalDiffeomorph)
    D.localDiffeomorph_outward

-- Gives actual disk model as a `CollaredManifold`.
private lemma inward_zero (x : Circle) : D.inward (x, 0) = x := by
  rw [show D.inward (x, 0) = D.outward (x, Band.reflect 0) from rfl, show Band.reflect 0 =
      0 from Band.neg_zero, D.outward_zero]

lemma disk_diff_rim : closedUnitDisk \ (range fun t => D.inward (t, 0)) = unitDiskInterior := by
  ext x; constructor
  · rintro ⟨h, Q⟩; apply (mem_openDisk (r := 1)).2; apply lt_of_le_of_ne ((mem_closedUnitDisk x).1 h)
    intro e; exact Q ⟨(⟨x, mem_sphere_zero_iff_norm.mpr e⟩ : Circle), D.inward_zero _⟩
  intro h; refine ⟨(mem_closedUnitDisk x).2 (mem_openDisk.mp h).le, ?_⟩; rintro ⟨a, rfl⟩
  change D.inward (a, 0) ∈ unitDiskInterior at h; rw [D.inward_zero] at h; exact (mem_openDisk.mp h).ne (Circle.norm_coe a)

def oneSidedRegion : OneSidedRegion Circle closedUnitDisk where
  tube := D.inward
  open_emb := D.isOpenEmbedding_outward.comp (IsOpenEmbedding.id.prodMap Band.reflect.isOpenEmbedding)
  mem_iff _ _ := (D.outward_mem_closedUnitDisk _).trans neg_nonpos
  isOpen_inside := D.disk_diff_rim.symm ▸ openUnitDisk.2

def collaredDisk : CollaredManifold closedUnitDisk smoothCircle :=
  OneSidedRegion.manifold (T := smoothCircle) D.oneSidedRegion planeStructure
    D.localDiffeomorph_inward

lemma foot_body (x : Circle) : (D.collaredDisk.collar.boundary x : ℂ) = x := D.inward_zero _

end CollarWidth
end

end OAI.Geometry.Manifold.Surface

/-! ## Hole charts -/

namespace OAI.Geometry.Manifold.Surface

open Set Metric Filter Function _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
open Gluing
noncomputable section
variable {M : Type} [TopologicalSpace M] (A : SmoothStructure M 2)

structure DiskChart where
  collarWidth : CollarWidth
  radius : ℝ
  outerRadius_lt : collarWidth.outerRadius < radius
  map : openDisk radius → M
  injective : Injective map
  localDiffeomorph : (planeStructure.restrict (openDisk radius)).LocalDiffeo A map

variable {A}
namespace DiskChart
variable (C : DiskChart A)

lemma one_lt_radius : 1 < C.radius := C.collarWidth.one_lt_outerRadius.trans C.outerRadius_lt

lemma isOpenEmbedding : IsOpenEmbedding C.map :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding C.localDiffeomorph C.injective

def diskInclusion : closedUnitDisk → openDisk C.radius :=
  inclusion fun x hx => mem_openDisk.mpr (lt_of_le_of_lt ((mem_closedUnitDisk x).1 hx)
      C.one_lt_radius)

def center : M := C.map ⟨0, mem_openDisk.mpr (by simpa using (zero_lt_one.trans C.one_lt_radius))⟩

def annulusMap : Circle × Band → openDisk C.radius := fun x =>
  ⟨C.collarWidth.outward x, mem_openDisk.mpr ((C.collarWidth.norm_outward_lt x).trans
        C.outerRadius_lt)⟩

def collar := C.map ∘ C.annulusMap

lemma localDiffeomorph_annulusMap :
    (circleStructure.prod bandAtlas).LocalDiffeo (planeStructure.restrict (openDisk C.radius))
      C.annulusMap :=
  fun x => SmoothStructure.cancel_left (SmoothStructure.localDiffeoAt_inclusion
      (A := planeStructure) _ (C.annulusMap x)) Subtype.val_injective
    (C.collarWidth.localDiffeomorph_outward x)

lemma localDiffeomorph_collar : (circleStructure.prod bandAtlas).LocalDiffeo A C.collar :=
  SmoothStructure.LocalDiffeo.comp C.localDiffeomorph_annulusMap C.localDiffeomorph

lemma isOpenEmbedding_collar : IsOpenEmbedding C.collar :=
  C.isOpenEmbedding.comp (SmoothStructure.LocalDiffeo.isOpenEmbedding C.localDiffeomorph_annulusMap
      (fun {_ _} h => C.collarWidth.injective_outward (congrArg Subtype.val h)))

-- Working with actual image in M even where manifolds embedded into others.
def closedImage : Set M := C.map '' (Subtype.val ⁻¹' closedUnitDisk)

def openImage : Set M := C.map '' (Subtype.val ⁻¹' unitDiskInterior)

lemma openImage_subset_closedImage : C.openImage ⊆ C.closedImage :=
  image_mono fun _ hx => ball_subset_closedBall hx

lemma closedImage_eq_range : C.closedImage = range (C.map ∘ C.diskInclusion) := by
  ext x; constructor
  · rintro ⟨a, h, rfl⟩; exact ⟨⟨a, h⟩, rfl⟩
  rintro ⟨a, rfl⟩; exact ⟨_, a.2, rfl⟩

lemma isCompact_closedImage : IsCompact C.closedImage := by
  rw [C.closedImage_eq_range]; exact isCompact_range (C.isOpenEmbedding.continuous.comp (continuous_inclusion (show closedUnitDisk ⊆ (openDisk C.radius).1 from fun x hx => mem_openDisk.mpr (lt_of_le_of_lt ((mem_closedUnitDisk x).1 hx) C.one_lt_radius))))

lemma isOpen_openImage : IsOpen C.openImage :=
  C.isOpenEmbedding.isOpenMap _ (openUnitDisk.2.preimage continuous_subtype_val)

lemma map_mem_openImage (x : openDisk C.radius) : C.map x ∈ C.openImage ↔ ‖(x : ℂ)‖ < 1 :=
  C.injective.mem_set_image.trans mem_openDisk

lemma map_mem_closedImage (x : openDisk C.radius) : C.map x ∈ C.closedImage ↔ ‖(x : ℂ)‖ ≤ 1 :=
  C.injective.mem_set_image.trans (mem_closedUnitDisk _)

lemma collar_mem_openImage (x : Circle × Band) : C.collar x ∈ C.openImage ↔ x.2.val < 0 :=
  C.injective.mem_set_image.trans (C.collarWidth.outward_mem_interior x)

lemma disk_boundary_eq_range :
    C.closedImage \ C.openImage = range (fun x : Circle => C.collar (x, 0)) := by
  ext x; constructor
  · rintro ⟨⟨v, H, rfl⟩, k⟩
    have E : ‖(v : ℂ)‖ = 1 :=
      le_antisymm ((mem_closedUnitDisk _).1 H) (le_of_not_gt fun t => k
          ((C.map_mem_openImage _).2 t))
    let p : Circle := ⟨(v : ℂ), mem_sphere_zero_iff_norm.mpr E⟩
    exact ⟨p, congrArg C.map (Subtype.ext (C.collarWidth.outward_zero p))⟩
  rintro ⟨t, rfl⟩
  have H : ‖(C.annulusMap (t, 0) : ℂ)‖ = 1 :=
    (congrArg norm (C.collarWidth.outward_zero t)).trans t.norm_coe
  exact ⟨(C.map_mem_closedImage _).2 H.le, fun e => H.not_lt ((C.map_mem_openImage _).1 e)⟩

end DiskChart

variable {θ : Type} [TopologicalSpace θ] [DiscreteTopology θ]

structure DiskFamily (A : SmoothStructure M 2) (ι : Type) where
  chart : ι → DiskChart A
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (chart i).map) (range (chart j).map)

namespace DiskFamily
variable (P : DiskFamily A θ)

def boundaryCircles (θ : Type) [TopologicalSpace θ] [DiscreteTopology θ] : OpenManifold 1 :=
  DiscreteProduct.manifold θ smoothCircle

def collar : (θ × Circle) × Band → M := fun x => (P.chart x.1.1).collar (x.1.2, x.2)

omit [TopologicalSpace θ] [DiscreteTopology θ] in
lemma index_eq_of_map_eq (i) {x : openDisk (P.chart i).radius} (j) {y : openDisk (P.chart j).radius}
    (h : (P.chart i).map x = (P.chart j).map y) :
    i = j :=
  by_contra fun E => disjoint_left.mp (P.pairwise_disjoint E) (mem_range_self x)
    (h.symm ▸ mem_range_self y)

lemma localDiffeomorph_collar : ((boundaryCircles θ).atlas.prod bandAtlas).LocalDiffeo A P.collar :=
  DiscreteProduct.prod_local_of_fibers circleStructure bandAtlas A
    fun i => (P.chart i).localDiffeomorph_collar

lemma isOpenEmbedding_collar : IsOpenEmbedding P.collar :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding P.localDiffeomorph_collar
    (fun ⟨⟨x, v⟩, t⟩ ⟨⟨y, w⟩, u⟩ h => by
  obtain rfl : x = y := P.index_eq_of_map_eq x y h
  obtain ⟨i, j⟩ := Prod.mk.inj ((P.chart x).isOpenEmbedding_collar.injective h); exact Prod.ext (Prod.ext rfl i) j)

def complement : Set M := (⋃ i : θ, (P.chart i).openImage)ᶜ

def interiorSet : Set M := (⋃ i : θ, (P.chart i).closedImage)ᶜ

omit [TopologicalSpace θ] [DiscreteTopology θ] in
lemma isClosed_complement : IsClosed P.complement :=
  (isOpen_iUnion fun i => (P.chart i).isOpen_openImage).isClosed_compl

omit [TopologicalSpace θ] [DiscreteTopology θ] in
lemma interior_subset : P.interiorSet ⊆ P.complement :=
  compl_subset_compl.mpr (iUnion_mono fun i => (P.chart i).openImage_subset_closedImage)

instance [CompactSpace M] : CompactSpace P.complement :=
  isCompact_iff_compactSpace.mp P.isClosed_complement.isCompact

omit [TopologicalSpace θ] [DiscreteTopology θ] in
lemma map_mem_complement (i) (x : openDisk (P.chart i).radius) :
    (P.chart i).map x ∈ P.complement ↔ 1 ≤ ‖(x : ℂ)‖ := by
  change (P.chart i).map x ∉ iUnion _ ↔ _; simp_rw [mem_iUnion, not_exists]; constructor
  · intro h; exact le_of_not_gt fun v => h i (((P.chart i).map_mem_openImage x).2 v)
  intro h j k; by_cases e : i = j
  · subst j; exact h.not_gt (((P.chart i).map_mem_openImage x).1 k)
  obtain ⟨z, H, k⟩ := k; exact e (P.index_eq_of_map_eq i j k.symm)

omit [TopologicalSpace θ] [DiscreteTopology θ] in
lemma map_mem_iff_not_mem_openImage (i) (x : openDisk (P.chart i).radius) :
    (P.chart i).map x ∈ P.complement ↔ (P.chart i).map x ∉ (P.chart i).openImage := by
  rw [P.map_mem_complement, (P.chart i).map_mem_openImage]; exact not_lt.symm

omit [TopologicalSpace θ] [DiscreteTopology θ] in
lemma collar_mem_complement (x : (θ × Circle) × Band) : P.collar x ∈ P.complement ↔ 0 ≤ x.2.val :=
  (P.map_mem_iff_not_mem_openImage ..).trans
    ((not_congr ((P.chart x.1.1).collar_mem_openImage (x.1.2, x.2))).trans not_lt)

omit [TopologicalSpace θ] [DiscreteTopology θ] in
lemma complement_diff_rim : P.complement \ range (fun t => P.collar (t, 0)) = P.interiorSet := by
  ext x; constructor
  · rintro ⟨h, k⟩ t
    obtain ⟨i, a⟩ := mem_iUnion.1 t
    obtain ⟨v, rfl⟩ :=
      (show x ∈ _ from ((P.chart i).disk_boundary_eq_range ▸ (show x ∈
              (P.chart i).closedImage \ _ from ⟨a, fun e => h (mem_iUnion.2 ⟨i, e⟩)⟩)) :
      x ∈ range (fun x : Circle => (P.chart i).collar (x, 0)))
    exact k ⟨(i, v), rfl⟩
  intro h; refine ⟨P.interior_subset h, ?_⟩
  rintro ⟨⟨i, y⟩, rfl⟩; apply h; apply mem_iUnion.2
  have l : (P.chart i).collar (y, 0) ∈ (P.chart i).closedImage \ (P.chart i).openImage :=
    (P.chart i).disk_boundary_eq_range.symm ▸ mem_range_self y
  exact ⟨i, l.1⟩

variable [T2Space M] [Finite θ]

omit [TopologicalSpace θ] [DiscreteTopology θ] in
lemma isOpen_interiorSet : IsOpen P.interiorSet :=
  (isClosed_iUnion_of_finite fun i => (P.chart i).isCompact_closedImage.isClosed).isOpen_compl

def oneSidedRegion : OneSidedRegion (θ × Circle) P.complement :=
  ⟨P.collar, P.isOpenEmbedding_collar, fun x t => P.collar_mem_complement (x, t),
      P.complement_diff_rim.symm ▸ P.isOpen_interiorSet⟩

def collaredSurface : CollaredManifold P.complement (boundaryCircles θ) :=
  OneSidedRegion.manifold P.oneSidedRegion A P.localDiffeomorph_collar

lemma coe_collar (i x t) :
    Subtype.val (P.collaredSurface.collar.map ((i, x), t)) = (P.chart i).collar (x, Band.pos t) :=
      rfl

end DiskFamily
end

end OAI.Geometry.Manifold.Surface
