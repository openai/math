module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Sphere calculus

Sphere-valued smoothness via inclusion, radial projection (`toSph`),
tangent coordinates in ambient space, and conformal formula for `round`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph

set_option autoImplicit false
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {n m : ℕ}

theorem rad_incl (x : sph n) : rad (incl x) = 1 := rad_eq_one.mpr x.2

theorem incl_ne_zero (x : sph n) : incl x ≠ 0 :=
  rad_pos_iff.mp ((rad_incl x).symm ▸ zero_lt_one)

theorem hasJacAt_incl (x : sph n) :
    HasJacAt (sph n) (flat _) incl (frame x) x :=
  (cd_incl 1 x).hasJacAt le_rfl

theorem isometry_incl : Isometry (incl (n := n)) := fun _ _ => rfl

section Smooth

variable {M : Mfd m} {k : ℕ∞ω} {f : M → sph n} {s : Set M} {x : M}

theorem cdWithinAt_iff_incl :
    CdWithinAt M (sph n) k f s x ↔ CdWithinAt M (flat _) k (incl ∘ f) s x := by
  refine ⟨fun h => (cd_incl k _).comp_cdWithinAt x h, fun h => ?_⟩
  have hx : f x ∈ (stereo (side (f x))).source := (sph n).mem _
  refine (cdWithinAt_iff_target (isChart _ _) hx).mpr ⟨?_, ?_⟩
  · exact isometry_incl.isEmbedding.isInducing.continuousWithinAt_iff.mpr h.continuousWithinAt
  · change CdWithinAt M (flat n) k (proj (side (f x)) ∘ (incl ∘ f)) s x
    exact (cdAt_flat_iff.mpr (contDiffAt_proj _ k hx)).comp_cdWithinAt x h

theorem cdAt_iff_incl :
    CdAt M (sph n) k f x ↔ CdAt M (flat _) k (incl ∘ f) x := cdWithinAt_iff_incl

theorem cdOn_iff_incl :
    CdOn M (sph n) k f s ↔ CdOn M (flat _) k (incl ∘ f) s :=
  forall_congr' fun _ => forall_congr' fun _ => cdWithinAt_iff_incl

theorem cd_iff_incl :
    Cd M (sph n) k f ↔ Cd M (flat _) k (incl ∘ f) :=
  forall_congr' fun _ => cdAt_iff_incl

end Smooth

/-! ## Radial projection -/

/-- Radial projection onto the sphere, sending zero to the pole on the positive side. -/
def toSph (v : V (n+1)) : sph n := by
  classical
  exact if h : v ≠ 0 then ⟨dir v, rad_eq_one.mp (rad_dir h)⟩ else pole true

theorem incl_toSph {v : V (n+1)} (hv : v ≠ 0) :
    incl (toSph v) = dir v := by rw [toSph, dite_eq_left hv]; rfl

theorem rad_smul_incl_toSph (v : V (n+1)) :
    rad v • incl (toSph v) = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [incl_toSph hv, rad_smul_dir]

theorem toSph_incl (x : sph n) : toSph (incl x) = x :=
  isometry_incl.injective ((incl_toSph (incl_ne_zero x)).trans (dir_eq (rad_incl x)))

theorem toSph_smul {r : ℝ} (hr : 0 < r) (v : V (n+1)) :
    toSph (r • v) = toSph v := by
  by_cases hv : v = 0
  · rw [hv, smul_zero]
  · apply isometry_incl.injective
    rw [incl_toSph (smul_ne_zero hr.ne' hv), incl_toSph hv, dir_smul hr]

theorem eventually_incl_toSph {v : V (n+1)} (hv : v ≠ 0) :
    incl ∘ toSph =ᶠ[𝓝 v] dir :=
  (eventually_ne_nhds hv).mono fun _ hw => incl_toSph hw

theorem cdAt_toSph {k : ℕ∞ω} {v : V (n+1)} (hv : v ≠ 0) :
    CdAt (flat _) (sph n) k toSph v :=
  cdAt_iff_incl.mpr <|
    (cdAt_flat_iff.mpr (contDiffAt_dir hv)).congr_of_eventuallyEq (eventually_incl_toSph hv)

theorem continuousAt_toSph {v : V (n+1)} (hv : v ≠ 0) :
    ContinuousAt toSph v := (cdAt_toSph (k := 1) hv).continuousAt

theorem exists_lipschitzOnWith
    {f : ℝ × sph n → ℝ × sph n} {x : ℝ × sph n}
    (h : CdAt (line ×ᵐ sph n) (line ×ᵐ sph n) 1 f x) :
    ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K f U := by
  let i : ℝ × sph n → ℝ × V (n+1) := Prod.map id incl
  let r : ℝ × V (n+1) → ℝ × sph n := Prod.map id toSph
  have iso : Isometry i := fun _ _ => rfl
  have left (y : ℝ × sph n) : r (i y) = y := Prod.ext rfl (toSph_incl _)
  have hi : Cd (line ×ᵐ sph n) (line ×ᵐ flat _) 1 i :=
    fun y => CdAt.prodMap y reg_line.id.cdAt (cd_incl 1 _)
  have hr : CdAt (line ×ᵐ flat _) (line ×ᵐ sph n) 1 r (i x) :=
    CdAt.prodMap _ reg_line.id.cdAt (cdAt_toSph (incl_ne_zero _))
  rw [← left x] at h
  have h' : CdAt (line ×ᵐ flat (n+1)) (line ×ᵐ flat (n+1)) 1 ((i ∘ f) ∘ r) (i x) :=
    CdAt.comp (N := line ×ᵐ sph n) _ (hi.cdAt.comp _ h) hr
  rw [cdAt_iff_contDiffAt] at h'
  obtain ⟨K, U, hx, hl⟩ := h'.exists_lipschitzOnWith
  refine ⟨_, iso.continuous.continuousAt.preimage_mem_nhds hx, K, ?_⟩
  intro y hy z hz
  have H := hl (x := i y) (y := i z) hy hz
  simpa only [Function.comp_apply, left, iso.edist_eq] using H

/-! ## Tangent coordinates -/

/-- Projection from ambient space onto tangent space in preferred coordinates. -/
def coframe (x : sph n) : Mat n (n+1) :=
  jac (flat _) (sph n) toSph (incl x)

theorem hasJacAt_toSph_incl (x : sph n) :
    HasJacAt (flat _) (sph n) toSph (coframe x) (incl x) :=
  (cdAt_toSph (k := 1) (incl_ne_zero x)).hasJacAt le_rfl

theorem coframe_mul_frame (x : sph n) : coframe x * frame x = 1 :=
  jac_left_inv (cd_incl 1 x) (cdAt_toSph (incl_ne_zero x)) (Eventually.of_forall toSph_incl)

theorem coframe_frame (x : sph n) (v : V n) :
    coframe x *ᵥ (frame x *ᵥ v) = v := by
  rw [mulVec_mulVec, coframe_mul_frame, one_mulVec]

theorem frame_injective (x : sph n) : Function.Injective (frame x).mulVec :=
  Function.LeftInverse.injective (coframe_frame x)

theorem frame_jac_toSph {v : V (n+1)} (hv : v ≠ 0) (w : V (n+1)) :
    frame (toSph v) *ᵥ (jac (flat _) (sph n) toSph v *ᵥ w) =
      (rad v)⁻¹ • (w - (dir v ⬝ᵥ w) • dir v) := by
  rw [mulVec_mulVec, frame, ← jac_comp _ (cd_incl 1 _) (cdAt_toSph hv),
    jac_congr (eventually_incl_toSph hv), jac_flat_mulVec, fderiv_dir hv]

theorem frame_coframe (x : sph n) (v : V (n+1)) :
    frame x *ᵥ (coframe x *ᵥ v) = v - (incl x ⬝ᵥ v) • incl x := by
  simpa only [coframe, toSph_incl, dir_eq (rad_incl x), rad_incl, inv_one, one_smul] using
    frame_jac_toSph (incl_ne_zero x) v

theorem dot_frame (x : sph n) (v : V n) :
    incl x ⬝ᵥ (frame x *ᵥ v) = 0 := by
  have h := frame_coframe x (frame x *ᵥ v)
  rw [coframe_frame] at h
  exact (smul_eq_zero.mp (sub_eq_self.mp h.symm)).resolve_right (incl_ne_zero x)

theorem frame_coframe_of_ortho (x : sph n) {v : V (n+1)} (hv : incl x ⬝ᵥ v = 0) :
    frame x *ᵥ (coframe x *ᵥ v) = v := by rw [frame_coframe, hv, zero_smul, sub_zero]

theorem mem_range_frame (x : sph n) (v : V (n+1)) :
    v ∈ range (frame x).mulVec ↔ incl x ⬝ᵥ v = 0 := by
  constructor
  · rintro ⟨w, rfl⟩; exact dot_frame x w
  · exact fun hv => ⟨_, frame_coframe_of_ortho x hv⟩

theorem coframe_incl (x : sph n) : coframe x *ᵥ incl x = 0 :=
  frame_injective x (by
    rw [frame_coframe, show incl x ⬝ᵥ incl x = 1 from x.2,
      one_smul, sub_self, mulVec_zero])

theorem jac_toSph {v : V (n+1)} (hv : v ≠ 0) :
    jac (flat _) (sph n) toSph v = (rad v)⁻¹ • coframe (toSph v) := by
  apply ext_of_mulVec_single
  intro i
  apply frame_injective (toSph v)
  rw [frame_jac_toSph hv, smul_mulVec, mulVec_smul, frame_coframe, incl_toSph hv]

section

variable {M : Mfd m} {f : M → sph n} {A : Mat n m} {s : Set M} {x : M}

theorem hasJacWithinAt_iff_incl :
    HasJacWithinAt M (sph n) f A s x ↔
      HasJacWithinAt M (flat _) (incl ∘ f) (frame (f x) * A) s x := by
  constructor
  · exact (hasJacAt_incl _).comp_hasJacWithinAt x
  · intro h
    have t : HasJacWithinAt M (sph n) (toSph ∘ (incl ∘ f))
        (coframe (f x) * (frame (f x) * A)) s x :=
      HasJacAt.comp_hasJacWithinAt x (hasJacAt_toSph_incl _) h
    rwa [← Matrix.mul_assoc, coframe_mul_frame, Matrix.one_mul,
      show toSph ∘ (incl ∘ f) = f from funext fun _ => toSph_incl _] at t

theorem hasJacAt_iff_incl :
    HasJacAt M (sph n) f A x ↔ HasJacAt M (flat _) (incl ∘ f) (frame (f x) * A) x :=
  hasJacWithinAt_iff_incl

end

/-! ## The round metric in stereo coordinates -/

theorem differentiableAt_factor (y : V n) : DifferentiableAt ℝ factor y :=
  ((contDiff_factor 1).differentiable one_ne_zero y)

theorem fderiv_factor (y v : V n) :
    fderiv ℝ factor y v = -(factor y ^ 2 * (y ⬝ᵥ v)) := by
  have h : fderiv ℝ (fun z => factor z * (1 + rad z ^ 2)) y v = 0 := by
    simp_rw [rad_sq, factor_mul]; rw [fderiv_const_apply]; rfl
  have hd : DifferentiableAt ℝ (fun z => 1 + rad z ^ 2) y :=
    (differentiableAt_const _).add ((contDiff_sq_rad (k := 1)).differentiable one_ne_zero _)
  rw [fderiv_fun_mul (differentiableAt_factor _) hd,
    fderiv_const_add, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul, fderiv_sq_rad, rad_sq] at h
  linear_combination factor y / 2 * h - fderiv ℝ factor y v / 2 * factor_mul y

theorem fderiv_param (b : Bool) (y v : V n) :
    fderiv ℝ (param b) y v =
      factor y • (Fin.snoc v 0 : V (n+1))
        - (factor y ^ 2 * (y ⬝ᵥ v)) • (Fin.snoc y (sign b) : V (n+1)) := by
  funext i
  have reduce : fderiv ℝ (param b) y v i = fderiv ℝ (fun z => param b z i) y v := by
    rw [fderiv_apply ((contDiff_param b 1).differentiable one_ne_zero y)]; rfl
  rw [reduce, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp_rw [param_last, Fin.snoc_last]
    rw [fderiv_const_mul ((differentiableAt_factor _).sub_const _), fderiv_sub_const,
      _root_.smul_apply, smul_eq_mul, fderiv_factor]
    ring
  · simp_rw [param_castSucc, Fin.snoc_castSucc]
    let p : V n →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change fderiv ℝ (fun z => factor z * p z) y v = _
    rw [fderiv_fun_mul (differentiableAt_factor _) p.differentiableAt, p.fderiv,
      _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul, fderiv_factor]
    change factor y * v j + y j * _ = _
    ring

theorem dot_fderiv_param (b : Bool) (y v w : V n) :
    fderiv ℝ (param b) y v ⬝ᵥ fderiv ℝ (param b) y w = factor y ^ 2 * (v ⬝ᵥ w) := by
  simp only [fderiv_param, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dot_snoc, sign_mul_self, dotProduct_comm v y]
  linear_combination factor y ^ 3 * (y ⬝ᵥ v) * (y ⬝ᵥ w) * factor_mul y

theorem cd_stereo_symm (b : Bool) (k : ℕ∞ω) :
    Cd (flat n) (sph n) k (stereo b).symm :=
  fun y => (isChart b k).symm_cdAt (mem_univ y)

theorem frame_jac_stereo_symm (b : Bool) (y v : V n) :
    (frame ((stereo b).symm y) * jac (flat n) (sph n) (stereo b).symm y) *ᵥ v =
      fderiv ℝ (param b) y v := by
  rw [frame, ← jac_comp _ (cd_incl 1 _) (cd_stereo_symm b 1 y), jac_flat_mulVec]
  rfl

theorem frame_mulVec (x : sph n) (v : V n) :
    frame x *ᵥ v = fderiv ℝ (param (side x)) ((sph n).chart x x) v :=
  matCL_symm_mulVec _ _

theorem dot_round (x : sph n) (v w : V n) :
    v ⬝ᵥ round x *ᵥ w = (frame x *ᵥ v) ⬝ᵥ (frame x *ᵥ w) := by
  rw [round, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem eq_of_dot {u v : V n} (h : ∀ w, w ⬝ᵥ u = w ⬝ᵥ v) : u = v := by
  funext i
  simpa only [single_one_dotProduct] using h (Pi.single i 1)

theorem round_in_stereo (b : Bool) (y : V n) :
    let j := jac (flat n) (sph n) (stereo b).symm y
    jᵀ * round ((stereo b).symm y) * j = factor y ^ 2 • (1 : Mat n n) := by
  apply ext_of_mulVec_single
  intro i
  apply eq_of_dot
  intro w
  rw [← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, dot_round, mulVec_mulVec, mulVec_mulVec,
    frame_jac_stereo_symm, frame_jac_stereo_symm, dot_fderiv_param, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]

theorem round_eq (x : sph n) :
    round x = denom (side x) (incl x) ^ 2 • (1 : Mat n n) := by
  let b := side x
  let e := (sph n).chart x
  have h : factor (e x) = denom b (incl x) :=
    factor_proj _ x.2 ((sph n).mem x)
  apply ext_of_mulVec_single
  intro i
  apply eq_of_dot
  intro w
  rw [dot_round, frame_mulVec, frame_mulVec, dot_fderiv_param, h, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]

theorem frame_transpose_mulVec (x : sph n) (v : V (n+1)) :
    (frame x)ᵀ *ᵥ v = round x *ᵥ (coframe x *ᵥ v) := by
  apply eq_of_dot
  intro w
  rw [dotProduct_mulVec, vecMul_transpose, dot_round, frame_coframe, dotProduct_sub,
    dotProduct_smul, dotProduct_comm _ (incl x), dot_frame, smul_zero, sub_zero]

theorem frame_transpose (x : sph n) : (frame x)ᵀ = round x * coframe x := by
  apply ext_of_mulVec_single
  intro i
  rw [frame_transpose_mulVec, mulVec_mulVec]

theorem round_pos (x : sph n) {v : V n} (hv : v ≠ 0) :
    0 < v ⬝ᵥ round x *ᵥ v := by
  rw [dot_round, ← rad_sq]
  apply pow_pos
  exact rad_pos_iff.mpr ((frame_injective x).ne hv |>.trans_eq (mulVec_zero _))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph
