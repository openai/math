module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.CharOperator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereRotation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Differential properties of the spin-frame shell
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

namespace Global.Q
open Extensions

open scoped Quaternion
open Set

variable {k l : ℕ∞} {n : WithTop ℕ∞}
variable {E : Type}
variable {s t : Set Plane} {x : Shell} {f h : Shell → E} {g : ℍ[ℝ]}

/-! ### Tube and radial extension -/

lemma mem_tube : x ∈ tube s ↔ x.1 ∈ s ∧ ‖x.2‖ = 1 := Iff.rfl

lemma tube_mono (h : s ⊆ t) : tube s ⊆ tube t :=
  fun _ hx => ⟨h hx.1, hx.2⟩

lemma isCompact_tube (hs : IsCompact s) : IsCompact (tube s) := by
  simpa [Metric.sphere, dist_zero_right] using! hs.prod (isCompact_sphere (0 : ℍ[ℝ]) 1)

lemma isClosed_tube (hs : IsClosed s) : IsClosed (tube s) :=
  hs.prod (isClosed_eq continuous_norm continuous_const)

lemma rad_mem (hx : x.1 ∈ s) (hne : x.2 ≠ 0) : rad x ∈ tube s :=
  ⟨hx, by simp only [rad, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩

lemma rad_eq (hx : ‖x.2‖ = 1) : rad x = x := by
  rw [rad, hx, inv_one, one_smul]

lemma radial_eq (hx : ‖x.2‖ = 1) : radial f x = f x :=
  congrArg f (rad_eq hx)

lemma radial_radial (f : Shell → E) : Radial (radial f) := by
  funext x
  change f (rad (rad x)) = f (rad x)
  by_cases h : x.2 = 0
  · simp [rad, h]
  · rw [rad_eq (rad_mem (mem_univ _) h).2]

lemma Radial.rad (hf : Radial f) (x : Shell) : f (rad x) = f x :=
  congrFun hf x

@[fun_prop] lemma contDiffAt_rad (hx : x.2 ≠ 0) : ContDiffAt ℝ n rad x :=
  contDiffAt_fst.prodMk (((contDiffAt_snd.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_snd)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.radial (hf : CAt k f x) (hx : ‖x.2‖ = 1) :
    CAt k (radial f) x := by
  have h : CAt k f (rad x) := by rwa [rad_eq hx]
  exact h.comp x (contDiffAt_rad (norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.COn.radial (hf : COn k f (tube s)) :
    COn k (radial f) (tube s) :=
  fun _ hx => (hf _ hx).radial hx.2

/-! ### Angular generators -/

/-- Generator vectors in ℝ³, ordered J,−I,K. -/
def axis3 : Fin 3 → X 3 :=
  Fin.lastCases (axis (X 3) 2) ![axis (X 3) 1, -axis (X 3) 0]

/-- Unit imaginary generators. -/
def axisQ (i : Fin 3) : ℍ[ℝ] := asQuat (axis3 i)

lemma angular_castSucc (g : ℍ[ℝ]) (i : Fin 2) :
    angular g i.castSucc = horizontal g i :=
  Fin.lastCases_castSucc ..

lemma angular_two (g : ℍ[ℝ]) : angular g 2 = vertical g :=
  Fin.lastCases_last ..

lemma angular_axis (g : ℍ[ℝ]) (i : Fin 3) :
    angular g i = (2 : ℝ)⁻¹ • (g * axisQ i) := by
  cases i using Fin.lastCases <;> simp only [angular, axisQ, axis3, vertical, horizontal,
    Fin.lastCases_last, Fin.lastCases_castSucc]

@[fun_prop] lemma contDiff_angular (i : Fin 3) : ContDiff ℝ n (angular · i) := by
  simp_rw [angular_axis]
  fun_prop

lemma fderiv_angular (g h : ℍ[ℝ]) (i : Fin 3) :
    fderiv ℝ (angular · i) g h = angular h i := by
  simp_rw [angular_axis]
  let L := (2 : ℝ)⁻¹ • ContinuousLinearMap.mul ℝ ℍ[ℝ] |>.flip (axisQ i)
  exact DFunLike.congr_fun (L.fderiv (x := g)) h

lemma star_axisQ (i : Fin 3) : star (axisQ i) = - axisQ i := star_asQuat _

lemma axisQ_zero : axisQ 0 = ⟨0, 0, 1, 0⟩ := rfl
lemma axisQ_one : axisQ 1 = ⟨0, -1, 0, 0⟩ := by
  change (⟨0, -1, -0, -0⟩ : ℍ[ℝ]) = _
  rw [neg_zero]
lemma axisQ_two : axisQ 2 = ⟨0, 0, 0, 1⟩ := rfl

lemma axisQ_cyclic (i : Fin 3) : axisQ i * axisQ (i+1) = axisQ (i+2) := by
  fin_cases i <;> erw [axisQ_zero, axisQ_one, axisQ_two] <;>
    apply Quaternion.ext <;> simp

lemma axisQ_cyclic' (i : Fin 3) : axisQ (i+1) * axisQ i = -axisQ (i+2) := by
  simpa only [star_mul, star_axisQ, neg_mul_neg] using congrArg Star.star (axisQ_cyclic i)

private lemma len_axis3 (i : Fin 3) : len (axis (X 3) i) = 1 :=
  (len_single _ _).trans abs_one

lemma norm_axisQ (i : Fin 3) : ‖axisQ i‖ = 1 := by
  rw [axisQ, norm_asQuat]
  fin_cases i
  · exact len_axis3 1
  · exact (len_neg _).trans (len_axis3 0)
  · exact len_axis3 2

lemma axisQ_mul_self (i : Fin 3) : axisQ i * axisQ i = -1 := by
  have h := mul_star_unit (norm_axisQ i)
  rwa [star_axisQ, mul_neg, neg_eq_iff_eq_neg] at h

lemma angular_cyclic (g : ℍ[ℝ]) (i : Fin 3) :
    angular (angular g i) (i+1) - angular (angular g (i+1)) i = angular g (i+2) := by
  simp only [angular_axis, smul_mul_assoc, mul_assoc, axisQ_cyclic, axisQ_cyclic', mul_neg,
    smul_neg, sub_neg_eq_add]
  rw [← smul_add, ← add_smul]
  norm_num

/-! ### Angular paths -/

/-- One-parameter quaternions generating each angular derivative. -/
def turn (i : Fin 3) (t : ℝ) : ℍ[ℝ] :=
  Real.cos (t/2) • 1 + Real.sin (t/2) • axisQ i

@[simp] lemma turn_zero (i : Fin 3) : turn i 0 = 1 := by simp [turn]

lemma turn_add (i : Fin 3) (a b : ℝ) : turn i (a+b) = turn i a * turn i b := by
  simp only [turn, add_div, Real.cos_add, Real.sin_add, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, axisQ_mul_self, smul_neg, smul_smul, sub_smul, add_smul,
    smul_add, mul_comm (_ : ℝ)]
  abel

lemma star_turn (i : Fin 3) (t : ℝ) : star (turn i t) = turn i (-t) := by
  simp [turn, neg_div, star_axisQ]

@[simp] lemma norm_turn (i : Fin 3) (t : ℝ) : ‖turn i t‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  calc
    ‖turn i t‖ ^ 2 = ‖turn i t * star (turn i t)‖ := by rw [norm_mul, norm_star, sq]
    _ = _ := by rw [star_turn, ← turn_add, add_neg_cancel, turn_zero, norm_one, one_pow]

@[fun_prop] lemma contDiff_turn (i : Fin 3) : ContDiff ℝ n (turn i) := by
  unfold turn
  fun_prop

lemma hasDerivAt_turn (i : Fin 3) (t : ℝ) :
    HasDerivAt (turn i) (angular (turn i t) i) t := by
  have h : HasDerivAt (fun x : ℝ => x/2) (1/2) t :=
    (hasDerivAt_id' t).div_const _
  convert! (h.cos.smul_const (1 : ℍ[ℝ])).add (h.sin.smul_const (axisQ i)) using 1
  simp only [angular_axis, turn, add_mul, smul_mul_assoc, axisQ_mul_self, one_mul,
    smul_add, smul_smul, smul_neg, mul_neg, neg_smul, one_div, mul_comm _ (2 : ℝ)⁻¹]
  rw [add_comm]

/-- Angular flow. -/
def roll (i : Fin 3) (t : ℝ) (x : Shell) : Shell := (x.1, x.2 * turn i t)

@[simp] lemma roll_zero (i : Fin 3) (x : Shell) : roll i 0 x = x := by
  rw [roll, turn_zero, mul_one]

@[fun_prop] lemma contDiff_roll (i : Fin 3) :
    ContDiff ℝ n (fun z : ℝ × Shell => roll i z.1 z.2) := by
  unfold roll
  fun_prop

lemma roll_mem (i : Fin 3) (t : ℝ) (hx : x ∈ tube s) : roll i t x ∈ tube s :=
  ⟨hx.1, by simp [roll, norm_mul, hx.2]⟩

lemma hasDerivAt_roll (i : Fin 3) (t : ℝ) (x : Shell) :
    HasDerivAt (roll i · x) (0, angular (roll i t x).2 i) t := by
  refine (hasDerivAt_const _ _).prodMk ?_
  simpa only [angular_axis, mul_smul_comm, ← mul_assoc] using!
    (hasDerivAt_turn i t).const_mul x.2

lemma hasDerivAt_roll_comp (i : Fin 3) (t : ℝ) (x : Shell)
    (hf : DifferentiableAt ℝ f (roll i t x)) :
    HasDerivAt (fun a => f (roll i a x)) (dang i f (roll i t x)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_roll i t x)

lemma hasDerivAt_roll_zero (i : Fin 3) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (roll i t x)) (dang i f x) 0 := by
  simpa only [roll_zero] using hasDerivAt_roll_comp i 0 x (f := f) (by rwa [roll_zero])

/-! ### Derivative congruence -/

lemma dang_castSucc (i : Fin 2) : dang i.castSucc f = da i f := by
  ext
  rw [dang, angular_castSucc, da]

lemma dang_two : dang 2 f = dv f := by
  ext
  rw [dang, angular_two, dv]

lemma dang_congr (i : Fin 3) (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (hx : x ∈ tube s) (he : EqOn f h (tube s)) :
    dang i f x = dang i h x := by
  have a := hasDerivAt_roll_zero i hf
  have e : (fun t => f (roll i t x)) = fun t => h (roll i t x) :=
    funext fun t => he (roll_mem i t hx)
  rw [e] at a
  exact a.unique (hasDerivAt_roll_zero i hh)

lemma dv_congr (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (hx : x ∈ tube s) (he : EqOn f h (tube s)) :
    dv f x = dv h x := by
  rw [← dang_two, ← dang_two]
  exact dang_congr _ hf hh hx he

lemma du_dy_congr (hs : s ⊆ closure (interior s)) (hf : CAt 1 f x) (hh : CAt 1 h x)
    (hx : x ∈ tube s) (he : EqOn f h (tube s)) :
    du f x = du h x ∧ dy f x = dy h x := by
  rcases x with ⟨p, g⟩
  have e : EqOn (fun z => f (z, g)) (fun z => h (z, g)) s := fun _ hz => he ⟨hz, hx.2⟩
  have lin : CAt 1 (fun z => (z, g)) p := contDiffAt_id.prodMk contDiffAt_const
  have aux (i : Unit ⊕ Unit) : pd (.inl i) f (p, g) = pd (.inl i) h (p, g) :=
    (pds_left [i] hf).symm.trans ((pd_eq_boundary (hs hx.1)
      e.eventuallyEq_nhdsWithin i (hf.comp p lin) (hh.comp p lin)).trans (pds_left [i] hh))
  exact ⟨aux (.inl ()), aux (.inr ())⟩

lemma hasDerivAt_u (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun u => f ((u, x.1.2), x.2)) (du f x) x.1.1 :=
  hf.along_path ((hasDerivAt_pair_left x.1.1 x.1.2).prodMk (hasDerivAt_const _ x.2)) rfl

lemma hasDerivAt_y (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y => f ((x.1.1, y), x.2)) (dy f x) x.1.2 :=
  hf.along_path ((hasDerivAt_pair_right x.1.1 x.1.2).prodMk (hasDerivAt_const _ x.2)) rfl

lemma du_congr_line {a b : ℝ} (hab : a ≠ b) (hx : x.1.1 ∈ uIcc a b)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (he : ∀ u ∈ uIcc a b, f ((u, x.1.2), x.2) = h ((u, x.1.2), x.2)) :
    du f x = du h x :=
  (uniqueDiffOn_uIcc hab _ hx).eq_deriv _ (hasDerivAt_u hf).hasDerivWithinAt
    ((hasDerivAt_u hh).hasDerivWithinAt.congr he (he _ hx))

lemma dy_congr_line {a b : ℝ} (hab : a ≠ b) (hx : x.1.2 ∈ uIcc a b)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (he : ∀ y ∈ uIcc a b, f ((x.1.1, y), x.2) = h ((x.1.1, y), x.2)) :
    dy f x = dy h x :=
  (uniqueDiffOn_uIcc hab _ hx).eq_deriv _ (hasDerivAt_y hf).hasDerivWithinAt
    ((hasDerivAt_y hh).hasDerivWithinAt.congr he (he _ hx))

/-! ### Regularity -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.du (hf : CAt k f x) (hk : l + 1 ≤ k) : CAt l (du f) x :=
  hf.pd (Sum.inl (Sum.inl ())) hk

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.dy (hf : CAt k f x) (hk : l + 1 ≤ k) : CAt l (dy f) x :=
  hf.pd (Sum.inl (Sum.inr ())) hk

/-- Angular vector fields as ambient linear maps. -/
def angVec (i : Fin 3) : Shell →L[ℝ] Shell :=
  ContinuousLinearMap.prod 0
    (((2 : ℝ)⁻¹ • (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (axisQ i)).comp
      (ContinuousLinearMap.snd ..))

lemma angVec_apply (i : Fin 3) (x : Shell) : angVec i x = (0, angular x.2 i) := by
  rw [angular_axis]
  rfl

lemma dang_eq (i : Fin 3) : dang i f = fun x => fderiv ℝ f x (angVec i x) := by
  simp only [angVec_apply]
  rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.dang (hf : CAt k f x) (i : Fin 3) (hk : l + 1 ≤ k) :
    CAt l (dang i f) x := by
  rw [dang_eq]
  exact (hf.fderiv_c hk).clm_apply (angVec i).contDiff.contDiffAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.dv (hf : CAt k f x) (hk : l + 1 ≤ k) : CAt l (dv f) x := by
  rw [← dang_two]
  exact hf.dang _ hk

/-! ### Commutators -/

open VectorField

lemma dang_comm (i : Fin 3) (hf : CAt 2 f x) :
    dang i (dang (i+1) f) x - dang (i+1) (dang i f) x = dang (i+2) f x := by
  simp only [dang_eq]
  rw [← fderiv_apply_lieBracket hf (by simp) (angVec _).differentiableAt
    (angVec _).differentiableAt, lieBracket_eq]
  beta_reduce
  rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  simp only [angVec_apply, Prod.mk_sub_mk, sub_zero, angular_cyclic]

lemma fderiv_dang_plane (i : Fin 3) (hf : CAt 2 f x) (v : Plane) :
    fderiv ℝ (dang i f) x (v, 0) = dang i (fun z => fderiv ℝ f z (v, 0)) x := by
  simp only [dang_eq]
  rw [← sub_eq_zero,
    ← fderiv_apply_lieBracket hf (by simp) (angVec i).differentiableAt
      (differentiableAt_const (v, 0)),
    lieBracket_eq]
  beta_reduce
  rw [ContinuousLinearMap.fderiv, fderiv_const_apply, zero_apply, sub_zero,
    angVec_apply, angular_axis, zero_mul, smul_zero]
  exact map_zero _

lemma du_dang (i : Fin 3) (hf : CAt 2 f x) :
    du (dang i f) x = dang i (du f) x :=
  fderiv_dang_plane i hf _

lemma dy_dang (i : Fin 3) (hf : CAt 2 f x) :
    dy (dang i f) x = dang i (dy f) x :=
  fderiv_dang_plane i hf _

lemma du_dy (hf : CAt 2 f x) : du (dy f) x = dy (du f) x :=
  pd_comm (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr ())) hf

end Global.Q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
