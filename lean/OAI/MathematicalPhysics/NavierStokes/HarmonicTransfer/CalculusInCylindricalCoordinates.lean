module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PolarDefinition
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Periodic
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Growth
import Mathlib.Analysis.SpecialFunctions.Complex.Arg


open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField

variable [Scale]

/-! ## Points -/

lemma area_nonneg (x : AsymptoticVector3) : 0 ≤ area x :=
  div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two

lemma two_mul_area (x : AsymptoticVector3) : 2 * area x = x 0 ^ 2 + x 1 ^ 2 :=
  mul_div_cancel₀ _ two_ne_zero

lemma area_eq_zero {x : AsymptoticVector3} : area x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  simp [area, div_eq_zero_iff, add_eq_zero_iff_of_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))]

lemma norm_area_eq (x : AsymptoticVector3) : ‖area x‖ = max ‖x 0‖ ‖x 1‖ ^ 2 := by
  rw [area, norm_div, um_add_nonneg (sq_nonneg _) (sq_nonneg _), norm_pow, norm_pow,
    norm_ofNat_col, div_one]
  have h : MonotoneOn (fun a : ℝ => a ^ 2) (Set.Ici 0) :=
    fun _ ha _ _ hab => pow_le_pow_left₀ ha hab _
  exact (h.map_max (norm_nonneg _) (norm_nonneg _)).symm

lemma norm_asymptoticVector3_max (x : AsymptoticVector3) : ‖x‖ = max (max ‖x 0‖ ‖x 1‖) ‖x 2‖ := by
  rw [norm_asymptoticVector3, norm_asymptoticVector2, hor_zero, hor_one]

namespace Polar

variable {Y r : 𝓡}

/-- Radius as a function of area. -/
def rad (Y : 𝓡) := csqrt (2 * Y)

lemma cont_rad : Continuous rad :=
  (continuousOn_univ.mp ni_csqrt.continuousOn).comp (continuous_const.mul continuous_id)

lemma rad_nonneg (Y : 𝓡) : 0 ≤ rad Y := csqrt_nonneg _
lemma rad_pos (h : 0 < Y) : 0 < rad Y := csqrt_pos.mpr (mul_pos zero_lt_two h)
lemma rad_wall : rad (1 / 2) = 1 := by simp [rad]
lemma sq_rad (h : 0 ≤ Y) : rad Y ^ 2 = 2 * Y := sq_csqrt (mul_nonneg zero_le_two h)
lemma norm_rad (h : 0 ≤ Y) : ‖rad Y‖ = Real.sqrt ‖Y‖ := by
  rw [rad, norm_csqrt (mul_nonneg zero_le_two h), norm_mul, norm_ofNat_col, one_mul]

lemma rad_half_sq (h : 0 ≤ r) : rad (r ^ 2 / 2) = r := by
  rw [rad, mul_div_cancel₀ _ two_ne_zero, csqrt_sq_eq_abs, abs_of_nonneg h]

end Polar
open Polar

lemma polar_zero (z θ Y : 𝓡) : polar z θ Y 0 = csqrt (2 * Y) * ccos θ := rfl
lemma polar_one (z θ Y : 𝓡) : polar z θ Y 1 = csqrt (2 * Y) * csin θ := rfl
@[simp] lemma polar_two (z θ Y : 𝓡) : polar z θ Y 2 = z := rfl

@[simp] lemma area_polar (z θ : 𝓡) {Y : 𝓡} (h : 0 ≤ Y) : area (polar z θ Y) = Y := by
  rw [area, polar_zero, polar_one, mul_pow, mul_pow, ← mul_add,
    sq_csqrt (mul_nonneg zero_le_two h), add_comm, csin_sq_add_ccos_sq, mul_one]
  exact mul_div_cancel_left₀ _ two_ne_zero

lemma polar_eq {z z' θ θ' Y Y' : 𝓡} (hY : 0 < Y) (hY' : 0 < Y') :
    polar z θ Y = polar z' θ' Y' ↔ z = z' ∧ wave θ = wave θ' ∧ Y = Y' := by
  constructor
  · intro h
    have e : Y = Y' := by
      rw [← area_polar z θ hY.le, h, area_polar _ _ hY'.le]
    subst Y'
    refine ⟨congrFun h 2, ?_, rfl⟩
    have ne := (csqrt_pos.mpr (mul_pos zero_lt_two hY)).ne'
    have ea : ccos θ = ccos θ' := mul_left_cancel₀ ne (congrFun h 0)
    have eb : csin θ = csin θ' := mul_left_cancel₀ ne (congrFun h 1)
    rw [wave_trig θ, ea, eb, ← wave_trig]
  · rintro ⟨rfl, h, rfl⟩
    simp only [polar, ccos, csin, h]

lemma exists_polar (x : AsymptoticVector3) : ∃ θ, polar (x 2) θ (area x) = x := by
  let z : ℕ → ℂ := fun i => ⟨reprSeq (x 0) i, reprSeq (x 1) i⟩
  let θ := DCol.lift (fun i => (z i).arg)
  have rθ : Represents (fun i => (z i).arg) θ :=
    DCol.represents_lift ((PolyGrowth.const Real.pi).mono (Filter.Eventually.of_forall fun i =>
      le_trans (Complex.abs_arg_le_pi _) (le_abs_self _)))
  have r₀ := represents_reprSeq (x 0)
  have r₁ := represents_reprSeq (x 1)
  have rr : Represents (fun i => ‖z i‖) (csqrt (2 * area x)) := by
    rw [two_mul_area, sq, sq]
    simp only [Complex.norm_def, Complex.normSq_apply]
    exact ((r₀.mul r₀).add (r₁.mul r₁)).csqrt
  refine ⟨θ, ?_⟩
  funext i
  fin_cases i
  · exact (rr.mul rθ.ccos).eq (r₀.congr (Filter.Eventually.of_forall fun i =>
      (Complex.norm_mul_cos_arg (z i)).symm))
  · exact (rr.mul rθ.csin).eq (r₁.congr (Filter.Eventually.of_forall fun i =>
      (Complex.norm_mul_sin_arg (z i)).symm))
  · rfl

lemma continuous_polar_area (z θ : 𝓡) : Continuous (polar z θ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact cont_rad.mul continuous_const
  · exact cont_rad.mul continuous_const
  · exact continuous_const

/-! ## Velocities -/

section
variable (x : AsymptoticVector3)

lemma polarVec_zero (X A W : 𝓡) : polarVec x X A W 0 = W * x 0 - A * x 1 := rfl
lemma polarVec_one (X A W : 𝓡) : polarVec x X A W 1 = W * x 1 + A * x 0 := rfl
@[simp] lemma polarVec_two (X A W : 𝓡) : polarVec x X A W 2 = X := rfl

/-- Area differential. -/
def dArea (v : AsymptoticVector3) : 𝓡 := x 0 * v 0 + x 1 * v 1

/-- Numerator of the angular differential. We often work directly with this,
to avoid division by radius (and its nonzero side condition). -/
def angular (v : AsymptoticVector3) : 𝓡 := x 0 * v 1 - x 1 * v 0

@[simp] lemma dArea_polarVec (X A W : 𝓡) :
    dArea x (polarVec x X A W) = 2 * area x * W := by
  rw [dArea, polarVec_zero, polarVec_one, two_mul_area]
  ring

@[simp] lemma angular_polarVec (X A W : 𝓡) :
    angular x (polarVec x X A W) = 2 * area x * A := by
  rw [angular, polarVec_zero, polarVec_one, two_mul_area]
  ring

lemma polarVec_dot (X A W : 𝓡) (v : AsymptoticVector3) :
    dotProduct (polarVec x X A W) v = X * v 2 + A * angular x v + W * dArea x v := by
  rw [dotProduct, Fin.sum_univ_three, polarVec_zero, polarVec_one, polarVec_two, angular, dArea]
  ring

end

/-! ## First derivatives -/

section calculus
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {S : Set E} {a v : E} {x : E → AsymptoticVector3} {dx : AsymptoticVector3}

@[fun_prop]
lemma Asymptotic.RegOn.area (hx : RegularOn x S) : RegularOn (fun t => area (x t)) S :=
  (((hx.apply 0).pow 2).add ((hx.apply 1).pow 2)).div (.const _) (fun _ _ => two_ne_zero)

@[jet_rule]
lemma Asymptotic.CDAt.area (hx : HasRegularDerivAlongAt a v x dx) :
    HasRegularDerivAlongAt a v (fun t => area (x t)) (dArea (x a) dx) := by
  unfold HarmonicTransfer.area
  jets
  rw [dArea]
  norm_num
  ring

@[fun_prop]
lemma Asymptotic.RegAt.area (hx : RegularAt x a) : RegularAt (fun t => area (x t)) a :=
  (CDAt.area (hx.cdat 0)).reg

lemma dirDerivWithin_area (y w : AsymptoticVector3) : dirDerivWithin Set.univ w area y = dArea y w :=
  (Asymptotic.CDAt.area HasRegularDerivAlongAt.id).eqn

variable {z θ Y : E → 𝓡} {dz dθ dY : 𝓡}

@[fun_prop]
lemma Asymptotic.RegOn.polar (hz : RegularOn z S) (hθ : RegularOn θ S)
    (hY : RegularOn Y S) (hpos : ∀ t ∈ S, 0 < Y t) :
    RegularOn (fun t => polar (z t) (θ t) (Y t)) S := by
  have hr := ((RegularOn.const 2).mul hY).csqrt fun t ht => mul_pos zero_lt_two (hpos t ht)
  apply RegularOn.pi
  intro i
  fin_cases i
  · exact hr.mul hθ.ccos
  · exact hr.mul hθ.csin
  · exact hz

lemma Asymptotic.CDAt.radial (hY : HasRegularDerivAlongAt a v Y dY) (hpos : 0 < Y a) :
    HasRegularDerivAlongAt a v (fun t => csqrt (2 * Y t)) (dY / (2 * Y a) * csqrt (2 * Y a)) := by
  have h : 0 < 2 * Y a := mul_pos zero_lt_two hpos
  have h2 : HasRegularDerivAlongAt a v (fun t => 2 * Y t) (2 * dY) := by jets; ring
  refine (HasRegularDerivAlongAt.after csqrt h2 (regularAt_csqrt h)).of_eq ?_
  rw [dirDerivWithin_univ, (hasDerivAt_csqrt h).hasFDerivAt.fderiv]
  change 2 * dY * (2 * csqrt (2 * Y a))⁻¹ = _
  rw [← div_eq_mul_inv, mul_div_mul_left _ _ two_ne_zero, div_mul_eq_mul_div,
    div_eq_div_iff (csqrt_pos.mpr h).ne' h.ne', mul_assoc, ← sq, sq_csqrt h.le]

lemma Polar.der_rad {Y : 𝓡} (h : 0 < Y) : HasDerivAt rad ((rad Y)⁻¹) Y := by
  refine (Asymptotic.CDAt.radial HasRegularDerivAlongAt.id h).hasDerivAt.congr_deriv ?_
  change 1 / (2 * Y) * rad Y = _
  rw [← sq_rad h.le, sq, one_div, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (rad_pos h).ne', mul_one]

@[jet_rule]
lemma Asymptotic.CDAt.polar (hz : HasRegularDerivAlongAt a v z dz)
    (hθ : HasRegularDerivAlongAt a v θ dθ)
    (hY : HasRegularDerivAlongAt a v Y dY) (hpos : 0 < Y a) :
    HasRegularDerivAlongAt a v (fun t => polar (z t) (θ t) (Y t))
      (polarVec (polar (z a) (θ a) (Y a)) dz dθ (dY / (2 * Y a))) := by
  unfold HarmonicTransfer.polar
  jets [radial hY hpos]
  unfold polarVec
  simp
  constructor <;> ring

@[fun_prop]
lemma Asymptotic.RegAt.polar (hz : RegularAt z a) (hθ : RegularAt θ a)
    (hY : RegularAt Y a) (hpos : 0 < Y a) :
    RegularAt (fun t => polar (z t) (θ t) (Y t)) a :=
  (CDAt.polar (hz.cdat 0) (hθ.cdat 0) (hY.cdat 0) hpos).reg

variable {X A W : E → 𝓡} {dX dA dW : 𝓡}

@[jet_rule]
lemma Asymptotic.CDAt.polarVec (hx : HasRegularDerivAlongAt a v x dx)
    (hX : HasRegularDerivAlongAt a v X dX)
    (hA : HasRegularDerivAlongAt a v A dA) (hW : HasRegularDerivAlongAt a v W dW) :
    HasRegularDerivAlongAt a v (fun t => polarVec (x t) (X t) (A t) (W t))
      (polarVec (x a) dX dA dW + polarVec dx 0 (A a) (W a)) := by
  unfold HarmonicTransfer.polarVec
  jets
  funext i
  fin_cases i <;> simp <;> abel

end calculus

/-- Variation of a polar vector along another polar vector, again as a polar vector. -/
lemma polarVec_chain (x : AsymptoticVector3) (tz ta tw dX dA dW A W : 𝓡) :
    polarVec x dX dA dW + polarVec (polarVec x tz ta tw) 0 A W =
      polarVec x dX (dA + W * ta + A * tw) (dW + W * tw - A * ta) := by
  funext i
  fin_cases i <;> simp [polarVec] <;> ring

/-! ## Vector form and Jacobian -/

open Set

/-- Cylindrical to Cartesian, input order (axial, angular, area). -/
def polarize (u : AsymptoticVector3) : AsymptoticVector3 := polar (u 0) (u 1) (u 2)

namespace Polar

@[simp]
lemma area_polarize {u : AsymptoticVector3} (h : 0 ≤ u 2) :
    area (polarize u) = u 2 := area_polar _ _ h

@[simp] lemma polarize_two (u : AsymptoticVector3) : polarize u 2 = u 0 := rfl

/-- Noncanonical (not regular) argument choice for coordinates. -/
def lower (x : AsymptoticVector3) : AsymptoticVector3 := ![x 2, (exists_polar x).choose, area x]

@[simp] lemma lower_zero (x : AsymptoticVector3) : lower x 0 = x 2 := rfl
@[simp] lemma lower_two (x : AsymptoticVector3) : lower x 2 = area x := rfl

@[simp] lemma polarize_lower (x : AsymptoticVector3) : polarize (lower x) = x :=
  (exists_polar x).choose_spec

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {S : Set E} {a v : E} {u : E → AsymptoticVector3} {du : AsymptoticVector3}

@[fun_prop]
lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegOn.polarize
    (hu : RegularOn u S) (h : ∀ t ∈ S, 0 < u t 2) :
    RegularOn (fun t => polarize (u t)) S :=
  Asymptotic.RegOn.polar (hu.apply 0) (hu.apply 1) (hu.apply 2) h

@[fun_prop]
lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegAt.polarize
    (hu : RegularAt u a) (h : 0 < u a 2) :
    RegularAt (fun t => polarize (u t)) a :=
  Asymptotic.RegAt.polar (hu.apply 0) (hu.apply 1) (hu.apply 2) h

@[jet_rule]
lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CDAt.polarize
    (hu : HasRegularDerivAlongAt a v u du) (h : 0 < u a 2) :
    HasRegularDerivAlongAt a v (fun t => polarize (u t))
      (polarVec (polarize (u a)) (du 0) (du 1) (du 2 / (2 * u a 2))) :=
  Asymptotic.CDAt.polar (hu.apply 0) (hu.apply 1) (hu.apply 2) h

end

lemma dirDerivWithin_polarize {u : AsymptoticVector3} (h : 0 < u 2) (w : AsymptoticVector3) :
    dirDerivWithin univ w polarize u = polarVec (polarize u) (w 0) (w 1) (w 2 / (2 * u 2)) :=
  (Asymptotic.CDAt.polarize HasRegularDerivAlongAt.id h).eqn

lemma det_jacobianWithin_polarize {u : AsymptoticVector3} (h : 0 < u 2) :
    (jacobianWithin univ polarize u).det = -1 := by
  rw [Matrix.det_fin_three]
  simp [jacobianWithin, dirDerivWithin_polarize h, polarVec_zero, polarVec_one, asymptoticUnitVec]
  calc
    _ = -((polarize u 0 ^ 2 + polarize u 1 ^ 2) / (2 * u 2)) := by ring
    _ = -1 := by
      rw [← two_mul_area, area_polarize h.le, div_self (mul_ne_zero two_ne_zero h.ne')]

end Polar

/-! ## Jet bounds -/

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

lemma Asymptotic.CJet.rad {P : Set E} {Y : E → 𝓡} {x : E}
    (hY : JetBound P Y x ‖Y x‖) (hp : 0 < Y x) :
    JetBound P (fun y => rad (Y y)) x ‖rad (Y x)‖ :=
  ((JetBound.const 2).mul hY).csqrt (mul_pos zero_lt_two hp) (norm_mul 2 (Y x)).symm.le

/-- Rates angular 1 and area comparable to current area give Cartesian
jets at most comparable to the radius (both for large and small radii).
No restriction on axial coordinate or base angle. -/
lemma Polar.cjet_xy {P : Set E} {z θ Y : E → 𝓡} {x : E}
    (hY : JetBound P Y x ‖Y x‖) (hp : 0 < Y x) (ht : PositiveOrderJetBound P θ x {v | ‖v‖ ≤ 1}) :
    JetBound P (fun y => polar (z y) (θ y) (Y y) 0) x (Real.sqrt ‖Y x‖) ∧
    JetBound P (fun y => polar (z y) (θ y) (Y y) 1) x (Real.sqrt ‖Y x‖) := by
  have hr := Asymptotic.CJet.rad hY hp
  rw [norm_rad hp.le] at hr
  exact ⟨(hr.mul ((cjet_ccos _).comp ht)).mono (mul_one _).le,
    (hr.mul ((cjet_csin _).comp ht)).mono (mul_one _).le⟩

variable {r R : ℝ}

lemma cart_coord_jet (x : AsymptoticVector3) (i : Fin 3) (hr : 0 ≤ r) :
    PositiveOrderJetBound {v | ‖v‖ ≤ r} (fun y => y i) x {v | ‖v‖ ≤ r} :=
  (PositiveOrderJetBound.id_box x hr).clm (ContinuousLinearMap.proj i)
    (fun v hv => (norm_le_pi_norm v i).trans hv)

lemma area_offset (x : AsymptoticVector3) (hr : 0 ≤ r) (hr' : r ≤ R)
    (h₀ : ‖x 0‖ ≤ R) (h₁ : ‖x 1‖ ≤ R) :
    CJetOffset {v | ‖v‖ ≤ r} area x (r * R) := by
  have h {i} (hi : ‖x i‖ ≤ R) :
      CJetOffset {v | ‖v‖ ≤ r} (fun y => y i ^ 2) x (r * R) := by
    refine (((cart_coord_jet x i hr).toOffset hr).pow 2).mono
      (mul_le_mul_of_nonneg_left ?_ hr)
    simpa using max_le hr' hi
  exact (((h h₀).add (h h₁)).div_const 2).mono (by simp)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
