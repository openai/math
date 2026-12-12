import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.Geometry.Skein.Khovanov.Resolution

/-!
Complex coordinates on four-space and angle lifts describe winding on the first semicircle.
-/

namespace OAI.Geometry.Skein.CircleCoordinates.Winding

open scoped ContDiff _root_.Manifold _root_.Topology Function ComplexConjugate
open Skein Khovanov Khovanov.DoublePoints Khovanov.RegularProjection
open Function Set Filter Real

noncomputable section
open Classical

abbrev period := 2*Real.pi

-- Cyclic motion components.

def unitVector (t : ℝ) : ℂ := ⟨cos t, sin t⟩

lemma unitVector_eq_exp (t) : unitVector t = (Circle.exp t : ℂ) := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; apply Complex.ext <;> simp [unitVector, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma periodic_unitVector : Periodic unitVector period :=
  fun t => by rw [unitVector_eq_exp, unitVector_eq_exp, Circle.periodic_exp t]

@[simp] lemma norm_unitVector (t) : ‖unitVector t‖ = (1 : ℝ) := by
  rw [unitVector_eq_exp, Circle.norm_coe]

lemma contDiff_unitVector : ContDiff ℝ ∞ unitVector := by
  have h : unitVector = fun t : ℝ => Complex.equivRealProdCLM.symm (cos t, sin t) := rfl
  rw [h]; exact Complex.equivRealProdCLM.symm.contDiff.comp (Real.contDiff_cos.prodMk contDiff_sin)

lemma injOn_unitVector (a : ℝ) : InjOn unitVector (Ico a (a+period)) :=
  fun _ u _ v w => Circle.exp_injOn_Ico
    (by linarith only [show a+period-a = 2*π by unfold period; ring]) u v
    (Subtype.ext (show ((Circle.exp _ : Circle) : ℂ) = _ from (unitVector_eq_exp _).symm.trans
        (w.trans (unitVector_eq_exp _))))

def normalizer (a : ℝ):=√(1+a^2)

lemma normalizer_sq (a) : normalizer a ^ 2 = 1+a^2 := Real.sq_sqrt (by positivity)

theorem normalizer_pos (a) : 0 < normalizer a := by unfold normalizer; positivity

end

end OAI.Geometry.Skein.CircleCoordinates.Winding

namespace OAI.Geometry.Skein.CircleCoordinates.Winding

open scoped ContDiff _root_.Manifold _root_.Topology Function ComplexConjugate
open Skein Khovanov Khovanov.DoublePoints Khovanov.RegularProjection
open Function Set Filter Real

noncomputable section

abbrev halfTurns (M : ℕ) := 2*M

abbrev Breakpoint (M) := Fin (halfTurns M+1)

structure AngleLift (M : ℕ) where
 two_le_degree : 2 ≤ M
 angle : ℝ→ℝ
 smooth : ContDiff ℝ ∞ angle
 add_period (i : ℝ) : angle (i+period) = angle i+M*period
 const_second_half : ∀ i ∈ Icc π period, angle i = M*period
 breakpoint : Breakpoint M→ ℝ
 breakpoint_zero : breakpoint 0 = 0
 breakpoint_last : breakpoint (Fin.last _) = π
 strictMono_breakpoint : StrictMono breakpoint
 angle_breakpoint (i) : angle (breakpoint i) = i.val*π
 strictMonoOn_first_half : StrictMonoOn angle (Icc 0 π)
 deriv_pos : ∀ i ∈ Ioo 0 π, 0 < deriv angle i

structure SlopePair where
 upper : ℝ
 lower : ℝ
 upper_le : upper ≤ 1/4
 lower_lt_upper : lower < upper
 lower_pos : 0 < lower

end

end OAI.Geometry.Skein.CircleCoordinates.Winding

namespace OAI.Geometry.Skein.CircleCoordinates.Winding.Subdivision

open scoped ContDiff _root_.Manifold _root_.Topology Function ComplexConjugate
open Skein Khovanov Khovanov.DoublePoints Khovanov.RegularProjection
open Function Set Filter Real

noncomputable section
open Classical

variable {k : ℕ} (i j : Fin k) (t : ℝ)

def spacing (k : ℕ) := π/((k : ℝ)+1)

def endpoint (u : Fin (k+1)) := π+(u.val : ℝ)*spacing k

abbrev left (i : Fin k) := endpoint i.castSucc

abbrev right (i : Fin k) := endpoint i.succ

def midpoint := (left i+right i)/2

def amplitude (k : ℕ) := spacing k/3

def angle := midpoint i+amplitude k*sin t

lemma spacing_pos : 0 < spacing k := by unfold spacing; positivity

lemma right_eq : right i = left i+spacing k := by unfold left right endpoint spacing; simp; ring

lemma pi_le_endpoint (u : Fin (k+1)) : π ≤ endpoint u :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) spacing_pos.le)

lemma strictMono_endpoint : StrictMono (endpoint (k := k)) :=
  fun i j z => add_lt_add_right (mul_lt_mul_of_pos_right
      ((Nat.cast_lt.mpr (show i.val < j.val from z))) spacing_pos) _

lemma last_lt_period : endpoint (Fin.last k) < period := by
  unfold period endpoint spacing; simp only [Fin.val_last]; field_simp; linarith [Real.pi_pos]

lemma endpoint_lt_period (u : Fin (k+1)) : endpoint u < period :=
  (strictMono_endpoint.monotone (Fin.le_last u)).trans_lt last_lt_period

lemma angle_mem : angle i t ∈ Ioo (left i) (right i) := by
 have j := sin_le_one t; have k0 := neg_one_le_sin t; have p := @spacing_pos k
 unfold angle midpoint amplitude; rw [right_eq i]; constructor <;> nlinarith

lemma angle_mem_period (i : Fin k) (t) : angle i t ∈ Ico 0 period :=
  ⟨(Real.pi_pos.trans ((pi_le_endpoint _).trans_lt (angle_mem i t).1)).le,
      (angle_mem i t).2.trans (endpoint_lt_period _)⟩

lemma index_eq_of_mem {u v : Fin k} {x : ℝ} (p : x ∈ Ioo (left u) (right u))
    (q : x ∈ Icc (left v) (right v)) :
    u = v := by
 have a {u v : Fin k} (p : u < v) : right u ≤ left v :=
   strictMono_endpoint.monotone (show u.succ ≤ v.castSucc from p)
 exact le_antisymm (le_of_not_gt (fun v => (le_trans q.2 (a v)).not_gt p.1))
   (le_of_not_gt (fun v => (le_trans (a v) q.1).not_gt p.2))

lemma angles_ne {u v : Fin k} {t s} (p : u ≠ v) : angle u t ≠ angle v s :=
  fun h => p (index_eq_of_mem (angle_mem u t) (h ▸ (Ioo_subset_Icc_self (angle_mem v s))))

-- Radius ratio 4/3 in W= w/|z|.

def slope : ℝ := 4/3

lemma normalizer_slope : normalizer slope = 5/3 := by
  have h := normalizer_sq slope; have u := normalizer_pos slope; unfold slope at *; nlinarith

end

end OAI.Geometry.Skein.CircleCoordinates.Winding.Subdivision

namespace OAI.Geometry.Skein.CircleCoordinates.ComplexCoordinates

open Function Set Filter Manifold.PartialDiffeomorph Real
open scoped ContDiff _root_.Manifold _root_.Topology Function Matrix
open Skein Khovanov Khovanov.DoublePoints Khovanov.RegularProjection _root_.Manifold

noncomputable section

abbrev ComplexPlanePair := ℂ × ℂ

def realCoords : ComplexPlanePair ≃L[ℝ] RadialModel := LinearEquiv.toContinuousLinearEquiv {
 toFun p := (-p.2.re, p.1, p.2.im)
 invFun v := (v.2.1, Complex.mk (-v.1) v.2.2)
 left_inv x := by rcases x with ⟨x,y⟩; simp
 right_inv x:= by rcases x with ⟨s,x,h⟩; simp
 map_smul' a v:= by simp
 map_add' v w:= by simp [add_comm]
 }

def toFour : ComplexPlanePair≃L[ℝ] AmbientSpace := realCoords.trans ChartOrientation.orient

def z : AmbientSpace →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ _ _).comp toFour.symm.toContinuousLinearMap

def w : AmbientSpace →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ _ _).comp toFour.symm.toContinuousLinearMap

@[simp] lemma z_toFour (v : ComplexPlanePair) : z (toFour v) = v.1 :=
  congrArg Prod.fst (toFour.symm_apply_apply v)

@[simp] lemma w_toFour (v : ComplexPlanePair) : w (toFour v) = v.2 :=
  congrArg Prod.snd (toFour.symm_apply_apply v)

lemma toFour_z_w (v : AmbientSpace) : toFour (z v, w v) = v := toFour.apply_symm_apply _

def normSq (x : DiagramSpace) := ‖x.1‖^2+x.2^2

theorem norm_orient_sq (v : RadialModel) : ‖ChartOrientation.orient v‖^2 = v.1^2+normSq v.2 := by
  rw [EuclideanSpace.norm_sq_eq]; change ∑ (i : Fin 4), ‖((EuclideanSpace.equiv _ _) (ChartOrientation.orient v)) i‖ ^ 2 = _
  rw [ChartOrientation.orient_coords]; simp [Fin.sum_univ_succ, normSq, Real.norm_eq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma norm_toFour_sq (v : ComplexPlanePair) : ‖toFour v‖^2 = ‖v.1‖^2+‖v.2‖^2 := by
 change ‖ChartOrientation.orient (realCoords v)‖^2 = _; rw [norm_orient_sq]; change (-v.2.re)^2+(‖v.1‖^2+v.2.im^2) = _; rw [← Complex.normSq_eq_norm_sq v.2, Complex.normSq_apply]; ring

end

end OAI.Geometry.Skein.CircleCoordinates.ComplexCoordinates

namespace OAI.Geometry.Skein.CircleCoordinates.ComplexCoordinates

open Function Set Filter Manifold.PartialDiffeomorph Real
open scoped ContDiff _root_.Manifold _root_.Topology Function Matrix
open Skein Khovanov Khovanov.DoublePoints Khovanov.RegularProjection _root_.Manifold

noncomputable section
open Winding
namespace Latitude

abbrev radius (x : ℝ) := (normalizer x)⁻¹

lemma radius_pos (x : ℝ) : 0 < radius x := inv_pos.mpr (normalizer_pos _)

end Latitude

end

end OAI.Geometry.Skein.CircleCoordinates.ComplexCoordinates
