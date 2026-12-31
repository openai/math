module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppend
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Coordinate concatenation
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X

open Set Filter
open scoped Topology
set_option autoImplicit false

variable {d e : ℕ}

@[simp] theorem append_left (x : X d) (y : X e) (i : Fin d) :
    append x y (Fin.castAdd e i) = x i := Fin.append_left x y i

@[simp] theorem append_right (x : X d) (y : X e) (i : Fin e) :
    append x y (Fin.natAdd d i) = y i := Fin.append_right x y i

@[simp] theorem fst_append (x : X d) (y : X e) : fst (append x y) = x :=
  funext (append_left x y)

@[simp] theorem snd_append (x : X d) (y : X e) : snd (append x y) = y :=
  funext (append_right x y)

@[simp] theorem append_fst_snd (z : X (d+e)) : append (fst z) (snd z) = z :=
  Fin.append_castAdd_natAdd

@[simp] theorem fst_zero : fst (0 : X (d+e)) = 0 := rfl
@[simp] theorem fst_add (z w : X (d+e)) : fst (z+w) = fst z + fst w := rfl
@[simp] theorem fst_sub (z w : X (d+e)) : fst (z-w) = fst z - fst w := rfl
@[simp] theorem fst_neg (z : X (d+e)) : fst (-z) = -fst z := rfl
@[simp] theorem fst_smul (a : ℝ) (z : X (d+e)) : fst (a • z) = a • fst z := rfl

@[simp] theorem snd_zero : snd (0 : X (d+e)) = 0 := rfl
@[simp] theorem snd_add (z w : X (d+e)) : snd (z+w) = snd z + snd w := rfl
@[simp] theorem snd_sub (z w : X (d+e)) : snd (z-w) = snd z - snd w := rfl
@[simp] theorem snd_neg (z : X (d+e)) : snd (-z) = -snd z := rfl
@[simp] theorem snd_smul (a : ℝ) (z : X (d+e)) : snd (a • z) = a • snd z := rfl

theorem ext_append {z w : X (d+e)} (h : fst z = fst w) (g : snd z = snd w) :
    z = w := by
  exact (append_fst_snd z).symm.trans (by rw [h, g, append_fst_snd])

@[simp] theorem append_zero_zero : append (0 : X d) (0 : X e) = 0 :=
  append_fst_snd 0

theorem append_add (x x' : X d) (y y' : X e) :
    append (x+x') (y+y') = append x y + append x' y' := by
  apply ext_append <;> simp

theorem append_sub (x x' : X d) (y y' : X e) :
    append (x-x') (y-y') = append x y - append x' y' := by
  apply ext_append <;> simp

theorem append_neg (x : X d) (y : X e) :
    append (-x) (-y) = -append x y := by
  apply ext_append <;> simp

theorem append_smul (a : ℝ) (x : X d) (y : X e) :
    append (a • x) (a • y) = a • append x y := by
  apply ext_append <;> simp

theorem norm_fst_le (z : X (d+e)) : ‖fst z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i =>
    norm_le_pi_norm z (Fin.castAdd e i)

theorem norm_snd_le (z : X (d+e)) : ‖snd z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i =>
    norm_le_pi_norm z (Fin.natAdd d i)

theorem norm_append (x : X d) (y : X e) : ‖append x y‖ = max ‖x‖ ‖y‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans (le_max_left _ _))).mpr ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [append_left]
      exact (norm_le_pi_norm x i).trans (le_max_left ..)
    · rw [append_right]
      exact (norm_le_pi_norm y i).trans (le_max_right ..)
  · simpa only [fst_append, snd_append] using
      max_le (norm_fst_le (append x y)) (norm_snd_le (append x y))

/-- Concatenation as a linear isometry equivalence. -/
def appendEquiv (d e : ℕ) : X d × X e ≃ₗᵢ[ℝ] X (d+e) where
  toFun p := append p.1 p.2
  invFun z := (fst z, snd z)
  left_inv _ := Prod.ext (fst_append _ _) (snd_append _ _)
  right_inv z := append_fst_snd z
  map_add' _ _ := append_add _ _ _ _
  map_smul' _ _ := append_smul _ _ _
  norm_map' _ := norm_append _ _

theorem appendEquiv_apply (p : X d × X e) :
    appendEquiv d e p = append p.1 p.2 := rfl

theorem appendEquiv_symm_apply (z : X (d+e)) :
    (appendEquiv d e).symm z = (fst z, snd z) := rfl

theorem append_cons (x : X 1) (y : X d) :
    append x y = cons (x 0) y ∘ Fin.cast (Nat.add_comm ..) :=
  Fin.append_left_eq_cons x y

@[fun_prop] theorem continuous_append :
    Continuous (fun z : X d × X e => append z.1 z.2) :=
  (appendEquiv d e).continuous

@[fun_prop] theorem differentiable_append :
    Differentiable ℝ (fun z : X d × X e => append z.1 z.2) :=
  (appendEquiv d e).toContinuousLinearEquiv.differentiable

@[fun_prop] theorem contDiff_append {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : X d × X e => append z.1 z.2) :=
  (appendEquiv d e).toContinuousLinearEquiv.contDiff

def fstL (d e : ℕ) : X (d+e) →L[ℝ] X d :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (appendEquiv d e).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem fstL_apply (z : X (d+e)) : fstL d e z = fst z := rfl

@[fun_prop] theorem continuous_fst : Continuous (@fst d e) :=
  (fstL d e).continuous

@[fun_prop] theorem differentiable_fst : Differentiable ℝ (@fst d e) :=
  (fstL d e).differentiable

@[fun_prop] theorem contDiff_fst {n : WithTop ℕ∞} : ContDiff ℝ n (@fst d e) :=
  (fstL d e).contDiff

def sndL (d e : ℕ) : X (d+e) →L[ℝ] X e :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (appendEquiv d e).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem sndL_apply (z : X (d+e)) : sndL d e z = snd z := rfl

@[fun_prop] theorem continuous_snd : Continuous (@snd d e) :=
  (sndL d e).continuous

@[fun_prop] theorem differentiable_snd : Differentiable ℝ (@snd d e) :=
  (sndL d e).differentiable

@[fun_prop] theorem contDiff_snd {n : WithTop ℕ∞} : ContDiff ℝ n (@snd d e) :=
  (sndL d e).contDiff

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X
