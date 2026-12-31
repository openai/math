module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice

-- internal

/-!
# Smooth-field operator algebra

Identities at the ordinary (not asymptotic) level.
In `Slab.SM`, bundled counterparts of pointwise differential identities:
a partial, or word of partials, acts as a linear map in its own right.
Leibniz for `bil`, the lift of a bilinear map (so also for pointwise multiplication).
Also commutation with translation and slicing.

In `Fourth.Ultra`, use slots to write the wave equation.
`op_slots` displays the pointwise operator as

```
∂tt u − ∑ s, (s.act G) (∂[s.part] u)
```

with the slot matrix linear in the coefficients and acting on component tuples
(so it works over ℂ as well as ℝ).
`applyOp` is the same operator bundled on smooth fields; here the sum being subtracted
is itself bilinear, `accel`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Filter Topology

section
namespace Slab.SM

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section
variable {d : ℕ} {P : Torus.Z 3 → X d} {u v : SM P E}

theorem cat (u : SM P E) {n : ℕ∞} {x} : CAt n u x :=
  (u.smooth.of_le (by exact_mod_cast le_top (a := n))).contDiffAt

theorem derivs_apply (w : List (Fin d)) (u : SM P E) (x) :
    derivs w u x = pds w u x :=
  congrFun (derivs_val w u) x

theorem derivs_congr (w : List (Fin d)) {x}
    (h : u.val =ᶠ[𝓝 x] v.val) :
    derivs w u x = derivs w v x := by
  rw [derivs_apply, derivs_apply]
  exact pds_congr w h

@[simp] theorem derivs_nil (u : SM P E) : derivs [] u = u := rfl
theorem derivs_cons (i : Fin d) (w) (u : SM P E) :
    derivs (i :: w) u = deriv i (derivs w u) := rfl

theorem derivs_append (w w' : List (Fin d)) (u : SM P E) :
    derivs (w ++ w') u = derivs w (derivs w' u) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.cons_append, derivs_cons, derivs_cons, ih]

theorem derivs_perm {w w' : List (Fin d)} (h : w.Perm w') (u : SM P E) :
    derivs w u = derivs w' u :=
  ext fun _ => by
    rw [derivs_apply, derivs_apply]
    exact pds_perm h u.cat

@[simp] theorem derivs_compL (L : E →L[ℝ] F) (w) (u : SM P E) :
    derivs w (compL L u) = compL L (derivs w u) :=
  ext fun _ => by
    rw [compL_apply, derivs_apply, derivs_apply]
    exact pds_clm L w u.cat

@[simp] theorem deriv_compL (L : E →L[ℝ] F) (i) (u : SM P E) :
    deriv i (compL L u) = compL L (deriv i u) :=
  derivs_compL L [i] u

/-- Translate (precompose by addition). -/
def shift (z : X d) : SM P E →ₗ[ℝ] SM P E where
  toFun u := ⟨fun x => u (x+z), u.smooth.comp (contDiff_id.add contDiff_const),
    fun x k => by rw [add_right_comm, u.per]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem shift_apply (z) (u : SM P E) (x) : shift z u x = u (x+z) := rfl

@[simp] theorem deriv_shift (i) (z) (u : SM P E) :
    deriv i (shift z u) = shift z (deriv i u) :=
  val_injective (pd_comp_add_right i u z)

@[simp] theorem derivs_shift (w) (z) (u : SM P E) :
    derivs w (shift z u) = shift z (derivs w u) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [derivs_cons, ih, deriv_shift]; rfl

def bil (B : E →L[ℝ] F →L[ℝ] G) : SM P E →ₗ[ℝ] SM P F →ₗ[ℝ] SM P G :=
  LinearMap.mk₂ ℝ (fun u v =>
    ⟨_, (B.contDiff.comp u.smooth).clm_apply v.smooth,
     fun x k => by simp only [Function.comp_apply, u.per, v.per]⟩)
    (fun u v w => ext fun x => DFunLike.congr_fun (B.map_add (u x) (v x)) (w x))
    (fun c u v => ext fun x => DFunLike.congr_fun (B.map_smul c (u x)) (v x))
    (fun u v w => ext fun x => (B (u x)).map_add (v x) (w x))
    (fun c u v => ext fun x => (B (u x)).map_smul c (v x))

@[simp] theorem bil_apply (B : E →L[ℝ] F →L[ℝ] G) (u : SM P E) (v : SM P F) (x) :
    bil B u v x = B (u x) (v x) := rfl

theorem deriv_bil (B : E →L[ℝ] F →L[ℝ] G) (i) (u : SM P E) (v : SM P F) :
    deriv i (bil B u v) = bil B (deriv i u) v + bil B u (deriv i v) :=
  ext fun x => pd_bilinear B i (u.diffAt x) (v.diffAt x)

theorem list_sum_apply (l : List (SM P E)) (x) :
    l.sum x = (l.map (·.val x)).sum :=
  map_list_sum (eval x) l

theorem derivs_bil (B : E →L[ℝ] F →L[ℝ] G) (w) (u : SM P E) (v : SM P F) :
    derivs w (bil B u v) =
      ((splits w).map (fun p => bil B (derivs p.1 u) (derivs p.2 v))).sum :=
  ext fun _ => by
    rw [list_sum_apply, List.map_map]
    simp only [Function.comp_def, bil_apply, derivs_apply]
    exact pds_bilinear B w u.cat v.cat

/-- Pointwise multiplication. -/
def mult : SM P ℝ →ₗ[ℝ] SM P E →ₗ[ℝ] SM P E :=
  bil (ContinuousLinearMap.lsmul ℝ ℝ)

@[simp] theorem mult_apply (h : SM P ℝ) (u : SM P E) (x) :
    mult h u x = h x • u x := rfl

theorem deriv_mult (i) (h : SM P ℝ) (u : SM P E) :
    deriv i (mult h u) = mult (deriv i h) u + mult h (deriv i u) :=
  deriv_bil _ _ _ _

end

@[simp] theorem slice_compL (t) (L : E →L[ℝ] F) (u : St E) :
    slice t (compL L u) = compL L (slice t u) := rfl

theorem slice_bil (t) (B : E →L[ℝ] F →L[ℝ] G) (u : St E) (v : St F) :
    slice t (bil B u v) = bil B (slice t u) (slice t v) := rfl

theorem deriv_slice (i : Fin 3) (t) (u : St E) :
    deriv i (slice t u) = slice t (deriv i.succ u) := /-impl-/
  ext fun _ => Wave.pd_slice i (u.diffAt _)

theorem derivs_slice (w : List (Fin 3)) (t) (u : St E) :
    derivs w (slice t u) = slice t (derivs (w.map Fin.succ) u) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [derivs_cons, ih, deriv_slice]; rfl

theorem slice_time_shift (t a) (u : St E) :
    slice t (shift (X.cons a 0) u) = slice (t+a) u :=
  ext fun _ => by rw [slice_apply, shift_apply, slice_apply, ← X.cons_add, add_zero]

end Slab.SM
end

namespace Fourth.Ultra

open Slab Slab.SM
variable {ι : Type} [Fintype ι]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Entrywise field transformation. -/
def each (L : E →L[ℝ] F) : (ι → E) →L[ℝ] ι → F :=
  ContinuousLinearMap.pi fun j => L.comp (ContinuousLinearMap.proj j)

omit [Fintype ι] in
@[simp] theorem each_apply (L : E →L[ℝ] F) (u : ι → E) (j : ι) :
    each L u j = L (u j) := rfl

open Wave (AccSlot)

theorem each_act (s : AccSlot) (L : E →L[ℝ] F) (P : Wave.Coeff ι) (u : ι → E) :
    each L (s.act P u) = s.act P (each L u) := by
  rcases s with _ | _ | _
  · exact (each L).map_smul _ _
  · exact (each L).map_smul _ _
  · funext i; simp only [AccSlot.act, each_apply, map_sum, L.map_smul]

theorem op_slots (G : Medium ι) (u : St (ι → E)) (x) :
    op G u x = derivs [0, 0] u x - ∑ s : AccSlot, s.act (G x) (derivs s.part u x) := by
  simp only [op, Wave.Coeff.acc_slots, derivs_apply, AccSlot.form_apply]

theorem each_op (L : E →L[ℝ] F) (G : Medium ι) (u : St (ι → E)) (x) :
    each L (op G u x) = op G (compL (each L) u) x := by
  simp only [op_slots, derivs_compL, compL_apply, map_sub, map_sum, each_act]

theorem op_congr {G G' : Medium ι} {u v : St (ι → E)} {x}
    (hg : G x = G' x) (hu : u.val =ᶠ[𝓝 x] v.val) :
    op G u x = op G' v x := by
  simp only [op_slots, hg, derivs_congr _ hu]

theorem op_shift (z) (G : Medium ι) (u : St (ι → E)) (x) :
    op (shift z G) (shift z u) x = op G u (x+z) := by
  simp only [op_slots, derivs_shift, shift_apply]

/-- Acceleration term, bilinear in coefficients and displacement. -/
def accel : Medium ι →ₗ[ℝ] St (ι → E) →ₗ[ℝ] St (ι → E) where
  toFun G := ∑ s : AccSlot, (bil s.form G).comp (derivs s.part)
  map_add' G G' := by simp only [map_add, LinearMap.add_comp, Finset.sum_add_distrib]
  map_smul' c G := by simp only [map_smul, LinearMap.smul_comp, RingHom.id_apply, Finset.smul_sum]

theorem accel_eq (G : Medium ι) (u : St (ι → E)) :
    accel G u = ∑ s : AccSlot, bil s.form G (derivs s.part u) :=
  LinearMap.sum_apply ..

/-- The operator on smooth periodic fields. -/
def applyOp (G : Medium ι) : St (ι → E) →ₗ[ℝ] St (ι → E) :=
  derivs [0, 0] - accel G

theorem applyOp_apply (G : Medium ι) (u : St (ι → E)) (x) :
    applyOp G u x = op G u x := by
  rw [applyOp, LinearMap.sub_apply, accel_eq, SM.sub_apply, SM.sum_apply, op_slots]
  simp only [bil_apply, AccSlot.form_apply]

theorem op_eq_iff {G : Medium ι} {u f : St (ι → E)} :
    op G u = f.val ↔ applyOp G u = f := by
  rw [← SM.val_injective.eq_iff, show (applyOp G u).val = _ from funext (applyOp_apply G u)]

theorem op_zero (G : Medium ι) :
    op G (0 : St (ι → E)) = 0 :=
  op_eq_iff (f := 0) |>.mpr (map_zero (applyOp G))

theorem op_sub (G : Medium ι) (u v : St (ι → E)) :
    op G (u-v) = op G u - op G v :=
  funext fun x => by
    rw [Pi.sub_apply, ← applyOp_apply, map_sub, SM.sub_apply, applyOp_apply, applyOp_apply]

theorem applyOp_change (G G' : Medium ι) (u : St (ι → E)) :
    applyOp G u - applyOp G' u = accel (G'-G) u := by
  simp only [applyOp, LinearMap.sub_apply, map_sub, sub_sub_sub_cancel_left]

end Fourth.Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
