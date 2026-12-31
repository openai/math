module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI

-- internal

/-!
# Moderate and negligible sequences: linear operations

* Applying bounded linear maps varying with the index, or fixed.
* Negligible sequences in finite products.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false
open scoped Accelerate FastAdditive

variable {K : Scale}

theorem const_m {X : Type*} [Norm X] (x : X) : K.Modt x := (K.const_bd x).modt

section Composition

variable {E F : ℋ (Type*)}
  [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedAddCommGroup F]
  {x : ℋ E}

variable [∀ [Cur], NormedSpace ℝ E] [∀ [Cur], NormedSpace ℝ F]
  {L : ℋ (E →L[ℝ] F)}

theorem Modt.at_modt (h : K.Modt L) (hx : K.Modt x) : K.Modt (L x) := /-impl-/
  (h.norm.mul hx.norm).mono_norm (Ev.all (L.le_opNorm x))

theorem Modt.at_negl (h : K.Modt L) (hx : K.Negl x) : K.Negl (L x) := /-impl-/
  (h.norm.mul_negl hx.norm).mono_norm (Ev.all (L.le_opNorm x))

theorem Negl.at_modt (h : K.Negl L) (hx : K.Modt x) : K.Negl (L x) := /-impl-/
  (h.norm.mul_modt hx.norm).mono_norm (Ev.all (L.le_opNorm x))

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] {v : ℋ X}

theorem Modt.fixL (hx : K.Modt v) (A : X →L[ℝ] Y) : K.Modt (A v) :=
  (const_m A).at_modt hx

theorem Negl.fixL (hx : K.Negl v) (A : X →L[ℝ] Y) : K.Negl (A v) :=
  (const_m A).at_negl hx

theorem Bd.fixL {m : ℝ} (hx : K.Bd m v) (A : X →L[ℝ] Y) : K.Bd m (A v) :=
  of_dom_bd (.of_const (C := ‖A‖) (Ev.all (by intro; rw [abs_norm]; exact A.le_opNorm _))) hx.norm

theorem Bd.ofReal {m : ℝ} {x : ℋ ℝ} (hx : K.Bd m x) : K.Bd m (Complex.ofReal x) :=
  hx.fixL Complex.ofRealCLM

end Composition

variable {ι X : Type*} [Fintype ι] [SeminormedAddCommGroup X] {x : ℋ (ι → X)}

theorem Negl.apply (hx : K.Negl x) (i : ι) : K.Negl (x i) := /-impl-/
  hx.mono_left (Ev.all (norm_le_pi_norm _ _))

theorem Negl.of_pi (h : ∀ i, K.Negl (x i)) : K.Negl x := by
  intro b c hc
  have he : Ev (∀ i, ‖x i‖ ≤ K.val ^ c) := Filter.eventually_all.mpr fun i => h i b c hc
  exact he.mono fun hh => (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg K.pos.le _)).mpr hh

theorem negl_pi_iff : K.Negl x ↔ ∀ i, K.Negl (x i) :=
  ⟨Negl.apply, Negl.of_pi⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
