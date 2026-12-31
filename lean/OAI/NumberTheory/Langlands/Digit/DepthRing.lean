module

public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.UnitBall
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Finite-depth quotients of the valuation ring of Cp
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

variable (p : ℕ) [Fact p.Prime]

/-- Ideal of elements of depth ≥ t. -/
def depthIdeal (t : ℝ) : Ideal (unitBall (Cp p)) where
  carrier := {x | ‖x‖ ≤ Real.exp (-t)}
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := norm_zero.trans_le (Real.exp_pos _).le
  smul_mem' c x hx := (norm_mul_le c x).trans
    ((mul_le_of_le_one_left (norm_nonneg _) c.property).trans hx)

/-- Quotient by the ideal of elements of depth ≥ t. -/
def DepthRing (t : ℝ) := unitBall (Cp p) ⧸ depthIdeal p t

instance {t : ℝ} : CommRing (DepthRing p t) :=
  inferInstanceAs (CommRing (unitBall (Cp p) ⧸ depthIdeal p t))

/-- Quotient map. -/
def depthMk (t : ℝ) : unitBall (Cp p) →+* DepthRing p t :=
  Ideal.Quotient.mk _

lemma depthMk_surjective (t : ℝ) : Function.Surjective (depthMk p t) :=
  Ideal.Quotient.mk_surjective

lemma depthMk_eq_zero {t : ℝ} {x : unitBall (Cp p)} :
    depthMk p t x = 0 ↔ ‖x‖ ≤ Real.exp (-t) :=
  Ideal.Quotient.eq_zero_iff_mem

lemma depthMk_eq {t : ℝ} {x y : unitBall (Cp p)} :
    depthMk p t x = depthMk p t y ↔ ‖x - y‖ ≤ Real.exp (-t) := by
  rw [← sub_eq_zero, ← map_sub, depthMk_eq_zero]

/-- Reduction to a lesser depth. -/
def depthMap {s t : ℝ} (h : s ≤ t) : DepthRing p t →+* DepthRing p s :=
  Ideal.Quotient.lift _ (depthMk p s) fun _ hx =>
    (depthMk_eq_zero p).mpr (le_trans hx (Real.exp_le_exp.mpr (neg_le_neg h)))

@[simp]
lemma depthMap_depthMk {s t : ℝ} (h : s ≤ t) (x : unitBall (Cp p)) :
    depthMap p h (depthMk p t x) = depthMk p s x :=
  rfl

/-- Representatives for a comparison. -/
def depthRep (t : ℝ) : DepthRing p t → unitBall (Cp p) :=
  Function.surjInv (depthMk_surjective p t)

@[simp] lemma depthMk_depthRep (t : ℝ) (x : DepthRing p t) :
    depthMk p t (depthRep p t x) = x :=
  Function.surjInv_eq _ x

end OAI.NumberTheory.Langlands.Digit
