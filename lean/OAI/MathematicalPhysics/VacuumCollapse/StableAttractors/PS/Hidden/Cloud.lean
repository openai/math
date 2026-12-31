module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Basic
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import Mathlib.LinearAlgebra.Vandermonde
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Gaussian stencil: the nodes

Tensor quadrature for formal (complex variance) Gaussians, with slowly
growing precision and other costs subpower.
Internal.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Hidden

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Sat.Tactic

open Finset

/-- The chosen weights match through degree `m`. -/
theorem weight_spec (m : ℕ) (a : Axis) :
    ∀ j : Fin (m + 1), ∑ i, weight m a i * (i.val : ℂ) ^ j.val = moment (variance a) j.val := by
  let P (w : Fin (m + 1) → ℂ) :=
    ∀ j : Fin (m + 1), ∑ i, w i * (i.val : ℂ) ^ j.val = moment (variance a) j.val
  refine Classical.epsilon_spec (p := P) ?_
  let M := Matrix.vandermonde (fun i : Fin (m + 1) => (i.val : ℂ))
  have hM : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr
      (Nat.cast_injective.comp Fin.val_injective))
  let r (j : Fin (m + 1)) := moment (variance a) j.val
  refine ⟨Matrix.vecMul r M⁻¹, ?_⟩
  have h : Matrix.vecMul (Matrix.vecMul r M⁻¹) M = r := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one]
  exact congrFun h

theorem weight_sum (m : ℕ) (a : Axis) :
    ∑ i, weight m a i = 1 := by
  simpa only [Fin.val_zero, pow_zero, mul_one, moment] using weight_spec m a 0

theorem mass_sum (m : ℕ) :
    ∑ w : Batch m, mass w = 1 := by
  simp [mass, ← Fintype.prod_sum, weight_sum]

/-- Chosen degree (hypernatural). -/
@[expose] def level (K : Scale) : ℋ ℕ := stage K inferInstance

variable (K : Scale)

/-- Infinite with subpower price, by saturation. -/
theorem stage_spec :
    (∀ n : ℕ, Ev (n ≤ level K)) ∧ K.Bd 0 (price (level K)) := by
  refine Classical.epsilon_spec
    (p := fun M : Cur → ℕ =>
      (∀ n, Ev (n ≤ M inferInstance)) ∧ K.Bd 0 (price (M inferInstance))) ?_
  let p (n : ℕ) (x : ℋ ℕ) := Ev (n ≤ x) ∧ K.Bd 0 (price x)
  obtain ⟨M, h⟩ := Sat.compact_nat (P := p) (by intro; unfold p; sati)
    (fun m => ⟨m, fun _ hn => ⟨Ev.all hn, K.const_bd (price m)⟩⟩)
  exact ⟨@M, fun n => (h n).1, (h 0).2⟩

theorem bd_level : K.Bd 0 (Nat.cast (R := ℝ) (level K)) := by
  apply (stage_spec K).2.mono_left (Ev.all ?_)
  intro
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans (le_add_of_nonneg_right ?_) (le_abs_self (price (level K)))
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem bd_weight (a : Axis) (i : ℋ (Fin (level K + 1))) :
    K.Bd 0 (weight (level K) a i) := by
  apply (stage_spec K).2.mono_left (Ev.all ?_)
  intro
  refine le_trans ?_ (le_abs_self (price (level K)))
  unfold price
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ a))
  exact single_le_sum (fun _ _ => norm_nonneg _) (mem_univ i)

theorem bd_batch : K.Bd 0 (Nat.cast (R := ℝ) (Fintype.card (Batch (level K)))) := by
  simp only [Batch, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact (((bd_level K).add (K.const_bd 1)).pow _).mono (zero_mul _).le

theorem bd_mass (w : ℋ (Batch (level K))) : K.Bd 0 (mass w) := by
  unfold mass
  rw [← prod_fn]
  exact prod_induction _ (K.Bd 0) (fun _ _ hx hy => (hx.mul hy).mono (zero_add _).le)
    (K.const_bd _) (fun _ _ => bd_weight _ _ _)

theorem bd_node (i : ℋ (Fin (level K + 1))) :
    K.Bd 0 (Nat.cast (R := ℝ) i.val) := by
  refine (bd_level K).mono_left (Ev.all ?_)
  intro
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
  exact Nat.le_of_lt_succ i.isLt

theorem bd_pair (w : ℋ (Batch (level K))) :
    K.Bd 0 (pair (vector w)) := by
  have h (a : Axis) : K.Bd 0 (vector w a) := bd_node K (w a)
  exact (Scale.Bd.pi fun _ => (h _).add (h _)).prodMk (.pi fun _ => (h _).sub (h _))

/-! Package as `cloud`. -/

theorem card_pos [Cur] : 0 < (cloud K).card :=
  Fintype.card_pos (α := Batch (level K))

theorem card : K.Bd 0 (Nat.cast (R := ℝ) (cloud K).card) :=
  bd_batch K

theorem wt (i : ℋ (Fin (cloud K).card)) : K.Bd 0 ((cloud K).wt i) :=
  bd_mass K (toBatch _ i)

theorem node (i : ℋ (Fin (cloud K).card)) :
    K.Bd 0 ((cloud K).s i, (cloud K).t i) :=
  bd_pair K (toBatch _ i)

theorem expect_sum [Cur] {A : Type} [AddCommMonoid A] [SMul ℂ A]
    (f : Pair → A) :
    expect K f = ∑ w : Batch (level K), mass w • f (pair (vector w)) :=
  (toBatch (level K)).sum_comp (fun w => mass w • f (pair (vector w)))

/-! ## Sum bounds with even the finite type allowed to vary internally -/

variable {K}
variable {I : ℋ (Type)} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
  {E F ι : Type} [NormedAddCommGroup F]

private theorem dom_sum (hc : K.Bd 0 (Nat.cast (R := ℝ) (Fintype.card I)))
    {f : ℋ (I → F)} {w : ℋ ℝ} (h : ∀ i : ℋ I, K.g.Dom (f i) w) :
    K.g.Dom (∑ i, f i) w := by
  have hm : ∀ [Cur], ∃ i : I, i ∈ univ ∧ ∀ j ∈ univ, ‖f j‖ ≤ ‖f i‖ := by
    intro
    exact univ.exists_max_image _ univ_nonempty
  let i : ℋ I := hm.choose
  have ht := (Scale.Bd.zero_iff.mp hc).mul (h i).norm
  refine (ht.congr_right (Ev.all (one_mul _))).mono_left (Ev.all ?_)
  intro
  refine le_trans ?_ (le_abs_self _)
  simpa [i] using norm_sum_le_of_le _ hm.choose_spec.2

theorem bd_sum (hc : K.Bd 0 (Nat.cast (R := ℝ) (Fintype.card I)))
    {f : ℋ (I → F)} {w : ℝ} (h : ∀ i : ℋ I, K.Bd w (f i)) :
    K.Bd w (∑ i, f i) :=
  .of_dom <| dom_sum hc fun i => (h i).dom

theorem sym_sum [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [NormedSpace ℝ F]
    (hc : K.Bd 0 (Nat.cast (R := ℝ) (Fintype.card I)))
    {f : ℋ (I → E → F)} {x : ℋ E} {c : ℋ (ι → ℝ)} {w : ℋ ℝ}
    (h : ∀ i : ℋ I, K.g.Sym ⊤ (f i) x c w) :
    K.g.Sym ⊤ (fun y => ∑ i, f i y) x c w := by
  have hu (n : ℕ) : Ev (∀ i, CAt n (f i) x) :=
    Ev.forall_dep.mpr fun i => (h i).uc n le_top
  constructor
  · exact fun n _ => (hu n).mono fun hu => ContDiffAt.sum fun i _ => hu i
  · intro word _ _
    have hw := dom_sum (f := fun i => pds word (f i) x) hc
      (fun i => (h i).bound word le_top)
    exact hw.congr ((hu _).mono fun h => (pds_sum word fun i _ => h i).symm)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Hidden
