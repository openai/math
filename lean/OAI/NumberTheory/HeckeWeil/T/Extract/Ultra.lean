module
public import OAI.NumberTheory.HeckeWeil.T.Core.Marginal
public import OAI.NumberTheory.HeckeWeil.T.Extract.Fair

/-!
# Extending nonarchimedean local operations by marginal type
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open Filter
open scoped Classical

variable {E F : Type} [Field F]
variable {X Y : Type} [Finite X] [Finite Y]

/-- Matrix tensor power. -/
def tpowMat (A : Matrix Y X F) (n : ℕ) : Matrix (Fin n → Y) (Fin n → X) F :=
  Matrix.of fun y x => ∏ i, A (y i) (x i)

omit [Finite Y] in
lemma mv_tpowMat (A : Matrix Y X F) (T : X → F) (n : ℕ) :
    mv (tpowMat A n) (tpow T n) = tpow (mv A T) n := by
  let := Fintype.ofFinite X
  ext y
  simp [tpowMat, mv_apply, tpow, Fintype.prod_sum, Finset.prod_mul_distrib]

lemma ultra_mv {C : Tariff F} {p : Book E F} {w : ℝ} (hw : 0 ≤ w)
    (ht : Times p)
    (hs : Soft w p)
    (smul : ∀ {X : Type} [Finite X] (L : Layout E X) (a : F) (T),
      p.val L (a • T) ≤ p.val L T + C.scalar a)
    (bit : ∀ {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y} {B},
      Box (M.prod L).view B → ∀ T,
      p.val M (fun y => ∑ᶠ x, B.indicator (fun _ => T x) (y, x)) ≤ p.val L T)
    {L : Layout E X} {M : Layout E Y} {A : Matrix Y X F} (h : IsLocal L M A) (T) :
    p.val M (mv A T) ≤ p.val L T + C.feeOp A := by
  let := Fintype.ofFinite X
  refine le_of_counts (Y × X) w fun n => ?_
  let V := (M.prod L).view
  let g (z : (Fin n → Y) × (Fin n → X)) : Fin n → Y × X := fun i => (z.1 i, z.2 i)
  let B (m : Marginal V n) := g ⁻¹' m.cell
  let a (m : Marginal V n) := ∏ i, A (m.rep i).1 (m.rep i).2
  let U (m : Marginal V n) (y) := ∑ᶠ x, (B m).indicator (fun _ => tpow T n x) (y, x)
  have e : tpow (mv A T) n = ∑ m, a m • U m := by
    rw [← mv_tpowMat]
    ext y
    simp only [mv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U,
      finsum_eq_sum_of_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    let d := marginal V (g (y, x))
    rw [Finset.sum_eq_single d]
    · have hx : (y, x) ∈ B d := rfl
      rw [Set.indicator_of_mem hx]
      exact congrArg (· * _) ((Marginal.same (x := g (y, x)) hx).pure h)
    · intro m _ hm
      rw [Set.indicator_of_notMem (show (y, x) ∉ B m from Ne.symm hm), mul_zero]
    · simp
  rw [← ht.val_tpow, e]
  apply (hs _ _).trans
  refine le_trans (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card hw ?_) (add_le_add le_rfl
    (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (Marginal.log_le V n) hw)))
  intro m
  rw [nsmul_add, ← ht.val_tpow]
  refine (smul _ _ _).trans (add_le_add ?_ ?_)
  · have hb : Box ((M.pow n).prod (L.pow n)).view (B m) :=
      m.box.pull fun _ _ _ e i => ⟨e.1 i, e.2 i⟩
    exact bit hb (tpow T n)
  · dsimp only [a]
    rw [C.scalar_prod]
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => C.le_feeOp A (m.rep i).1 (m.rep i).2)

end OAI.NumberTheory.HeckeWeil.T
