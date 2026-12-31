module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Secant
public import OAI.NumberTheory.Langlands.Reach
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Length.Short
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Grade bounds in a wire system
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Secant

open scoped Ac
universe u
variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C] (W : Wires N C)
variable {X Y Z : N} {a b : ℝ}

noncomputable def curve (f : W.Mat X Y) : ℝ → ℝ := fun d => W.crk d f

theorem delta_curve (f : W.Mat X Y) (a : ℝ) (hb : 0 ≤ b) :
    delta (curve W f) a b = (len C).h (W.coeff f (a+b)).range.obj b := by
  have e := W.sb_D_range f (show a ≤ a+b from le_add_of_nonneg_right hb)
  rw [add_sub_cancel_left, Length.sb_D] at e
  exact (sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp e))

theorem bound_curve (f : W.Mat X Y) : Bound (curve W f) (W.rank X) where
  zero := by
    rw [curve, Wires.crk, Wires.delay_nonpos le_rfl, Length.rk_zero]
  nonneg _ := (len C).nonneg _
  slope {a b} ha hb := by
    rw [delta_curve _ _ _ hb]
    have e := (len C).h_epic (W.coeff f (a+b)).factor_epic b
    rwa [W.h_eval, min_eq_left (le_add_of_nonneg_left ha), max_eq_left hb] at e

private theorem h_push_le [(len C).Balanced]
    {T U : C} (g : Mor T U) (S : Sb T) (t : ℝ) :
    (len C).h S.obj t ≤
      (len C).h g.ker.obj t + (len C).h (S.incl ≫ₐ g).range.obj t := by
  let q := S.incl ≫ₐ g
  have e : ExactA q.ker.incl q.factor := by
    rw [ExactA.iff_range, Sb.range_incl, Mor.ker_factor]
  refine ((len C).h_exact_le e t).trans (add_le_add ?_ le_rfl)
  have k : (q.ker.incl ≫ₐ S.incl).range ≤ g.ker := by
    rw [Mor.range_le_ker_iff, Mor.seq_assoc, ← Mor.range_le_ker_iff, Sb.range_incl]
  have h : ((g.ker.lift _ k) ≫ₐ g.ker.incl).Monic := by
    rw [Sb.lift_incl]
    exact q.ker.incl_monic.seq S.incl_monic
  exact (len C).h_monic h.of_seq _

theorem factor_curve (f : W.Mat X Y) (g : W.Mat Y Z) :
    Factor (W.rank Y) (curve W (f ≫ₐ g)) (curve W f) (curve W g) where
  lower {a b} ha hb := by
    have := W.balanced
    rw [delta_curve _ _ _ hb, delta_curve _ _ _ hb, Wires.coeff_seq,
      Mor.range_seq, ← Sb.range_incl (W.coeff f (a+b)).range, ← Mor.range_seq,
      Sb.range_incl, sub_le_iff_le_add']
    have e := W.h_ker g (show b ≤ a+b from le_add_of_nonneg_left ha)
    rw [max_eq_left hb] at e
    rw [curve, ← e]
    exact h_push_le ..
  upper {a b} ha hb := by
    rw [delta_curve _ _ _ hb, delta_curve _ _ _ hb, Wires.coeff_seq,
      Mor.range_seq, ← Sb.range_incl (W.coeff f (a+b)).range, ← Mor.range_seq,
      Sb.range_incl]
    exact (len C).h_epic (Mor.factor_epic _) _

-- In particular superadditivity, taking the factorization through source.
theorem add_curve (f : W.Mat X Y) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    curve W f a + curve W f b ≤ curve W f (a+b) := by
  have h := (factor_curve W (aid _) f).lower ha hb
  have q : delta (curve W (aid (W.wire X))) a b = b * W.rank X := by
    unfold delta curve Wires.crk
    rw [Wires.coeff_aid,Wires.coeff_aid,Length.rk_aid,Length.rk_aid,
      Wires.len_eval,Wires.len_eval,max_eq_left (add_nonneg ha hb),max_eq_left ha,
      add_mul, add_sub_cancel_left]
  rwa [q, sub_sub_cancel, Mor.aid_seq, delta, le_sub_iff_add_le'] at h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Secant
