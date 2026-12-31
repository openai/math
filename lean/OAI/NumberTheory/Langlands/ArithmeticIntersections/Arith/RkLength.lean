module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Rank length on coherent objects

`R.rkLength` is `R.rk` as a length on `R.C`; some API for `R.rk` itself
matching the API for `R.deg`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) {X Y : R.C}

def rkLength : Length R.C ℝ where
  toFun := R.rk
  zero := IsTorsion.rk_eq _
  add h := R.rk_exact h
  nonneg := R.rk_nonneg

theorem rkLength_apply (X : R.C) : R.rkLength X = R.rk X := rfl

protected theorem rk_mono {U V : Sb X} (h : U ≤ V) : R.rk U.obj ≤ R.rk V.obj :=
  R.rkLength.sb_mono h

protected theorem rk_le (U : Sb X) : R.rk U.obj ≤ R.rk X := R.rkLength.sb_le U

@[simp] protected theorem rk_bot (X : R.C) : R.rk (⊥ : Sb X).obj = 0 :=
  R.rkLength.sb_bot X

@[simp] protected theorem rk_top (X : R.C) : R.rk (⊤ : Sb X).obj = R.rk X :=
  R.rkLength.sb_top X

protected theorem rk_quot (U : Sb X) : R.rk U.quot = R.rk X - R.rk U.obj :=
  eq_sub_of_add_eq' (R.rk_exact U.short).symm

protected theorem rk_range_of_monic {f : Mor X Y} (hf : f.Monic) :
    R.rk f.range.obj = R.rk X := R.rkLength.rk_monic hf

protected theorem rk_push_of_monic {f : Mor X Y} (hf : f.Monic) (U : Sb X) :
    R.rk (f.push U).obj = R.rk U.obj :=
  R.rkLength.sb_push_monic hf U

protected theorem rk_push (f : Mor X Y) (U : Sb X) :
    R.rk (f.push U).obj = R.rk U.obj - R.rk (U ⊓ f.ker).obj :=
  eq_sub_of_add_eq (R.rkLength.sb_push_add f U)

protected theorem rk_proj_push (U V : Sb X) :
    R.rk (V.proj.push U).obj = R.rk U.obj - R.rk (U ⊓ V).obj := by
  rw [R.rk_push, Sb.ker_proj]

protected theorem rk_pull (f : Mor X Y) (V : Sb Y) :
    R.rk (f.pull V).obj = R.rk f.ker.obj + R.rk (V ⊓ f.range).obj :=
  (R.rkLength.sb_pull f V).trans (add_comm _ _)

protected theorem rk_pull_of_epic {f : Mor X Y} (hf : f.Epic) (V : Sb Y) :
    R.rk (f.pull V).obj = R.rk f.ker.obj + R.rk V.obj := by
  rw [R.rk_pull, hf.range, inf_top_eq]

protected theorem rk_sup_add_rk_inf (U V : Sb X) :
    R.rk (U ⊔ V).obj + R.rk (U ⊓ V).obj = R.rk U.obj + R.rk V.obj :=
  R.rkLength.modular _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
