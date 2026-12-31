module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Degree on subobjects
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) {X Y Z : R.C}

theorem deg_range_of_monic {f : Mor X Y} (hf : f.Monic) :
    R.deg f.range.obj = R.deg X := by
  exact R.deg_iso (f.range.incl_monic.iso hf f.range.range_incl)

@[simp] theorem deg_bot (X : R.C) : R.deg (⊥ : Sb X).obj = 0 := by
  apply R.deg_eq_zero_of
  apply IsZeroA.iff_elements.mpr
  intro x
  exact (⊥ : Sb X).incl_monic (by simpa only [Sb.mem_bot, Mor.map_zero] using (⊥ : Sb X).incl_mem x)

@[simp] theorem deg_top (X : R.C) : R.deg (⊤ : Sb X).obj = R.deg X := by
  simpa using R.deg_range_of_monic (Mor.IsIso.aid X).monic

theorem deg_quot (U : Sb X) : R.deg U.quot = R.deg X - R.deg U.obj :=
  eq_sub_of_add_eq' (R.deg_exact U.short).symm

theorem deg_push_of_monic {f : Mor X Y} (hf : f.Monic) (U : Sb X) :
    R.deg (f.push U).obj = R.deg U.obj := by
  simpa only [Mor.range_seq, Sb.range_incl] using
    R.deg_range_of_monic (U.incl_monic.seq hf)

theorem deg_push (f : Mor X Y) (U : Sb X) :
    R.deg (f.push U).obj = R.deg U.obj - R.deg (U ⊓ f.ker).obj := by
  have h := R.deg_exact (U.incl ≫ₐ f).short_factor
  rw [Mor.ker_seq, Mor.range_seq, Sb.range_incl, ← R.deg_push_of_monic U.incl_monic,
    Mor.push_pull, Sb.range_incl, inf_comm] at h
  exact eq_sub_of_add_eq' h.symm

theorem deg_proj_push (U V : Sb X) :
    R.deg (V.proj.push U).obj = R.deg U.obj - R.deg (U ⊓ V).obj := by
  rw [R.deg_push, Sb.ker_proj]

theorem deg_pull (f : Mor X Y) (V : Sb Y) :
    R.deg (f.pull V).obj = R.deg f.ker.obj + R.deg (V ⊓ f.range).obj := by
  rw [← Mor.push_pull, R.deg_push, inf_eq_right.mpr (f.ker_le_pull V)]
  exact (add_sub_cancel _ _).symm

theorem deg_pull_of_epic {f : Mor X Y} (hf : f.Epic) (V : Sb Y) :
    R.deg (f.pull V).obj = R.deg f.ker.obj + R.deg V.obj := by
  rw [R.deg_pull, hf.range, inf_top_eq]

theorem deg_sup_add_deg_inf (U V : Sb X) :
    R.deg (U ⊔ V).obj + R.deg (U ⊓ V).obj = R.deg U.obj + R.deg V.obj := by
  have h := R.deg_pull_of_epic V.proj_epic (V.proj.push U)
  rw [Mor.pull_push, Sb.ker_proj, R.deg_proj_push] at h
  rw [h, add_assoc, sub_add_cancel, add_comm]

theorem eq_bot_of_deg_eq_zero {U : Sb X} [IsTorsion U.obj] (h : R.deg U.obj = 0) :
    U = ⊥ := by
  rw [← U.range_incl, (R.deg_eq_zero.mp h).eq_from U.incl, Mor.range_zero]

theorem deg_strictMono [IsTorsion X] : StrictMono fun U : Sb X => R.deg U.obj := by
  intro V U h
  rw [← sub_pos]
  have d := R.deg_proj_push U V
  rw [inf_eq_right.mpr h.le] at d
  rw [← d]
  apply R.deg_pos
  intro g
  exact h.not_ge (by
    rw [← V.ker_proj, ← Mor.pull_bot, ← Mor.push_le_iff]
    exact (R.eq_bot_of_deg_eq_zero (R.deg_eq_zero.mpr g)).le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
