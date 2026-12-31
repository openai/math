module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Degree detects inclusions of equal rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

variable (R) {X Y : R.C}

theorem torsion_coker_iff {f : Mor X Y} (hf : f.Monic) :
    IsTorsion f.range.quot ↔ R.rk X = R.rk Y := by
  rw [← R.rk_eq_zero, R.rk_exact ⟨hf, f.exact_range, f.range.proj_epic⟩]
  rw [eq_comm (a := R.rk X), add_eq_left]

theorem deg_le_of_monic {f : Mor X Y} (hf : f.Monic) (hr : R.rk X = R.rk Y) :
    R.deg X ≤ R.deg Y := by
  have := (R.torsion_coker_iff hf).mpr hr
  rw [R.deg_exact ⟨hf, f.exact_range, f.range.proj_epic⟩]
  exact le_add_of_nonneg_right (R.deg_nonneg _)

theorem isIso_of_deg {f : Mor X Y} (hf : f.Monic) (hr : R.rk X = R.rk Y)
    (hd : R.deg Y ≤ R.deg X) : f.IsIso := by
  have he := hd.antisymm (R.deg_le_of_monic hf hr)
  rw [R.deg_exact ⟨hf, f.exact_range, f.range.proj_epic⟩, add_eq_left] at he
  have := (R.torsion_coker_iff hf).mpr hr
  exact hf.isIso (f.exact_range.epic_iff.mpr ((R.deg_eq_zero.mp he).eq_to _))

variable {U V : Sb X}

theorem deg_le_of_le (h : U ≤ V) (hr : R.rk U.obj = R.rk V.obj) :
    R.deg U.obj ≤ R.deg V.obj :=
  R.deg_le_of_monic (Sb.ofLE_monic h) hr

theorem eq_of_le_of_deg (h : U ≤ V) (hr : R.rk U.obj = R.rk V.obj)
    (hd : R.deg V.obj ≤ R.deg U.obj) : U = V := by
  have hi := R.isIso_of_deg (Sb.ofLE_monic h) hr hd
  simpa using hi.epic.range_seq V.incl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
