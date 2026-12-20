module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-! # Tensor exactness by length -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR Arr
variable {C : Sheet} [C.Length] [C.Ranked]

theorem Exact.of_rk {f g : C.Arr} (mid : f.tgt = g.src)
    (h : g ⊚ f = f.src.zero g.tgt) (hl : f.tgt.rk ≤ len f + len g) : Exact f g := by
  refine ⟨mid, eq_of_len ((comp_eq_zero_iff mid).mp h) ?_⟩
  rw [mid, add_comm, ← g.len_add_ker] at hl
  exact le_of_add_le_add_left hl

theorem Ob.flat_of_len [C.Tensor] (X : C.Ob) (c : ℝ)
    (h : ∀ f : C.Arr, len (f * X.id) = len f * c) : X.Flat := by
  intro f g p
  apply Exact.of_rk (by simp [p.mid])
  · rw [← comp_mul_id p.mid, p.comp]
    simp
  · rw [tgt_mul, tgt_id, ← len_id, id_mul, h, h, h, ← add_mul,
      len_id, p.rk_eq]

theorem biexact_of_len_mul [C.Tensor]
    (h : ∀ f g : C.Arr, len (f * g) = len f * len g) : C.Biexact :=
  ⟨fun X => X.flat_of_len _ (h · _)⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
