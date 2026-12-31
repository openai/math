module

public import OAI.NumberTheory.Langlands.AF.Scales
import Mathlib.Algebra.Order.Field.Basic

/-!
# Changing length normalization

Sometimes we need the same category with a different choice of `Measured`
structure (changing the normalization of length). Here is
`C.rescale k hk`, a (defeq but *not reducible*) copy of C.
It has its own `Measured` instance scaling length by k.

As always when using multiple instances for the same parameter, take care:
don't unfold `Ac.rescale` around lengths and dependent data, and annotate
categories explicitly as needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ac

/-- Semireducible type synonym at the level of categories. -/
def rescale (C : Ac) (k : ℝ) (_ : 0 < k) : Ac := C

variable (C : Ac) (k : ℝ) (h : 0 < k)

/-- Canonical functor, identity on objects and maps. -/
def promote : AF C (C.rescale k h) := AF.id C

/-- Reverse functor. -/
def demote : AF (C.rescale k h) C := AF.id C

variable [Abel C]

instance : Abel (C.rescale k h) := ‹Abel C›

variable [Measured C]

instance : Measured (C.rescale k h) where
  len :=
    { toFun := fun X => k * len C X
      zero := by change k * len C 0 = _; rw [Length.zero, mul_zero]
      add := fun hs => (congrArg (k * ·) ((len C).add hs)).trans (mul_add ..)
      nonneg := fun _ => mul_nonneg h.le (Length.nonneg ..) }
  faithful _ hx := len_faithful C _ ((mul_eq_zero.mp hx).resolve_left h.ne')

theorem len_rescale (X) : len (C.rescale k h) X = k * len C X := rfl

theorem sb_rescale {X} (U : Sb X) : (len (C.rescale k h)).sb U = k * (len C).sb U := rfl

theorem rk_rescale {X Y} (f : Mor X Y) : (len (C.rescale k h)).rk f = k * (len C).rk f := rfl

theorem sbDist_rescale {X} (U V : Sb X) :
    (len (C.rescale k h)).sbDist U V = k * (len C).sbDist U V :=
  (mul_sub ..).symm

theorem promote_scales : (C.promote k h).Scales k :=
  ⟨fun _ _ _ _ _ hs => hs, fun _ => rfl, h.le⟩

theorem demote_scales : (C.demote k h).Scales k⁻¹ :=
  ⟨fun _ _ _ _ _ hs => hs, fun _ => (inv_mul_cancel_left₀ h.ne' _).symm,
    inv_nonneg.mpr h.le⟩

instance [LengthComplete C] : LengthComplete (C.rescale k h) where
  complete X s hs := by
    have hc : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, (len C).sbDist (s i) (s j) < ε := by
      intro ε hε
      obtain ⟨N,hN⟩ := hs _ (mul_pos h hε)
      refine ⟨N, fun i hi j hj => ?_⟩
      have ht := hN i hi j hj
      rw [sbDist_rescale] at ht
      exact (mul_lt_mul_iff_right₀ h).mp ht
    obtain ⟨S,hS⟩ := LengthComplete.complete (C := C) X s hc
    refine ⟨S, fun ε hε => ?_⟩
    obtain ⟨N,hN⟩ := hS _ (div_pos hε h)
    refine ⟨N, fun i hi => ?_⟩
    erw [sbDist_rescale]
    exact (lt_div_iff₀' h).mp (hN i hi)

end OAI.NumberTheory.Langlands.Ac
