module

public import OAI.NumberTheory.Langlands.Digit.Fiber
public import OAI.NumberTheory.Langlands.Digit.Shift
public import OAI.NumberTheory.Langlands.Digit.Geometry.Distance
public import Mathlib.Algebra.Exact.Basic

/-!
# Fiber theory API
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands


open Function
open scoped ENNReal

/-- Fiber geometry for finite modules killed by p-power. -/
class FiberFacts (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (AinfC p) M] :
    Prop where
  laws : (fiber p M).Laws
  complete : (fiber p M).Complete
  finite {U V : Raw p M} : IsLat U → IsLat V → boxOut p U V ≠ ∞
  shift_le_of_gap_lt {U V : Raw p M} {s : ℝ} : IsLat U → IsLat V →
    boxGap p U V < s → shift s U ≤ V
  approx_fg {U V : Raw p M} : IsLat U → IsLat V → V.FG → V ≤ U → ∀ ε > (0 : ℝ),
    ∃ W, V ≤ W ∧ W ≤ U ∧ W.FG ∧ (fiber p M).rank W U < ε
  gap_map {N : Type} [AddCommGroup N] [Module (AinfC p) N] {U V : Raw p M} :
    IsLat U → IsLat V → ∀ f : Loc p M →ₗ[AinfC p] Loc p N,
      boxGap p (U.map f) (V.map f) ≤ boxGap p U V
  gap_comap {N : Type} [AddCommGroup N] [Module (AinfC p) N] {U V : Raw p M} :
    IsLat U → IsLat V → ∀ f : Loc p N →ₗ[AinfC p] Loc p M,
      boxGap p (U.comap f) (V.comap f) ≤ boxGap p U V
  gap_exact {N P : Type} [AddCommGroup N] [Module (AinfC p) N] [AddCommGroup P]
      [Module (AinfC p) P] {f : Loc p N →ₗ[AinfC p] Loc p M}
      {g : Loc p M →ₗ[AinfC p] Loc p P} {U V : Raw p M} :
    Exact f g → IsLat U → IsLat V →
      boxGap p U V =
        boxGap p ((U ⊔ V).comap f) (V.comap f) + boxGap p (U.map g) (V.map g)

class FiberAPI : Prop where
  fiberFacts (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (AinfC p) M]
    [Module.Finite (AinfC p) M] [PPower p M] : FiberFacts p M

attribute [instance] FiberFacts.laws FiberAPI.fiberFacts


variable {p : ℕ} [Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]
variable {N : Type} [AddCommGroup N] [Module (AinfC p) N]
variable {P : Type} [AddCommGroup P] [Module (AinfC p) P]

lemma Between.window [FiberFacts p M] {U : Raw p M} {a b : ℝ} (h : Between a b U) :
    (fiber p M).Window a b U :=
  ⟨h.isLat,
    (fiber p M).gap_of_le h.isLat ((isLat_std ..).shift _) h.2,
    (fiber p M).gap_of_le ((isLat_std ..).shift _) h.isLat h.1⟩

lemma fg_std [Module.Finite (AinfC p) M] : (std p M).FG := by
  rw [std, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

lemma fg_qshift {U : Raw p M} (h : U.FG) (q : ℚ) : (qshift q U).FG := h.map _

end OAI.NumberTheory.Langlands.Digit
