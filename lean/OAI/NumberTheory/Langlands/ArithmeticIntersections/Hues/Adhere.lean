module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.RealizationTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Amplify
public import OAI.ArithmeticGeometry.Langlands.RectangleBoundedModules

/-!
# Initial length bound after base change.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open Submodule TensorProduct
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type} [AddCommGroup M] [Module (AinfC p) M] {n : ℕ} {r : ℚ}
variable {S : Type} [CommRing S] [Algebra (AinfC p) S]

lemma baseGrav (p : ℕ) [Fact p.Prime] : Grav p (boxVal p) :=
  ⟨boxVal_one p, boxVal_mul p, boxVal_congr p, boxVal_div p⟩

lemma kill_base (h : BoxBound p M n r) (x : M) : ∃ n : ℕ, p^n • x = 0 :=
  ⟨n, by rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow]; exact h.pow x⟩

lemma kill_tensor (h : BoxBound p M n r) (x : S ⊗[A] M) : ∃ n : ℕ, p^n • x = 0 := by
  have hx := tensor_ann _ h.pow x
  rw [← Nat.cast_pow, map_natCast, Nat.cast_smul_eq_nsmul] at hx
  exact ⟨_,hx⟩

lemma emit_drip_top : emit (drip A S) (⊤ : Submodule A M) = ⊤ := by
  change span S (drip A S '' (Set.univ : Set M)) = ⊤
  rw [Set.image_univ]
  exact span_drip

structure Adhere (p : ℕ) [Fact p.Prime] [Algebra (AinfC p) S]
    (v : S → ℝ≥0∞) : Prop extends Grav p v where
  base (a) : v (algebraMap (AinfC p) S a) = boxVal p a

variable [Module.Finite (AinfC p) M] {v : S → ℝ≥0∞}

lemma Adhere.le (hv : Adhere p v) (h : BoxBound p M n r) :
    valGap v (⊤ : Submodule S (S ⊗[A] M)) ⊥ ≤ boxLen p M := by
  have h := emit_le_gap (baseGrav p) hv.toGrav (fun a ↦ (hv.base a).le)
    (drip A S) (kill_base h) ⊥ (Module.Finite.fg_top (R := A))
  rw [emit_drip_top, emit_bot] at h
  rw [boxLen, boxOut_eq]
  exact h

lemma Adhere.finite (hv : Adhere p v) (h : BoxBound p M n r)
    (X Y : Submodule S (S ⊗[A] M)) : valGap v X Y < ∞ :=
  ((valGap_mono le_top bot_le).trans (hv.le h)).trans_lt (lt_top_iff_ne_top.mpr h.len_ne_top)
