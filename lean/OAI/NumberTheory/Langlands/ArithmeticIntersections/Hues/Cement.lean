module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Cling
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.SpreadRange
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Preservation of lengths and ranks.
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

variable {T : Type} [CommRing T] [Algebra (AinfC p) T]
variable {v : S → ℝ≥0∞} {w : T → ℝ≥0∞}
variable [Module.Finite (AinfC p) M]
variable (hv : Adhere p v) (hw : Cling p w)
variable (σ : S →ₐ[AinfC p] T) (hs : ∀ a, w (σ a) ≤ v a)

omit [Module.Finite (AinfC p) M] in
lemma emit_spout_top :
    emit (spout σ) (⊤ : Submodule S (S ⊗[A] M)) = ⊤ := by
  apply top_unique
  conv_lhs => rw [← emit_drip_top]
  refine emit_le.mpr (fun x _ ↦ ?_)
  rw [mem_comap, ← spout_drip σ]
  exact mem_emit _ mem_top

include hv hw hs

lemma cement_emission (h : BoxBound p M n r) {Y : Submodule S (S ⊗[A] M)} (hy : Y.FG) :
    valGap w (emit (spout σ) Y) ⊥ = valGap v Y ⊥ := by
  have h₁ := emit_le_gap hv.toGrav hw.toGrav hs (spout σ) (kill_tensor h) ⊥ hy
  rw [emit_bot] at h₁
  refine le_antisymm h₁ (ENNReal.le_of_add_le_add_left (hv.finite h ⊤ Y).ne ?_)
  have h₂ := emit_le_gap hv.toGrav hw.toGrav hs (spout σ) (kill_tensor h) Y Module.Finite.fg_top
  rw [emit_spout_top] at h₂
  refine le_trans ?_ (add_le_add h₂ le_rfl)
  rw [hv.toGrav.add bot_le le_top, hw.toGrav.add bot_le le_top]
  exact (hv.le h).trans (hw.tensor h).ge

variable {D : Type} [AddCommGroup D] [Finite D]

lemma cement_range (h : BoxBound p M n r) (c : D →+ S ⊗[A] M) :
    valGap w (relay σ c).range ⊥ = valGap v (ream c).range ⊥ := by
  rw [range_relay]
  exact cement_emission hv hw σ hs h (fg_ream c)

lemma cement_ker (h : BoxBound p M n r) (c e : D →+ S ⊗[A] M) :
    valGap w (relay σ c).ker (relay σ e).ker = valGap v (ream c).ker (ream e).ker := by
  rw [hw.toGrav.ker (ker_relay c e σ) (hw.toAdhere.finite h ..),
      hv.toGrav.ker (ker_ream_stitch c e) (hv.finite h ..),
      cement_range hv hw σ hs h c, cement_range hv hw σ hs (h.prod h) (stitch c e)]
