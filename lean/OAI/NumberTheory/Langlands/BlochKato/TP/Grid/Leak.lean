module

public import Mathlib.Basic.ENNReal.Operations
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Leak between submodules over a point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function
open scoped ENNReal

variable {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]

variable {a b c k : Submodule E.R V} {v w : ℝ}

abbrev leak (a b : Submodule E.R V) : ℝ≥0∞ := E.h (a : Set V) b

theorem leak_mono (ha : a ≤ c) (hb : k ≤ b) : leak a b ≤ leak c k :=
  E.h_mono ha hb

theorem leak_triangle (a b c : Submodule E.R V) : leak a c ≤ leak a b + leak b c :=
  (E.stable_submodule a).h_triangle b c

theorem leak_add (ha : b ≤ a) (hb : k ≤ b) : leak a b + leak b k = leak a k := by
  have h : leak a b = leak (a.map k.mkQ) (b.map k.mkQ) := by
    have eq : (b.map k.mkQ).comap k.mkQ = b :=
      Submodule.comap_map_eq_self (by rwa [k.ker_mkQ])
    conv_lhs => rw [← eq]
    exact (E.equivar_linearMap k.mkQ).h_preimage a (b.map k.mkQ)
  rw [h]
  simpa only [E.length_map_mkQ] using!
    E.h_add_length (Submodule.map_mono (f := k.mkQ) ha)

/-- Leak bound in both directions. -/
structure Near (a b : Submodule E.R V) (v : ℝ) : Prop where
  nonneg : 0 ≤ v
  lr : leak a b ≤ ENNReal.ofReal v
  rl : leak b a ≤ ENNReal.ofReal v

namespace Near

theorem refl (hv : 0 ≤ v) : Near a a v :=
  have h : leak a a ≤ ENNReal.ofReal v :=
    (E.stable_submodule a).h_self.le.trans zero_le
  ⟨hv, h, h⟩

theorem mono (h : Near a b v) (hle : v ≤ w) : Near a b w :=
  ⟨h.nonneg.trans hle, h.lr.trans (ENNReal.ofReal_le_ofReal hle),
    h.rl.trans (ENNReal.ofReal_le_ofReal hle)⟩

theorem symm (h : Near a b v) : Near b a v := ⟨h.nonneg, h.rl, h.lr⟩

theorem trans (h : Near a b v) (h' : Near b c w) : Near a c (v + w) := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, ?_, ?_⟩
  · rw [ENNReal.ofReal_add h.nonneg h'.nonneg]
    exact (leak_triangle ..).trans (add_le_add h.lr h'.lr)
  · rw [ENNReal.ofReal_add h.nonneg h'.nonneg, add_comm]
    exact (leak_triangle ..).trans (add_le_add h'.rl h.rl)

/-- Two spaces of equal length modulo `k` with common upper of small excess. -/
theorem excess (ka : k ≤ a) (kb : k ≤ b) (ac : a ≤ c) (bc : b ≤ c)
    (ha : leak a k = ENNReal.ofReal w) (hb : leak b k = ENNReal.ofReal w)
    (hc : leak c k ≤ ENNReal.ofReal (v + w)) (hv : 0 ≤ v) :
    Near a b v := by
  refine ⟨hv, (leak_mono ac le_rfl).trans ?_, (leak_mono bc le_rfl).trans ?_⟩
  · apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal w) ENNReal.ofReal_ne_top
    conv_lhs => rw [← hb, leak_add bc kb]
    exact hc.trans ENNReal.ofReal_add_le
  · apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal w) ENNReal.ofReal_ne_top
    conv_lhs => rw [← ha, leak_add ac ka]
    exact hc.trans ENNReal.ofReal_add_le

end Near

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
