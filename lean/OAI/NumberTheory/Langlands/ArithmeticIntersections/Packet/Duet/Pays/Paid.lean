module

public import Mathlib.Basic.ENNReal.Real

/-!
# Real epigraph of ENNReal charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Duet

open scoped ENNReal

structure Pays (x : ℝ≥0∞) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  le : x ≤ ENNReal.ofReal a

namespace Pays

variable {x y : ℝ≥0∞} {a b : ℝ}

theorem mono (h : Pays x a) (le : a ≤ b) : Pays x b :=
  ⟨h.nonneg.trans le, h.le.trans (ENNReal.ofReal_le_ofReal le)⟩

theorem sub (h : Pays x a) (le : y ≤ x) : Pays y a :=
  ⟨h.nonneg, le.trans h.le⟩

theorem zero (e : x = 0) : Pays x 0 :=
  ⟨le_rfl, by simp [e]⟩

theorem add (h : Pays x a) (k : Pays y b) : Pays (x + y) (a + b) :=
  ⟨add_nonneg h.nonneg k.nonneg, by
    rw [ENNReal.ofReal_add h.nonneg k.nonneg]; exact add_le_add h.le k.le⟩

theorem nat_mul (h : Pays x a) (n : ℕ) : Pays (n * x) (n * a) :=
  ⟨mul_nonneg (by positivity) h.nonneg, by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl h.le⟩

theorem ne (h : Pays x a) : x ≠ ⊤ :=
  (h.le.trans_lt ENNReal.ofReal_lt_top).ne

theorem exact_cost (h : Pays x a) : Pays x x.toReal :=
  ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal h.ne).ge⟩

theorem toReal_le (h : Pays x a) : x.toReal ≤ a :=
  (ENNReal.ofReal_le_ofReal_iff h.nonneg).mp
    ((ENNReal.ofReal_toReal h.ne).le.trans h.le)

theorem rebate (h : Pays (x + y + ENNReal.ofReal b) a) :
    ∃ c d : ℝ, Pays x c ∧ Pays y d ∧ c + d + b ≤ a := by
  have m := h.sub le_self_add
  have px := (m.sub le_self_add).exact_cost
  have py := (m.sub le_add_self).exact_cost
  refine ⟨_, _, px, py, le_trans ?_ h.toReal_le⟩
  rw [ENNReal.toReal_add m.ne ENNReal.ofReal_ne_top, ENNReal.toReal_add px.ne py.ne]
  exact add_le_add le_rfl (by rw [ENNReal.toReal_ofReal']; exact le_max_left ..)

theorem split (h : Pays (x + y) a) :
    ∃ c d : ℝ, Pays x c ∧ Pays y d ∧ c + d ≤ a := by
  simpa using rebate (x := x) (y := y) (a := a) (b := 0) (by simpa)

end Pays
end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
