module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Gear
import OAI.NumberTheory.Langlands.Search.WindowFacts
import Mathlib.Tactic.Linarith

/-!
# Parameters of a single payload scale

Once the scale parameters are tiny enough, all cases of the spike and
reserve laws apply.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench

open Search Pave

variable {g n : ℕ}

/-- Smallness for the current payload scale, independent of final tests. -/
structure Tiny (p : Cfg g n) (w : ℝ) : Prop where
  wpos : 0 < w
  cpos : 0 < p.c
  t : 0 < tolerance n
  tsmall : tolerance n < 1
  delta : 2 * p.δ ≤ 1 / N n
  age : w * p.y0 ≤ tolerance n * (1 / N n)
  span : 1 / (N n : ℝ) ≤ w
  meter (i) : p.v i ≤ tolerance n / 2
  band : p.v 0 ≤ 1 / N n
  nlarge : 2 ≤ (N n : ℝ)

/-- Relative smallness given the current test shape. -/
structure Fine (p : Cfg g n) (r : ℝ) (V : Ax g → ℝ) : Prop where
  pos (i) : 0 < V i
  t : tolerance n ≤ r
  meter (i) : p.v i ≤ r * V i

namespace Tiny

variable {p : Cfg g n} {w : ℝ} (h : Tiny p w)

include h

lemma meter_pos (i) : 0 < p.v i := p.v_pos h.cpos i

lemma meter_lt (i) : p.v i < 1 := (h.meter i).trans_lt (by linarith [h.tsmall])

lemma npos : 0 < (N n : ℝ) := by linarith [h.nlarge]

lemma short : 1 / (N n : ℝ) ≤ 0.54 :=
  (div_le_iff₀ h.npos).mpr (by linarith [h.nlarge])

lemma δ_le : p.δ ≤ 0.54 := by linarith [h.delta, h.short]

lemma marker (X) : (footprint p w X).Good w := by
  refine ⟨p.δ_pos, mul_pos h.wpos (p.y0_pos h.cpos), h.δ_le, ?_⟩
  have hm : p.δ * p.y0 ≤ 1 := by simpa [Cfg.v] using (h.meter_lt 0).le
  simp only [footprint]
  rw [mul_left_comm]
  exact mul_le_of_le_one_right h.wpos.le hm

lemma inner (X) : (Bench.inner p X).Good w :=
  ⟨by dsimp [Bench.inner]; linarith [p.δ_pos], one_div_pos.mpr h.npos,
    h.delta.trans h.short,
    (mul_le_of_le_one_left (one_div_pos.mpr h.npos).le
      ((h.delta.trans h.short).trans (by norm_num))).trans h.span⟩

lemma fits (X : ℝ) (k) : window p w X k ≤ Bench.inner p X := by
  constructor
  · refine Set.Ioc_subset_Ioc ?_ ?_ <;> dsimp [Bench.inner, window, footprint, left]
    · nlinarith [p.δ_pos, offset_pos k]
    · nlinarith [p.δ_pos, offset_lt_one k]
  · exact h.age.trans (mul_le_of_le_one_left (one_div_pos.mpr h.npos).le h.tsmall.le)

lemma fits_offset (X y : ℝ) (k : Search.Win g n)
    (hy₁ : p.δ * (offset g n k - 1) ≤ y)
    (hy₂ : y ≤ p.δ * (offset g n k - 1 + pitch g n)) :
    footprint p w (X+y) ≤ Bench.inner p X := by
  refine ⟨Set.Ioc_subset_Ioc ?_ ?_, (h.fits X k).2⟩ <;> dsimp [footprint, Bench.inner]
  · nlinarith [p.δ_pos, offset_pos k]
  · nlinarith [p.δ_pos, offset_pitch_lt_one k]

omit h in
lemma engulf {ℓ z X y : ℝ} (hy₁ : p.δ - ℓ ≤ y) (hy₂ : y ≤ -p.δ)
    (hz : 1 / (N n : ℝ) ≤ z) :
    Bench.inner p X ≤ (⟨X+y,ℓ,z⟩ : Block) :=
  ⟨Set.Ioc_subset_Ioc (by dsimp [Bench.inner]; linarith)
    (by dsimp [Bench.inner]; linarith), hz⟩

lemma blanket_age (x) : 1 / (N n : ℝ) ≤ (blanket n w x).h :=
  h.span.trans (le_mul_of_one_le_right h.wpos.le (by linarith [h.nlarge]))

lemma blanket_area (x) :
    (blanket n w x).ℓ * (blanket n w x).h = w * (1 - 1 / (N n : ℝ)) := by
  have := h.npos
  dsimp [blanket]
  field_simp

lemma both_area (x y) :
    (footprint p w x).ℓ * (footprint p w x).h +
    (blanket n w y).ℓ * (blanket n w y).h ≤ w := by
  rw [h.blanket_area]
  dsimp [footprint]
  have hv := h.band
  simp only [Cfg.v, ↓reduceIte] at hv
  nlinarith [h.wpos]

lemma blanket_good (x) : (blanket n w x).Good w := by
  have hv := one_div_pos.mpr h.npos
  refine ⟨hv, hv.trans_le (h.blanket_age x), h.short, ?_⟩
  rw [h.blanket_area]
  exact mul_le_of_le_one_right h.wpos.le (sub_le_self 1 hv.le)

lemma blanket_far {X} (hX : 2 ≤ X) (k) :
    Disjoint (window p w X k).band (blanket n w 0).band := by
  refine Disjoint.mono_left (h.fits X k).1
    (Set.Ioc_disjoint_Ioc_of_le ?_).symm
  dsimp [Bench.inner, blanket]; linarith [h.short, h.δ_le]

end Tiny
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
