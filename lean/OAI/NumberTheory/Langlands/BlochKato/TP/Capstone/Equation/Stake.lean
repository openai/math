module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp

/-! Three-corner intersection: pulse-level stake, under two zero-width hypotheses. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {X : Rectangular K E}

private theorem zero_width (h : X.Rect) {d : ℕ →₀ Pole K} {x} (hw : X.t.w x + Pole.width (d x) ≤ 0) :
    X.W d = ⊥ := by
  apply Submodule.subsingleton_iff_eq_bot.mp
  apply (h.stone d).subsingleton_of_length_eq_zero
  rw [h.length, RR.Weight.vol_one _ x, X.weight_w, max_eq_right hw, zero_mul, ENNReal.ofReal_zero]

theorem stake (h : X.Rect) {a g w : ℕ →₀ Pole K} (x : ℕ)
    (hw : X.t.w x + Pole.width (a x ⊓ w x) ≤ 0)
    (hg : X.t.w x + Pole.width ((a x ⊔ w x) ⊓ g x) ≤ 0) :
    X.W a ⊓ (X.W g ⊔ X.W w) = ⊥ := by
  calc
    _ = X.W a ⊓ (X.W (a ⊔ w) ⊓ (X.W g ⊔ X.W w)) := by
      rw [← inf_assoc, inf_eq_left.mpr (h.mono le_sup_left)]
    _ = X.W a ⊓ X.W w := by
      rw [← inf_sup_assoc_of_le _ (h.mono le_sup_right), ← h.inf,
        zero_width (d := (a ⊔ w) ⊓ g) (x := x) h hg, bot_sup_eq]
    _ = ⊥ := (h.inf a w).symm.trans (zero_width (d := a ⊓ w) (x := x) h hw)

/-- In the Yard shape. Relative to the width-zero level z
on axis x, origin adds spare A; wharf debits stamp t but
adds twice A; bank adds total stamp s. -/
theorem stake_stamp (h : X.Rect) {a g w : ℕ →₀ Pole K} (x : ℕ)
    {z s t A : Pole K} (ha : a x = z + A) (hg : g x = z + s)
    (hw : w x = z - t + (A + A)) (hz : X.t.w x + Pole.width z = 0)
    (coin : Pole.width A = Pole.width t) (A0 : 0 ≤ A) (t0 : 0 ≤ t)
    (d : t ⊓ A = 0) (d' : (A + A) ⊓ s = 0) :
    X.W a ⊓ (X.W g ⊔ X.W w) = ⊥ := by
  apply stake h x
  · have h₁ : z + A = z - t + A + t := by abel
    rw [ha, hw, h₁, ← add_assoc, ← add_inf, d, add_zero, map_add, map_sub, coin,
      sub_add_cancel, hz]
  · have u : a x ⊔ w x ≤ z + (A + A) := by
      rw [ha, hw]
      exact sup_le (add_le_add_right (le_add_of_nonneg_right A0) _)
        (add_le_add_left (sub_le_self _ t0) _)
    have v : (a x ⊔ w x) ⊓ g x ≤ z := by
      apply (inf_le_inf_right (g x) u).trans
      rw [hg, ← add_inf, d', add_zero]
    exact (add_le_add_right (Pole.width_mono v) _).trans_eq hz

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation
