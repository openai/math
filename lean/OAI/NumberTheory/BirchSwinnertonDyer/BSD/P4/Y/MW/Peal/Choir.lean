module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape

/-!
# One-point jet filling
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Peal

open Masks P2

open Filter PowerSeries Common

variable {S : ℕ}

lemma cost {k : ℕ} {u : ℚ} (hex : 2*(S:ℝ) = k * u) {b : ℝ} (hb : 0 < b) (a : ℕ) :
    (b^a)^S = Real.exp (k * u * (a/2 * Real.log b)) := by
  rw [← hex, show 2*(S:ℝ)*(a/2*Real.log b) = S*(a*Real.log b) by ring,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hb]

/-- For one point, substantial jets can be lifted even with *no*
codimension loss: use a weight bigger than the requested depth there. -/
theorem echoes : Padded → Haloes → Echoes := by
  rintro ⟨a, pad⟩ halo b b4
  have one : 1 < b := by linarith
  have bp := zero_lt_one.trans one
  have le : b ≤ b^64 := le_self_pow₀ one.le (by decide)
  have pos := Real.log_pos one
  refine ⟨((4+64*a : ℕ):ℝ)/2 * Real.log b, by positivity, ?_⟩
  intro M D hd g e I _ R u hu
  filter_upwards [g.eventual_S hu, g.eventual_dvd hu _ (pow_pos M.m_pos 2),
    (g.tendsto_S hu).eventually (eventually_gt_atTop 0),
    (g.tendsto_S hu).eventually (pad hd.toDisc le (R.map e))]
    with n hex dv hs parts
  intro l i x s lo r hr r1 A hA bound
  obtain ⟨w, hw, eqn⟩ := (halo ℂ (R.map e)).peak D hd.toDisc _ dv i
  dsimp only at hex
  have lt : ⌊n.factorial * s⌋₊ < 2*w i := by
    rw [eqn]
    apply lt_of_le_of_lt (b := 6 * g.S u n.factorial) _ (by omega)
    rw [← Nat.floor_natCast (R := ℝ) (6 * _)]
    apply Nat.floor_mono
    push_cast
    linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) n.factorial)]
  obtain ⟨f, fi, -, bnd⟩ := parts w hw i _ lt
  obtain ⟨y, hy⟩ := l.view.surjective (f (l.view x))
  refine ⟨y, ?_, (l.order ..).mp ?_⟩
  · specialize bnd (l.view x) (r:ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le, ← hy] at bnd
    refine (l.back (bnd hr r1 A hA bound)).trans (le_of_eq ?_)
    rw [← cost hex bp]
    ring
  · rw [map_sub, hy]
    exact fi _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Peal
