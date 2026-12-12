module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Frequency bands for the high-digit low signals

One low signal per clock bit and per chunk. The dilation `l` in the tag test
selects a chunk; for that chunk, the scale condition on
the horizontal frequency forces `l * s` inside our low band, as in (a:band) of
the ERH paper. We use ratio 16 instead of 2 for the chunks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

variable (p : Params)

/-- The start of chunk `i`. Here `u` is the slack base `b` from the scale data (not
`p.b`, which is the upper speed bound). We use `p.B` chunks. -/
def chunkStart (u : ℝ) (i : Fin p.B) : ℝ := 16 ^ i.val / u

/-- The left endpoint of the low band for chunk `i`. The right endpoint
is `p.q` times this. -/
def freq (u : ℝ) (i : Fin p.B) : ℝ := chunkStart p u i * p.a / 8

private theorem exists_chunk {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, chunkStart p u i ≤ l ∧ l < 16 * chunkStart p u i := by
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((div_le_iff₀ hu).mp hl)
    (by norm_num : (1 : ℝ) < 16)
  have bound : i < p.B := by
    scl only [hu, hu', hl, hl', hi, p.q_lower, p.B_lower, p.m_upper]
  refine ⟨⟨i, bound⟩, (div_le_iff₀ hu).mpr hi, ?_⟩
  unfold chunkStart
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ hu).mpr (by simpa only [pow_succ'] using hi')

theorem freq_pos {u : ℝ} (hu : 0 < u) (i : Fin p.B) : 0 < freq p u i := by
  scl unfold [freq, chunkStart, Params.a, Params.k] only [p.lower, hu]

/-- (a:band), including enough horizontal speed to reach past the gap. -/
theorem exists_good_freq {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      freq p u i < l * s ∧ l * s < p.q * freq p u i ∧ 1 < p.V * s := by
  obtain ⟨i, hi, hi'⟩ := exists_chunk p hu hu' hl hl'
  refine ⟨i, fun s hs hs' => ?_⟩
  scl unfold [freq, Params.a, Params.b, Params.k, Params.V]
    only [p.lower, hi, hi', hs, hs']

theorem inv_freq_le {u : ℝ} (hu : 0 < u) (i : Fin p.B) :
    (freq p u i)⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u := by
  scl unfold [freq, chunkStart, Params.a, Params.k] only [p.lower, hu]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
