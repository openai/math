module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Room

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Positive support interpolation, in thickness coordinates.

The operation `run p T E h` is required to preserve the spectral packet;
in this structure it is only applied to seams (including signed ones).
`fiber` ensures it preserves every level. The estimates, at each level,
are uniform in `T`, the support set `E` (subject to room) and the seam.

This strengthens the existential version of positive interpolation by
requiring the output seam not to depend on the level used in its estimates.
It allows pointwise choices working for *all* controlled families.
-/
structure Padder (a b C : ℝ) where
  run (p : Seam) (T : ℝ) (E : Set ℝ) (h : P1.Room E T C) : Seam
  nonneg (p T E h) : 0 ≤ run p T E h
  packet (p T E h) : run p T E h - p ∈ nulls Seam
  support (p T E h z) : run p T E h z ≠ 0 → z.t ∈ E
  fiber (p : Seam) (T E h) {g g' : GQ} : p.signal g = p.signal g' →
    (run p T E h).signal g = (run p T E h).signal g'
  of_null (p : Seam) (T E h) : p ∈ nulls Seam → run p T E h = 0
  decay (p T E h) : (run p T E h).HasDecay b
  bound (F : Level) : ∃ k : ℕ, ∀ j : ℕ, ∃ M > 0,
    ∀ (p : Seam), p.AtLevel F → ∀ T E h,
      ((run p T E h).U ⟨-T,1⟩).decayNorm b j ≤
        M * Real.exp (a * |T|) * p.decayNorm a (j+k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
