module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Passes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ReadHull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.RoundDefs

/-!
# Maxwell samplers

A Pad state with rotational symmetry, from a seed on a finite band. Interval
`Span.unit` (cold=0, hot=1). Also includes a quantitative transfer of a
phase test in bounded sets of frames with |det|=1. This last
part needs the band sufficiently wide and the thermal parameter large.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Maxwell

open _root_.Matrix Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Labels on the bottom band [−R,0). -/
abbrev Bottom (α : Type) (R : ℕ) := Labels (fun _ : α => Band.bottom R)

/-- Maxwell state produced from one seed `v`, with estimates at rate `c`. -/
structure Sample (q : (α → ℝ) →ₗ[ℝ] ℂ) (c : ℝ) {S : World} {R : ℕ}
    (v : S.Sky (Bottom α R)) where
  y : S.Pad .unit α
  cool : y.Cool c (-2 * R)
  warm : y.Warm c 0
  len_le : y.len ≤ v.len
  dist_le : dist y.val (S.step .unit α 0) ≤ √(v.len) + c
  round : y.Round
  rot : ∀ {g : Matrix α α ℝ} {ζ : ℂ},
    g ∈ orthogonalGroup α ℝ → ‖ζ‖ = 1 → (∀ x, q (g *ᵥ x) = ζ * q x) → y.act g = y

/-- Select Maxwell states for all seeds, with uniform quantitative estimates
and a transfer law. -/
structure Sampler (q : (α → ℝ) →ₗ[ℝ] ℂ) where
  c : ℝ
  pos : 0 < c
  sample : ∀ {S : World} {R : ℕ} (v : S.Sky (Bottom α R)),
    v ∈ S.readHull _ → Sample q c v
  /-- Uniform phase test transfer through any bounded family of frames. -/
  passes : ∀ (B : ℝ) (K : Set (Matrix α α ℝ)),
    IsCompact K → (∀ g ∈ K, |g.det| = 1) →
    ∃ (C : ℝ) (k₀ : ℕ), ∀ {S : World} {R : ℕ} (v : S.Sky (Bottom α R)) (hv : v ∈ S.readHull _),
      k₀ ≤ S.k → 32 * S.k ≤ R →
      v.test (fun x => q (Labels.frac _ x)) ≤ B → (sample v hv).y.Passes q K v.len C

end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
