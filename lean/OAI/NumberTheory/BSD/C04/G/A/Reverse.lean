module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C04.G

open Real

structure Reverse (D : ℕ) (w : Fin D → ℝ) (t₀ : ℝ → ℝ → ℝ) where
  t : Fin (D + 1) → ℝ → ℝ → ℝ
  first : t 0 = t₀
  nonneg (i z u) : 0 ≤ t i z u
  bound (i z u) : t i z u ≤ exp (-z)
  anti_u (i z) : Antitone (t i z)
  anti_z (i u) : Antitone fun z => t i z u
  anti_gap (i u) : Antitone fun z => exp (-z) - t i z u
  step (i : Fin D) (z u : ℝ) :
    (∫ s in (0:ℝ)..1, t i.succ z (u + s * w i)) ≤
    ∫ r in Set.Ioi z, t i.castSucc r u
  last (z) {u : ℝ} (hu : u < 1) : t (Fin.last D) z u = exp (-z)

end OAI.NumberTheory.BSD.C04.G
