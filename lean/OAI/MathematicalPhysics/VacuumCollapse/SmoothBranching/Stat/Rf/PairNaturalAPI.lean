module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairBasisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairPacketAPI

/-!
# Natural covariance (Rf7)

Along an admissible remainder path, the wave equation uses a
generator with insertion of the path's low frequencies. We want a
model covariance approximately transported even for this perturbed
generator. Its shape and residual must be accurate in rapid pair
norms; the shape error should also have a good stress estimate at
the positive regularity needed for the response.

Our price here tracks the feedback costs directly. In particular the
evolution error may have a velocity cost (the norm of the path
derivative). The shape error may not.

We need an insertion version and also a cubic estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra Set

/-- Price tracking the remainder in spatial L². -/
def shapeCost {I : Type} (N : ℝ) (r : FSeq 3 I) : ℝ :=
  N⁻¹ + wnorm 1 r

/-- Price including remainder velocity. -/
def evoCost {I : Type} (N : ℝ) (r r' : FSeq 3 I) : ℝ :=
  shapeCost N r + wnorm (vsob (-1)) r'

local notation "N" => Freq.N

section
variable [Freq] {I : Type} [Fintype I] {X : Indices} (s : Hy (Sys I X))

/-- Pointwise-in-time target accuracy and transport error for a
natural covariance. -/
structure NaturalAt (q : Hy (Spectrum I)) (r r' : Hy (ℝ → FSeq 3 I))
    (c : Hy (PairPath I)) (t : Hy ℝ) : Prop where
  close : PairCost sharp (c.1 t - target N (qsum q t)) (shapeCost N (r t))
  little : PairLittle (c.1 t - target N (qsum q t))
  stress : OBall sharp (vsob 0.9)
    (imprint N (s.q N t) (c.1 t - target N (qsum q t))) (shapeCost N (r t))
  evo : PairCost sharp (c.resid (s.gen N .hard r t) t) (evoCost N (r t) (r' t))
  evoLittle : PairLittle (c.resid (s.gen N .hard r t) t)

/-- Approximate solution for insertion into the natural covariance.
We write the insertion source using just the target. -/
structure NaturalInsertAt (q : Hy (Spectrum I)) (r z : Hy (ℝ → FSeq 3 I))
    (w : Hy (PairPath I)) (t : Hy ℝ) : Prop where
  size : PairCost sharp (w.1 t) N⁻¹
  stress : OBall sharp (vsob 0.9) (imprint N (s.q N t) (w.1 t)) N⁻¹
  evo : PairCost sharp
    (w.resid (s.gen N .hard r t) t -
      lyap ((2 : ℂ) • s.q N t (z t)) (target N (qsum q t))) N⁻¹

end

class NaturalAPI [Engine] [Spectral] : Prop where
  covariance [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
      {s : Hy (Sys I X)} (hs : Good s)
      {q : Hy (Spectrum I)} (hq : Model s q)
      {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)} (hr : Ev (StrongHist N T r r')) :
    ∃ c : Hy (PairPath I), Ev (PairCOne N (Icc 0 T) c) ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → NaturalAt s q r r' c t

  insert [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
      {s : Hy (Sys I X)} (hs : Good s)
      {q : Hy (Spectrum I)} (hq : Model s q)
      {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)} (hr : Ev (StrongHist N T r r'))
      {z z' : Hy (ℝ → FSeq 3 I)} (hz : InsertLow T z z') :
    ∃ w : Hy (PairPath I), Ev (PairCOne N (Icc 0 T) w) ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → NaturalInsertAt s q r z w t

class CubicPairAPI [Engine] [Spectral] : Prop where
  /-- One low argument and a pair near the target. -/
  estimate [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
      {s : Hy (Sys I X)} (hs : Good s)
      {q : Hy (Spectrum I)} (hq : Model s q)
      {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)} (hr : Ev (StrongHist N T r r'))
      {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T))
      {y : Hy (FPair I I)} (hc : Ev (PairCapped N y))
      (h : PairCost subpow (y - target N (qsum q t)) N⁻¹) :
    OBall sharp (vsob 0.9) (imprint N (s.c N t (low .hard N (r t))) y) (shapeCost N (r t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
