module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Fields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Hit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.MomentAPI

/-!
# Rf slab statistical estimates

Given the open seed and the modeled system, with high probability we
have good estimates on **all** statistical field trajectories along
**all** strongly admissible remainder histories (including the feedback
history used in a closure argument), provided we initialize with a
parameter satisfying the `Passed` pairing requirements.

The estimates (`Report`) include:

* Bounds and dyadic envelopes needed for continuation.
* Payment for the statistical part of the remainder equation.
* Correct wave readings for a family of tests.

This is the statistical input for Rf8 (including the hp remainder
estimates) and Rf9.1; see also Rf5,7 for the estimates themselves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra Set
open Freq (N)

section
open scoped FilterAll

variable [Freq] {I : Type} [Fintype I] {X : Indices}
    {K : Hy Type} [∀ [UIdx], Fintype K]
    (s : Hy (Sys I X)) (q : Hy (Spectrum I)) (Q : Hy (Query I))
    (g : Family (K → ℝ))
    (T : Hy ℝ) (r r' : Hy (ℝ → FSeq 3 I))
    (F : Family (ℝ → Blocks I K))

local notation "Y(" t ")" => pieces g (F t)
local notation "Y'(" t ")" => pieces g (s.fieldRhs N t (r t) (F t))

structure Report : Prop where
  coeff : Ev (∀ t ∈ Icc 0 T, ∀ b i k, ‖F t b i k‖ ≤ N ^ 100)
  real : Ev (∀ t ∈ Icc 0 T, ∀ i, vflipConj (Y(t) i) = Y(t) i)
  run : Ev (RunPieces N T (fun t => Y(t)) (fun t => Y'(t)))
  amp {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → Amp s t Y(t) Y'(t)
  posted : Posted s T r r' (fun t => s.tab N t (r t) Y(t) Y'(t))
  measured {t : Hy ℝ} : Ev (t ∈ Icc 0 T) →
    ∃ C : Hy (FPair I I), Ev (PairCapped N C) ∧
      PairLittle (C - target N (qsum q t)) ∧ Sample Q (Y(t) .a) C

variable {s q Q g r r' F}

/-- On the full interval, extract a measured wave. -/
theorem Report.measuredWave (h : Report s q Q g 1 r r' F) :
    MeasuredWave s q Q (fun t => Y(t) .a) (fun t => Y'(t) .a) where
  real := h.real.mono fun k t ht => k t ht .a
  deriv := h.run.mono fun k => k.deriv .a
  cont := h.run.mono fun k => k.cont .a
  wave _ ht := {
    capped := filter_all _i => (¡h.run).capped ¡ht .a
    peak hp := (h.amp ht).peak .a hp
    tail hp h₁ := (h.amp ht).tail .a hp h₁
  }
  diff _ ht := {
    capped := filter_all _i => ((¡h.run).capped' ¡ht .a).sub
      (s.capped_lin (¡Freq.huge.one_lt).le _ _)
    peak hp := (h.amp ht).peakD .a hp
    tail hp h₁ := (h.amp ht).tailD .a hp h₁
  }
  measured _ ht := h.measured ht

end

/-- Guarantees `Report` on every trajectory with the given start.
Here the pairing requirements are already discharged. -/
def RenderOK [Freq] {I : Type} [Fintype I] {X : Indices}
    {K : Hy Type} [∀ [UIdx], Fintype K]
    (s : Hy (Sys I X)) (q : Hy (Spectrum I)) (Q : Hy (Query I))
    (g : Family (K → ℝ)) (F₀ : Family (Blocks I K)) : Prop :=
  ∀ ⦃T : Hy ℝ⦄ ⦃r r' : Hy (ℝ → FSeq 3 I)⦄ ⦃F : Family (ℝ → Blocks I K)⦄,
    Ev (StrongHist N T r r') → Ev (IsFields s N T r F) → Ev (F 0 = F₀) →
    Report s q Q g T r r' F

class RenderAPI [Engine] [Spectral] : Prop where
  render [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
      {P K : Hy Type} [Testable P] [∀ [UIdx], Fintype K] [Testable K]
      {s : Hy (Sys I X)} {q : Hy (Spectrum I)} {Q : Hy (Query I)}
      {F₀ : Family (P → Blocks I K)}
      (hs : Good s) (hq : Model s q) (hQ : CheapQuery Q) (hF : Seed F₀)
      (hK : ↑(Fintype.card K) ≲[poly] 1) :
    ∀ᶠ g in gauss K 1, ∀ p : Family P, Passed (qsum q 0) g (F₀ p) →
      RenderOK s q Q g (F₀ p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
