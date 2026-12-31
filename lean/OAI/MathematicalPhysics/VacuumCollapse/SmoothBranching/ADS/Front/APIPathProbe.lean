module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRecovery

/-!
# More local versions of path estimates

Helpers when proving local path estimates at packet scale, including
estimates with better control on a subset of the labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory
open Micro Ultra RM Action
open scoped Real

/-- The error in passing the phase through to the labels.
Here `w` is the original potential, and `v` is used on the label
side for demodulation. -/
def Veil.mismatch [Press] [UIdx] (w v : Veil) (r : Rake) (t : ℝ) :
    MatOp (S3.Freq × WaveIx) r.Label :=
  r.matrix t ⊚ w.space t - MatOp.diag (v.rate r t) ⊚ r.matrix t

def probeSlot (tc R : ℝ) : Set ℝ := Set.Icc (tc - 0.002 * R) (tc + 0.002 * R)

variable [Request] [Design] [Scene]

/-- Time cutoff hypothesis. -/
structure ProbeCut (χ : Hy (ℝ → ℂ)) (tc R : Hy ℝ) : Prop where
  path : Ev (Tpath χ)
  supp : Ev (PathSupp tc (0.002 * R) χ)
  size (t : Hy ℝ) : ‖χ t‖ ≲[faint] 1
  deriv (t : Hy ℝ) : R * ‖deriv χ t‖ ≲[faint] 1

class ProbeAPI [Kit] [RakeData] [Press] : Prop where
  /-- Weak equation on the labels, with a local error envelope.
  One can subtract off an arbitrary L² source `g` from the equation. -/
  test {p R tc : Hy ℝ} (h : RakeScale p R)
    {χ : Hy (ℝ → ℂ)} (hc : ProbeCut χ tc R)
    {w v : Hy Veil} (hw : Veil.Basic w) (hv : Veil.Basic v)
    {x g : Hy Wave} (hx : Ev (Fits (full 2) x)) (hg : Ev (Fits 1 g))
    {f : [UIdx] → ℝ → (rake p R tc).Fiber} (hf : Ev (Tpath f)) :
    let r : Hy Rake := rake p R tc
    ‖∫ t, inner ℂ (f t) (v.equation r (χ • r.coeff x) t)‖ ≲[faint]
      T R f * Xdual opPath (opPath x + w.op x - g) +
      lpNorm f 2 (volume.restrict (probeSlot tc R)) * wnorm 1 g +
      ∫ t in probeSlot tc R, ‖f t‖ *
        (wnorm 1 (w.mismatch v r t (atTime x t)) + wnorm 1 (atTime x t) / R)

  /-- The free path bound with sup-norm tests mixed with T tests. -/
  soft_bound {r : Hy Rake} {tc R A E G : Hy ℝ} {a : [UIdx] → ℝ → r.Fiber}
    (hR : Ev (R ∈ Set.Ioc 0 1))
    (ha : Ev (Tpath a)) (hs : Ev (PathSupp tc R a))
    (hd : lpNorm (deriv a) 2 volume ≲[coarse] 1)
    (hA : Ev (∀ t, ‖a t‖ ≤ A)) (hn : Ev (0 ≤ E ∧ 0 ≤ G))
    (test : ∀ f : ([UIdx] → ℝ → r.Fiber), Ev (Tpath f) → ∀ L : Hy ℝ, Ev (∀ t, ‖f t‖ ≤ L) →
      ‖∫ t, inner ℂ (f t) (Veil.equation [] r a t)‖ ≲[faint] E * T R f + G * L)
    (k : ℝ) :
    T R a ≲[faint] E + √(A * G) + A + m ^ k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
