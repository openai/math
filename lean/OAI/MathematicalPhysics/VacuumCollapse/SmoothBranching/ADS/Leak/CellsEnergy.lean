module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsComm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsSlice

/-!
# High-band wave estimate for propagation of leakage

A positive test controlling the exterior of the joint ordinary and
transverse frequency windows progressively improves the estimates,
through the path-norm recovery on a higher band. Compare ADS yleak
"Recovery of the outside norms".

This is a single-step criterion. Given the estimates at cost `r`,
improve them gaining a fixed power. Inputs:
* an upper bound for the variation using the positive test,
  including the critical phase at a working frequency cutoff;
* equations tested against high wave variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

open Years Front Ultra RM Micro Action

variable [Request] [Design] [Scene] [Pace] [Kit]

/-- The estimates at this level. -/
structure Muster [Span] (x : Hy WaveField) (r : Hy ℝ) : Prop where
  motif : Motif 8 x
  cone : Ev (InCone 0.1 x)
  tt : Ev (IsTT x)
  warm : Warm x
  bill (u : Slide) (i : HPane) (a : Slide) :
    ∃ b : Hy WaveField, Around b i ∧ Fine none a i b ∧
      W (mark i) * X opPath (Wide i (comb u x) - b) ≲[faint] r
  tail (u : Slide) (i : HPane) :
    W (mark i) * wnorm 1 (Wide i (x - comb u x)) ≲[faint] r

/-- Wave tests for the working-frequency equation through the inner seam.
They reject narrower two-band states even with a broader time window. -/
structure MusterTest [Span] (u : Slide) (i : HPane) (a : Slide) (t : Hy WaveField) : Prop where
  motif : Motif 8 t
  near : Near t i
  cone : Ev (InCone 0.29 t)
  tt : Ev (IsTT t)
  size : X opPath t ≲[faint] 1
  through : FullBw (seam u (mark i)) (seam u (mark i)) t
  kills (b : Hy WaveField) : Around b i → Fine none a i b →
    ‖cbra t b‖ ≺[coarse] 1

variable [WGeo.Yard] [Press]

/-- Equation hypotheses for one working cutoff. -/
structure MusterWork [Span] (x : Hy WaveField) (r : Hy ℝ) (u : Slide) (v : Hy Veil) :
    Prop where
  veil : YearVeil v
  upper (a : Slide) (Q : Hy (COp WaveIx WaveIx)) (hQ : WaveOK none a Q) :
    max 0 ((pair (opPi x) (tremor Q x)).re +
      (pair (v.op (comb u x)) (tremor Q (comb u x))).re) ≲[faint]
      N ^ (-kap / 2) * r ^ 2
  residual (u' : Slide) (hu : u' < u) (i : HPane) (a : Slide) (t : Hy WaveField)
    (ht : MusterTest u' i a t) :
    W (mark i) * ‖cbra t ((opPi + v.op) x)‖ ≲[faint] N ^ (-kap / 2) * r

class MusterAPI : Prop where
  /-- Improved outside estimate, together with a narrow approximant. -/
  improve [Span] [GoodSpan] (x : Hy WaveField) (r : Hy ℝ)
    (hr₀ : Ev (0 < r)) (hr : 1 ≐[coarse] r)
    (hm : Muster x r)
    (hw : ∀ u : Slide, ∃ v : Hy Veil, MusterWork x r u v)
    (u : Slide) (i : HPane) (a : Slide) :
    ∃ b : Hy WaveField, Around b i ∧ Fine none a i b ∧
      Ev (InCone 0.15 b) ∧ Ev (IsTT b) ∧
      X opPath b ≲[faint] X opPath (Wide i (comb u x)) ∧
      W (mark i) * X opPath (Wide i (comb u x) - b) ≲[faint] N ^ (-kap / 10) * r

  /-- The very-high-frequency tail also improves. -/
  improve_tail [Span] [GoodSpan] (x : Hy WaveField) (r : Hy ℝ)
    (hr₀ : Ev (0 < r)) (hr : 1 ≐[coarse] r)
    (hm : Muster x r)
    (hw : ∀ u : Slide, ∃ v : Hy Veil, MusterWork x r u v)
    (u : Slide) (i : HPane) :
    W (mark i) * wnorm 1 (Wide i (x - comb u x)) ≲[faint] N ^ (-kap / 10) * r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
