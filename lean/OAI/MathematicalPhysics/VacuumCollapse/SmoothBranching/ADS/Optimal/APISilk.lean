module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIBase

/-!
# Preparing the gauge for doubling

Cut: from a raw reel with small curvature and controlled connection, get
another with the same estimates and even-reflectible principal coefficients
for the Dirac operator, via a sequence of wall-preserving changes of gauge.
Crucially the curvature agrees to quadratic error (with derivative loss),
the spacetime parity estimate transfers, and the smallness test for high
curvature derivatives can be transferred in both directions without loss.
We allow small box buffers for the gauge changes and work on a long time
interval.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set Filter MeasureTheory
open scoped ContDiff
open scoped FastInstances FastInstances.Normed
open CEFE

/-- Lower action slots used by the Dirac coefficients. -/
def underSpin (a : Frm TAlg) := fun i => ((a i).lam, (a i).γ)

/-- Wall-jet normalization of connection deviations. -/
structure EvenJet (g : Reel) (p : ESU) : Prop where
  zero : conn g p = 0
  lower (i : Fin 4) : underSpin (Ederiv i (conn g) p) = 0
  solder (w : List (Fin 4)) (hw : w.length ≤ 2) :
    legs (Ederivs w (conn g) p) = 0

/-- Smallness test for curvature. -/
def Thin (d : ℕ) (ε a b : Hy ℝ) (g : Hy Reel) :=
  ∀ t : Hy ℝ, Ev (Fits a b t) → cost d t (weyl g) ≺ ε

structure Trim (d : ℕ) (ε a b : Hy ℝ) (g h : Hy Reel) : Prop where
  live : Ev (Live (a+100) (b-100) h)
  even : Ev (∀ p : ESU, p.1 ∈ Icc (a+100) (b-100) → ESU.z p = 0 → EvenJet h p)
  cool : Cool d ε (a+100) (b-100) h
  close (t : Hy ℝ) : Ev (Fits (a+100) (b-100) t) →
    cost (d-1) t (weyl h - weyl g) ≲ ε^2
  turns {t : Hy ℝ} : Ev (Fits (a+200) (b-200) t) →
    (∀ s : Hy ℝ, Ev (Fits (t-50) (t+50) s) → cost d s (Δconn g) ≲ ε^2) →
    cost d t (Δconn h) ≲ ε^2
  thin {t : Hy ℝ} : Ev (Fits (a+200) (b-200) t) →
    Thin d ε (t-50) (t+50) g → cost d t (weyl h) ≺ ε
  untrim {t : Hy ℝ} : Ev (Fits (a+200) (b-200) t) →
    Thin d ε (t-50) (t+50) h → cost d t (weyl g) ≺ ε

class SilkAPI : Prop where
  trim {d : ℕ} (hd : 1000 ≤ d) {ε a b : Hy ℝ} {g : Hy Reel}
      (pos : Ev (0 < (ε : ℝ))) (tiny : ε ≺ 1)
      (wide : Ev ((a : ℝ) + 30000 ≤ b))
      (live : Ev (Live a b g)) (cool : Cool d ε a b g) :
    ∃ h : Hy Reel, Trim d ε a b g h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal
