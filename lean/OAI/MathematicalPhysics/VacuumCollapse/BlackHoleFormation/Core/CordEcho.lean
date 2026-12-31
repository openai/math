module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reprise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed.RepairClosed

/-!
# Echo horizons

Interface supplementing `Reprise` (the limiting periodic station for
*individual* launches) with horizons. Chosen before probes. We work
with the *auxiliary* E metric; the profile `Passage.h` is exactly
the same one used by repair and downstream gluing.

We provide:

* validity (all times), for the echo horizon and actual one;
* shallow convergence of both, to the base;
* at fixed launch, deep convergence of the actual one to the echo,
  including estimates of the error with an exponentially growing weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
noncomputable section

public section
open SmoothBranching

open Set Filter SmoothBranching.Merger Refrain SmoothBranching.Closed SmoothBranching.ECore
open SmoothBranching.BaseStation (P)
open scoped Topology ContDiff

class Echo where
  h : ℕ → Graph.Horizon

variable [BaseStation] [Stride] [Refrain] [Echo]

structure Echo.Valid [Reprise] (n : ℕ) : Prop where
  basic : (Echo.h n).Basic 4 univ
  null : (Echo.h n).Null (Reprise.ge n) univ
  period : Function.Periodic (Echo.h n).r (T n, 0)

class EchoOK [Reprise] [ECore] : Prop where
  valid : ∀ᶠ n in atTop, Echo.Valid n
  tends {t x} : rad x = 1 →
    TendsCAt 4 shallow
      (fun nk p => (Echo.h nk.1).r (p.1 + nk.2 * P, p.2))
      Γ.r (t, x)

variable [Passage]

structure Echo.Track (n : ℕ) : Prop where
  window {t x} : rad x = 1 →
    TendsCAt 4 atTop
      (fun (k : ℕ) p => (Passage.h n).r (p.1 + -(k * T n), p.2))
      (Echo.h n).r (t, x)
  rate :
    ∃ r > (0 : ℝ), ∀ t x, rad x = 1 →
      TendsCAt 4 atTop
        (fun k : ℕ => Real.exp (r * k) •
          ((fun p : ℝ × V 3 => (Passage.h n).r (p.1 + -(k * T n), p.2)) - (Echo.h n).r))
        0 (t, x)

class TracksEcho [IField] [EField] [ECore] : Prop where
  valid : ∀ᶠ n in atTop,
    (Passage.h n).Basic 4 univ ∧ (Passage.h n).Null (EField.phys n) univ
  tends {t x} : rad x = 1 →
    TendsCAt 4 shallow
      (fun nk p => (Passage.h nk.1).r (p.1 + nk.2 * P, p.2))
      Γ.r (t, x)
  often : ∀ᶠ n in atTop, Echo.Track n

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
