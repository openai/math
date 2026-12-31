module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EarlyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.MeasureRecords
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress

/-!
# Transport interface for calibration

Entry: tests of signal eligibility at the *macro* seam (time zero
in late coordinates). Exit: the same tests at the fold seam
(time zero in chamber coordinates). We carry a two-sided comparison
of costs, using the address chart `addr` from the pulse-entry seam to
the fold. Valid uniformly on a compact interval of experiment
parameters, though all we require geometrically between experiments
is shared early data and a ferry series through the pulse region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration

set_option autoImplicit false
@[expose] public section

open SmoothBranching
open Set Physical Kerr
open SmoothBranching.ADS.Star (Core)

/-- Cost comparison as seen at the fold. -/
structure Rate (S : Scene) (c : Core) (f : V 4 → S.N) (z : V 3)
    (δ M d : ℝ) (target : Set S.N) : Prop where
  subset : target ⊆ S.D \ S.R
  upper : Chamber.Upper c z δ M d (arrivalSet S f target)
  lower : Chamber.Lower c z δ M d (arrivalSet S f target)

def Compare (K q cost : ℝ) (yes : Prop) : Prop :=
  (yes → cost ≤ K * q) ∧ (¬ yes → q ≤ K * cost)

/-- The threshold for depth inside the edge is comparable to
`exp (-d)` + squared angular error (at the pulse-entry seam). -/
structure Priced (S : Scene) (f : V 3 → ℝ) (A : V 3 → V 3) (place : V 4 → S.N)
    (z : V 3) (K d : ℝ) (T : Set S.N) : Prop where
  target : T ⊆ S.D \ S.R
  compare (y : V 4) :
    y 0 = 0 → x y ∈ Ioo 0 wallX →
    let q := f (ang y) - x y
    0 < q → q ≤ 1/4 →
    Compare K q (Real.exp (-d) + dist (A (ang y)) z ^ 2)
      (Accepted S T (place y))

variable {a : Hearth} {beacon : Beacon}

def Transfer {b : Pulse.Ferry} (u : Setup a beacon b)
    (z : V 3) (K δ M : ℝ) : Prop :=
  ∀ {d T},
    Priced u.scene b.f b.addr u.foot.ff z K d T →
    Rate u.scene a.c u.seat.panel (a.b.addr a.f.G z) δ M d T

class MidAPI : Prop where
  uniform {I J : Set ℝ} (hI : IsCompact I) (hJ : I ⊆ J)
    {F : ℝ → Pulse.Ferry} (s : Pulse.Ferry.Series J F)
    {a : Hearth} {beacon : Beacon} {u : ∀ x, Setup a beacon (F x)}
    (ready : ∀ x ∈ I, ∃ f m, (u x).Ready f m)
    {z} (hz : rad z = 1) (K : ℝ) :
    ∃ δ > 0, ∃ M > 0, ∀ x ∈ I, Transfer (u x) z K δ M

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration
