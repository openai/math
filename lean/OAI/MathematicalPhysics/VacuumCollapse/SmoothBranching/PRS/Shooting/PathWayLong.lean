module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooting.PathWaySpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathFlightSign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound

/-!
# Longer shots

Uniform exponential costs for long sending segments, near the fixed
stations. For use by Signal.

We also include an extension of short estimates in `Way.Spot`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooting

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Stab.Port Stab.Laser.Ray Bichar Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Sky along the shot (home outward). -/
def outward (g : Met) (a : Node) (z : Label × ℝ) : Sky :=
  Sky.atTime g (a.spot g z.1) z.2

def sender (g : Met) (a : Node) (z : Label × ℝ) :=
  Signal.send g (a.stamp g z.1.1) (outward g a z)

/-- Property of an exponential rate at given jet order. -/
def High (j : ℕ) (C : ℝ) : Prop :=
  0 < C ∧
  ∀ {b : Bool} {p m k : ℕ} {g : Cyl.Fabric} {g' : Hy Cyl.Fabric} {a : Node} {a' : Hy Node}
    {l : Hy Label} {t : Hy ℝ}, j + 5 ≤ m → Course k p g → Cyl.IsCd m g →
    Flight.Drift m p g' g → Ev (Cyl.IsCd ∞ g') → Flight.SafeNode g b a →
    Near (𝓝 a) a' → Near (𝓝 0) l → Near atTop t →
    jnorm j (outward (gout b g') a') (l, t) ≲ Real.exp (C * t) ∧
    jnorm j (sender (gout b g') a') (l, t) ≲ Real.exp (C * t)

class LongAPI : Prop where
  high (j : ℕ) : ∃ C, High j C

  /-- Short-range convergence with neighborhood hypotheses. -/
  spot_near {g : Met} {a : Node} (hv : a.Valid g)
      {g' : Hy Met} {a' : Hy Node} (ha : Near (𝓝 a) a')
      {m : ℕ} (hm : 2 ≤ m)
      (hg : ∀ᶠ x in 𝓝 a.event, TendsCAt m uf (@g') g x)
      (hs : ∀ᶠ x in 𝓝 a.event, Sliced (g x)) :
      ∀ᶠ l in 𝓝 (0 : Label), TendsCAt m uf (fun _ => a'.spot g') (a.spot g) l

  live_near {g : Met} {a : Node} : Regular g a.event → a.Valid g →
    ∀ᶠ l in 𝓝 (0 : Label), Live g a l

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooting
