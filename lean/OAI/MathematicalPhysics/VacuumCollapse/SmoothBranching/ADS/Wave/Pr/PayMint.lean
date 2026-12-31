module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayDraw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreePair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Boat.Admit

/-!
# The payment solve

Reflecting proof, ADS iprice.

Random access to the station solve at the rounded solution with
speed locked. We may introduce a *divided* load satisfying the
divided Ward conditions. The solve can be to doubled precision in
the load size rather than exact.

We record how the dial family is made. In particular we have the
divided packet data even at dormant satellite settings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Screen Lab Echo

variable [Request] [Design] [Block] [Loom] [OptNorm] [SecNorm]
  [Beacon] [Tidy] [Portal] [Draw] [Dress]

def drawHelm (χ : Signal) : Helm :=
  Helm.play Beacon.pilot Draw.marks χ

/-- Station data underlying the dial family. -/
structure Coin (plate : Tray) (v : Boat) : Prop where
  fits (i p) : 1 + 3 * a₁ / 5 ≤ p → ((plate i).Fits p ↔ Dress.width i ≤ p)
  nonneg : 0 ≤ Dress.z₀
  price : Price 0 Dress.z₀
  present (i) : v.grid.u i ≠ 0
  plain : Bank.Plain v.x
  plan (p) : Draw.plan p = v.grid.plan (plate.trim p) false p (Strip.base v.grid)
  speed : Dress.speed = v.actual
  target (z) : Draw.target z = (v.inflate z).target
  stock : ∃ χ, (drawHelm χ).effective = Draw.χ ∧
    ∀ z p, Vol z → DialTier p z →
      (v.inflate z).Admit (drawHelm χ) (plate.trim p) false p

/-- We can pay the divided load. This may activate new satellites,
and uses the extended mode. -/
structure Award (plate : Tray) (v : Boat) (T : ℝ) (b : Bank) (z : Dial) : Prop where
  lifts : Lifts z
  price : Price (T / 2 - s 844) (z - Dress.z₀)
  twist : ∃ φ : Phase, ∀ t : K,
    Twist φ (Dress.z₀ + t • (z - Dress.z₀)) (Dress.z₀ - t • (z - Dress.z₀))
  stock : ∃ (χ : Signal) (w : Boat),
    w.Admit (drawHelm χ) plate true (1 + a₁) ∧
    w.actual = Dress.speed ∧
    w.Near (v.inflate z) (T - s 844) ∧
    Price (T - s 844) ((drawHelm χ).effective - Draw.χ) ∧
    Price (2 * T - s 844) (w.G (drawHelm χ) + Bank.inflate z b)

class Mint : Prop where
  claim : ∃ (plate : Tray) (v : Boat), Coin plate v ∧
    ∀ T : ℝ, 2 * (s 930 : ℝ) ≤ T →
      ∀ b : Bank, Bank.Fits plate true (1 + 3 * a₁ / 5) b → Price (T - s 843) b →
        Bank.Covers v.grid v.actual.Ω (Dress.z₀ ^ 2) b v.x →
          ∃ z, Award plate v T b z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
