module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.LogicLadder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.PressImprint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.API

/-!
# Station law at the end of a spur

An interface between the inner cap construction and combining many
high-probability laws along the ladder. For the station and inner cap
data, one may request any minimum aperture and gets an aperture such
that the law holds for **any** compatible subsequent settings.
With high probability, any candidate for the station meeting the
tests admits the dock conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Docket

set_option autoImplicit false

@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Ultra Cyl Render Stat Stat.D Studio Cone.Center
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

class API [Tape] : Prop where
  dock (k : ℕ) :
    ∃ (cost : ℕ → ℕ) (height : ℕ),
      ∀ {W : Hy ℝ} {y : Hy Seed} {n l budget : Hy ℕ},
        Std 1 W → Std 1 y → Std 1 n → Std 1 l → Std 1 budget → Huge 0 ↑l →
        Ev (cost l ≤ n) → Ev (MacroSeed n y) → Ev (Berth n y) →
        ∃ B : Hy ℝ, Std 1 B ∧ Ev (W ≤ B) ∧ Ev (10^6 ≤ B) ∧
          ∀ [Freq] [Later] {t : Tune} {c : Hy Chart} {P : Hy ℕ},
            t.Good → t.ag = Tape.ag → t.δ = Tape.δ → height ≤ t.k →
            Ev (c.B = B) → Ev (c.m ≤ l) → Guard {stationed y} c P →
            ∀ᶠ ω in odds, Ev (∀ z,
              let d := stationed y
              let X := poster N t c d P (@ω _)
              let A := readPrint d X z
              Imprint N t l d P X z → (cdGauge (t.k + 20)).mem (X z) →
              (∃ p, 0 < p ∧ Echo p A ∧ Damping.Damped coreLevel A) →
              Dock budget k A)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Docket
