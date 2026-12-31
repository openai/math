module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Division by powers of the defining function

Over K, identify `FG.strip` with iterations of `kPeel`. This upgrades
local smoothness to quantitative width and liftability.
Use for scalars (real or complex), then componentwise.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

local macro "∀scalar " E:ident ", " t:term : term =>
  `(∀ [Zoom] {$E : Type} [Field $E] [Algebra K $E] [Algebra ℚ $E]
    [Prices $E] [Arcs $E] [Cart $E] [Cal.Laws K $E] [Cal.Factor K $E], $t)

class KStripTheory : Prop where
  strip_iterate : ∀scalar E, ∀ {f : (Fin 4 → K) → E} {n},
    (∀ x, kZ x = 0 → Cal.nice f x) →
    (∀ t (w : KS2), FG.Vanish n f t w.1) →
    FG.strip n f = kPeel^[n] f
  peel_wall : ∀scalar E, ∀ {f : (Fin 4 → K) → E} {n},
    (∀ x, kZ x = 0 → Cal.nice f x) →
    (∀ t (w : KS2), FG.Vanish n f t w.1) →
    ∀ j < n, ∀ x, kZ x = 0 → kPeel^[j] f x = 0
  regularZ_strip : ∀scalar E, ∀ {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
      [Reps E R] [RepsCart E R] {f : (Fin 4 → K) → E} {p n},
    0 ≤ p → RegularZ p f kTube → (∀ t (w : KS2), FG.Vanish n f t w.1) →
    RegularZ p (FG.strip n f) kTube
  price_strip : ∀scalar E, ∀ {f : (Fin 4 → K) → E} {p q n},
    0 ≤ p → (∀ x ∈ kTube, Hol f (disc p x)) →
    (∀ t (w : KS2), FG.Vanish n f t w.1) → (∀ x ∈ kTube, Price q (f x)) →
    ∀ x ∈ kTube, Price (q - n*p) (FG.strip n f x)

export KStripTheory (strip_iterate peel_wall regularZ_strip price_strip)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
