module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Split

-- internal

/-!
# ELaunch
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch

set_option autoImplicit false

open Run

/-- Launch onto seam atoms from a localized source.

Hypotheses in `Source` include safety, equality to the host operator on
a patch, and low coupling bounds. We assume the seam `Book` works for
the requested cap (or larger). The result gives `Launched`: a short
solution up to seam handoffs and low residual, amplitude estimates, and
an incidence lemma (each coefficient tested back to the source via a
geometric optics wave). One internal solver for all source centers and
inputs.
-/
theorem launch : Usually (
    ∀ (R : Region) (k : Shape) (c : Clock), c.Good R →
    ∀ (C : ℋ (Coupler k)) (B : ℋ (Book R k)) (n : ℕ) (x b g Xcap : ℝ),
      2 * R.base ≤ x → x ≤ Xcap → 0 < g → g ≤ x →
      Book.Works c C Xcap B →
    ∃ L : ℋ (X 4 → k.Field → Output R k),
        ∀ (y : ℋ (X 4)) (f : ℋ k.Field), Source c R C n x b y f →
          Launched c C n x b g B y f (L y f)
    ) := /-impl-/ by
  apply Filter.Eventually.of_forall
  intro _ R k c hc C B n x b g Xcap hx hx' hg hxg w
  exact deliver hc hx hx' hg hxg w

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch
