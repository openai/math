module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book

/-!
# Further genericity in the geometric design

The slope, width and genericity adjustments of `Refiner`, simultaneously
with an additional countable exclusion. We use this stronger version
for achieving a static determinant test for *every* relevant harmonic.
The common translation of the design is a free parameter in the force
equations; the countable exclusion concerns just this parameter and
can be effected after suitable adjustments of the geometry but before
fixing the widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section

class Refined [AlgebraBase] : Prop where
  refine (g : ℝ) (hg : 0 < g) (hs : g ≠ 1) {n : ℕ}
      (p : Pattern n) (ho : Odd n)
      (hr : ∀ i, 0 < p.R i) (hm : ∀ i, 0 < p.m i)
      (hf : p.Force) (i j : Fin n) (hne : i ≠ j)
      (hij : p.Pivots i j)
      (ε : ℝ) (he : 0 < ε)
      (Q : Pattern n → Prop)
      (hq : ∀ r : Pattern n, (∀ i, 0 < r.R i) → (∀ i, 0 < r.m i) →
        Set.Countable {s | ¬ Q (r.shift s)}) :
    ∃ q : Plan n, q.g = g ∧ q.Force ∧
      (∀ k, |q.T k - p.T k| ≤ ε ∧ |q.R k - p.R k| ≤ ε ∧ |q.m k - p.m k| ≤ ε) ∧
      (q.Shape → q.Good ∧ q.Widths ∧ Q q.toPattern)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
