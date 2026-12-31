module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceMarket

/-!
# Signal threshold in chamber E

Chamber-side estimate of VI §IG3 for both peak measurements. Pertains to the
auxiliary metric on the strict pre-side. We isolate this step as it must be
sharp: a fixed error per seam in the logarithmic clearance would be much too
large.

Fix a core and a contact label `z`. Assume `Market` (including precompact
slab geometry) and `Premium` (step costs large compared with angular
expansion, near this label).

We ask if there can be a signal coming through E, from time `≤ seam c n` to
an acceptable endpoint on section zero. The endpoint test may be arbitrary:
we just need bounds as in §IG2 in a collar, with threshold of order
`exp (-d)`. Then, uniformly over a class of such tests, the threshold
for this transmission question is

  `d = bill c z n + O(1)`

(Yes above, No below). One-sided endpoint bounds suffice for the
corresponding one-sided answers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set
open SmoothBranching.ADS.Star (Core)

def pre (c : Core) : Set (V 4) :=
  {p ∈ Graph.chamber (Iic 0) | c.h.gap p < 0}

/-- Some signal succeeds from at least `n` seams back, with target `A`. -/
def reach (c : Core) (A : Set (V 4)) (n : ℕ) : Prop :=
  ∃ p q : V 4, p 0 ≤ seam c n ∧ (Lor.ofSlice c.ge).Causal (pre c) p q ∧ q 0 = 0 ∧ q ∈ A

/-- Upper bound on acceptance: requires clearance proportional to squared
angular error plus `exp(-d)`. -/
def Upper (c : Core) (z : V 3) (δ M d : ℝ) (A : Set (V 4)) : Prop :=
  ∀ p ∈ pre c, p 0 = 0 → -c.h.gap p ≤ δ → p ∈ A →
    Real.exp (-d) + dist (angle (sp p)) z ^ 2 ≤ M * -c.h.gap p

/-- Lower bound on acceptance along the chosen angle. -/
def Lower (c : Core) (z : V 3) (δ M d : ℝ) (A : Set (V 4)) : Prop :=
  ∀ p ∈ pre c, p 0 = 0 → -c.h.gap p ≤ δ → angle (sp p) = z →
    M * Real.exp (-d) < -c.h.gap p → p ∈ A

class API : Prop where
  compare {ρ : ℝ} {c : Core} {z : V 3} (m : Market ρ c) (prem : Premium c z)
      {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ d A,
      (Upper c z δ M d A → reach c A n → bill c z n ≤ d + C) ∧
      (Lower c z δ M d A → bill c z n + C ≤ d → reach c A n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber
