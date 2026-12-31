module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck

/-!
# Fitting genuine launch families

Intermediate contracts for the path and knob construction (compare
Part 4 of the ADS cap exit launch theorem; here also covering reversal
in the AD experiments).

The operation splits at a seam just outside the pulse.

* `Melts`: in a ring containing the pulse we can deform the solution
  to erase its fast transverse variation. Only need this on a short
  slab and up to just outside the seam.
* `Tailors`: on the outer portion, perturb and correct. The input
  modification near the seam is smooth and small; we retain a little
  of it, enough to fit to the solution on the inside. We can add the
  desired knob perturbations as part of this operation. When the
  input at the seam is unchanged at an endpoint, we can run the
  solution for considerably longer in the outer region, respecting
  a buffer.

The hypotheses use the same families of compact metrics and
`TendsCAt` continuity as in `Deck`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Filter Years Canvas Align
open scoped ContDiff Real Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

abbrev Loft := V 4 → Mat 4 4
abbrev Batch [Dial] := Control → Loft

def Varies [Dial] (s : Set (V 4)) (z : Batch) : Prop :=
  ∀ q ∈ controlSet, ∀ p ∈ s, TendsCAt ∞ (𝓝[controlSet] q) z (z q) p

variable [Request] [Design]

section
variable [Moment]

/-- Seam radius. -/
def rim : ℝ := r0 + 0.2 * r1

/-- Erasure target region. -/
def bed : Set (V 4) :=
  {p | |p 0 - r0| ≤ 0.01 * r1 ∧
      r0 - 8 * r1 ≤ rad (sp p) ∧ rad (sp p) ≤ rim + 0.05 * r1}

/-- Shortly before and after launch; outer portion. -/
def jacketShort : Set (V 4) :=
  {p | |p 0 - r0| ≤ 0.00001 * r1 ∧
      rim - 0.001 * r1 ≤ rad (sp p) ∧ rad (sp p) ≤ π / 2}

/-- Extra extent, for the last endpoint. -/
def jacketLong : Set (V 4) :=
  {p | |p 0 - r0| ≤ 10 * r0 ∧ 50 * r0 ≤ rad (sp p) ∧ rad (sp p) ≤ π / 2}

end

variable [Scene] [Dial]

def Exterior [Arenas] (g : Hy Loft) : Prop :=
  Ev (g = arena.cap) ∨ Ev (g = arena.seed)

/-- A deformation on the pulse annulus. -/
structure Melt (g : Hy Loft) (z v : Hy Batch) : Prop where
  valid : Ev (∀ q ∈ controlSet, ∀ p ∈ bed, Valid 1 ∞ (v q) p)
  varies : Ev (Varies bed v)
  agree : Ev (∀ q ∈ controlSet, ∀ p ∈ bed,
    q.1 = 1 ∨ rad (sp p) ≤ r0 - 7 * r1 → v q p = z q p)
  price {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ bed) → Con b1 m (v q - g) p
  -- Can erase the pulse. Here `fill` need not appear: take out
  -- the exterior at the annulus.
  erased {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ bed ∧ q.1 ≤ 0.6) →
      AllJetAt b1 m (v q - g) p

class Melts [Arenas] : Prop where
  deform {g : Hy Loft} {z : Hy Batch} :
    Exterior g →
    Ev (Varies sparkSlab z) →
    (∀ q : Hy Control, Ev (q ∈ controlSet) → Spark g arena.fill (z q)) →
    ∃ v : Hy Batch, Melt g z v

/-- Small perturbation, bringing a vacuum solution at the seam. -/
structure Swatch (g : Hy Loft) (e : Hy Batch) : Prop where
  smooth : Ev (∀ q ∈ controlSet, ContDiff ℝ ∞ (e q))
  symm : Ev (∀ q ∈ controlSet, ∀ p, (e q p).IsSymm)
  varies : Ev (Varies Set.univ e)
  support : Ev (∀ q ∈ controlSet, ∀ p, e q p ≠ 0 →
    |p 0 - r0| ≤ 0.008 * r1 ∧ |rad (sp p) - rim| ≤ 0.04 * r1)
  price {q : Hy Control} (p : Hy (V 4)) :
    Ev (q ∈ controlSet) → AllJetAt b1 m (e q) p
  valid : Ev (∀ q ∈ controlSet, ∀ p,
    |p 0 - r0| ≤ 0.002 * r1 → |rad (sp p) - rim| ≤ 0.02 * r1 →
      Valid 1 ∞ (g + e q) p)
  endpoint : Ev (∀ q ∈ controlSet, q.1 = 1 → e q = 0)

variable [Motives]

/-- Outer solution with the perturbation added (to tolerance). -/
structure Jacket (g : Hy Loft) (e w : Hy Batch) : Prop where
  valid : Ev (∀ q ∈ controlSet, ∀ p,
    (p ∈ jacketShort ∨ (q.1 = 1 ∧ p ∈ jacketLong)) →
      Valid 1 ∞ (w q) p ∧ Normalized (w q) p)
  varies : Ev (Varies jacketShort w)
  price {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ (p ∈ jacketShort ∨ (q.1 = 1 ∧ p ∈ jacketLong))) →
      AllJetAt b1 (slack q) (w q - g - light (amp q)) p
  agree : Ev (∀ q ∈ controlSet, ∀ p ∈ jacketShort,
    rad (sp p) ≤ rim + 0.001 * r1 → w q p = (g + e q) p)
  buffer : Ev (∀ q ∈ controlSet, q.1 = 1 → ∀ p ∈ jacketShort ∪ jacketLong,
    amp q = 0 ∨ rad (sp p) ≤ 700 * r0 → w q p = g p)

class Tailors [Arenas] : Prop where
  fit {g : Hy Loft} {e : Hy Batch} :
    Exterior g → Swatch g e → ∃ w : Hy Batch, Jacket g e w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch
