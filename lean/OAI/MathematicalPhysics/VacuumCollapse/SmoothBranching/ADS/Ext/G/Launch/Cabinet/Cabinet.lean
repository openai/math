module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Rotor

/-!
# Cleaning lower jets at the wall

Reflecting proof (ADS G end). The radial slot gauge through order
five suffices for the rotor construction, once lower jets are
correct. Here we isolate the implication from the approximate
vacuum equation to approximate correctness of lower jets.
We subtract their errors preserving the radial condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Cabinet

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Drums
open scoped Matrix

section
variable [Zoom]

def edgePoint (x : KV 4) : KV 4 :=
  x + z x • dr x

def trace (d : Drum K) (g : Cloth) (j : ℕ) (x : KV 4) : Sq 4 K :=
  (j.factorial : K)⁻¹ • inward d g j (edgePoint x)

def peel (d : Drum K) (g : Cloth) (n : ℕ) : Cloth :=
  fun x => g x - ∑ j ∈ Finset.range n, z x ^ j • trace d g j x

/-- Correct through second order. -/
abbrev shave (d : Drum K) (g : Cloth) : Cloth := peel d g 3

/-- Working conditions through a wall disc. -/
structure Base (d : Drum K) (g : Cloth) (r : ℝ) (x : KV 4) : Prop where
  framed : d.Framed
  width : 0 ≤ r
  depth : High r (z x)
  hol : Hol g (disc r x)
  symm {y} : y ∈ disc r x → (g y).IsSymm
  price {y} : y ∈ disc r x → Price 0 (g y)
  radial {y} (hy : y ∈ disc r x) : z y = 0 →
    ∀ j < 6, inward d g j y *ᵥ dr y = 0

structure Clean (d : Drum K) (g : Cloth) (p r : ℝ) (x : KV 4) : Prop where
  wall {y} : y ∈ disc r x → z y = 0 → Price p (g y - d.blank y)
  ein {y} : y ∈ disc r x → Price p (WAction.B omega g y)

end

/-- Wall cleaning on discs. -/
class Theory : Prop where
  paid [Zoom] {d g p r x} : Base d g r x → Clean d g p r x → 100*r < p →
    Canvas d (shave d g) r x ∧ FG5 d (shave d g) r x ∧
      (z x = 0 → cubic d (shave d g) x = cubic d g x) ∧
      Price (p - 100*r) (shave d g x - g x) ∧ Price (p - 100*r) (WAction.B omega (shave d g) x)
  vacuum [Zoom] {d g r x} : Base d g r x →
    (∀ y ∈ disc r x, z y = 0 → g y = d.blank y) →
    (∀ y ∈ disc r x, WAction.B omega g y = 0) →
    Canvas d g r x ∧ FG5 d g r x
  radial [Zoom] {d : Drum K} {g : Cloth} {r x} :
    d.Framed → 0 ≤ r → High r (z x) → Hol g (disc r x) →
    (∀ y ∈ disc r x, (g y - d.blank y) *ᵥ dr y = 0) →
    ∀ j, inward d g j x *ᵥ dr x = 0
  lifts [Zoom] {d g r} {U : Set (KV 4)} :
    (∀ x ∈ U, Base d g r x) → (∀ x ∈ U, disc r x ⊆ U) → LiftsOn g U →
    LiftsOn (shave d g) U

  rigid [Zoom] (R : Rigid) {d : Drum K} {g g' : Cloth} {r x} :
    d.Framed → 0 ≤ r → High r (z x) →
    Hol g (disc r x) → Hol g' (disc r (R.φ x)) →
    (∀ y ∈ disc r x, g y = R.cloth (g' (R.φ y))) →
    cubic d g x = R.cloth (cubic d g' (R.φ x)) ∧
      shave d g x = R.cloth (shave d g' (R.φ x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Cabinet
