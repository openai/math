module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets

/-!
# Compensating pair over one color
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

structure Seam.Solid (K : OpenNormalSubgroup G) (g : G) (p : Seam G) : Prop where
  nonneg : 0 ≤ p
  compact : HasCompactSupport p
  level : p.Level K
  mono : ∀ z, p z ≠ 0 → g⁻¹ * z.2 ∈ K

def Seam.Short (B : ℝ) (p : Seam G) : Prop :=
  ∃ l u : ℝ, u - l < B ∧ ∀ z, p z ≠ 0 → z.1.toAdd ∈ Set.Icc l u

namespace Packets

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (P : Packets G)

/-- A compact compensating pair, with allowances dominated by mass gain. -/
def Hinge (K : OpenNormalSubgroup G) (g : G) (B : ℝ) : Prop :=
  ∃ a b : Seam G, a.Solid K g ∧ b.Solid K g ∧ a.Short B ∧
    (∃ u v, P.Allows (b-a) u v ∧ u < (a-b).mass ∧ v < (a-b).flip.mass) ∧
    ∃ l r c : ℝ, l < r ∧ 0 < c ∧ ∀ z, z.1.toAdd ∈ Set.Icc l r →
      g⁻¹ * z.2 ∈ K → c ≤ a z ∧ b z = 0

/-- Connected family of compensating pairs for recovery, with
* deficit larger than specified `M`,
* saddle pair locally shared,
* ability to cover any sufficiently short arc in the color.

`a` is the short edge, `b` the actual compensation. These may overlap. But
the smaller arc to be covered can always be required separated from `b`.
-/
structure Swing (K : OpenNormalSubgroup G) (g : G) (B M : ℝ) where
  a : ℝ × ℝ → Seam G
  b : ℝ × ℝ → Seam G
  pos x : (a x).Solid K g
  neg x : (b x).Solid K g
  short x : (a x).Short B
  gain x : ∃ u v, P.Allows (b x - a x) u v ∧
    u + M < (a x - b x).mass ∧ v + M < (a x - b x).flip.mass
  local_gain x : ∃ c d : Seam G, c.Solid K g ∧ c.Short B ∧ 0 ≤ d ∧ HasCompactSupport d ∧
    M < (c-d).mass ∧ ∀ᶠ y in 𝓝 x, c ≤ a y ∧ b y ≤ d
  separate : ∃ x y, (b x).Apart 1 (b y)
  cover : ∃ δ : ℝ, 0 < δ ∧ ∀ p : Seam G, 0 ≤ p → (∀ z, p z ≠ 0 → g⁻¹ * z.2 ∈ K) →
    p.Short δ → ∃ x, p ≤ a x ∧ p.Apart δ (b x)

end Packets

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
