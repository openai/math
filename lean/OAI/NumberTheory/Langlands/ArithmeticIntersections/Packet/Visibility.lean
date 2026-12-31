module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.MPZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomIndex

/-!
# Visibility via cell costs (geometric input API)

A density-point style lemma for comparing two monotone potentials on profiles.
Informally, relative to a zoom z, a source potential w lives where a target gap g
vanishes. Use tiny bands there. After starting from an ancestor H on the target
side, we may vary the source profile Y over the corresponding interval.
Mixed variation Δw × Δg is bounded above by variation of an auxiliary potential
p (converging to 0 pointwise), plus the access error c |C|, plus a mass deficit
× |C|. Contradiction to growing together, by sweeping a fixed subinterval.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Topology
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- A monotone potential normalized at zero, with unit (mass) Lipschitz bound. -/
structure Potential (g : Profile G → ℝ) : Prop where
  zero : g 0 = 0
  mono : Monotone g
  lip {Y Z} (le : Y ≤ Z) : g Z - g Y ≤ Z.mass - Y.mass

/-- Band edge test hypothesis of `Visibility`. -/
def Edge (z : TimeGroup G) (X : Profile G) (w g : Profile G → ℝ) : Prop :=
  ∀ H : Profile G, H ≤ X.zoom z →
  ∀ b : ZIdx → Strip G, Tendsto b thinU.f (thin z) → (∀ i, (b i).mass = zMass i) →
  ∃ (c : ZIdx → ℝ) (p : ZIdx → Profile G → ℝ),
    Tendsto (fun i => c i / zMass i) thinU.f (𝓝 0) ∧
    (∀ Y : Profile G, H.zoom z⁻¹ ≤ Y → Y ≤ X →
      Tendsto (fun i => p i Y / zMass i) thinU.f (𝓝 0)) ∧
    (∀ᶠ i in thinU.f, ∀ Y C : Profile G, H.zoom z⁻¹ ≤ Y → Y + C ≤ X →
      ∀ s t : Strip G, Test (b i).profile s t → C ≤ s.profile → t.mass ≤ zMass i →
      (w (Y+C) - w Y) * (g (H+t.profile) - g H) ≤
        (p i (Y+C) - p i Y) + (c i + (zMass i - t.mass)) * C.mass)

class Visibility : Prop where
  zero {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G]
    {z : TimeGroup G} {X : Profile G} {w g : Profile G → ℝ}
    (hw : Potential w) (hg : Potential g)
    (hX : ∀ Y, Y ≤ X → Y.mass < X.mass → w Y < w X)
    (e : Edge z X w g) :
    g (X.zoom z) = 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
