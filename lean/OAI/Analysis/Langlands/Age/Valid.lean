module

public import OAI.Analysis.Langlands.Age.Laws

/-!
# Additional fixed-level API: localization and recovery
-/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace

open MeasureTheory Filter Set Multiplicative
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (G) in
/-- Local density for ages. -/
structure Rich : Prop where
  approx (f : Age G) (hf : 0 ≤ f) (l : TimeGroup G → ℝ) (hl : Integrable l (kappa G))
    (hb : ∀ᵐ z ∂kappa G, l z ∈ Icc 0 (f z)) (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Icc 0 f, (∫ z, (1 + u z) * |l z - t z| ∂kappa G) < ε
  bump (z : TimeGroup G) (s : Set (TimeGroup G)) (hs : s ∈ 𝓝 z) :
    ∃ f : Age G, f.Compact ∧ Continuous (⇑f) ∧ 0 ≤ f ∧ 0 < f z ∧
      ∀ y, y ∉ s → f y = 0

namespace Score

variable (M : Score G)

/-- Laws including localization. `relative` is the analytic input for
`sw:X4:spectral`, modified: recover pairing for kernels. -/
structure Valid : Prop extends Sound M where
  rich : Rich G
  relative (w : M.Space) (f : Age G) (hf : 0 ≤ f)
    (l : TimeGroup G → ℝ) (hl : Integrable l (kappa G))
    (hb : ∀ᵐ z ∂kappa G, l z ∈ Icc 0 (f z))
    (C R δ : ℝ) (hδ : 0 < δ)
    (near : ∀ a, R < a → ∀ g : Age G, 0 ≤ g → g.InPitch (Ioc a (a+δ)) →
      ∃ D : ℝ, ∀ t ∈ Icc 0 f,
        |⟪w - M.vec t, M.vec g⟫| ≤ C * H g + D * ∫ z, |l z - t z| ∂kappa G)
    (g : Age G) (hc : g.Compact) (ht : M.Test g) :
    ⟪w, M.vec g⟫ = ∫ z, rt z * l z * M.K g z ∂kappa G
  axis_H (w : M.Space) (C : ℝ)
    (h : ∀ g : Age G, 0 ≤ g → g.Compact → |⟪w, M.vec g⟫| ≤ C * H g) : w = 0
  axis_V (w : M.Space) (C : ℝ)
    (h : ∀ g : Age G, 0 ≤ g → g.Compact → |⟪w, M.vec g⟫| ≤ C * V g) : w = 0

end Score
end OAI.Analysis.Langlands.Age
