module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Motion
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.HeightScale
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarCorrespondence

/-!
# A ray without Gram poles
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

/-- Gram is everywhere nonsingular; pole movement from a hypothetical
bad height up to a nearby point. -/
lemma no_poles : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {f : HeightScale} {k}, Crisp f k →
    ∀ {P P' : Pc i}, PR f.red P P' → ∀ {A A' : Gc i}, GR f.red A A' →
    ∀ {N : Mc i}, MR f.red N N → ☆(IsNilpotent N) → ∀ d : Marks i,
      (∀ y ∈ f.L, k ≤ y → ☆(P'.Positive (harp d (line N A' y)).fil)) →
      ☆(∀ y, k ≤ y → ∀ j, IsUnit ((harp d (line N A' y)).gram P' j)) := by
  eventually M =>
  intro i _ f k c P P' p A A' h N n nil d pos
  suffices ∀ y, k ≤ y → ∀ j : ★ ℤ, ☆(IsUnit ((harp d (line N A' y)).gram P' j)) by
    transfer [this]; exact this
  intro y hy j
  by_cases b : y ∈ f.L
  · have u := pos _ b hy
    transfer [u]; exact gram_unit u j
  obtain ⟨x,m,g⟩ := c.base
  have u := pos _ m g
  obtain ⟨δ,hδ,v⟩ : ∃ δ : ★ ℝ, 0 < δ ∧
      ☆(∀ z, |z-x| < δ → P'.Positive (harp d (line N A' z)).fil) := by
    transfer [u]
    obtain ⟨δ,hδ,v⟩ := Metric.isOpen_iff.mp open_line x u
    exact ⟨δ,hδ,fun z t => v t⟩
  obtain ⟨z,out,near⟩ := c.nearby m hδ
  obtain ⟨σ,e,fix⟩ := HeightScale.ride b out
  have r := follows_cable σ
  have keep {U V : Mc i} (w : MR f.red U V) : MR (follows σ) V V :=
    fun a b => fix (w a b)
  have s := ‡g_line r (fix f.i_refl) (keep n) nil e
    (A := A') ⟨keep h.val, keep h.back⟩
  have t := ‡follows_unit σ (‡m_gram r (P := P') (keep p.mat) s d j)
  transfer [v,near,t]
  exact t (gram_unit (v z near) j)

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
