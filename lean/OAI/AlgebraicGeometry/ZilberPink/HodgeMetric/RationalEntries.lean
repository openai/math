module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Correspondence
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Standard

/-!
# Rational-entry correspondence
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

section
variable [M : World] [Arith M]

@[expose] def brass : Link :=
  fun z w => ∃ q : ℚ, (q : ★ ℂ) = z ∧ (q : ★ ℂ) = w

lemma brass_cable : EntryCorrespondence brass where
  zero := ⟨0,Rat.cast_zero,Rat.cast_zero⟩
  add := by
    rintro _ _ _ _ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    exact ⟨p+q,Rat.cast_add ..,Rat.cast_add ..⟩
  func := by rintro _ _ _ ⟨_,rfl,rfl⟩ ⟨_,e,rfl⟩; exact e.symm
  rat q := ⟨q,rfl,rfl⟩
  conj := by rintro _ _ ⟨q,rfl,rfl⟩; exact ⟨q,by simp,by simp⟩
  ties := by
    rintro _ _ _ _ ⟨p,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    exact ⟨p*q,Rat.cast_mul ..,Rat.cast_mul ..⟩

omit [Arith M] in
lemma brass_out {i : Ix} {A B : Mc i} (h : MR brass A B) {R} (r : EntryCorrespondence R) : MR R A B :=
  fun a b => by
    obtain ⟨q,e,g⟩ := h a b
    rw [← e,← g]; exact r.rat q

abbrev Dc (i : Ix) := ★ (NearOrbitData (n := i))

end

abbrev Hc [World] (i : Ix) := ★ (Groups.MHS i)

open FlagGeneration.GrowthBounds

lemma K_std : ∀ᵂ M, ∀ {i : Ix} {m}, Standard m →
    ∀ {p : Dc i} {H : Hc i} {k : ★ ℝ}, ☆(p.Good m H k) → Standard ☆p.K := by
  eventually M =>
  intro i m sm p H k h
  exact sm.of_le (by transfer [h]; exact h.cost)

lemma nc_brass : ∀ᵂ M, ∀ {i : Ix} {m}, Standard m →
    ∀ {p : Dc i} {H : Hc i} {k : ★ ℝ}, ☆(p.Good m H k) →
      MR brass ☆p.nc ☆p.nc := by
  eventually M =>
  intro i m sm p H k h a b
  obtain ⟨q,e⟩ := ‡HeightBound.standard_rat (‡K_std sm h) (x := ☆(p.N a b))
    (by transfer [h]; exact h.light _ _)
  refine byEnds (brass_cable.rat q) ?_
  rw [← map_ratCast (algebraMap (★ ℚ) (★ ℂ)), ← coeQC, e]
  transfer; simp [NearOrbitData.nc]

lemma nc_nil : ∀ᵂ M, ∀ {i : Ix} {m : ★ ℕ} {p : Dc i} {H : Hc i} {k : ★ ℝ},
    ☆(p.Good m H k) → ☆(IsNilpotent p.nc) := by
  eventually M =>
  transfer
  intro i m p H k h
  exact h.nil.map (algebraMap ℚ ℂ).mapMatrix

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
