module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.HeightScale
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarCorrespondence

/-!
# Residues of invertible matrices
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

lemma m_reduce : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (f : HeightScale) (A : Mc i) {c},
    f.σ.Bnd c → ☆(‖A‖ ≤ c) → ∃ A', MR f.red A A' := by
  eventually M =>
  intro i _ f A c b h
  refine ‡m_out (fun a d => f.reduce (b.of_le ?_))
  rw [abs_of_nonneg (ComplexAPI.cnorm_nonneg _)]
  transfer [h]
  exact (Matrix.norm_entry_le_entrywise_sup_norm A).trans h

lemma g_reduce : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (f : HeightScale) (A : Gc i) {c},
    f.σ.Bnd c → ☆(both A ≤ c) → ∃ A', GR f.red A A' := by
  eventually M =>
  intro i _ f A c b h
  obtain ⟨U,u⟩ := ‡m_reduce f ☆A.val b (by transfer [h]; exact (le_max_left ..).trans h)
  obtain ⟨V,v⟩ := ‡m_reduce f ☆(A⁻¹.val) b (by transfer [h]; exact (le_max_right ..).trans h)
  have t := ‡m_eq f.cable.toStrand (‡m_mul f.cable u v) (‡m_one f.cable)
  obtain ⟨S,p⟩ : ∃ S : Gc i, ☆(U = S.val ∧ V = S⁻¹.val) := by
    transfer [t]
    have e := t A.mul_inv
    exact ⟨⟨U,V,e,mul_eq_one_symm e⟩,rfl,rfl⟩
  exact ⟨S, byEnds u (by transfer [p]; exact ⟨rfl,p.1⟩),
    byEnds v (by transfer [p]; exact ⟨rfl,p.2⟩)⟩

lemma p_reduce : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (f : HeightScale) (P : Pc i) {c},
    f.σ.Bnd c → ☆(max ‖P.Q‖ ‖P.Q⁻¹‖ ≤ c) → ∃ P', PR f.red P P' := by
  eventually M =>
  intro i _ f P c b h
  obtain ⟨S,s⟩ := ‡g_reduce f ☆P.isUnit.unit b (by transfer [h]; simpa [both] using h)
  have t := ‡m_eq f.cable.toStrand (‡m_adj f.cable s.val) s.val
  obtain ⟨P',p,j⟩ : ∃ P' : Pc i, ☆(S.val = P'.Q) ∧ ☆(P.steps = P'.steps) := by
    transfer [t]
    exact ⟨⟨_,t P.herm,S.isUnit,P.L⟩,rfl,rfl⟩
  exact ⟨P',byEnds s.val (by transfer [p]; exact ⟨rfl,p⟩),j⟩

lemma g_near : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (f : HeightScale) (g : Gc i) {e},
    f.σ.Tiny e → ☆(‖g.val - 1‖ ≤ e ∧ both g ≤ 2) → GR f.red g ☆1 := by
  eventually M =>
  intro i _ f g e t h
  obtain ⟨S,s⟩ := ‡g_reduce f g (f.σ.num 2) (by transfer [h]; exact h.2)
  have u : MR f.red ☆g.val ☆1 := by
    intro a b
    refine f.congr (‡m_one f.cable a b) (t.of_le ?_)
    rw [abs_of_nonneg (ComplexAPI.cnorm_nonneg _)]
    transfer [h]
    exact (Matrix.norm_entry_le_entrywise_sup_norm (g.val - 1)).trans h.1
  have v := ‡m_eq f.cable.toStrand s.val u rfl
  exact byEnds s (by transfer [v]; exact ⟨rfl,Units.ext v⟩)

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
