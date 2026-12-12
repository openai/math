module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DeligneSplitting

/-!
# Descending the filtration
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

private lemma r_pow : ∀ᵂ M, ∀ {R : Link}, EntryCorrespondence R → ∀ {z}, R z z →
    ∀ {d}, Standard d → R ☆(z^d) ☆(z^d) := by
  eventually M =>
  intro R r z h d sd
  refine Standard.induction ?_ ?_ sd
  · exact byEnds r.one (by transfer; simp)
  · intro j _ ih; exact byEnds (r.ties ih h) (by transfer; simp [pow_succ])

private lemma mu_step : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {f : HeightScale} {H H' : Hc i} {t},
    ResidueFrame f H H' t → ∀ (z : ★ ℂˣ) (p : ★ ℤ),
    f.red ☆(z.val ^ p) ☆(z.val ^ p) →
    (∀ x : Vc i, ☆(x ∈ H.F (p+1)) → VB f.red x → VB f.red ☆((H.mu z).val *ᵥ x)) →
     ∀ x : Vc i, ☆(x ∈ H.F p) → VB f.red x → VB f.red ☆((H.mu z).val *ᵥ x) := by
  eventually M =>
  intro i _ f H H' t B z p s u x m h
  obtain ⟨a,b,w,⟨b',r⟩,e⟩ := ‡basin_split B ☆(p+1) x h
  obtain ⟨a',v⟩ := u a (by transfer [e]; exact e.1) w
  refine ⟨☆(a' + (z.val ^ p) • b'), byEnds
    (‡v_add f.cable.toStrand v (‡v_smul f.cable s r)) ?_⟩

  transfer [m,e]
  obtain ⟨ha,hb,rfl⟩ := e
  have hp := (Submodule.add_mem_iff_right _ (H.opposed.antiF (by show p ≤ _; omega) ha)).mp m
  rw [mulVec_add,tail_mu H p t hp hb]
  exact ⟨rfl,rfl⟩

lemma mu_descend : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {f : HeightScale} {H H' : Hc i} {t},
    ResidueFrame f H H' t → ∀ {d}, Standard d → ☆(FlagInterpolation.Fits d H.F) →
    ∀ (z : ★ ℂˣ), f.red ☆z.val ☆z.val → f.red ☆(z.val⁻¹) ☆(z.val⁻¹) →
    ∀ x : Vc i, VB f.red x → VB f.red ☆((H.mu z).val *ᵥ x) := by
  eventually M =>
  intro i _ f H H' t B d sd fits z pos neg
  suffices ∀ j, Standard j → ∀ x : Vc i, ☆(x ∈ H.F (d+1-j)) →
      VB f.red x → VB f.red ☆((H.mu z).val *ᵥ x) by
    intro x
    exact this _ ((sd.add standard_one).add sd) x (by
      transfer [fits]
      push_cast
      rw [sub_add_eq_sub_sub,sub_self,zero_sub,fits.lo]; trivial)
  intro j sj
  refine Standard.induction ?_ ?_ sj
  · intro x m _
    exact ⟨☆0, byEnds (‡v_zero f.cable.toStrand) (by
      transfer [fits,m]
      simp [fits.hi] at m
      simp [m])⟩

  · intro j sj ih x m
    refine ‡mu_step B z ☆((d:ℤ)-j) ?_ ?_ x ?_
    · refine byEnds (f.cable.ties (‡r_pow f.cable pos sd) (‡r_pow f.cable neg sj)) ?_
      transfer
      simp [sub_eq_add_neg,zpow_add₀]
    · intro y a
      exact ih y (by
        transfer [a]
        rwa [show (d:ℤ)+1-j = d-j+1 by omega])
    · transfer [m]
      push_cast at m
      rwa [add_sub_add_right_eq_sub] at m

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
