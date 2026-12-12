module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.AdditiveExtension
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FiltrationFormula
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Exponential

/-!
# Monodromy filtration correspondence
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma s_mw : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R}, EntryCorrespondence R →
    ∀ {d}, Standard d → ∀ {N : Mc i}, MR brass N N → ☆(N^d = 0) →
      ∀ a : ★ ℤ, SR R ☆(mw N a) ☆(mw N a) := by
  eventually M =>
  intro i _ R r d sd N n z a
  obtain ⟨S,s,l⟩ := stream r
  have p (j : ★ ℕ) : MR brass ☆(N^j) ☆(N^j) := by
    rcases le_total j d with h | h
    · exact ‡m_pow brass_cable n (sd.of_le h)
    · refine byEnds (‡m_zero brass_cable.toStrand) ?_
      transfer [z,h]; rw [pow_eq_zero_of_le h z]; exact ⟨rfl,rfl⟩
  have part (j : ★ ℕ) : SR S ☆(stringPart N a j) ☆(stringPart N a j) :=
    byEnds (‡s_inf (‡s_range s (p j)) (‡s_ker s (p ☆((a+j+1).toNat))))
  have run {k} (h : Standard k) : SR S ☆(strings N a k) ☆(strings N a k) := by
    refine Standard.induction ?_ ?_ h
    · exact byEnds (‡s_bot s.toStrand) (by transfer; simp [strings_zero])
    · intro j _ ih
      exact byEnds (‡s_stream s ih (part j)) (by transfer; simp [strings_succ])
  have t : SR S ☆(mw N a) ☆(mw N a) := byEnds (run sd) (by transfer [z]; simp [all_strings z])
  exact fun _ _ v => t (fun j => l (v j))

lemma s_weight : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R}, EntryCorrespondence R →
    ∀ {d}, Standard d → ∀ {p : Dc i} {H : Hc i} {k : ★ ℝ}, ☆(p.Good d H k) →
      ∀ j : ★ ℤ, SR R ☆(H.W j) ☆(H.W j) := by
  eventually M =>
  intro i _ R r d sd p H k h j
  have n := ‡nc_brass sd h
  have nil := ‡nc_nil h
  exact byEnds
    (‡s_mw r sd n (by transfer [nil,h]; exact nil_arrays nil h.rank) ☆(j-p.w))
    (by transfer [h]; simp [h.W])

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
