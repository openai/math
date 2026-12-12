module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Correspondence
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp

/-!
# Nilpotent exponential

Cf. Availability.ClockSpin gives also cost via finite sum; same strategy.
Here we synchronize exact equations.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

private def term {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (d : ℕ) :=
  ∑ j ∈ Finset.range d, (j.factorial : ℂ)⁻¹ • A ^ j

lemma m_pow : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {A B : Mc i}, MR R A B → ∀ {d : ★ ℕ}, Standard d → MR R ☆(A^d) ☆(B^d) := by
  eventually M =>
  intro i _ R r A B h d sd
  refine Standard.induction ?_ ?_ sd
  · exact byEnds (‡m_one r) (by transfer; simp)
  · rintro _ _ ih; exact byEnds (‡m_mul r ih h) (by transfer; simp [pow_succ])

private lemma factor : ∀ᵂ M, ∀ {R : Link}, EntryCorrespondence R →
    ∀ {d : ★ ℕ}, Standard d →
      R ☆((d.factorial : ℂ)⁻¹) ☆((d.factorial : ℂ)⁻¹) := by
  eventually M =>
  intro R r d sd
  obtain ⟨j,hj⟩ : Standard ☆(d.factorial) := by
    have one : Standard 1 := ⟨1, Nat.cast_one⟩
    refine Standard.induction ?_ ?_ sd
    · convert one using 1; transfer; rfl
    · intro x sx ih
      convert (sx.add one).mul ih using 1
      transfer; rw [Nat.factorial_succ]
  refine byEnds (r.rat ((j:ℚ)⁻¹)) ?_
  rw [Rat.cast_inv,Rat.cast_natCast]
  transfer [hj]
  simp [← hj]

private lemma finite_sum : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {A B : Mc i}, MR R A B →
    ∀ {d : ★ ℕ}, Standard d → MR R ☆(term A d) ☆(term B d) := by
  eventually M =>
  intro i _ R r A B h d sd
  refine Standard.induction ?_ ?_ sd
  · exact byEnds (‡m_zero r.toStrand) (by transfer; simp [term])
  · intro j sj ih
    refine byEnds (‡m_add r.toStrand ih
      (‡m_smul r (‡factor r sj) (‡m_pow r h sj))) ?_
    transfer; simp [term,Finset.sum_range_succ]

theorem m_exp : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {A B : Mc i}, MR R A B → ☆(IsNilpotent A) → ☆(IsNilpotent B) →
      MR R ☆(NormedSpace.exp A) ☆(NormedSpace.exp B) := by
  eventually M =>
  intro i fin R r A B h n p
  have := ‡indexWorld
  refine byEnds (‡finite_sum r h ((Ix.finite_iff i).mp fin)) ?_
  transfer [n,p]
  exact ⟨(Grid.exp_of_pow_zero ℂ (Groups.isNilpotent_iff_pow_card.mp n)).symm,
    (Grid.exp_of_pow_zero ℂ (Groups.isNilpotent_iff_pow_card.mp p)).symm⟩

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
