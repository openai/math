module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Root
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.AlgebraicLoad
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Eliminate
import all OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.GapTransfer
import all OAI.NumberTheory.Transcendence.Arith.AlgHeight.RootBounds
import all OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonSheetHeight

/-!
# Algebraic cost of root solutions

Adapted from Arith.AlgHeight.RootBounds.
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith Elim MvPolynomial

variable {ι : Type} {d e h g : ℝ}

theorem Root.holds [Fintype ι] (r : Root ι) {x} (hx : x ∈ r.base) (i : ι) :
    Holds (x ∘ r.idx) (r.e.P i) (x i) :=
  PeriodBounds.ReturnBounds.Heights.Shelf.holds_of_good hx.good (hx.value i)

lemma Load.root_cost [Finite ι] {x : ι → ℂ} (hx : Load x e g)
    {p : MvPolynomial (Option ι) ℤ}
    (hh : 0 ≤ h) (hp : IntMvSize d h p)
    {y : ℂ} (hy : Holds x p y) :
    Cost (e*d) (1+(Nat.card ι*d+(h+d*g))) y := by
  obtain ⟨u,rfl,-,he,hg⟩ := hx.qbarLift
  have hd := (Nat.cast_nonneg _).trans hp.deg
  obtain ⟨halg, hd', hh'⟩ := specialized_coefficient_bounds u hd hh hp
  obtain ⟨h1,h2,h3⟩ := root_bounds hy.1 halg hy.2
  refine ⟨h1.isIntegral, (Nat.cast_le.mpr h2).trans ?_, h3.trans ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul ((Nat.cast_le.mpr hd').trans he)
      ((Nat.cast_le.mpr (natDegree_atTuple ..)).trans hp.deg)
      (Nat.cast_nonneg _) hx.nonneg
  · exact add_le_add Dioph.log2_le (hh'.trans
      (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg hd))))

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
