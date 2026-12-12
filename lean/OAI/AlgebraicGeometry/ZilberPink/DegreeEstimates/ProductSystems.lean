module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Predicate
import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.TilePowers

/-!
# Reprise in Nonstandard
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

@[expose] def Admitted (R : Predicate) [M : World] [Arith M] (A : InternalSystem) :=
  LimitedSize A ∧ R A

@[expose] def again (i : FI) (X : AffineSystem (keys i 1)) (n : ℕ) : SystemData :=
  ⟨keys i (n+1), reprise i X n⟩

variable {R : Predicate}

theorem admitted_power (h : Stable R) (i : FI) (X : AffineSystem (keys i 1))
    (hg : X.Good) (hr : Native R X) :
    ∀ᵂ M, ∀ (n : ★ ℕ), Standard n → Admitted R ☆(again i X n) := by
  let b : SystemData := ⟨_,X⟩
  unfold Stable at h
  change ∀ᵂ M, R ☆b at hr
  let : Nonempty FI := ⟨.of Unit⟩
  eventually M =>
  have base : Admitted R ☆b := ⟨‡(limitedSize_fixed b hg), ‡hr⟩
  intro n hn
  refine Standard.induction ?_ ?_ hn
  · exact (congrArg (Admitted R) (by transfer; rfl)).mp base
  intro n _ ih
  let a := ☆(again i X n)
  have ha : ☆(a.X.Good) := by transfer +zeta; exact reprise_good i hg n
  let k := ☆(keys i (n+1+1))
  obtain ⟨z,hz⟩ : ∃ z : Glue a ☆b k, ☆(a.pair b k z = again i X (n+1)) := by
    transfer +zeta
    exact ⟨unzip i (n+1) 1,rfl⟩

  have u := ‡h a ☆b k z ha (by transfer; exact hg) ih.1 base.1 ih.2 base.2
  have t := ‡limitedSize_pair (A := a) (B := ☆b) ih.1 base.1 k z
  refine (congrArg (Admitted R) ?_).mp ⟨t,u⟩
  transfer [hz]
  exact hz

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
