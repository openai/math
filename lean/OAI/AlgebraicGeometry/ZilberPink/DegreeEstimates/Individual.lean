module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.IndividualInput
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.ProductSystems

/-!
# Individual statement

For bookkeeping we bundle native assumptions on an individual
case with a single resource b. The general nonstandard estimate
we will prove treats such a case at any standard b, with the
availability hypothesis on the instrument.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

structure Stage.Valid (s : Stage) (b : ℕ) : Prop extends s.Proper b where
  stock : stock s.e ≤ b
  size : s.X.Size b
  card : Fintype.card s.J ≤ b
  cost : s.n ≤ b

structure OptimizationInput.Request (v : OptimizationInput) (b : ℕ) : Prop
    extends v.toStage.Valid b, v.Meets

abbrev Stage.staff (s : Stage) := SystemData.mk _ s.X

@[expose] def Individual (R : Predicate) : Prop :=
  ∀ᵂ M, ∀ (v : ★ OptimizationInput) (b : ★ ℕ), Standard b → ☆(v.Request b) → R ☆(v.staff) →
    ∀ m, ¬ Standard m → ☆(v.Answer m)

lemma Individual.wins {R : Predicate} (h : Individual R) :
    ∀ᵂ M, ∀ (s : ★ Stage), Admitted R ☆(s.staff) →
      ∀ c, Standard c → ☆(s.Proper c) →
        Standard ☆(stock s.e) → Standard ☆(Fintype.card s.J) → Standard ☆(s.n) →
        ∀ m, ¬ Standard m → ☆(s.Wins m) := by
  unfold Individual at h
  eventually M =>
  rintro s ⟨⟨d,hd,hsize⟩,hr⟩ c hc hp hst hj hn m hm
  let b := c + d + ☆(stock s.e) + ☆(Fintype.card s.J) + ☆(s.n)
  have hb : Standard b := (((hc.add hd).add hst).add hj).add hn
  have hv : ☆(s.Valid b) := by
    transfer +zeta [hp,hsize]
    exact {
      hp with
      safe := fun j => (hp.safe j).mono (by omega)
      stock := by omega
      size := hsize.mono (by omega)
      card := by omega
      cost := by omega }
  have hall : ∀ (v : ★ OptimizationInput), ☆(v.toStage = s) → ☆(v.Meets) → ☆(v.Answer m) := by
    intro v he hw
    apply ‡h v b hb _ _ m hm
    · transfer [he,hw,hv]
      subst s
      exact ⟨hv,hw⟩
    · refine (congrArg (fun a => R a) ?_).mp hr
      transfer [he]; subst s; rfl
  transfer [hall]
  exact hall

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
