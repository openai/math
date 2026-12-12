module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Extraction
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Individual

/-!
# Assembly for tiles

From the individual estimate (answering a single question),
conclude the result needed for extraction. The proof-search step
is done by other parts of the formalization.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

/-- Inputs on detectors and sectors. -/
structure Preparation : Prop where
  safe {i : FI} (X : AffineSystem i) : X.Good → ∃ c, Safe X c
  sweep {i : FI} (X : AffineSystem i) : X.Good → X.HasTate → ∃ e, MumfordTate.HasDetector X e
  limited : ∀ᵂ M, ∀ (A : InternalSystem), ☆(A.X.Good) → ☆(A.X.HasTate) → LimitedSize A →
    ∃ e : ★ TensorExpr, ☆(MumfordTate.HasDetector A.X e) ∧ Standard ☆(stock e)

variable {R : Predicate} (p : Preparation) (hs : Stable R) (hi : Individual R)
    {T : Tile} (ht : T.Spec)
    {X : AffineSystem (T.ipow 1)} (hg : X.Good) (ha : X.HasTate) (hr : Native R X)
    (hu : ∀ n, Tuned T (reprise T.I X n))

include p hs hi ht hg ha hr hu

private theorem wins :
    ∀ᵂ M, ∀ (r : ★ ℕ), Standard r →
      ∀ (e : ★ TensorExpr), ☆(MumfordTate.HasDetector (reprise T.I X r) e) → Standard ☆(stock e) →
      ∀ (J : ★ FI), Standard ☆(Fintype.card J) →
      ∀ (n m : ★ ℕ), Standard n → ¬ Standard m →
        ☆((Stage.mk T (r+1) (reprise T.I X r) e J n).Wins m) := by

  obtain ⟨c,hc⟩ := p.safe X hg
  let : Nonempty Stage := ⟨⟨T,1,X,.one,T.I,0⟩⟩
  eventually M =>
  intro r hd e he he' J hj n m hn hm
  let s := ☆(Stage.mk T (r+1) (reprise T.I X r) e J n)
  have ad := ‡(admitted_power hs T.I X hg hr) r hd
  have H : ☆(s.Wins m) := by
    refine ‡(Individual.wins hi) s ?_ ☆c (‡(standard_fixed c)) ?_ ?_ ?_ ?_ m hm
    · refine (congrArg (Admitted R) ?_).mp ad
      transfer +zeta; rfl
    · transfer +zeta [he]
      exact ⟨ht,reprise_good T.I hg _,reprise_tate T.I ha _,hu _,hc.power T.I _,he⟩
    · refine (congrArg Standard ?_).mp he'
      transfer +zeta; rfl
    · refine (congrArg Standard ?_).mp hj
      transfer +zeta; rfl
    · refine (congrArg Standard ?_).mp hn
      transfer +zeta; rfl
  transfer +zeta [H]
  exact H

private theorem output :
    ∀ᵂ M, ∀ (n m : ★ ℕ), Standard n → ¬ Standard m →
      ☆(∀ r (J : FI), r ≤ n → Fintype.card J ≤ n → Output T (r+1) J n m) := by
  eventually M =>
  intro n m hn hm
  have h : ∀ (r : ★ ℕ) (J : ★ FI), r ≤ n → ☆(Fintype.card J) ≤ n →
      ☆(Output T (r+1) J n m) := by
    intro r J hd hj
    have ad := ‡(admitted_power hs T.I X hg hr) r (hn.of_le hd)
    let A := ☆(again T.I X r)
    obtain ⟨e,he,he'⟩ := ‡(p.limited) A
      (by transfer +zeta; exact reprise_good T.I hg _)
      (by transfer +zeta; exact reprise_tate T.I ha _) ad.1
    have w := ‡(wins p hs hi ht hg ha hr hu) r (hn.of_le hd)
      e (by transfer +zeta [he]; exact he) he' J (hn.of_le hj) n m hn hm
    transfer [w]
    exact w.output (reprise_good T.I hg _) (hu _)
  transfer [h]
  exact h

private theorem huge (e : TensorExpr) (he : MumfordTate.HasDetector X e) :
    ∀ᵂ M, ∀ (n m : ★ ℕ), Standard n → ¬ Standard m → ☆(Goal T X e n m) := by
  eventually M =>
  intro n m hn hm
  have h := ‡(wins p hs hi ht hg ha hr hu) 0 standard_zero
    ☆e (by transfer; rwa [reprise])
    (by exact (congrArg Standard (by transfer; rfl)).mp (‡(standard_fixed (stock e))))
    ☆Line (by
      refine (congrArg Standard ?_).mp (‡(standard_fixed (Fintype.card Line)))
      transfer; rfl) n m hn hm
  have o := ‡(output p hs hi ht hg ha hr hu) n m hn hm
  transfer [h,o]
  exact goal_of_wins h o

omit hg ha hr hu in
theorem extracts_of_individual (ready : Ready (Native R) T) : Extracts T := by
  obtain ⟨X,hg,ha,hr,hu⟩ := ready
  obtain ⟨e,he⟩ := p.sweep X hg ha
  refine ⟨X,e,hg,ha,hu 0,he,?_⟩
  eventually M =>
  intro n hn
  by_contra bad
  obtain ⟨m,hm⟩ : ∃ m : ★ ℕ, ∀ i : ℕ, (i : ★ ℕ) < m ∧ ¬ ☆(Goal T X e n m) := by
    saturate
    intro s
    let j := s.sup id + 1
    refine ⟨j, fun i hi => ⟨?_, fun h => bad ⟨_, standard_natCast j, h⟩⟩⟩
    exact Nat.cast_lt.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have h : ¬ Standard m := by rintro ⟨i,rfl⟩; exact lt_irrefl _ (hm i).1
  exact (hm 0).2 (‡(huge p hs hi ht hg ha hr hu e he) n m hn h)

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
