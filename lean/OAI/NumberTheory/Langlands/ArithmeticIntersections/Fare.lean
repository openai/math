module

public import OAI.NumberTheory.Langlands.Search.Output
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver
public import OAI.NumberTheory.Langlands.RankHomScore

/-!
# Recognition credit for repeated scores
-/

@[expose] public section
set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Probability.Langlands

open Search

variable {I : Type} (d : Setup I)
  {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {X : I → Type} [∀ i, CompleteLattice (X i)] [∀ i, Ranked (X i)] [∀ i, CutOK (X i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
  (H : ∀ w : d.Ω, Score (X w.2) → Score (S w))
  (h : ∀ w, S w → EReal)
  (x : ∀ w : d.Ω, Tray d.g (d.n w.2) (X w.2))
  (u : ∀ i, RankHom L (X i))

/-- Credit criterion on a fixed nonnegative input. -/
structure Fare (f : Score L) : Prop where
  bounded : f.Bounded
  nonneg : 0 ≤ f
  split : ∀ᶠ i in d.U.f, Split ((u i).mapScore f)
  credit (a : ℝ) : 0 ≤ a → ∀ b < callPayoff f.law a / den L,
    ∃ r > b, Credit d H h x a (fun i => (u i).mapScore f) r

end OAI.NumberTheory.Langlands.ArithmeticIntersections
