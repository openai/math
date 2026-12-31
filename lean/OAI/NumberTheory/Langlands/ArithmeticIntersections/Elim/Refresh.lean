module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Reach
public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.DegreeAlgebra

/-!
# Refreshing

Given a finite bonus on a bundle, we may go to a limit arithmetic in which
on this generic object we have a bundle realizing the tilt. We need *exact*
profit and estimates on all old cuts (also after tensoring).

Here we specify this property of a zone, as `Zone.Refresh`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

variable {O : Arith}

namespace Hub

/-- Data realizing a tilt in a limit. -/
structure Fresh {ι : Type} (U : UFrame ι)
    (h : Hub O) (P : h.R.Bundle) (J : CutTilt P.Cut)
    (k : Hub O) (Q : k.R.Bundle) where
  L : PlateLimit U (fun _ => h) (fun _ => P.gen) k Q.gen
  /-- Lifting cuts at the bare object. -/
  bare : P.Cut → Q.Cut
  /-- Lifting plate cuts. -/
  lift {A : O.B} : h.Cut P.gen A → k.Cut Q.gen A
  pass {A : O.B} (p : h.Cut P.gen A) :
    L.rel (fun _ => p) (lift p)
  cyl_bare (A : O.B) (u : P.Cut) :
    lift (A := A) ((tRight (h.F A)).sub u) = (tRight (k.F A)).sub (bare u)
  bare_top : bare ⊤ = ⊤
  bare_bot : bare ⊥ = ⊥
  rank (u : P.Cut) : rk (bare u) = rk u
  profit : Q.degree.profit = (P.degree + J.degree).profit
  d_bare (u : P.Cut) : P.d u + ↑(J.bonus u) ≤ Q.d (bare u)
  d_lift {A : O.B} (p : h.Cut P.gen A) :
    (h.obj P A).d p + ↑((J.refMap (tRight (h.F A)).sub).bonus p) ≤
      (k.obj Q A).d (lift p)

end Hub

/-- Refresh property in a zone. -/
def Zone.Refresh (Z : Zone O) : Prop :=
  ∀ (h : Hub O), Z h → ∀ (P : h.R.Bundle) (J : CutTilt P.Cut), J.Uses P.Rational →
    ∃ (ι : Type) (U : UFrame ι), U.CI ∧
      ∃ k : Hub O, Z k ∧ ∃ Q : k.R.Bundle, Nonempty (Hub.Fresh U h P J k Q)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
