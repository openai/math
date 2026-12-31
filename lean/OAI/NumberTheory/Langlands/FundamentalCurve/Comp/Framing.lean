module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Picks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches

/-!
# Framing for toric return

The sector assignment from a local frame (towards the theorem
`fc:component:return:return`). Our criterion uses *only one*
tape width, and only the neutral summands and short-window
labeled-slot incidence property of the ms local frame at that
width. Expressed dually, on the orientation of the main tower
(the return axes themselves still live in the emitter orientation).

Use throughout for finite level only.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Tower

variable {E B : Base} {T : Tower B} {r : Nat.Primes}

/-- Primes in use splitting in the finite straight level `q`. -/
def pool (q : LieQuotient T.K) : Set Nat.Primes :=
  {p | p ∈ (T.motion q).retained ∧ ∃ e, (T.motion q).h p e = 1}

section
variable {G : Type} [Group G]

/-- On a witnessing tape: kernel cuts at width one annihilating the
neutral summands; and labeled-slot incidence on short intervals. -/
structure Marks {a} {t : Tape B.P a} (l : t.Label G)
    (s : B.P.Eval r → G) (K : G → (t.T 1).Cut) : Prop where
  clear (i) : (t.T 1).Clear (K i)
  pairwise : Pairwise fun i j => K i ⊔ K j = ⊤
  incident (I : Box a) (e : B.P.Eval r) (g : G) {d : ℝ} :
    0 ≤ d → d ≤ I.band.lower * (1 - I.age * logPrime r) →
    e.gap (B.P.sp r (-d) 0 _ (K (g * s e)))
      (((B.P.reduce r (-d) 0).map (t.ev I 1)).pull (l.spCell r I 1 (-d) 0 {g}ᶜ)) = 0

end

/-- A frame sector assignment. -/
def Framing (q : LieQuotient T.K) (s : B.P.Eval r → q.G) : Prop :=
  ∃ (a : ℝ) (t : Tape B.P a) (l : t.Label q.G) (K : q.G → (t.T 1).Cut),
    (Level.lie q).IsTape l ∧ r ∈ t.uses ∧ Marks l s K

/-- Placing the sectors by actual places on the emitter side. -/
structure Placement {G : Type} [Finite G] {g} (d : E.Dual B g)
    (s : B.P.Eval r → G) (v : G → E.R.Place) : Prop where
  groups : (E.prime r).Groups v
  picks (i e) : e.Picks (v i) ↔ s ((d.prime r).eval e) = i
  weight (i) : (v i).weight = 1 / Nat.card G

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
