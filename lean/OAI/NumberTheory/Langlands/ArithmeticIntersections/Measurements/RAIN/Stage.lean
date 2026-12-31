module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill

/-!
# Vertical comparison: setting up a price function

A family of component calculations. Scores on small legs are affine
expressions in finitely many varying score parameters. Some full requests
have live signals depending on inputs: polynomials in live signals there
and the inputs. Fixed additive price offsets can go into the cash as shifts.

First define on algebraic inputs; use stable dependence and interpolation
later for analytic inputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

/-- Affine scoring expressions. -/
inductive Scoring {T : Type} : ((T → ℝ) → ℝ) → Prop
  | read (i : T) : Scoring (fun s => s i)
  | const (c) : Scoring (fun _ => c)
  | add {x y} : Scoring x → Scoring y → Scoring (x+y)
  | smul {x} (c : ℝ) : Scoring x → Scoring (c • x)

variable {c : LocalScene p N} {H T : Type}

/-- A full request with polynomial parameter dependence. -/
structure Line (p : ℕ) [Fact p.Prime] (L H T : Type) where
  time : ℝ
  X : Type
  [finite : Finite X]
  z : X → Signal p L
  poly : Poly p (X ⊕ H)
  score : (T → ℝ) → ℝ
  scores : Scoring score

attribute [instance] Line.finite

def Line.request (r : Line p L H T) (u : H → QpBar p) : Signal p L :=
  fun l => MvPolynomial.aeval
    (Sum.elim (fun j => r.z j l) (MvPolynomial.C ∘ u)) r.poly

def Line.fleet (r : Line p L H T) (c : LocalScene p N)
    (u : H → QpBar p) (s : T → ℝ) : Set (Offer c.s p N L) :=
  full c.frame (0, r.time) (r.request u) (r.score s)

structure Version (c : LocalScene p N) (L T : Type) where
  site : Book N
  val : Waves c.s p L
  score : (T → ℝ) → ℝ
  scores : Scoring score

def Version.offer (v : Version c L T) (s : T → ℝ) : Offer c.s p N L :=
  ⟨v.site, v.score s, v.val⟩

structure Show (c : LocalScene p N) (L H T : Type) [Finite L] where
  base : Kit c.s p N L
  good : base.Good
  versions : Set (Version c L T)
  proper : ∀ v ∈ versions, Proper base.osc v.val
  lines : Finset (Line p L H T)
  live : ∀ r ∈ lines, ∀ j, base.Live r.time (r.z j)
  static : Stamp c.s p N L
  legal : static.Legal base.osc
  score : (T → ℝ) → static.tag.Val → ℝ
  format : ∀ s, static.tag.fmt.LocalSum (score s)
  scores : ∀ t, Scoring (fun s => score s t)
  cash : Probe c.D.data L

namespace Show

variable [Finite L] (sh : Show c L H T)

abbrev stamp (s : T → ℝ) : Stamp c.s p N L :=
  { sh.static with tag := { sh.static.tag with score := sh.score s, ok := sh.format s } }

abbrev kit (u : H → QpBar p) (s : T → ℝ) :=
  (sh.base.add ((Version.offer · s) '' sh.versions)).add
    {a | ∃ r ∈ sh.lines, a ∈ r.fleet c u s}

def pay (u : H → QpBar p) (s : T → ℝ) : EReal :=
  (total c sh.cash (sh.kit u s) (sh.stamp s)).price

end Show

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
