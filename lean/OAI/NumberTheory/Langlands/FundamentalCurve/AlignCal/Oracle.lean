module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Dini
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section
open scoped Ac


open Var

/-!
# Oracle interface

For calibration in the alignment proof.

An `Oracle` runs certain PP queries on noise-dependent slots. Queries are
evaluated in parallel in a "base" category N — through which all inactive
factors can be treated as common passive amplifiers — and an "actual"
stage (which tests probes, degrees, etc.).

The relation `Plays` abstracts the queries. One can start with the basic
success bit on each disjoint pair (including pairs between a slot and
an inactive one), then use PP operations. Reindex and tensor are useful
for constructing the elementary constraints. We *do not* need equations
of the calculus other than rank preservation — but this implies plays
are pointwise functional.

Uses: transfer of widths and cost between representations; continuity
in all noises; lower bound of actual degree trace by active-noise derivative.
-/

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]

/-- Family with independent noise inputs, one at each position. -/
abbrev Families (slot : Noise → N) (s : Shape) (E : N) :=
  (x : s.pos → Noise) → Sb ((s.eval fun i => slot (x i)) ⊗ₒ E)

structure Oracle (S : Stage M N C) where
  slot : Noise → N
  pair : ∀ x y, Sb (slot x ⊗ₒ slot y)
  Plays (s : Shape) (E : N) :
    Families slot s E → Families S.slot s (S.amp E) → Prop

namespace Families
variable {slot : Noise → N} {s t : Shape} {E F : N}

/-- Product on disjoint variables. -/
def join (p : Families slot s E) (q : Families slot t F) :
    Families slot (s.pair t) (E ⊗ₒ F) :=
  fun x => (tInterchange ..).hom.push
    ((p (fun i => x (.inl i))).tensor (q fun i => x (.inr i)))


def push (p : Families slot s E) (f : Mor E F) : Families slot s F :=
  fun x => (_ ◁ₐ f).push (p x)

def pull (p : Families slot s F) (f : Mor E F) : Families slot s E :=
  fun x => (_ ◁ₐ f).pull (p x)

def reindex (p : Families slot s E) (e : s.pos ≃ t.pos) : Families slot t E :=
  fun y =>
    let i : Ctx.Iso ⟨s, y ∘ e⟩ ⟨t, y⟩ := ⟨e, fun _ => rfl⟩
    ((i.coh slot).hom ▷ₐ E).push (p (y ∘ e))

end Families

namespace Oracle

variable {S : Stage M N C}

structure Playbook (O : Oracle S) : Prop where
  pair (E : N) : O.Plays (.pair .leaf .leaf) E
    (fun x => (O.pair (x (.inl ())) (x (.inr ()))).tensor ⊤)
    (fun x => (S.pair (x (.inl ())) (x (.inr ()))).tensor ⊤)
  left (y : Noise) :
    ∃ q, O.Plays .leaf (O.slot y) (fun x => O.pair (x ()) y) q
  right (x : Noise) :
    ∃ q, O.Plays .leaf (O.slot x)
        (fun y => (tBraid ..).hom.push (O.pair x (y ()))) q

  top (s : Shape) (E : N) : O.Plays s E ⊤ ⊤
  bot (s : Shape) (E : N) : O.Plays s E ⊥ ⊥
  meet {s E p P q Q} :
    O.Plays s E p P → O.Plays s E q Q → O.Plays s E (p ⊓ q) (P ⊓ Q)

  sup {s E p P q Q} :
    O.Plays s E p P → O.Plays s E q Q → O.Plays s E (p ⊔ q) (P ⊔ Q)
  push {s E F p P} (f : Mor E F) :
    O.Plays s E p P → O.Plays s F (p.push f) (P.push (S.amp.map f))
  pull {s E F p P} (f : Mor E F) :
    O.Plays s F p P → O.Plays s E (p.pull f) (P.pull (S.amp.map f))
  join {s t E F p P q Q} :
    O.Plays s E p P → O.Plays t F q Q →
      O.Plays (s.pair t) (E ⊗ₒ F) (p.join q) ((P.join Q).push (S.amp.mul ..).hom)
  reindex {s t : Shape} {E p P} (e : s.pos ≃ t.pos) :
    O.Plays s E p P → O.Plays t E (p.reindex e) (P.reindex e)

variable [Measured N] [Measured C]

open scoped Classical

/-- Weighted diagonal test. -/
def diag (M : ModeAlg) {ι : Type} (h : ι → ℝ) : M.Sq ι :=
  Matrix.diagonal (fun i => h i • 1)

structure Valid (O : Oracle S) : Prop extends O.Playbook where
  rank {s E p P} : O.Plays s E p P →
    ∀ x, (len N).sb (p x) = (len C).sb (P x)
  continuous {s E p P} : O.Plays s E p P →
    Continuous fun x => (len N).sb (p x)
  regular {s E p P} : O.Plays s E p P →
    ∀ x, S.Regular ⟨s, x⟩ E (P x)

  dini {s : Shape} {E p P} : O.Plays s E p P →
    ∀ (x : ℝ → s.pos → Noise) (d : s.pos → ℝ),
      (∀ i, 0 < d i) →
      (∀ i, HasDerivAt (fun t => (x t i).val) (-d i) 0) →
      Dini (fun t => (len N).sb (p (x t))) (M.eval (S.g ⟨s, x 0⟩ E (P (x 0))) (diag M d))

  len_slot (x : Noise) : len N (O.slot x) = 1
  len_pair : ∃ c : ℝ, 0 < c ∧ ∀ x y,
    (len N).sb (O.pair x y) = c * Matching.det x y ^ M.a
  /-- Approximation by cylinders (uniform across pairs, with each constituent
  depending only on its own noise). -/
  approx : ∀ ε : ℝ, 0 < ε → ∃ (J : Type) (_ : Fintype J)
      (L R : J → (x : Noise) → Sb (O.slot x)), ∀ x y,
      (len N).sbDist (O.pair x y)
        (Finset.univ.inf fun j => (L j x).tensor ⊤ ⊔ Sb.tensor ⊤ (R j y)) ≤ ε

end Oracle

end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
