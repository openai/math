module

public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Sheet.Develop
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.NullityStatement
public import OAI.Probability.Langlands.ProbabilityDefs

/-!
# First-moment product rule

Variants of sw:S8:tensor. Completed degrees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Probability.Langlands

open Crossover

variable {n m : ℕ} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- On this cell, rank multiplies, degree satisfies the Leibniz rule,
and calls are bounded by those of the convolution. -/
structure Flake (d : Degree L) (A : FlagChain L n) (B : FlagChain L m)
    (x : Fin n × Fin m) {a b : L} (h : a ≤ b) : Prop where
  fin : d a ≠ ⊥ ∧ d b ≠ ⊥
  mass : rk b - rk a = A.mass x.1 * B.mass x.2
  total : (d.slice' h).total = bill (fun _ => d) A B false x
  call_le (t) : callPayoff (d.slice' h).hn.law t ≤
    callPayoff (((slope d A x.1).law.prod (slope d B x.2).law).map (fun p => p.1+p.2)) t

structure Cornice (d : Degree L) (A : FlagChain L n) (B : FlagChain L m) : Prop where
  finite (s) : Down s → d (window A B s) ≠ ⊥
  area (s) : Down s → rk (window A B s) = ∑ x ∈ s, A.mass x.1 * B.mass x.2
  cost (s) : Down s → (d (window A B s)).toReal = ∑ x ∈ s, bill (fun _ => d) A B false x
  step (s x) : Ready s x → Flake d A B x (window_mono A B (Finset.subset_insert x s))
  sup_win (s t) : window A B (s ∪ t) = window A B s ⊔ window A B t
  inf_win (s t) : Down s → Down t → window A B (s ∩ t) = window A B s ⊓ window A B t
  full : window A B Finset.univ = ⊤

open ArithmeticIntersections.Packet

/-- Downset results (rank, completed degree, call bound) for good grids.
Does not require second moments on cells. -/
def Eaves {D : DivSys} (F : Fam D) [Scene F] : Prop :=
  ∀ (i : Bool) {n m} (A : FlagChain F.Generic n) (B : FlagChain F.Generic m),
  (∀ j, F.Good (A.cut j)) →
  (∀ j, F.Good (B.cut j)) →
  Apart A.cut B.cut →
  Cornice (F.free.axis i) A B

def Splice {D : DivSys} (F : Fam D) [Scene F] : Prop :=
  ∀ (i : Bool) {n m} (A : FlagChain F.Generic n) (B : FlagChain F.Generic m),
  (∀ j, F.Thin i (A.cut j)) →
  (∀ j, F.Thin i (B.cut j)) →
  (∀ j, F.free.axis i (A.cut j) ≠ ⊥) →
  (∀ j, F.free.axis i (B.cut j) ≠ ⊥) →
  Apart A.cut B.cut →
  Cornice (F.free.axis i) A B

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
