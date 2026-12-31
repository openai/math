module

public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.ActionA.Measured
public import Mathlib.Basic.Countable.Defs

/-!
# Attainment and coupling (API)

Attainment: every realizable external law on a countable additive shape
has an actual realization; two realizations are approximately isomorphic
after common amplification.

Coupling: two realizable module categories with common diagram
(equal external laws) admit action-compatible coupling identifying those
diagrams.

`Attains`, `Couples` are predicates abstracting the two conclusions,
independent of particular ways to prove them.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable (A : Ac) [Tensor A] [Abel A] [Measured A]

/-- Tail factorizations for sequences of batteries. -/
def BatterySequences : Prop :=
  ∀ D : ℕ → A, (∀ n, len A (D n) = 1) →
    ∃ E : ℕ → A, (∀ n, len A (E n) = 1) ∧
      ∀ n, Nonempty (IsoA (E n) (D n ⊗ₒ E (n+1)))

/-- Battery properties as at neutral:attainment. -/
structure BatteryRich : Prop where
  match_iso (X Y : A) (h : len A X = len A Y) :
    ∃ D : A, len A D = 1 ∧ Nonempty (IsoA (X ⊗ₒ D) (Y ⊗ₒ D))
  split {X Y : A} (f : Mor X Y) (h : f.Monic) :
    ∃ D : A, len A D = 1 ∧
      ∃ g : Mor (Y ⊗ₒ D) (X ⊗ₒ D), f ▷ₐ D ≫ₐ g = aid _
  sequences : BatterySequences A

namespace Law

open ActionA

structure Attains (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  realize {C : Ac.{0}} [Countable C] [∀ X Y : C, Countable (Mor X Y)]
      {L : TLaw C A} (h : Realizable L) :
    ∃ F : AF C A, own F = L
  approx_iso {C : Ac.{0}} [Countable C] {F G : AF C A} (h : own F = own G)
      (s : Finset (Σ X Y : C, Mor X Y)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : A) (e : ∀ X, IsoA (F X ⊗ₒ D) (G X ⊗ₒ D)), len A D = 1 ∧
      ∀ {X Y} (f : Mor X Y), (⟨X, Y, f⟩ : Σ X Y, Mor X Y) ∈ s →
        (len A).rk (F.map f ▷ₐ D ≫ₐ (e Y).hom - (e X).hom ≫ₐ G.map f ▷ₐ D) ≤ ε

def Couples (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop :=
  ∀ {B C D : Ac.{0}} [Abel B] [Measured B] [Abel D] [Measured D]
    {S : ActionA B A} {T : ActionA D A}
    {F : AF C B} {G : AF C D},
    S.Coherent → T.Coherent → S.IsRealizable → T.IsRealizable →
    S.law.pull F = T.law.pull G →
    ∃ (E : Ac.{0}) (_ : Abel E) (_ : Measured E) (U : ActionA E A)
      (i : ModFun S U) (j : ModFun T U),
      U.Coherent ∧ U.IsRealizable ∧ U.IsMeasured ∧
      i.toAF.Scales 1 ∧ j.toAF.Scales 1 ∧ Nonempty (AI (F.seq i.toAF) (G.seq j.toAF))

end Law
end OAI.NumberTheory.Langlands

