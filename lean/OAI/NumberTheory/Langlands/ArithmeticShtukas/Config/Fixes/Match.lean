module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
import OAI.NumberTheory.Langlands.Sounds

/-!
# Matching a high visit
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

variable (l : g.setup.Scope p)

lemma Config.Fixes.turned {d : Donor K} (hθ : l.theta = g.frob d.F)
    {k : g.d.High → ℤ} (h : g.Fixes (d.frobs k)) :
    g.d.turned l.perm (g.d.highFold k).turn = g.d.letter := by
  rw [Scope.perm,hθ]
  exact (g.fixes_frobs_iff d k).mp h

lemma Config.Fixes.bankMatches {d : Donor K} (hθ : l.theta = g.frob d.F)
    {k : g.d.High → ℤ} (h : g.Fixes (d.frobs k)) (X) :
    g.BankMatches l (.high d k) X
      (g.plainLag l k (g.clock.fold p (g.d.highFold k) ∘ X)) := by
  have hs := g.slot_shape l k (fun i => congrFun (h.turned l hθ) i)
  unfold Config.BankMatches Config.plainLag Config.plain Config.bankVisit Config.bank
  have e : g.bankSide p (g.d.highFold k) (g.d.highFold k) ∘ X = fun _ => false := by
    ext; simp [Config.bankSide]
  rw [hs]
  dsimp only [Visit.high, Visit.one]
  rw [e]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
