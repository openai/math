module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Wind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.CascadeMore

/-!
A flight motion with at least one destination.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace Config

structure Flyable (g : Config F) (S : Finset Nat.Primes) (s : Stage g.d.N)
    (b : U.Branch V) (h : J → s.Packet → TimeGroup K) : Prop where
  stabilizes : ∀ᶠ j in V.f, g.Stabilizes s (h j)
  buffets : ∃ q, g.Buffets S s b h q

abbrev Soars (g : Config F) (S : Finset Nat.Primes) (s : Stage g.d.N)
    (b : U.Branch V) (q : Lander g K s J) : Prop :=
  g.Buffets S s b q.motion q

variable {b : U.Branch V} {h : J → s.Packet → TimeGroup K} {q : Lander g K s J}

lemma Flight.flyable {c} (hf : g.Flight S s b h c) (hc : c.OK V) :
    g.Flyable S s b h := by
  obtain ⟨_, hv⟩ := List.exists_mem_of_ne_nil _ hc.ne
  obtain ⟨_, _, hw⟩ := hf.visits _ hv
  exact ⟨hf.stabilizes, _, hw⟩

lemma Soars.flyable (hq : g.Soars S s b q) :
    g.Flyable S s b q.motion :=
  ⟨hq.visit.restores, q, hq⟩

lemma Buffets.soars (hq : g.Buffets S s b h q) :
    g.Soars S s b q where
  prime := hq.prime
  ok := hq.ok
  offset := ⟨1, .of_forall fun _ => by simp⟩

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
