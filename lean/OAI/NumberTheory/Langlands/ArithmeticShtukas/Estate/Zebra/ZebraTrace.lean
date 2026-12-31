module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Zebra
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BlockIdentity
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trace

/-!
# Zebra supplies ascent base and last-stage trace
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

variable {w : Street g K L}

namespace Estate

variable (b : Estate w)

variable {b} [HasDonors g K] {S : Finset Nat.Primes}

namespace Zebra

variable (h : b.Zebra)
include h

lemma first (hS : g.S₀ ⊆ S) : b.Agrees S hS (Stage.first g.N_pos) := by
  intro d hd e he I U c p i hp hi
  rw [← b.fare_eq, ← b.fare_eq]
  exact funext ((h.crosswalk hS _ hp hi c).common hS hd he)

lemma agrees (a : b.Ascends) (hS : g.S₀ ⊆ S) (s) : b.Agrees S hS s :=
  Stage.induction g.N_pos s (h.first hS) (a S hS)

lemma block (a : b.Ascends) (hS : g.S₀ ⊆ S) (d : Donor K) (hd : d.p ∉ S)
    {I : Type} {U : UFrame I} {p : Spark g} {i : (w.G S (Stage.last g.N_pos)).Pad U}
    (hp : p.Short) (hi : (w.G S (Stage.last g.N_pos)).GApt (p.ramp I) i) (c : I → Multiplier) :
    BlockIdentity g S b.galaxy.roots
      ((b.tips S (Stage.last g.N_pos) d (at_base hS hd)).read c p i)
      (fun x z => ((w.traffic S (Stage.last g.N_pos)).turn w.D p i z).h.obj x) :=
  (h.crosswalk hS (Stage.last g.N_pos) hp hi c).trace hS _ fun e he =>
    (b.fare_eq _ _ _ _ _ _ (at_base hS he)).trans
      (h.agrees a hS (Stage.last g.N_pos) e he d hd c hp hi)

end Zebra
end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
