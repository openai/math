module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Express.FastSpin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SpinLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trace

/-!
# Spin law at final stage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Traffic.Express

lemma momentum {q : Fuel} {u : Traffic R G (Stage.last g.N_pos)}
    [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [Lab.BookLaw]
    (w : u.Express D q S) {a : Tips D G} (r : a.Resilient) (ci : U.CI)
    {p : Spark g} (hp : p.Short) {i : G.Pad U} (hi : G.GApt (p.ramp I) i) (c : Multiplier) :
    SpinLaw g U (a.read (fun _ => c) p i) (u.turn D p i) := by
  choose acc f using w.faster (i := i) hp ci hi
  refine ⟨u.whirl D p i, acc, fun _ _ => rfl, ?_⟩
  intro x m b h stable rows lim
  exact w.fast_spin hp ci hi hi r
    (m := m) ⟨.of_forall fun n => .of_forall fun j =>
      (Config.stabilizes_last _).mpr (stable n j), .of_forall rows, _, lim⟩
      (f x) (fun _ => c)

end Traffic.Express
end OAI.NumberTheory.Langlands.ArithmeticShtukas
