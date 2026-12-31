module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Excursion
public import OAI.NumberTheory.Langlands.AdeleModulus

/-!
# Excursion lifts

For the generic coefficient crossings, we need idèle lifts of
the current kernel motion through packet excursions. These are
representatives of the *inverse* Picard classes. Here we abstract
just the properties needed to choose such lifts or construct
excursions through given lifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

variable {s : Stage g.d.N}

variable (g) in
/-- Adequacy for idèle transport. -/
structure Config.RoundTrip (r : TimeGroup K → Idele g.E → Prop) : Prop where
  board (t) : ∃ x, g.frob x = 1 ∧ r x t
  get {x} : g.frob x = 1 → ∃ t, r x t
  rep {x t z} : r x t → IdeleClass.mk g.E t = IdeleClass.mk g.E z → r x z
  time {x t} : r x t → x.1 = (Idele.time _ t)⁻¹

namespace Excursion

/-- Lifting the kernel offsets of an excursion. -/
structure Lift (e : Excursion g K s I) (U : UFrame I)
    (r : TimeGroup K → Idele g.E → Prop)
    (x : I → s.Packet → Idele g.E) : Prop where
  lim : ∃ z, Tendsto x U.f (𝓝 z)
  rep : ∀ᶠ i in U.f, ∀ a, r (e.curr i a) (x i a)

end Excursion
end OAI.NumberTheory.Langlands.ArithmeticShtukas
