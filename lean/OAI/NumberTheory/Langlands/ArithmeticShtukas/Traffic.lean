module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov

/-!
# Horizontal Traffic

Motion-shift assignment throughout the two governments (generic
at a fixed level, and regular).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]

structure Traffic (R : RGov g K L) (G : GGov g L) (s : Stage g.d.N) where
  weaveCoil {J : Type} (V : UFrame J) :
    (J → s.Packet → TimeGroup K) → Coil G.year V (G.years J)
  flyCoil {J : Type} (V : UFrame J) :
    (J → s.Packet → TimeGroup K) → Coil G.year V (R.years J)

namespace Traffic

variable {R : RGov g K L} {G : GGov g L} {s : Stage g.d.N}
    (u : Traffic R G s) (b : U.Branch V) (h : J → s.Packet → TimeGroup K)

def weave : Shift (G.years I) b (G.years J) :=
  ⟨fun i => u.weaveCoil (b.over i) h⟩

def fly : Shift (G.years I) b (R.years J) :=
  ⟨fun i => u.flyCoil (b.over i) h⟩

end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
