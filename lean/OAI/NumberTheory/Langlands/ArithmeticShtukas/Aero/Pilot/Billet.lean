module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pilot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Toll

/-!
# The principal program reads the toll of the second visit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Depot L} {R : RGov g K L}
variable {q p : Pole g K}

namespace Pilot

variable (a : Pilot q p) (b : Spark g)

abbrev both : Ramp g.clock MainIdx := (a.box b).both MainIdx

/-- Dual-slot campaign requested with both visits. -/
abbrev patch (R : RGov g K L) :=
  R.rPatch (.absolute a.host) (a.both b)

abbrev y : LongVisit g K MainIdx :=
  ⟨p.d, fun _ => a.s.k⟩

/-- The movable charge. -/
abbrev toll {Q : Service g.setup L p.d.p} (r : Q.RHitch R) (tariff : Q.film.Tariff D)
    (c : Multiplier) (i : R.Pad mainU) :=
  Q.toll r tariff (fun _ => c) b.face (a.both b) a.y i

/-- At a dual-slot campaign pad. -/
structure Pad (R : RGov g K L) (i : R.Pad mainU) : Prop where
  apt : R.RApt (.absolute a.host) (a.both b) i
  tempo : i.tempo = mainTempo

end Pilot
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
