module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker.PreShow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit.MotorRoad
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trace

/-!
# Legitimate motor program
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Maker

open _root_.CategoryTheory SatakeEq DG

variable (t : Maker G)

variable [Theme.GrowLaw] [CableKit] {q : Fuel}
    {u : Traffic R G (Stage.last g.N_pos)}
    (w : u.Transit D q S)
include w

lemma motor_driven (rad : G.Radiant D mainU (g.district (Stage.last g.N_pos) _)) :
    t.Driven D u (u.turn D t.p t.i) where
  entry := t.enter_iso w.law.toBasicLaw (w.rush mainU).toNoon (w.rush mainU).plus rad
  one := w.turn_one t.short t.full
  mul he hf := (w.turn_comp t.short t.full
    ((Config.stabilizes_last _).mpr he) ((Config.stabilizes_last _).mpr hf)).symm
  iso he := w.whirl_iso t.short t.full (.const ((Config.stabilizes_last _).mpr he))
  motion {z} he := by
    unfold ByMotion moved
    rw [← Config.lag_last]
    exact w.whirl_witness t.short t.full (.const ((Config.stabilizes_last _).mpr he))

end Maker
end OAI.NumberTheory.Langlands.ArithmeticShtukas
