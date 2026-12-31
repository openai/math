module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Still
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Inlet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.ExcursionOps

/-!
# The straight appointment of a vertical year

Instantiate the angular-stock placement input ("lane") with
the screened missions. A fictitious appointment need not come
from a branch. For contact movement we can and do ask about the
same appointment for many different era actors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections

open FundamentalCurve LatticeModifications Supply Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (W : Pallas g) (b : Spark g) {S : Finset Nat.Primes}
  {d : Donor W.T.K} (hd : d.p ∉ g.S₀) (hs : d.p ∉ S)
  {I : Type} {U : UFrame I}
  {s : Stage g.d.N} (y : s.Packet)


abbrev appointmentRamp (f : Face) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I := ⟨f, fun _ => b.colors⟩

open Excursion WireSys

variable [(W.T.levelLock S).CanFold]

/-- The mission of a vertical appointment. -/
abbrev clip (w : Screening d.p s.Packet I) :
    Mission.Run (fun _ : I => W.parquet S s)
      (W.o d hd) (W.scope d hd) (fun _ => g.slot (W.scope d hd)) :=
  fun i => W.canoe hd hs (Screening.sprout (w.over i))
    y w.lag w.spot (fun _ => b.colors) ()

omit [(W.T.levelLock S).CanFold] in
include hs in
lemma lane_eligible (hb : b.Short) (U : UFrame I) (s : Stage g.d.N)
    {f : Face} (ne : f.Nonempty) :
    (straight g s I d).Eligible S U (appointmentRamp b f) where
  ok := straight_ok hs
  nonempty := ne
  all _ _ := straight_color.mpr ⟨_, tendsto_const_nhds, range b hb _ _⟩

theorem clip_lane (water : W.Inlet) (hb : b.Short) {w : Screening d.p s.Packet I}
    (hw : w.Active U y) {f : Face} (ne : f.Nonempty) :
    Hall.Lane W U (straight g s I d) hd hs (Emb.id _).spec
      (appointmentRamp b f) (clip W b hd hs y w) where
  eligible := lane_eligible W b hs hb U s ne

  good := by
    refine hw.mono fun i hi => ?_
    -- Thanks to the static straight palette all the placement
    -- conditions transport literally from a single outer year.
    have lane := water.coast hd hs
      (show Nub.SoundOver (Screening.sprout (w.over i)) y w.lag w.spot
        from .of_forall fun _ => hi)
      (lane_eligible W b hs hb Screening.unit s ne)
      (X := fun _ => b.colors) (.of_forall fun _ => rfl)
    exact lane.good


lemma clip_works (water : W.Inlet) (hb : b.Short) {w : Screening d.p s.Packet I}
    (hw : w.Active U y) :
    (clip W b hd hs y w).Works U :=
  (clip_lane W b hd hs y water hb hw b.nonempty).good.mono fun _ h => h.1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
