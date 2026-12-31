module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene.SoloCred
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Booked
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Acquire

/-!
# Book a stationary collector
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
open ArithmeticIntersections Arith LatticeModifications Supply Emission Choreo Stereo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {D : Daylight S} {a : S.QuakeShape}
  {I : Type} {U : UFrame I} {d : Deck U} {j : ℚ}

variable (g : Delight W D)
include g

variable {P : Solo.Stay W} {t : Terrain P.l fun _ => a} {θ : Tune P.l a}
  {m : (P.seat.script.theme I).Records}

lemma funds (s : P.Scene t θ j D) (k : (P.pulp t).RankDeck θ.pair.face d m) :
    ((P.role d m).series θ.pair).Funded ((P.office t U).meeting θ j)
      D d.epoch θ.n (θ.high j).Wide ((P.office t U).bill θ j) :=
  ((s.cred k).funds (g.backs s.vi k).seated g.agency P.strong s.pos).mono
    fun _ e => ((Tune.high_wide_iff s.sky.pair ..).mp e).2

theorem serve [U.CI] (s : P.Scene t θ j D) (k : (P.pulp t).RankDeck θ.pair.face d m)
    (c : (P.role d m).offers (P.office t U) θ j) :
    ∃ r, P.Booked t θ j U d m r := by
  obtain ⟨r,h⟩ := g.acquireHigh (g.backs s.vi k) (s.patron k) c
  exact ⟨r,k,inferInstance,h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
