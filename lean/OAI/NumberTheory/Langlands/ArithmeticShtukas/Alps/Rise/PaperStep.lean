module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Day
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-! # Keeping track of the actual EP record step

Obtain an ordinary sale by the P4 day law between the EP actual stations.
Thus in particular a hedge inclusion, with the bare voyage arrow
`Tyrol.depot.incl` acting directly on these seeds.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

open _root_.CategoryTheory Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {x : Rise l y I}
  {f : Face} {r : x.Forms t} {d : Deck U}
variable {e : Bool} {d' : Deck U} {n n' : x.Pages m}

lemma pageSale [DayLaw] (c : t.DayRights s l y Flt)
    (w : x.Wide U)
    (a : x.Area f d) (a' : x.Area f d') (i : d ⊆ d')
    (h : x.PageOK m e d n) (h' : x.PageOK m e d' n') (j : Theme.Agree (x.deck d) n n') :
    ((x.epYears s c.mood.polished).stage (x.burst U)).Sale .direct f n f n' 1 := by
  have z : x.deck d ⊆ x.deck d' := Deck.play_mono _ i
  have fuel : (x.book m e).Fueled (x.burst U) (B.fuel S) (fun i => (x.yaw e i).sched) :=
    .of_forall fun _ => rfl
  exact (h.age c w a).sale _ (h'.age c w a')
    (h.ok.augments h'.ok a'.burst.valid le_rfl rfl z j one_pos
      (.of_factors (fuel.mono a'.burst.valid z)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
