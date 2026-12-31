module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Backing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Latch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.ClosingSummons.Closing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.NickelSummons.Nickel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PrizeSummons.Prize

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flint
import OAI.NumberTheory.Langlands.Fanfare

/-! Arena backing via Latch, rights summons, static Epic echo. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin

open LatticeModifications Place Supply PIT
open scoped Ac
open Filter Cart Wall

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable {r : x.Forms t} {Flt : Fleet B.rates p} {d : Deck U}
variable [JacketKit]
variable {μ : Mist l y t} {c : t.DayRights s l y Flt}

private lemma closingBack [AddCommGroup D] [Module ℚ D]
    {a : Arena x t s U f D ι} (run : Tale μ c a)
    {K : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι} (cl : a.Closing a.beta K)
    (latch : Latch c μ)
    (ep : ∀ k : a.Trail, k.platform.full.Polished K (f.light (dims S))) :
    a.Backing K :=
  ⟨cl.toAges, fun p => ⟨_,cl.polished p⟩,
   latch.clutch run, fun k => ⟨_,ep k⟩, latch.clutch_ep run⟩

variable [Dust.ChartKit] [ClosingSummons] [LatchKit]
variable (sep : ∀ a, Display.Separable a t.pod) (snow : Snowman c μ)
include sep snow

set_option backward.isDefEq.lazyProjDelta false in -- faster projection defeq here
private lemma silverBacking [NickelSummons]
    (h : x.Stay t f d r) (H) (run : Tale μ c (h.bare c H)) :
    (h.bare c H).SilverBacking := by
  have gr := run.story.ground
  have high i : x.W i ≤ (Cloud.normalize (H i)).val :=
    (gr.width i).trans (gr.paper i)
  have latch := LatchKit.latch sep snow
  refine {
    toBacking := closingBack run (ClosingSummons.bare sep snow h high run)
      latch (latch.polished_ep h)
    nickel := NickelSummons.nickel sep snow run.story
    kin := fun k _ => .of_forall fun i => ⟨fun _ => rfl, ?_⟩
  }
  intro _ _ _ sub plain
  exact (k.twins i).echo_coin ((h.bare c H).j.level i) (gr.exactTwin c k i) sub plain

variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {M : Maze t c.mood z L Q}

set_option backward.isDefEq.lazyProjDelta false in -- faster projection defeq here
private lemma goldBacking [PrizeSummons]
    (pay : M.Finance c.amber.valid)
    (k : Maze.Floor z U) {r} (h : k.Tower μ f r) :
    GoldBacking μ c pay k h := by
  have latch := LatchKit.latch sep snow
  have run : Tale μ c (pay.paid k h) := .paid M pay k h
  refine {
    toBacking := closingBack run (ClosingSummons.paid sep snow pay k h)
      latch (latch.paid_ep pay k h)
    powered := PrizeSummons.powered sep snow pay k h
    kin := fun j _ => .of_forall fun i => ⟨fun _ => rfl, ?_⟩
  }
  intro r n A sub plain
  let w := M.yawCost (mesh n • Colors.fee Q r)
  exact (j.twins i).echo_award ((pay.paid k h).j.level i)
    (run.story.ground.exactTwin c j i) sub plain
    (fun u => (M.chief.sale k.cabin (k.H i) w u).sp)
    (fun v u => (M.chief.echo k.cabin (k.H i) (j.turns i) v w u).sp)
    (pay.agrees.guarded _ _ w _)
    (pay.agrees.shine _ _ _ w _).matches_sp

theorem backerStep [PrizeSummons] [NickelSummons] : Backer μ c where
  silver := silverBacking sep snow
  gold := goldBacking sep snow

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin
