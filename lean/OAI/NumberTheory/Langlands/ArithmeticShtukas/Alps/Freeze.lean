module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Chilly.Flurry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Ember.Mantle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Splice

/-! Activation of the temperature kit. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

open Timbral Flares Lander Rise Ember Dust
variable {H : Fleet B.rates p}
variable {R : t.DayRights s l y H}


namespace Arena.Chilly

variable [SprintKit] [JacketKit]
variable (b : a.Chilly R) (k : a.Trail)

include b

private lemma coats (hi : Bool)
    {A μ} (test : a.old.st.Subzero A μ) :
    a.old.st.Melts a.j.factor μ
      (fun i => (k.twins i).priceD (a.j.level i) (deg (A i)) (if hi then ⊤ else ⊥))
      (fun i => (k.twins i).priceA (a.j.level i) (deg (A i)) (fun _ => if hi then ⊤ else ⊥)) := by
  have good : Visit U f a.r A μ := test
  refine Station.melts (fun i => (a.j.pos i).le) ?_
  refine (boundaries R b.cover b.status (b.ok k.seen) (tug m) k.spin good.tagged
    (drips R b.cover good (b.freeze k.seen)) a.rd.jD (fun v => k.raw.jA v.1 v.2)
    (funext b.status.tray) hi).congr fun i => ?_
  rw [(k.twins i).priceD_eq, (k.twins i).priceA_eq]
  exact (a.factor_aperture i _ _).symm


lemma permafrost : a.Permafrost where
  ice := b.ice
  neve := b.neve
  frost k := { lo := b.coats k false, hi := b.coats k true }

end Arena.Chilly

variable [CableKit] [SundayKit] [SprintKit] [ChartKit] [Vacuum.SlimKit]

theorem winter (R : t.DayRights s l y H) : ∃ μ, Snowman R μ :=
  ⟨drizzle R,
   fun w q k => Ember.Saturated.temperate (suffices_winter w q k) (Ember.span w),
   fun run => run.chilly.permafrost⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Lander

theorem auroraRelative [CableKit] [SundayKit] [SprintKit]
    [Dust.ChartKit] [Supply.Vacuum.SlimKit] : AuroraKit where
  snowman := winter

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
