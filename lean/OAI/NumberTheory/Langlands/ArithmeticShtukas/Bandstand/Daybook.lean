module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.EncoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Season
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Spool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Bellows
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Production

/-!
# Unary recordings over a fleet
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Compression _root_.Filter Audition

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable (f : Festival B P R) (g : Config F) (S : Finset Nat.Primes)
open Pulse EN
variable {J κ : Type} [Fintype J] [Fintype κ]
variable {M : Lab finiteKit}

abbrev Dancer := ZF T.K g.i

def beat (a : Dancer T g) : ℝ := a.1.toAdd
def lateBeat : Filter (Dancer T g) := comap (beat T g) atTop

/-- Our convention: inverted Picard coordinate. -/
abbrev step (a : Dancer T g) := (picard T.K g.i a)⁻¹

structure Daybook (D : BandData g.setup.Main κ J g.split)
    (z : Msg g.setup.Main Unit M) (w : PosReal) where
  season : Season D S P (meter (f.screen.slot w))
    (fun _ x => f.lift.InSub (T.levelLock S).ambient.range _ (repeated x)) w z
  still (t) (a : J → Dancer T g) :
    (T.levelLock S).unary.Flag ((f.lift.regs t).onNeutral (R w M))
  stored (t a) : f.lift.Archive (T.levelLock S)
    (repeated (season.view (step T g ∘ a))) t (still t a)

variable {T f g S}

variable {D : BandData g.setup.Main κ J g.split}
variable {z : Msg g.setup.Main Unit M} {w : PosReal}
variable (d : Daybook T f g S D z w)

/-- Interpolate dyadic unary archives along separated times,
returning an airy flag jointly forecasting all late motions.
-/
def Daybook.Interpolates : Prop :=
  ∃ (js : List J), js.Nodup ∧ (∀ j, j ∈ js) ∧
    ∃ x : ((T.levelLock S).prod (Option J)).Flag (f.rep.wire (R w M)),
      (bandstand T f g S).airy _ w x ∧
      Recording.Spools (lateBeat T g) (ZF.subtype T.K g.i) js (d.still 1) x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
