module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook

/-! The matters reduced to one-axis recovery. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable {T : Tower B} [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable {g : Config F} {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)
open EN Pulse Compression _root_.Filter Spool
variable {J κ : Type} [Fintype J] [Fintype κ] {M : Lab finiteKit}
variable {D : BandData g.setup.Main κ J g.split}
variable {z : Msg g.setup.Main Unit M} {w : PosReal}
variable (d : Daybook T f g S D z w)

def Dice [DecidableEq J] : Prop :=
  ∀ t (r : ℝ), r ≠ 0 →
    Dial (lateBeat T g) ((T.levelLock S).shift ∘ ZF.subtype T.K g.i)
      (fun a => (d.still t a).ge r)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook
