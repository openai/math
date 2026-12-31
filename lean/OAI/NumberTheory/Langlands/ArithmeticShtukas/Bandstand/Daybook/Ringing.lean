module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.District
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook

/-! The two parts remaining in interpolation. -/

@[expose] public section
noncomputable section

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

def amp : Dancer T g → ℝ := Real.exp ∘ beat T g

/-- The tape condition. -/
def Traction (T : Tower B) [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
    (g : Config F) (S : Finset Nat.Primes) : Prop :=
  ∀ c : District g.split S,
    Servable (posts B) (T.levelLock S).ambient (lateBeat T g) amp
      ((T.levelLock S).shift ∘ ZF.subtype T.K g.i)
      (c.request (step T g) (beat T g))

/-- The echo condition. -/
def Ringing [DecidableEq J] : Prop :=
  ∀ (j : J) (t) (δ r : ℝ), 0 < δ → r ≠ 0 →
    ∃ (c : District g.split S) (C : ℝ),
    ∀ (r' : ℝ), |r'| = |r| →
    ∀ s, Repays (posts B) (T.levelLock S).ambient (lateBeat T g) amp
        (c.request (step T g) (beat T g)) δ C
        (fun a => (d.still t (Function.update s j a)).ge r')

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook
