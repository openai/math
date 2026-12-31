module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alias
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swivel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Tone
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Parallax
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GoodPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.PhysSlot

/-! Parallax production with horizon at the splitter and twins
on the policy lock. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup EN
open Compression Pulse FieldSetup Audition _root_.Filter

class Pirouette : Prop where
  rotates {B : Base} [HaveSun] [B.R.Full] [B.Valid] [B.R.GroupingKit]
      {K : LabelKit} {N : Sky K B.R} [N.Grouped]
      {T : Tower B} [T.Valid] [T.D.sub.sys.Complete] (G : GLift N) [G.Good] :
    Rotates T G

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid] [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) [AuthenticPolicy g T.K] {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)

variable [Pirouette] [HorizontalLockAPI] [T.D.sub.sys.Complete]

include hs

omit [GenericKit] [VelocityKit] [B.R.SlopeTensor] in
theorem twins {N : Sky K B.R} (G : GLift N) [G.Good] :
    Twins B N g.split (swivel G (T.levelLock S)) := by
  have := G.blue
  apply swivel.twins (Pirouette.rotates G)
  exact HorizontalLockAPI.horizontal _ _ _ ((allows T g hs).trans (kernel T g).le)

include hf

theorem parallax [Reprise] (hsplit : ∃ n, g.split = P.K n) (w : PosReal) :
    Parallax B (f.sky.pull (R w)) g.split P (meter (f.screen.slot w))
      (fun _ x => f.lift.InSub (tone T g).ambient.range _ (repeated x)) w
      (fun σ _ x y => swivel f.lift (T.levelLock S) σ _ (repeated x) (repeated y)) := by
  have := hf.lift
  obtain ⟨s,d,m,a,v,hd,_,hdm,hfm,_,hj,_⟩ := hf.tickets
  exact Reprise.produce v hd (hf.house.liftAt w) w.2 (hf.slot w)
    (hj.mono (sup_le hdm ((f.house.markAt_le w).trans hfm))) _ hsplit
    (slot_horizontal T hf g w) (twins T g hs (f.lift.pull (R w)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
