module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.EncoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HorizontalLockAPI.LockAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GoodPull

/-! Horizontal bandstand at any subtotal. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)

variable [HorizontalLockAPI] [AuthenticPolicy g T.K]
include hs

omit [GenericKit] [VelocityKit] [B.R.SlopeTensor] in
lemma sky_horizontal {N : Sky K B.R} (G : GLift N) [G.Good] :
    Horizontal B N g.split (G.InSub (T.levelLock S).ambient.range) := by
  have := G.blue
  refine HorizontalLockAPI.horizontal _ _ _ ?_
  intro x hx
  change g.split.proj _ = 1
  rw [← MonoidHom.mem_ker, GField.ker_proj]
  exact (mem_KF _ _ _).mp (AuthenticPolicy.small g hs hx)

include hf

lemma horizontal : Horizontal B f.sky g.split (f.lift.InSub (T.levelLock S).ambient.range) := by
  have := hf.lift
  exact sky_horizontal T g hs f.lift

lemma slot_horizontal (w : PosReal) :
    Horizontal B (f.sky.pull (R w)) g.split (fun _ x =>
      f.lift.InSub (T.levelLock S).ambient.range _ (EN.repeated x)) := by
  have := hf.lift
  exact sky_horizontal T g hs (f.lift.pull (R w))
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
