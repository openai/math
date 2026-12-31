module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Stage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Copper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HorizontalLockAPI.LockAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GoodPull

/-! Hor at splitter level. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup EN

variable {B : Base} (T : Tower B)
variable {F : Type} [Field F] [NumberField F] (g : Config F)

lemma kernel :
    (KF T.K g.i : Subgroup T.K) = (GalCompact.artin T.K g.split).ker := by
  ext x
  change x ∈ KF T.K g.i ↔ g.split.proj _ = 1
  rw [← MonoidHom.mem_ker, GField.ker_proj]
  exact mem_KF _ _ _

def tone : T.Lock where
  H := KF T.K g.i
  normal := by rw [kernel]; infer_instance
  closed := (KF T.K g.i).isClosed

lemma allows [Evaluators T.K] [HasPicard T.K] [LevelPolicy T.K] [AuthenticPolicy g T.K]
    {S} (hs : g.S₀ ⊆ S) : (T.levelLock S).H ≤ (tone T g).H :=
  AuthenticPolicy.small g hs

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F)

variable [HorizontalLockAPI]

omit [GenericKit] [VelocityKit] [B.R.SlopeTensor] in
lemma sky_horizontal {N : Sky K B.R} (G : GLift N) [G.Good] :
    Horizontal B N g.split (G.InSub (tone T g).ambient.range) := by
  have := G.blue
  refine HorizontalLockAPI.horizontal _ _ _ ?_
  exact (kernel T g).le

include hf

lemma horizontal : Horizontal B f.sky g.split (f.lift.InSub (tone T g).ambient.range) := by
  have := hf.lift
  exact sky_horizontal T g f.lift

lemma slot_horizontal (w : PosReal) :
    Horizontal B (f.sky.pull (R w)) g.split (fun _ x =>
      f.lift.InSub (tone T g).ambient.range _ (EN.repeated x)) := by
  have := hf.lift
  exact sky_horizontal T g (f.lift.pull (R w))
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
