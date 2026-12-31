module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.HorizAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.RegsNeutral
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.MotionArtin

/-! Wave criterion with action on flags. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open EN ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [HaveSun] [B.R.Full]
    {K : LabelKit} {N : Sky K B.R}
    (T : Tower B) [T.D.sub.sys.Complete]

def Rotates (G : GLift N) : Prop :=
  ∀ (t : PosReal) (E : GField) {A} (x : TimeGroup Gal(E/ℚ) → State N.gen A),
    Horizontal.Wave B N E x →
    ∃ f : T.D.sub.sys.Flag ((G.regs t).onNeutral A),
      ∀ z : T.Z,
        T.D.sub.incl.flag ((T.D.action.act z).flag f) =
          G.flag t (x (TimeGroup.map (GalCompact.artin T.K E) z))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
