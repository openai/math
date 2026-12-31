module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenRun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Pull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System

/-! # Physical systems from Gaussian lifts on a giant kit -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith Persistence

variable {K : LabelKit} {R : Arith}

@[implicit_reducible]
def Regs.physical (F : Regs K.groupoid R) (A : RateAtlas K) :
    Regs PhysSG R where
  obj x := F.obj (PhysSG.obj A x)
  map f := F.map (PhysSG.map A f)
  map_id _ := F.map_id _
  map_seq _ _ := F.map_seq ..
  mul x y := F.mul (PhysSG.obj A x) (PhysSG.obj A y)
  unit := F.unit
  mul_nat f g := F.mul_nat (PhysSG.map A f) (PhysSG.map A g)
  assoc _ _ _ := F.assoc ..
  braid _ _ := F.braid ..
  lunit _ := F.lunit ..
  runit _ := F.runit ..
  neutral _ := F.neutral _
  dim _ := F.dim _

variable [HaveSys]

def GLift.horizon [LengthComplete R.G] {N : Sky K R}
    (G : GLift N) (v : R.Place) : Horizon v (G.regs 1) where
  loc := N.loc v
  fiber := N.fiber
  reg := N.reg
  eval := N.eval
  rep := G.loc 1 v
  image := G.fiber 1

lemma GLift.horizon_valid [Coherent R] {N : Sky K R}
    (G : GLift N) [G.Sound] (v : R.Place) : (G.horizon v).Valid where
  good := letI := G.blue; N.evalGood v
  sections := G.sections 1
  eval ω := G.eval 1 ω
  regular := G.reg_iff 1
  law ω {_} x y := by simpa using! G.fiberLaw 1 ω x y

variable {B : Base} [LengthComplete B.R.G] {N : Sky K B.R} {A : RateAtlas K}
  {T : Meters.Script finiteKit}

def Sky.Screen.system (M : Screen B N (T.multi A)) (G : GLift N) : System B T where
  regs := (G.regs 1).physical A
  run w := (M.slot w).run (G.pull (A w)) 1
  states w p := (G.pull (A w)).horizon (B.prime p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections

