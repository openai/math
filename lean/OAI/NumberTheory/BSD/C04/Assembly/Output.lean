module

public import OAI.NumberTheory.BSD.C04.Packet.Relabel
public import OAI.NumberTheory.BSD.C04.RF.Closure
public import OAI.NumberTheory.BSD.C04.RF.Stage
public import OAI.NumberTheory.BSD.C04.Wall.Defs
public import OAI.NumberTheory.BSD.C04.D.Finish.Realization
public import OAI.NumberTheory.BSD.C04.D.Diagram

@[expose] public section

namespace OAI.NumberTheory.BSD.C04

open RankCircuits.EC OrderDual
open scoped HeckeWeil.AR.DualLen

variable [RFClosed]

structure Assembled (S : ArithSys) (E : Geo) (C : ℝ) (T : AgeError.Output)
    (ι : Type) [Finite ι] where
  W : WallSys ι ℚ (rfStage (S.goodEnv E)) 1
  triangle : W.Triangle
  budget (A) : (W.obj A).rf.DegreeBound C
  gen (A) (w : ℝ) : TapeSym ι (goodPrimes E) → ((W.obj A).rf.tape w).DCut
  gen_good (A w z) : ((W.obj A).rf.tape w).DGood (gen A w z)
  laws (A : Herm ι ℚ) (hA : A.PD) (w) (hw : 0 < w) :
    TapeLaws E C (A, w) ((W.obj A).rf.tape w).cost (S.tapeOverlap _) (gen A w)
  cheap (A : Herm ι ℚ) (hA : A.PD) (w) (hw : 0 < w) :
    TapeCheap .selected E C T (A, w) ((W.obj A).rf.tape w).cost (gen A w)
  eval (A) (B : Box) (w) (hw : B.m ≤ w) :
    gen A w (.box B) = toDual ((W.obj A).rf.eval B w).fiber.ker
  wall (a : Wall ι) (s : Thick ℚ)
    (A B : Herm ι ℚ) (h : B = A + s.val • a.sq ℚ) (w) :
    gen B w (.wall a s.val) =
      toDual (((W.D.single a s).run A B).rf.tape w).fiber.range
  project_rad (p : goodPrimes E) (A) (u w : ℝ) (h : u ≤ w)
    (z : TapeSym ι (goodPrimes E)) (hz : z.IsProfile)
    (hx : z.Valid E (A, u)) (hy : z.Valid E (A, w)) :
    ((W.obj A).rf.trad p h).fiber.map (ofDual (gen A u z)) ≤ ofDual (gen A w z)
  project_wall (a : Wall ι) (s : Thick ℚ)
    (A B : Herm ι ℚ) (w)
    (z : TapeSym ι (goodPrimes E)) (hz : z.IsProfile)
    (hx : z.Valid E (A, w)) (hy : z.Valid E (B, w)) :
    (((W.D.single a s).run A B).rf.tape w).fiber.map (ofDual (gen A w z)) ≤ ofDual (gen B w z)

end OAI.NumberTheory.BSD.C04
