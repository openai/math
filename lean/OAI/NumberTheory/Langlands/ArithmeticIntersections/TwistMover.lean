module

public import OAI.NumberTheory.Langlands.Mover
import OAI.NumberTheory.Langlands.GatherSwap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.AddShift
public import OAI.CategoryTheory.Langlands.SwapRight
public import OAI.NumberTheory.Langlands.RenewalTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMover

/-!
# Spectators for twists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : Place R) (a : ℝ)
variable {W : Ac} [Tensor W] (F : TFun W R.B)

def shiftMover : (v.addShift a).Mover F F where
  app X P := (tSwapRight X (R.obj (F P)) (v.lineBundle a).obj).hom

theorem coh_shiftMover : (v.shiftMover a F).Coh where
  iso X _ := (tSwapRight X _ _).hom_isIso
  natural f g := tSwapRight_nat f (R.obj.map (F.map g)) (aid _)
  assoc X P Q := F.gather_swap X (v.lineBundle a).obj P Q
  unit X := F.dropWire_swap X (v.lineBundle a).obj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open Arith

variable {R : Arith} [R.NeutralTensor]
variable {G : Type} [Group G]
variable {P : PrimePlaces R} [TopologicalSpace G] (m : PrimeMotion P G)
variable (close : Bool) (v : Place R) (c : ℝ) (z : TimeGroup G)

def twistMover : (m.twist close v c).Mover (m.horiz close).F R.nInclT :=
  (m.horiz close).realize.mover.seq (v.shiftMover _ _)

def movedMover : (m.moved close v c z).Mover (m.horiz close).F R.nInclT :=
  (m.D.translate close z).mover.seq (m.twistMover close v _)

theorem coh_twistMover : (m.twistMover close v c).Coh :=
  (m.horiz close).realize.coh_mover.seq (v.coh_shiftMover _ _)

theorem coh_movedMover : (m.movedMover close v c z).Coh :=
  (m.D.translate close z).coh_mover.seq (m.coh_twistMover close v _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
