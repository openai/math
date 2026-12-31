module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Junction
public import OAI.NumberTheory.Langlands.ExtensionRowFun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JunctionOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
public import OAI.NumberTheory.Langlands.RowFun.RowSGFunctor

/-! # The junction determines a monoidal re-framing in diagonal passages -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith

variable {I : Type} {U : UFrame I} {R S : Arith}
    {p : Passage U (fun _ => R) S} {m : Map R S} (d : Diagonal p m)
    {Γ : SG} {F : Regs Γ R} {G : Regs Γ S}
    (j : Carry.Junction p (fun _ => F) G)

namespace Arith.Diagonal

abbrev row (A : Row R.B) : RowBridge p (fun _ => A) (m.bundleR.row A) :=
  d.bridge A.bdl

def compare {A B} (q : RowBridge p (fun _ => A) B) : (m.bundleR.row A).Iso B :=
  Row.isoOfBdlObj ((d.row A).comp q)

theorem compare_akin {A B} (q : RowBridge p (fun _ => A) B) :
    (d.row A).Akin q (fun _ => .refl _) (d.compare q) :=
  ((d.row A).comp_hom q).symm

theorem row_iso {A B} (e : Row.Iso A B) :
    (d.row A).Akin (d.row B) (fun _ => e) (m.bundleR.rowIso e) :=
  d.mor _ _ _
private lemma row_via {A B C} (a : RowBridge p (fun _ => A) B)
    (b : RowBridge p (fun _ => A) C) (e : B.Iso C) (h : b = a.via e.bdlObj) :
    a.Akin b (fun _ => .refl _) e :=
  (a.comp_hom b).symm.trans (congrArg _ (show a.comp b = e.bdlObj by rw [h, a.comp_via]))

theorem row_mul (A B) :
    ((d.row A).prod (d.row B)).Akin (d.row _) (fun _ => .refl _) (m.bundleR.mulIso A B) :=
  row_via _ _ _ (d.tensor ..)

theorem row_unit :
    (RowBridge.one p).Akin (d.row _) (fun _ => .refl _) m.bundleR.unitIso :=
  row_via _ _ _ d.unit

end Arith.Diagonal

def Carry.Junction.compare :
    SGNat (F.toSGFun.seq m.bundleR.asSGFun) G.toSGFun where
  app A := d.compare (j.row A)
  natural e :=
    ((d.row_iso (F.iso e)).trans (d.compare_akin _)).agree
      ((d.compare_akin _).trans (j.iso e)) (by intro; simp)
  mul A B :=
    (((d.row_mul _ _).trans (d.row_iso (F.mulIso A B))).trans (d.compare_akin _)).agree
      (((d.compare_akin _).mul (d.compare_akin _)).trans (j.mul A B)) (by
        intro
        apply Row.Iso.ext
        simp
        change _ = (tMap (aid _) (aid _)).seq _
        simp)
  unit :=
    ((d.row_unit.trans (d.row_iso F.unitIso)).trans (d.compare_akin _)).agree j.unit (by intro; simp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections

