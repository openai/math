module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArrayMor

/-!
# Arrays of tapes

Array amplifications. Data only. Strictly identity at `Mat.one`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith Packet

variable {R : Arith}

namespace TapeSource

def arrayMult (t : TapeSource R) (a : Mat) : ℝ :=
  match a with
  | .u => t.mult
  | a => Fintype.card (Idx a) * t.mult

@[implicit_reducible] def array (t : TapeSource R) (a : Mat) : TapeSource R where
  mult := t.arrayMult a
  T w := (t.T w).array a

theorem array_mult (t : TapeSource R) (a : Mat) :
    (t.array a).mult = Fintype.card (Idx a) * t.mult := by
  cases a
  case u =>
    change t.mult = Fintype.card (Idx Mat.one) * t.mult
    simp
  all_goals rfl

end TapeSource

variable {P : PrimePlaces R} {L : ℝ}

namespace Tape

variable (t : Tape P L) (a : Mat)

@[implicit_reducible] def array : Tape P L where
  toTapeSource := t.toTapeSource.array a
  uses := t.uses
  S B w := (t.S B w).array a
  ev B w := Bundle.objArrayHom (t.T w) (t.S B w) (t.ev B w) a
  res B C w := Bundle.objArrayHom (t.S B w) (t.S C w) (t.res B C w) a
  radT p u w := Bundle.objArrayHom (t.T u) (t.T w) (t.radT p u w) a
  radS p B u w := Bundle.objArrayHom (t.S B u) (t.S B w) (t.radS p B u w) a
  cross p B C w i j := (P.place p).arrayHom i j (t.S B w) (t.S C w) (t.cross p B C w i j) a

@[simp] theorem array_one : t.array Mat.one = t := rfl

theorem array_mult :
    (t.array a).mult = Fintype.card (Idx a) * t.mult := TapeSource.array_mult ..

theorem array_T (w) : (t.array a).T w = (t.T w).array a := rfl
theorem array_S (B w) : (t.array a).S B w = (t.S B w).array a := rfl

theorem array_ev (B w) :
    (t.array a).ev B w =
      Bundle.objArrayHom (t.T w) (t.S B w) (t.ev B w) a := rfl

theorem array_evG (B w) :
    (t.array a).evG B w =
      Bundle.genArrayHom (t.T w) (t.S B w) (t.evG B w) a :=
  Bundle.map_objArrayHom (t.T w) (t.S B w) (t.ev B w) a

theorem array_res (B C w) :
    (t.array a).res B C w =
      Bundle.objArrayHom (t.S B w) (t.S C w) (t.res B C w) a := rfl

theorem array_resG (B C w) :
    (t.array a).resG B C w =
      Bundle.genArrayHom (t.S B w) (t.S C w) (t.resG B C w) a :=
  Bundle.map_objArrayHom (t.S B w) (t.S C w) (t.res B C w) a

theorem array_radT (p u w) :
    (t.array a).radT p u w =
      Bundle.objArrayHom (t.T u) (t.T w) (t.radT p u w) a := rfl

theorem array_radTG (p u w) :
    (t.array a).radTG p u w =
      Bundle.genArrayHom (t.T u) (t.T w) (t.radTG p u w) a :=
  Bundle.map_objArrayHom (t.T u) (t.T w) (t.radT p u w) a

theorem array_radS (p B u w) :
    (t.array a).radS p B u w =
      Bundle.objArrayHom (t.S B u) (t.S B w) (t.radS p B u w) a := rfl

theorem array_radSG (p B u w) :
    (t.array a).radSG p B u w =
      Bundle.genArrayHom (t.S B u) (t.S B w) (t.radSG p B u w) a :=
  Bundle.map_objArrayHom (t.S B u) (t.S B w) (t.radS p B u w) a

theorem array_cross (p B C w i j) :
    (t.array a).cross p B C w i j =
      (P.place p).arrayHom i j (t.S B w) (t.S C w) (t.cross p B C w i j) a := rfl

end Tape

namespace ETape

variable (t : ETape P L) (a : Mat)

@[implicit_reducible] def array : ETape P L where
  toTapeSource := t.toTapeSource.array a
  S B w := (t.S B w).array a
  ev B w := Bundle.objArrayHom (t.S B w) (t.T w) (t.ev B w) a
  res B C w := Bundle.objArrayHom (t.S C w) (t.S B w) (t.res B C w) a
  radT p u w := Bundle.objArrayHom (t.T w) (t.T u) (t.radT p u w) a
  radS p B u w := Bundle.objArrayHom (t.S B w) (t.S B u) (t.radS p B u w) a
  cross p B C w i j := (P.place p).arrayHom i j (t.S C w) (t.S B w) (t.cross p B C w i j) a

@[simp] theorem array_one : t.array Mat.one = t := rfl

theorem array_mult :
    (t.array a).mult = Fintype.card (Idx a) * t.mult := TapeSource.array_mult ..

theorem array_T (w) : (t.array a).T w = (t.T w).array a := rfl
theorem array_S (B w) : (t.array a).S B w = (t.S B w).array a := rfl

theorem array_ev (B w) :
    (t.array a).ev B w =
      Bundle.objArrayHom (t.S B w) (t.T w) (t.ev B w) a := rfl

theorem array_evG (B w) :
    (t.array a).evG B w =
      Bundle.genArrayHom (t.S B w) (t.T w) (t.evG B w) a :=
  Bundle.map_objArrayHom (t.S B w) (t.T w) (t.ev B w) a

theorem array_res (B C w) :
    (t.array a).res B C w =
      Bundle.objArrayHom (t.S C w) (t.S B w) (t.res B C w) a := rfl

theorem array_resG (B C w) :
    (t.array a).resG B C w =
      Bundle.genArrayHom (t.S C w) (t.S B w) (t.resG B C w) a :=
  Bundle.map_objArrayHom (t.S C w) (t.S B w) (t.res B C w) a

theorem array_radT (p u w) :
    (t.array a).radT p u w =
      Bundle.objArrayHom (t.T w) (t.T u) (t.radT p u w) a := rfl

theorem array_radTG (p u w) :
    (t.array a).radTG p u w =
      Bundle.genArrayHom (t.T w) (t.T u) (t.radTG p u w) a :=
  Bundle.map_objArrayHom (t.T w) (t.T u) (t.radT p u w) a

theorem array_radS (p B u w) :
    (t.array a).radS p B u w =
      Bundle.objArrayHom (t.S B w) (t.S B u) (t.radS p B u w) a := rfl

theorem array_radSG (p B u w) :
    (t.array a).radSG p B u w =
      Bundle.genArrayHom (t.S B w) (t.S B u) (t.radSG p B u w) a :=
  Bundle.map_objArrayHom (t.S B w) (t.S B u) (t.radS p B u w) a

theorem array_cross (p B C w i j) :
    (t.array a).cross p B C w i j =
      (P.place p).arrayHom i j (t.S C w) (t.S B w) (t.cross p B C w i j) a := rfl

end ETape

end OAI.NumberTheory.Langlands.ArithmeticIntersections
