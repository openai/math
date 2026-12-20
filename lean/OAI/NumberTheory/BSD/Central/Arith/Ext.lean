module

public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Place
public import OAI.NumberTheory.BSD.Central.Arith.MapLinear
public import OAI.NumberTheory.BSD.Central.Arith.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.ArithSys
open Lit

structure ExtData (S T : ArithSys) (F : S.A.Strong T.A) where
  u_eq : T.coord.U = S.coord.U
  coord (X) : F.Link (S.coord.obj X) (T.coord.obj X)
  rel_map {X Y : Space} {f : X.Mat Y} (hf : f.Good ⊤) :
    (coord X).fiber.relHom (coord Y).fiber (S.coord.map f) (T.coord.map f)
  rel_unit :
    (coord .unit).fiber.relIso F.G.unitLink S.coord.unitIso.fiber T.coord.unitIso.fiber
  rel_tens (X Y : Space) :
    (coord (X.tens Y)).fiber.relIso ((coord X).fiber.tens (coord Y).fiber)
      (S.coord.tensIso X Y).fiber (T.coord.tensIso X Y).fiber
  line (d) :
    ∃ l : F.Link (S.coord.line d).bundle (T.coord.line d).bundle, l.fiber = F.G.unitLink
  here (r) : F.BarePlaceLink (S.coord.here r) (T.coord.here r)
  rat (p) : F.PlaceLink (S.rat p) (T.rat p)
  spot {K : Amb} [NumberField K] {p} (v : Spot K p) : F.PlaceLink (S.spot v) (T.spot v)
  linear : F.Linear S.k T.k

structure Ext (S T : ArithSys) where
  F : S.A.Strong T.A
  data : ExtData S T F

namespace Ext

variable {S T : ArithSys} (e : S.Ext T)

/-- Links on the coordinate bundles. -/
abbrev coord (X) : e.F.Link (S.coord.obj X) (T.coord.obj X) := e.data.coord X

include e in
theorem u_eq : T.coord.U = S.coord.U := e.data.u_eq

theorem rel_map {X Y : Space} {f : X.Mat Y} (hf : f.Good ⊤) :
    (e.coord X).fiber.relHom (e.coord Y).fiber (S.coord.map f) (T.coord.map f) :=
  e.data.rel_map hf

theorem rel_unit :
    (e.coord .unit).fiber.relIso e.F.G.unitLink S.coord.unitIso.fiber T.coord.unitIso.fiber :=
  e.data.rel_unit

theorem rel_tens (X Y : Space) :
    (e.coord (X.tens Y)).fiber.relIso ((e.coord X).fiber.tens (e.coord Y).fiber)
      (S.coord.tensIso X Y).fiber (T.coord.tensIso X Y).fiber :=
  e.data.rel_tens X Y

theorem line (d) :
    ∃ l : e.F.Link (S.coord.line d).bundle (T.coord.line d).bundle, l.fiber = e.F.G.unitLink :=
  e.data.line d

theorem here (r) : e.F.BarePlaceLink (S.coord.here r) (T.coord.here r) := e.data.here r

theorem rat (p) : e.F.PlaceLink (S.rat p) (T.rat p) := e.data.rat p

theorem place (p) : e.F.PlaceLink (S.place p) (T.place p) := e.rat (some p)

theorem spot {K : Amb} [NumberField K] {p} (v : Spot K p) :
    e.F.PlaceLink (S.spot v) (T.spot v) := e.data.spot v

theorem linear : e.F.Linear S.k T.k := e.data.linear

end Ext
end OAI.NumberTheory.BSD.ArithSys
