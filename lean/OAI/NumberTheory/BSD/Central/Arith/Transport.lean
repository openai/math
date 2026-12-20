module

public import OAI.NumberTheory.BSD.C03.Transport.Place
public import OAI.NumberTheory.BSD.Central.Arith.TransportLinear
public import OAI.NumberTheory.BSD.Central.Arith.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.ArithSys
open Lit

variable {ι : Type*}

structure TransportData {u : Ultrafilter ι} (S : ι → ArithSys) (T : ArithSys)
    (F : AC.Transport u (fun i => (S i).A) T.A) where
  u_eq : T.coord.U = u.bind (fun i => (S i).coord.U)
  coord (X) : F.Link (fun i => (S i).coord.obj X) (T.coord.obj X)
  rel_map {X Y : Space} {f : X.Mat Y} (hf : f.Good ⊤) :
    (coord X).fiber.relHom (coord Y).fiber (fun i => (S i).coord.map f) (T.coord.map f)
  rel_unit :
    (coord .unit).fiber.relIso F.G.unitLink
      (fun i => (S i).coord.unitIso.fiber) T.coord.unitIso.fiber
  rel_tens (X Y : Space) :
    (coord (X.tens Y)).fiber.relIso ((coord X).fiber.tens (coord Y).fiber)
      (fun i => ((S i).coord.tensIso X Y).fiber) (T.coord.tensIso X Y).fiber
  line (d) :
    ∃ l : F.Link (fun i => ((S i).coord.line d).bundle) (T.coord.line d).bundle,
      l.fiber = F.G.unitLink
  here (r) : F.BarePlaceLink (fun i => (S i).coord.here r) (T.coord.here r)
  rat (p) : F.PlaceLink (fun i => (S i).rat p) (T.rat p)
  spot {K : Amb} [NumberField K] {p} (v : Spot K p) : F.PlaceLink (fun i => (S i).spot v) (T.spot v)
  linear : F.Linear (fun i => (S i).k) T.k

structure Transport (u : Ultrafilter ι) (S : ι → ArithSys) (T : ArithSys) where
  F : AC.Transport u (fun i => (S i).A) T.A
  data : TransportData S T F

namespace Transport

variable {u : Ultrafilter ι} {S : ι → ArithSys} {T : ArithSys} (e : Transport u S T)

/-- Links on the coordinate bundles. -/
abbrev coord (X) : e.F.Link (fun i => (S i).coord.obj X) (T.coord.obj X) := e.data.coord X

include e in
theorem u_eq : T.coord.U = u.bind (fun i => (S i).coord.U) := e.data.u_eq

theorem rel_map {X Y : Space} {f : X.Mat Y} (hf : f.Good ⊤) :
    (e.coord X).fiber.relHom (e.coord Y).fiber (fun i => (S i).coord.map f) (T.coord.map f) :=
  e.data.rel_map hf

theorem rel_unit :
    (e.coord .unit).fiber.relIso e.F.G.unitLink
      (fun i => (S i).coord.unitIso.fiber) T.coord.unitIso.fiber :=
  e.data.rel_unit

theorem rel_tens (X Y : Space) :
    (e.coord (X.tens Y)).fiber.relIso ((e.coord X).fiber.tens (e.coord Y).fiber)
      (fun i => ((S i).coord.tensIso X Y).fiber) (T.coord.tensIso X Y).fiber :=
  e.data.rel_tens X Y

theorem line (d) :
    ∃ l : e.F.Link (fun i => ((S i).coord.line d).bundle) (T.coord.line d).bundle,
      l.fiber = e.F.G.unitLink :=
  e.data.line d

theorem here (r) : e.F.BarePlaceLink (fun i => (S i).coord.here r) (T.coord.here r) := e.data.here r

theorem rat (p) : e.F.PlaceLink (fun i => (S i).rat p) (T.rat p) := e.data.rat p

theorem place (p) : e.F.PlaceLink (fun i => (S i).place p) (T.place p) := e.rat (some p)

theorem spot {K : Amb} [NumberField K] {p} (v : Spot K p) :
    e.F.PlaceLink (fun i => (S i).spot v) (T.spot v) := e.data.spot v

theorem linear : e.F.Linear (fun i => (S i).k) T.k := e.data.linear

abbrev IsLimit := e.F.IsLimit

end Transport
end OAI.NumberTheory.BSD.ArithSys
