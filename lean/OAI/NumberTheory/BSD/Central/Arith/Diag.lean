module

public import OAI.NumberTheory.BSD.Central.Arith.ExtOps
public import OAI.NumberTheory.BSD.Central.Arith.Transport
public import OAI.NumberTheory.BSD.C03.Strong.PlaceSingle

/-!
# Diagonal and singleton

Over an AC transport: if both it and a family of extensions respect
arithmetic systems then so does the diagonal strong extension. Its
comparison on coordinates is the unique one compatible with those
of the individual extensions and the transport.

And an extension can always be viewed as a transport.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Filter

namespace OAI.NumberTheory.BSD.ArithSys
open Lit

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι} {U T : ArithSys} {S : ι → ArithSys}
    (P : Transport u S T) (e : ∀ i, U.Ext (S i))

theorem bind_const {α : Type*} (u : Ultrafilter ι) (v : Ultrafilter α) :
    u.bind (fun _ => v) = v := by
  ext s
  exact eventually_const (f := u.toFilter)

section

variable {F : U.A.Strong T.A} (d : P.F.Accompanies F fun i => (e i).F)

@[implicit_reducible]
def accompanyingData : ExtData U T F where
  u_eq := P.u_eq.trans (by rw [funext fun i => (e i).u_eq, bind_const])
  coord X := d.right (fun i => (e i).coord X) (P.coord X)
  rel_map hf := ((d.compat_right _ _).fiber.relHom_iff (d.compat_right _ _).fiber
    (fun i => (e i).rel_map hf)).mpr (P.rel_map hf)
  rel_unit := ((d.compat_right _ _).fiber.relHom_iff d.monoidalG.unit
    (fun i => (e i).rel_unit.hom)).mpr P.rel_unit.hom
  rel_tens X Y := ((d.compat_right _ _).fiber.relHom_iff
    (d.monoidalG.tens (d.compat_right _ _).fiber (d.compat_right _ _).fiber)
    (fun i => ((e i).rel_tens X Y).hom)).mpr (P.rel_tens X Y).hom
  line D := by
    choose l hl using fun i => (e i).line D
    obtain ⟨b,hb⟩ := P.line D
    refine ⟨d.right l b, ?_⟩
    rw [d.right_fiber, funext hl, hb]
    exact d.monoidalG.unit.right_eq
  here r := d.barePlaceLink (fun i => (e i).here r) (P.here r)
  rat p := d.placeLink (fun i => (e i).rat p) (P.rat p)
  spot v := d.placeLink (fun i => (e i).spot v) (P.spot v)
  linear := ⟨d.C.linear P.linear.C (fun i => (e i).linear.C),
    d.G.linear P.linear.G (fun i => (e i).linear.G)⟩

theorem compat_accompanyingData (X : Space) :
    d.Compat (fun i => (e i).coord X) ((P.accompanyingData e d).coord X) (P.coord X) :=
  d.compat_right _ _

end

@[implicit_reducible]
def diag : U.Ext T where
  F := P.F.diag fun i => (e i).F
  data := P.accompanyingData e (P.F.diagAccompanies _)

abbrev diagAccompanies : P.F.Accompanies (P.diag e).F (fun i => (e i).F) :=
  P.F.diagAccompanies _

theorem compat_diag (X : Space) :
    (P.diagAccompanies e).Compat (fun i => (e i).coord X) ((P.diag e).coord X) (P.coord X) :=
  (P.diagAccompanies e).compat_right _ _

section
variable (Q : Transport u (fun _ => U) T)

@[implicit_reducible]
def diagId : U.Ext T := Q.diag fun _ => Ext.id U

abbrev diagIdAccompanies :
    Q.F.Accompanies Q.diagId.F (fun _ => AC.Strong.id U.A) :=
  Q.F.diagIdAccompanies

theorem compat_diagId (X : Space) :
    Q.diagIdAccompanies.Compat (fun _ => .id (U.coord.obj X)) (Q.diagId.coord X) (Q.coord X) :=
  Q.compat_diag (fun _ => Ext.id U) X

end

end Transport

variable {S T : ArithSys}

@[implicit_reducible]
def Ext.transport (e : S.Ext T) : Transport (pure ()) (fun _ => S) T where
  F := e.F.transport
  data := {
    u_eq := e.u_eq.trans (Transport.bind_const _ _).symm
    coord X := (e.coord X).single
    rel_map hf := e.rel_map hf
    rel_unit := e.rel_unit
    rel_tens X Y := e.rel_tens X Y
    line D := by
      obtain ⟨l,h⟩ := e.line D
      exact ⟨l.single, congrArg AddFun.Link.transport h⟩
    here r := (e.here r).single
    rat p := (e.rat p).single
    spot v := (e.spot v).single
    linear := {
      C := { rel_scalar l r := e.linear.C.rel_scalar l.desingle r }
      G := { rel_scalar l r := e.linear.G.rel_scalar l.desingle r }
    }
  }

@[implicit_reducible]
def TransportData.extData {F : S.A.Strong T.A}
    (d : TransportData (fun _ => S) T F.transport) : ExtData S T F :=
  (Transport.mk F.transport d).accompanyingData (fun _ => Ext.id S) F.accompanies

end OAI.NumberTheory.BSD.ArithSys
