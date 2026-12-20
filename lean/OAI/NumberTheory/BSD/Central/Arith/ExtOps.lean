module

public import OAI.NumberTheory.BSD.Central.Arith.Ext
public import OAI.NumberTheory.BSD.C03.Strong.Ops
public import OAI.NumberTheory.BSD.C03.Place.Link

/-! # Identity and composition (arithmetic systems)

Matching Strong: left identity is definitional. Right identity
and associativity need proofs. The coordinate links for composition
are given by the composition of the links.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.ArithSys.Ext

variable {S T V W : ArithSys}

@[implicit_reducible]
def id (S : ArithSys) : S.Ext S where
  F := .id S.A
  data := {
    u_eq := rfl
    coord := fun _ => AC.Map.Link.id _
    rel_map := fun _ => AddFun.Link.id_map _
    rel_unit := AddFun.Link.id_map _
    rel_tens := fun X Y => by
      let u := S.coord.obj X
      let v := S.coord.obj Y
      let w := S.coord.obj (X.tens Y)
      let a := (S.coord.tensIso X Y).fiber
      change (AddFun.Link.id w.fiber).relIso
        ((AddFun.Link.id u.fiber).tens (.id v.fiber)) a a
      rw [AddFun.Link.tens_id]
      exact AddFun.Link.id_map _
    line := fun _ => ⟨AC.Map.Link.id _, rfl⟩
    here := fun _ => AC.Map.BarePlaceLink.id _
    rat := fun _ => AC.Map.PlaceLink.id _
    spot := fun _ => AC.Map.PlaceLink.id _
    linear := AC.Map.Linear.id
  }

@[implicit_reducible]
def comp (f : T.Ext V) (e : S.Ext T) : S.Ext V where
  F := f.F.comp e.F
  data := {
    u_eq := f.u_eq.trans e.u_eq
    coord := fun X => (f.coord X).comp (e.coord X)
    rel_map := fun h => (e.rel_map h).trans (f.rel_map h)
    rel_unit := e.rel_unit.trans_link f.rel_unit
    rel_tens := fun X Y => by
      have h := (e.rel_tens X Y).trans_link (f.rel_tens X Y)
      rw [AddFun.Link.tens_comp] at h
      exact h
    line := fun d => by
      obtain ⟨l, hl⟩ := e.line d
      obtain ⟨m, hm⟩ := f.line d
      refine ⟨m.comp l, ?_⟩
      change m.fiber.comp l.fiber = _
      rw [hl, hm]
      rfl
    here := fun r => (f.here r).comp (e.here r)
    rat := fun p => (f.rat p).comp (e.rat p)
    spot := fun v => (f.spot v).comp (e.spot v)
    linear := f.linear.comp e.linear
  }

theorem ext {e f : S.Ext T} (h : e.F = f.F)
    (hc : ∀ X, HEq (e.coord X).obj (f.coord X).obj) : e = f := by
  rcases e with ⟨E, _, a, _⟩
  rcases f with ⟨F, _, b, _⟩
  cases h
  have : a = b := funext fun X => AC.Map.Link.ext (eq_of_heq (hc X))
  cases this
  rfl

theorem id_comp (e : S.Ext T) : (id T).comp e = e := rfl

theorem comp_id (e : S.Ext T) : e.comp (id S) = e :=
  ext e.F.comp_id fun X => heq_of_eq (e.coord X).obj.comp_id

theorem comp_assoc (g : V.Ext W) (f : T.Ext V) (e : S.Ext T) :
    (g.comp f).comp e = g.comp (f.comp e) :=
  ext (g.F.comp_assoc f.F e.F) fun X =>
    heq_of_eq ((g.coord X).obj.assoc (f.coord X).obj (e.coord X).obj)

end OAI.NumberTheory.BSD.ArithSys.Ext
