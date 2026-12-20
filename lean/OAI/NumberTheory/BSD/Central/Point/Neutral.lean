module

public import OAI.NumberTheory.BSD.Central.Point.Basic
public import OAI.NumberTheory.BSD.Cat.Neutral.Basic
import OAI.NumberTheory.BSD.Central.Point.Exact
import OAI.NumberTheory.BSD.Cat.ExactCriteria
import OAI.NumberTheory.BSD.Cat.ScaleDefs

/-!
# Specialization of neutral objects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage Obj Bundle

variable {A : AC} [A.Tensor] (P : A.Point)

/-- Restriction to the neutral category. -/
@[implicit_reducible] def n : AddFun A.N P.D where
  obj X := P.obj (A.nb X)
  map f := P.map (A.nbMap f)
  map_id X := by rw [A.nbMap_id, P.map_id]
  map_comp g f := by rw [A.nbMap_comp, P.map_comp]
  map_add f g := by rw [A.nbMap_add, P.map_add]

variable {X Y : A.N.Obj}

theorem n_obj (X : A.N.Obj) :
    P.n.obj X = P.obj (A.nb X) := rfl

theorem n_map (f : X ⟶ₒ Y) :
    P.n.map f = P.map (A.nbMap f) := rfl

theorem n_mapIso (e : X ≅ₒ Y) :
    P.n.mapIso e = P.mapIso (A.nbIso e) := rfl

def nIso : (P.F.comp A.nC).NatIso P.n where
  app X := (P.link (A.nb X)).iso
  naturality f := (P.rel_map (A.nbMap f)).comm

instance : P.n.Vol where
  vol_obj X := P.vol_obj (A.nb X)

instance : P.n.Exact := by
  apply AddFun.Exact.of_short
  intro X Y Z f g h
  exact P.map_short (A.nC.map_short h)

instance : P.n.Faithful :=
  P.n.faithful_of_vol

theorem n_cut (U : X.Cut) :
    P.n.cut U = P.spec (A.nb X) (A.clearCut U) := by
  rw [AddFun.cut, P.n_map, A.nbMap_incl, P.range_map_incl]

theorem spec_nG_cut (U : X.Cut) :
    P.spec (A.nb X) (A.nG.cut U) = P.n.cut U := by
  rw [A.nG_cut, P.n_cut]

@[simp] theorem n_map_ofNbMap (f : A.nb X ⟶ᵦ A.nb Y) :
    P.n.map (A.ofNbMap X Y f) = P.map f := by
  rw [P.n_map, A.nbMap_ofNbMap]

@[simp] theorem n_mapIso_ofNbIso (e : A.nb X ≅ᵦ A.nb Y) :
    P.n.mapIso (A.ofNbIso X Y e) = P.mapIso e := by
  rw [P.n_mapIso, A.nbIso_ofNbIso]

variable {B D : A.Bundle} (h : B.Neutral) (k : D.Neutral)

theorem n_obj_nobj : P.n.obj (B.nobj h) = P.obj B := rfl

@[simp] theorem n_map_nhom (f : B ⟶ᵦ D) :
    P.n.map (f.nhom h k) = P.map f := by rw [P.n_map, A.nbMap_nhom]

@[simp] theorem n_mapIso_niso (e : B ≅ᵦ D) :
    P.n.mapIso (e.niso h k) = P.mapIso e := by rw [P.n_mapIso, A.nbIso_niso]

@[simp] theorem n_cut_ncut {U : B.Cut} (h : B.Clear U) :
    P.n.cut h.ncut = P.spec B U :=
  P.n_cut h.ncut

theorem genPoint_n (A : AC) [A.Tensor] :
    A.genPoint.n = A.nG := rfl

end OAI.NumberTheory.BSD.AC.Point
