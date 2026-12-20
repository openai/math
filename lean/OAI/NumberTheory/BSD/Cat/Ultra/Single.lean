module

import OAI.NumberTheory.BSD.Cat.LinkCut
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-!
# Transport on a singleton

Any additive functor `F` is a `Transport` on `Unit`. Links convert back and forth
definitionally on the underlying iso, map and cut transfer. Exactness and
monoidal structures are inherited.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C D : Stage} {F : AddFun C D} {X Y : C.Obj} {x y : D.Obj}

@[implicit_reducible] def AddFun.transport (F : AddFun C D) :
    Transport (fun _ : Unit => C) D where
  adm _ := True
  adm_prod _ _ := trivial
  adm_zero _ := trivial
  adm_iso _ _ := trivial
  obj {X} _ := F.obj (X ())
  map _ _ f := F.map (f ())
  map_id _ := F.map_id _
  map_add _ _ f g := F.map_add (f ()) (g ())
  map_comp _ _ _ g f := F.map_comp (g ()) (f ())

@[simp] theorem AddFun.transport_adm (F : AddFun C D) (X) : F.transport.adm X := trivial

instance [F.Exact] : F.transport.Exact where
  adm_sub _ _ := trivial
  adm_quot _ _ := trivial
  map_exact _ _ _ _ _ h := F.map_exact (h ())

def AddFun.Link.transport (l : F.Link X x) : F.transport.Link (fun _ => X) x :=
  ⟨trivial, l.iso⟩

def Transport.Link.desingle {X} (l : F.transport.Link X x) : F.Link (X ()) x :=
  ⟨l.iso⟩

namespace AddFun.Link
variable (l : F.Link X x) (m : F.Link Y y)

@[simp] theorem desingle_transport : l.transport.desingle = l := rfl

theorem transport_iso : l.transport.iso = l.iso := rfl

@[simp] theorem transport_map (f) :
    l.transport.map m.transport f = l.map m (f ()) := rfl

@[simp] theorem transport_cut [F.Exact] (U) :
    l.transport.cut U = l.cut (U ()) := rfl

@[simp] theorem transport_relHom (f f') :
    l.transport.relHom m.transport f f' ↔ l.relHom m (f ()) f' := .rfl

@[simp] theorem transport_relCut [F.Exact] (U u) :
    l.transport.relCut U u ↔ l.relCut (U ()) u := .rfl

@[simp] theorem transport_relIso (f f') :
    l.transport.relIso m.transport f f' ↔ l.relIso m (f ()) f' := .rfl

end AddFun.Link

namespace Transport.Link
variable {X : Unit → C.Obj} (l : F.transport.Link X x)

theorem desingle_iso : l.desingle.iso = l.iso := rfl
@[simp] theorem transport_desingle : l.desingle.transport = l := rfl

end Transport.Link

theorem AddFun.transport_limit (F : AddFun C D) [F.Vol] (u : Ultrafilter Unit) :
    F.transport.Limit u where
  scale_pos _ := zero_lt_one
  tendsto_vol {X x} l := by
    rw [l.desingle.vol]
    simp only [Pi.one_apply, one_mul]
    exact tendsto_const_nhds

theorem AddFun.id_ultra (C : Stage) [C.Strict] (u : Ultrafilter Unit) :
    (id C).transport.Ultra u where
  toLimit := (id C).transport_limit _
  strict := inferInstance
  adm _ := trivial
  lift x := ⟨_, ⟨(Link.id x).transport⟩⟩
  cut_surj {X x} l := by
    intro V
    let e : X () ≅ₒ x := l.iso
    refine ⟨fun _ => e.hom.comap V, ?_⟩
    change e.hom.map (e.hom.comap V).incl.range = V
    rw [Cut.range_incl, Hom.map_comap_of_surjective e.surjective]

variable [C.Tensor] [D.Tensor] [F.Monoidal]

instance : F.transport.Monoidal where
  unit := F.unitLink.transport
  tens l m := (l.desingle.tens m.desingle).transport
  rel_tens {X X' Y Y' x x' y y' l l' m m' f g a b} h k := by
    change l.desingle.relHom l'.desingle (f ()) a at h
    change m.desingle.relHom m'.desingle (g ()) b at k
    exact h.tens k
  rel_assoc l m n := l.desingle.rel_assoc m.desingle n.desingle
  rel_braid l m := l.desingle.rel_braid m.desingle
  rel_unitLeft l := l.desingle.rel_unitLeft
  rel_unitRight l := l.desingle.rel_unitRight

theorem AddFun.Link.transport_tens (l : F.Link X x) (m : F.Link Y y) :
    (l.tens m).transport = l.transport.tens m.transport := rfl

theorem AddFun.transport_unitLink :
    F.unitLink.transport = F.transport.unitLink := rfl

end OAI.NumberTheory.ShaFiniteness.Stage
