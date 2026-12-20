module

public import OAI.NumberTheory.BSD.C03.Strong.Monoidal
public import OAI.NumberTheory.BSD.C03.Strong.Link
public import OAI.NumberTheory.BSD.Cat.SquareTensor
public import OAI.NumberTheory.BSD.Cat.NaryCompose
public import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Tensor operations for arithmetic maps
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' A'' : AC} [A.Tensor] [A'.Tensor] [A''.Tensor]
variable (F : Map A A') [F.Monoidal]
variable {W X Y Z : A.Bundle} {w x y z : A'.Bundle}

instance : (id A).Monoidal where
  monoidalG := inferInstanceAs (AddFun.id A.G).Monoidal
  monoidalC := inferInstanceAs (AddFun.id A.C).Monoidal
  monoidalSq := AddFun.Square.isMonoidal_refl _

instance (H : Map A' A'') [H.Monoidal] : (H.comp F).Monoidal where
  monoidalG := inferInstanceAs (H.G.comp F.G).Monoidal
  monoidalC := inferInstanceAs (H.C.comp F.C).Monoidal
  monoidalSq :=
    AddFun.Square.IsMonoidal.horiz F.monoidal_sq H.monoidal_sq

@[implicit_reducible, xfer] def unitLink : F.Link A.unit A'.unit where
  obj := F.C.unitLink
  fiber := F.G.unitLink
  comm := F.sq.compat_unit F.monoidal_sq

@[acproj] theorem unitLink_obj : F.unitLink.obj = F.C.unitLink := rfl
@[acproj] theorem unitLink_fiber : F.unitLink.fiber = F.G.unitLink := rfl

theorem unit_id : (id A).unitLink = .id _ :=
  Link.ext (AddFun.unit_id _)

theorem unit_comp (H : Map A' A'') [H.Monoidal] (F : Map A A') [F.Monoidal] :
    H.unitLink.comp F.unitLink = (H.comp F).unitLink := rfl

namespace Link

variable {F} {H : Map A' A''} [H.Monoidal] {a b : A''.Bundle}
variable (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z)

@[implicit_reducible, xfer] def tens : F.Link (X ⊗ᵦ Y) (x ⊗ᵦ y) where
  obj := l.obj.tens m.obj
  fiber := l.fiber.tens m.fiber
  comm := l.comm.tens m.comm F.monoidal_sq

@[acproj] theorem tens_obj : (l.tens m).obj = l.obj.tens m.obj := rfl
@[acproj] theorem tens_fiber : (l.tens m).fiber = l.fiber.tens m.fiber := rfl

theorem tens_id (X Y : A.Bundle) : (id X).tens (id Y) = id _ :=
  ext (AddFun.Link.tens_id _ _)

theorem tens_comp (k : H.Link x a) (k' : H.Link y b) (l : F.Link X x) (m : F.Link Y y) :
    (k.tens k').comp (l.tens m) = (k.comp l).tens (k'.comp m) :=
  ext (AddFun.Link.tens_comp _ _ _ _)

@[xfer] theorem rel_assoc :
    ((l.tens m).tens n).relIso (l.tens (m.tens n)) (X.assoc Y Z) (x.assoc y z) :=
  l.obj.rel_assoc m.obj n.obj

@[xfer] theorem rel_braid : (l.tens m).relIso (m.tens l) (X.braid Y) (x.braid y) :=
  l.obj.rel_braid m.obj

@[xfer] theorem rel_unitLeft : (F.unitLink.tens l).relIso l X.unitLeft x.unitLeft :=
  l.obj.rel_unitLeft

@[xfer] theorem rel_unitRight : (l.tens F.unitLink).relIso l X.unitRight x.unitRight :=
  l.obj.rel_unitRight

variable {l m n} {o : F.Link W w}

@[xfer] theorem relHom.tens {f f' g g'} (h : o.relHom m f f') (k : l.relHom n g g') :
    (o.tens l).relHom (m.tens n) (f.tens g) (f'.tens g') :=
  h.obj.tens k.obj

@[xfer] theorem relIso.tens {f f' g g'} (h : o.relIso m f f') (k : l.relIso n g g') :
    (o.tens l).relIso (m.tens n) (f.tens g) (f'.tens g') :=
  h.hom.tens k.hom

section
variable {d : ℕ}
variable {S : Fin d → A.Bundle} {s : Fin d → A'.Bundle} (k : ∀ i, F.Link (S i) (s i))

@[xfer, implicit_reducible] def pack : F.Link (.pack S) (.pack s) where
  obj := .pack fun i => (k i).obj
  fiber := .pack fun i => (k i).fiber
  comm := by
    change F.sq.Compat (.pack fun i => (S i).link) (.pack fun i => (s i).link)
      (.pack fun i => (k i).obj) (.pack fun i => (k i).fiber)
    unfold AddFun.Square.Compat
    rw [AddFun.Link.comp_pack, AddFun.Link.comp_pack, AddFun.Link.pull_pack _ _ F.monoidal_sq]
    exact congrArg AddFun.Link.pack (funext fun i => (k i).comm)

@[acproj] theorem pack_obj : (pack k).obj = .pack fun i => (k i).obj := rfl
@[acproj] theorem pack_fiber : (pack k).fiber = .pack fun i => (k i).fiber := rfl

theorem pack_id (S : Fin d → A.Bundle) : pack (fun i => id (S i)) = id _ :=
  ext (AddFun.Link.pack_idLink _)

theorem pack_comp {v : Fin d → A''.Bundle} (j : ∀ i, H.Link (s i) (v i))
    (k : ∀ i, F.Link (S i) (s i)) :
    (pack j).comp (pack k) = pack (fun i => (j i).comp (k i)) :=
  ext (AddFun.Link.comp_pack _ _)

end

section
variable {ι : Type*} [Finite ι]
variable {S : ι → A.Bundle} {s : ι → A'.Bundle} (k : ∀ i, F.Link (S i) (s i))

@[xfer, implicit_reducible] def tensor : F.Link (.tensor S) (.tensor s) where
  obj := .tensor fun i => (k i).obj
  fiber := .tensor fun i => (k i).fiber
  comm := (pack fun i => k (Cat.enumFin ι i)).comm

@[acproj] theorem tensor_obj : (tensor k).obj = .tensor fun i => (k i).obj := rfl
@[acproj] theorem tensor_fiber : (tensor k).fiber = .tensor fun i => (k i).fiber := rfl

theorem tensor_id (S : ι → A.Bundle) : tensor (fun i => id (S i)) = id _ :=
  ext (AddFun.Link.tensor_idLink _)

theorem tensor_comp {v : ι → A''.Bundle} (j : ∀ i, H.Link (s i) (v i))
    (k : ∀ i, F.Link (S i) (s i)) :
    (tensor j).comp (tensor k) = tensor (fun i => (j i).comp (k i)) :=
  ext (AddFun.Link.comp_tensor _ _)

end

end Link

-- Open this scope to let xfer use bundle projections as rules at C/G.
namespace XferProj

attribute [scoped xfer] Link.obj Link.fiber Link.relHom.obj Link.relHom.fiber
  Link.relIso.obj Link.relIso.fiber

end XferProj
end OAI.NumberTheory.BSD.AC.Map
