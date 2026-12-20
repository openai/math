module
public import OAI.NumberTheory.BSD.C03.Nary
public import OAI.NumberTheory.BSD.C03.Transport.Link
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Nary

/-! Binary and n-ary tensor transfer for bundles.

The link `tensor` has definitionally both expected projections. As usual,
when elaborating defeq across bundle/Stage levels,
`without_expected_type` can help substantially.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

namespace Link
variable {P}

section
variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

@[xfer]
theorem rel_assoc :
    ((l.tens m).tens n).relIso (l.tens (m.tens n))
      (fun i => (X i).assoc (Y i) (Z i)) (x.assoc y z) :=
  l.obj.rel_assoc m.obj n.obj

@[xfer]
theorem rel_braid :
    (l.tens m).relIso (m.tens l) (fun i => (X i).braid (Y i)) (x.braid y) :=
  l.obj.rel_braid m.obj

@[xfer]
theorem rel_unitLeft :
    (P.unit.tens l).relIso l (fun i => (X i).unitLeft) x.unitLeft :=
  l.obj.rel_unitLeft

@[xfer]
theorem rel_unitRight :
    (l.tens P.unit).relIso l (fun i => (X i).unitRight) x.unitRight :=
  l.obj.rel_unitRight

variable {l m} {V W : ∀ i, (A i).Bundle} {v w : B.Bundle}
variable {r : P.Link V v} {s : P.Link W w}

@[xfer]
theorem relHom.tens {f : ∀ i, X i ⟶ᵦ Y i} {a : x ⟶ᵦ y}
    {g : ∀ i, V i ⟶ᵦ W i} {b : v ⟶ᵦ w}
    (h : l.relHom m f a) (k : r.relHom s g b) :
    (l.tens r).relHom (m.tens s) (fun i => (f i).tens (g i)) (a.tens b) :=
  h.obj.tens k.obj

@[xfer]
theorem relIso.tens {f : ∀ i, X i ≅ᵦ Y i} {a : x ≅ᵦ y}
    {g : ∀ i, V i ≅ᵦ W i} {b : v ≅ᵦ w}
    (h : l.relIso m f a) (k : r.relIso s g b) :
    (l.tens r).relIso (m.tens s) (fun i => (f i).tens (g i)) (a.tens b) :=
  h.obj.tens k.obj

end

section
variable {n : ℕ} {X : Fin n → ∀ i, (A i).Bundle} {x : Fin n → B.Bundle}
variable (l : ∀ j, P.Link (X j) (x j))

@[implicit_reducible, xfer]
def pack : P.Link (fun i => Bundle.pack (fun j => X j i)) (Bundle.pack x) where
  ui := P.stable.pack (fun j => (l j).ui)
  obj := .pack (fun j => (l j).obj)
  fiber := .pack (fun j => (l j).fiber)
  comm := without_expected_type P.monoidalSquare.pack (fun j => (l j).comm)

@[acproj] theorem pack_obj :
    (pack l).obj = .pack (fun j => (l j).obj) := rfl

@[acproj] theorem pack_fiber :
    (pack l).fiber = .pack (fun j => (l j).fiber) := rfl

variable {l} {Y : Fin n → ∀ i, (A i).Bundle} {y : Fin n → B.Bundle}
variable {m : ∀ j, P.Link (Y j) (y j)}

@[xfer]
theorem relHom.pack {f : ∀ j i, X j i ⟶ᵦ Y j i} {g : ∀ j, x j ⟶ᵦ y j}
    (h : ∀ j, (l j).relHom (m j) (f j) (g j)) :
    (Link.pack l).relHom (Link.pack m)
      (fun i => Bundle.Hom.pack (fun j => f j i)) (Bundle.Hom.pack g) := by
  rw [relHom, pack_obj, pack_obj]
  exact without_expected_type Stage.Transport.Link.rel_pack (fun j => (h j).obj)

@[xfer]
theorem relIso.pack {f : ∀ j i, X j i ≅ᵦ Y j i} {g : ∀ j, x j ≅ᵦ y j}
    (h : ∀ j, (l j).relIso (m j) (f j) (g j)) :
    (Link.pack l).relIso (Link.pack m)
      (fun i => Bundle.Iso.pack (fun j => f j i)) (Bundle.Iso.pack g) :=
  without_expected_type relHom.pack (fun j => (h j).hom)

end

section
variable {κ : Type*} [Finite κ]
variable {X : κ → ∀ i, (A i).Bundle} {x : κ → B.Bundle}
variable (l : ∀ j, P.Link (X j) (x j))

@[implicit_reducible, xfer]
def tensor : P.Link (fun i => Bundle.tensor (fun j => X j i)) (Bundle.tensor x) where
  ui := P.stable.tensor (fun j => (l j).ui)
  obj := .tensor (fun j => (l j).obj)
  fiber := .tensor (fun j => (l j).fiber)
  comm := without_expected_type P.monoidalSquare.tensor (fun j => (l j).comm)

@[acproj] theorem tensor_obj :
    (tensor l).obj = .tensor (fun j => (l j).obj) := rfl

@[acproj] theorem tensor_fiber :
    (tensor l).fiber = .tensor (fun j => (l j).fiber) := rfl

variable {l} {Y : κ → ∀ i, (A i).Bundle} {y : κ → B.Bundle}
variable {m : ∀ j, P.Link (Y j) (y j)}

@[xfer]
theorem relHom.tensor {f : ∀ j i, X j i ⟶ᵦ Y j i} {g : ∀ j, x j ⟶ᵦ y j}
    (h : ∀ j, (l j).relHom (m j) (f j) (g j)) :
    (Link.tensor l).relHom (Link.tensor m)
      (fun i => Bundle.Hom.tensor (fun j => f j i)) (Bundle.Hom.tensor g) := by
  rw [relHom, tensor_obj, tensor_obj]
  exact without_expected_type Stage.Transport.Link.rel_tensor (fun j => (h j).obj)

@[xfer]
theorem relIso.tensor {f : ∀ j i, X j i ≅ᵦ Y j i} {g : ∀ j, x j ≅ᵦ y j}
    (h : ∀ j, (l j).relIso (m j) (f j) (g j)) :
    (Link.tensor l).relIso (Link.tensor m)
      (fun i => Bundle.Iso.tensor (fun j => f j i)) (Bundle.Iso.tensor g) :=
  without_expected_type relHom.tensor (fun j => (h j).hom)

end

end Link
end Transport
end OAI.NumberTheory.BSD.AC
