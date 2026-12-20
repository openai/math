module
public import OAI.NumberTheory.BSD.Cat.Ultra.Link
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Monoidal transport
Tensorators are expressed directly via links.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}

variable [∀ i, (C i).Tensor] [D.Tensor]

/-- Symmetric strong monoidal structure. The tensor of any two links is a link,
naturally; and we have compatibility with units, commutors and associators.
No compatibility is required with the chosen finite products of tensor factors
(which will admit links via transport along isomorphisms).
-/
class Monoidal (P : Transport C D) where
  tens {X Y x y} (l : P.Link X x) (m : P.Link Y y) :
    P.Link (fun i => X i ⊗ₒ Y i) (x ⊗ₒ y)
  unit : P.Link (fun i => (C i).unit) D.unit
  rel_tens {X X' Y Y' x x' y y'} {l : P.Link X x} {l' : P.Link X' x'}
    {m : P.Link Y y} {m' : P.Link Y' y'} {f g a b} :
    l.relHom l' f a → m.relHom m' g b →
    (tens l m).relHom (tens l' m') (fun i => f i ⊗ₕ g i) (a ⊗ₕ b)
  rel_assoc {X Y Z x y z} (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z) :
    (tens (tens l m) n).relIso (tens l (tens m n)) (fun i => (X i).assoc (Y i) (Z i))
      (x.assoc y z)
  rel_braid {X Y x y} (l : P.Link X x) (m : P.Link Y y) :
    (tens l m).relIso (tens m l) (fun i => (X i).braid (Y i)) (x.braid y)
  rel_unitLeft {X x} (l : P.Link X x) :
    (tens unit l).relIso l (fun i => (X i).unitLeft) x.unitLeft
  rel_unitRight {X x} (l : P.Link X x) :
    (tens l unit).relIso l (fun i => (X i).unitRight) x.unitRight

variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}
variable (P) [P.Monoidal]

@[xfer]
def unitLink : P.Link (fun i => (C i).unit) D.unit := Monoidal.unit

theorem adm_unit : P.adm (fun i => (C i).unit) := P.unitLink.adm

namespace Link

variable {P} (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

@[xfer]
def tens : P.Link (fun i => X i ⊗ₒ Y i) (x ⊗ₒ y) :=
  Monoidal.tens l m

@[xfer]
theorem rel_assoc :
    ((l.tens m).tens n).relIso (l.tens (m.tens n)) (fun i => (X i).assoc (Y i) (Z i))
      (x.assoc y z) :=
  Monoidal.rel_assoc l m n

@[xfer]
theorem rel_braid :
    (l.tens m).relIso (m.tens l) (fun i => (X i).braid (Y i)) (x.braid y) :=
  Monoidal.rel_braid l m

@[xfer]
theorem rel_unitLeft :
    (P.unitLink.tens l).relIso l (fun i => (X i).unitLeft) x.unitLeft :=
  Monoidal.rel_unitLeft l

@[xfer]
theorem rel_unitRight :
    (l.tens P.unitLink).relIso l (fun i => (X i).unitRight) x.unitRight :=
  Monoidal.rel_unitRight l

variable {l m} {X' Y' : ∀ i, (C i).Obj} {x' y' : D.Obj}
variable {l' : P.Link X' x'} {m' : P.Link Y' y'}

@[xfer]
theorem relHom.tens {f : ∀ i, X i ⟶ₒ X' i} {a : x ⟶ₒ x'}
    {g : ∀ i, Y i ⟶ₒ Y' i} {b : y ⟶ₒ y'}
    (h : l.relHom l' f a) (k : m.relHom m' g b) :
    (l.tens m).relHom (l'.tens m') (fun i => f i ⊗ₕ g i) (a ⊗ₕ b) :=
  Monoidal.rel_tens h k

@[xfer]
theorem relIso.tens {f : ∀ i, X i ≅ₒ X' i} {a : x ≅ₒ x'}
    {g : ∀ i, Y i ≅ₒ Y' i} {b : y ≅ₒ y'}
    (h : l.relIso l' f a) (k : m.relIso m' g b) :
    (l.tens m).relIso (l'.tens m') (fun i => (f i).tens (g i)) (a.tens b) :=
  h.hom.tens k.hom

end Link

theorem adm_tens (h : P.adm X) (k : P.adm Y) : P.adm (fun i => X i ⊗ₒ Y i) :=
  ((P.root h).tens (P.root k)).adm

def tensIso (h : P.adm X) (k : P.adm Y) :
    P.obj (P.adm_tens h k) ≅ₒ P.obj h ⊗ₒ P.obj k :=
  ((P.root h).tens (P.root k)).iso

def unitIso : P.obj P.adm_unit ≅ₒ D.unit := P.unitLink.iso

namespace Link

variable {P}

theorem tens_iso_hom (l : P.Link X x) (m : P.Link Y y) :
    (l.tens m).iso.hom = l.iso.hom ⊗ₕ m.iso.hom ∘ₒ (P.tensIso l.adm m.adm).hom := by
  have h := l.root_rel.hom.tens m.root_rel.hom
  have h' := h.congr (f₁ := fun i => (X i ⊗ₒ Y i).id) fun i => id_tens_id _ _
  rw [relHom_iff, P.map_id, Hom.comp_id] at h'
  exact h'

section Fold

@[xfer]
def fold : {n : ℕ} → {A : Fin n → ∀ i, (C i).Obj} → {a : Fin n → D.Obj} →
    (∀ j, P.Link (A j) (a j)) →
      P.Link (fun i => fold (fun j => A j i)) (fold a)
  | 0, _, _, _ => P.unitLink
  | _+1, _, _, k => (k 0).tens (fold fun i => k i.succ)

variable {n : ℕ}
variable {A B : Fin n → ∀ i, (C i).Obj} {a b : Fin n → D.Obj}
variable {k : ∀ j, P.Link (A j) (a j)} {k' : ∀ j, P.Link (B j) (b j)}

@[xfer]
theorem rel_fold {f : ∀ j i, A j i ⟶ₒ B j i} {g : ∀ j, a j ⟶ₒ b j}
    (h : ∀ j, (k j).relHom (k' j) (f j) (g j)) :
    (fold k).relHom (fold k') (fun i => Hom.fold fun j => f j i) (Hom.fold g) := by
  induction n with
  | zero => exact P.unitLink.rel_id
  | succ n ih => exact (h 0).tens (ih fun i => h i.succ)

@[xfer]
theorem rel_fold_iso {f : ∀ j i, A j i ≅ₒ B j i} {g : ∀ j, a j ≅ₒ b j}
    (h : ∀ j, (k j).relIso (k' j) (f j) (g j)) :
    (fold k).relIso (fold k') (fun i => Iso.fold fun j => f j i) (Iso.fold g) :=
  rel_fold fun j => (h j).hom

variable (k)

@[xfer]
def pack : P.Link (fun i => pack (fun j => A j i)) (pack a) :=
  (fold k).move (fun i => packFoldIso (fun j => A j i)) (packFoldIso a)

@[xfer]
theorem rel_packFoldIso :
    (fold k).relIso (pack k) (fun i => packFoldIso (fun j => A j i)) (packFoldIso a) :=
  (fold k).rel_move _ _

variable {k}

@[xfer]
theorem rel_pack {f : ∀ j i, A j i ⟶ₒ B j i} {g : ∀ j, a j ⟶ₒ b j}
    (h : ∀ j, (k j).relHom (k' j) (f j) (g j)) :
    (pack k).relHom (pack k') (fun i => Hom.pack fun j => f j i) (Hom.pack g) :=
  (rel_packFoldIso k').hom.comp ((rel_fold h).comp (rel_packFoldIso k).symm.hom)

@[xfer]
theorem rel_pack_iso {f : ∀ j i, A j i ≅ₒ B j i} {g : ∀ j, a j ≅ₒ b j}
    (h : ∀ j, (k j).relIso (k' j) (f j) (g j)) :
    (pack k).relIso (pack k') (fun i => Iso.pack fun j => f j i) (Iso.pack g) :=
  rel_pack fun j => (h j).hom

end Fold

variable {κ : Type*} [Finite κ]
variable {A B : κ → ∀ i, (C i).Obj} {a b : κ → D.Obj}
variable (k : ∀ j, P.Link (A j) (a j)) {k' : ∀ j, P.Link (B j) (b j)}

@[xfer]
def tensor : P.Link (fun i => tensor (fun j => A j i)) (tensor a) :=
  pack fun j => k (BSD.Cat.enumFin κ j)

variable {k}

@[xfer]
theorem rel_tensor {f : ∀ j i, A j i ⟶ₒ B j i} {g : ∀ j, a j ⟶ₒ b j}
    (h : ∀ j, (k j).relHom (k' j) (f j) (g j)) :
    (tensor k).relHom (tensor k') (fun i => Hom.tensor fun j => f j i) (Hom.tensor g) :=
  rel_pack fun j => h (BSD.Cat.enumFin κ j)

@[xfer]
theorem rel_tensor_iso {f : ∀ j i, A j i ≅ₒ B j i} {g : ∀ j, a j ≅ₒ b j}
    (h : ∀ j, (k j).relIso (k' j) (f j) (g j)) :
    (tensor k).relIso (tensor k') (fun i => Iso.tensor fun j => f j i) (Iso.tensor g) := by
  rw [relIso]
  exact without_expected_type rel_tensor fun j => (h j).hom

end Link

theorem adm_tensor {κ : Type*} [Finite κ] {A : κ → ∀ i, (C i).Obj}
    (h : ∀ j, P.adm (A j)) : P.adm (fun i => tensor (fun j => A j i)) :=
  (Link.tensor fun j => P.root (h j)).adm

end OAI.NumberTheory.ShaFiniteness.Stage.Transport

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

variable {ι : Type*} {C : ι → Stage} {D E : Stage} (P : Transport C D)

/-- A family of functors accompanies a limiting functor. -/
@[ext]
structure Accompanies (F : AddFun E D) (G : ∀ i, AddFun E (C i)) where
  app (X : E.Obj) : P.Link (fun i => (G i).obj X) (F.obj X)
  rel_map {X Y} (f : X ⟶ₒ Y) :
    (app X).relHom (app Y) (fun i => (G i).map f) (F.map f)

variable {P} [∀ i, (C i).Tensor] [D.Tensor] [E.Tensor] [P.Monoidal]
variable {F : AddFun E D} {G : ∀ i, AddFun E (C i)} [F.Monoidal] [∀ i, (G i).Monoidal]

structure Accompanies.IsMonoidal (A : P.Accompanies F G) : Prop where
  rel_unit : (A.app E.unit).relIso P.unitLink (fun i => (G i).unitIso) F.unitIso
  rel_tens (X Y : E.Obj) : (A.app (X ⊗ₒ Y)).relIso ((A.app X).tens (A.app Y))
    (fun i => (G i).tensIso X Y) (F.tensIso X Y)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
