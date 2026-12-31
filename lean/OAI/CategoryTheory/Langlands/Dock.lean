module

public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.AbelPi
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Prod

/-!
# A mono comma category

Given functors Wᵥ on an additive category of rows, form the category of
rows X equipped with monics from Wᵥ X to local objects Yᵥ.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Dock

open NumberTheory.Langlands

open scoped Ac

variable {I : Type} {C : Ac.{0}} {D : I → Ac.{0}} [∀ i, Abel (D i)]
  (W : ∀ i, AF C (D i))

namespace Raw

structure Obj where
  row : C
  loc : ∀ i, D i
  inc i : Mor (W i row) (loc i)
  monic i : (inc i).Monic

def shore (x : ∀ i, D i) : Obj W where
  row := 0
  loc := x
  inc _ := 0
  monic i := by
    have hz : aid (W i 0) = 0 := (W i).map_isZero (IsZeroA.zero C)
    intro u v _
    simpa only [Mor.aid_apply] using (show (aid (W i 0)).act u = (aid (W i 0)).act v by rw [hz]; simp)

variable {W}

@[instance_reducible]
def plus (X Y : Obj W) : Obj W where
  row := bip X.row Y.row
  loc i := bip (X.loc i) (Y.loc i)
  inc i := ((W i).bipIso _ _).hom ≫ₐ bip.map (X.inc i) (Y.inc i)
  monic i := ((W i).bipIso _ _).hom_monic.seq (bip.monic_map (X.monic i) (Y.monic i))

def hom (X Y : Obj W) :
    AddSubgroup (Mor X.row Y.row × (∀ i, Mor (X.loc i) (Y.loc i))) where
  carrier := {f | ∀ i, (W i).map f.1 ≫ₐ Y.inc i = X.inc i ≫ₐ f.2 i}
  zero_mem' i := by simp
  add_mem' {f g} hf hg i := by simp [Mor.seq_add, Mor.add_seq, hf i, hg i]
  neg_mem' {f} hf i := by simp [hf i]

variable {X Y Z : Obj W}

theorem ext {f g : hom X Y}
    (h : f.val.1 = g.val.1) (k : ∀ i, f.val.2 i = g.val.2 i) : f = g :=
  Subtype.ext (Prod.ext h (funext k))

def seq (f : hom X Y) (g : hom Y Z) : hom X Z :=
  ⟨⟨f.val.1 ≫ₐ g.val.1, fun i => f.val.2 i ≫ₐ g.val.2 i⟩, fun i => by
    dsimp only
    rw [AF.map_seq, Mor.seq_assoc, g.property i, ← Mor.seq_assoc, f.property i, Mor.seq_assoc]⟩

end Raw

open bip in
@[instance_reducible]
def cat : Ac where
  Carrier := Raw.Obj W
  Hom X Y := Raw.hom X Y
  id _ := ⟨⟨aid _, fun _ => aid _⟩, fun _ => by simp⟩
  seq := Raw.seq
  id_seq _ := Raw.ext (Mor.aid_seq _) (fun _ => Mor.aid_seq _)
  seq_id _ := Raw.ext (Mor.seq_aid _) (fun _ => Mor.seq_aid _)
  seq_assoc _ _ _ := Raw.ext (Mor.seq_assoc ..) (fun _ => Mor.seq_assoc ..)
  add_seq _ _ _ := Raw.ext (Mor.add_seq ..) (fun _ => Mor.add_seq ..)
  seq_add _ _ _ := Raw.ext (Mor.seq_add ..) (fun _ => Mor.seq_add ..)
  zero := Raw.shore W (fun _ => 0)
  id_zero := Raw.ext (Mor.aid_zero _) (fun _ => Mor.aid_zero _)
  plus := Raw.plus
  fst := ⟨⟨fst, fun _ => fst⟩, fun _ => by simp [Raw.plus]⟩
  snd := ⟨⟨snd, fun _ => snd⟩, fun _ => by simp [Raw.plus]⟩
  inl := ⟨⟨inl, fun _ => inl⟩, fun _ => by simp [Raw.plus]⟩
  inr := ⟨⟨inr, fun _ => inr⟩, fun _ => by simp [Raw.plus]⟩
  inl_fst _ _ := Raw.ext (inl_fst ..) (fun _ => inl_fst ..)
  inl_snd _ _ := Raw.ext (inl_snd ..) (fun _ => inl_snd ..)
  inr_fst _ _ := Raw.ext (inr_fst ..) (fun _ => inr_fst ..)
  inr_snd _ _ := Raw.ext (inr_snd ..) (fun _ => inr_snd ..)
  total _ _ := Raw.ext (total ..) (fun _ => total ..)

@[instance_reducible]
def row : AF (cat W) C :=
  ⟨fun X => X.row, fun f => f.val.1, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

@[instance_reducible]
def loc (i : I) : AF (cat W) (D i) :=
  ⟨fun X => X.loc i, fun f => f.val.2 i, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable {W} {X Y : cat W}

def inc (X : cat W) (i) : Mor (W i (row W X)) (loc W i X) := X.inc i

theorem monic (X : cat W) (i) : (inc X i).Monic := X.monic i

theorem square (f : Mor X Y) (i) :
    (W i).map ((row W).map f) ≫ₐ inc Y i = inc X i ≫ₐ (loc W i).map f :=
  f.property i

theorem ext {f g : Mor X Y}
    (h : (row W).map f = (row W).map g)
    (k : ∀ i, (loc W i).map f = (loc W i).map g) : f = g :=
  Raw.ext h k

def arrow (u : Mor (row W X) (row W Y)) (v : ∀ i, Mor (loc W i X) (loc W i Y))
    (h : ∀ i, (W i).map u ≫ₐ inc Y i = inc X i ≫ₐ v i) : Mor X Y :=
  ⟨⟨u,v⟩, h⟩

theorem arrow_row (u v h) :
    (row W).map (arrow (X := X) (Y := Y) u v h) = u := rfl

theorem arrow_loc (u v h i) :
    (loc W i).map (arrow (X := X) (Y := Y) u v h) = v i := rfl

theorem isIso (f : Mor X Y)
    (h : ((row W).map f).IsIso)
    (k : ∀ i, ((loc W i).map f).IsIso) : f.IsIso := by
  have b (i) : (W i).map h.iso.inv ≫ₐ inc X i = inc Y i ≫ₐ (k i).iso.inv := by
    apply (k i).iso.hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, Mor.IsIso.iso_hom,
      ← square, ← Mor.seq_assoc, ← AF.map_seq]
    rw [show h.iso.inv ≫ₐ (row W).map f = aid _ from h.iso.inv_hom, AF.map_aid, Mor.aid_seq]
  refine ⟨arrow _ _ b, ext ?_ ?_, ext ?_ ?_⟩
  · rw [AF.map_seq, AF.map_aid, arrow_row]; exact h.iso.hom_inv
  · intro i; rw [AF.map_seq, AF.map_aid, arrow_loc]; exact (k i).iso.hom_inv
  · rw [AF.map_seq, AF.map_aid, arrow_row]; exact h.iso.inv_hom
  · intro i; rw [AF.map_seq, AF.map_aid, arrow_loc]; exact (k i).iso.inv_hom

variable (W)

/-- Rows as objects, with identity local attachments. -/
@[instance_reducible]
def hull : AF C (cat W) where
  obj X := ⟨X, fun i => W i X, fun _ => aid _, fun _ => (Mor.IsIso.aid _).monic⟩
  map f := arrow f (fun i => (W i).map f) fun _ =>
    (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  map_aid X := ext rfl fun i => (W i).map_aid X
  map_seq f g := ext rfl fun i => (W i).map_seq f g
  map_add f g := ext rfl fun i => (W i).map_add f g

/-- Arbitrary local arrows out of a locally supported object. -/
def send {Z : Ac.pi D} {B : cat W} (u : ∀ i, Mor (Z i) (loc W i B)) :
    Mor (C := cat W) (Raw.shore W (fun i => Z i)) B :=
  arrow 0 u fun _ => (by rw [AF.map_zero, Mor.zero_seq]; exact (Mor.zero_seq _ _).symm)

theorem shore_ext {Z : Ac.pi D} {B : cat W}
    {f g : Mor (C := cat W) (Raw.shore W (fun i => Z i)) B}
    (h : ∀ i, (loc W i).map f = (loc W i).map g) : f = g :=
  ext (((IsZeroA.zero _).eq_from _).trans ((IsZeroA.zero _).eq_from _).symm) h

/-- Locally supported objects. -/
@[instance_reducible]
def shore : AF (Ac.pi D) (cat W) where
  obj Z := Raw.shore W (fun i => Z i)
  map f := send W f.coord
  map_aid Z := shore_ext W (Z := Z) fun _ => rfl
  map_seq {Z _ _} _ _ := shore_ext W (Z := Z) fun _ => rfl
  map_add {Z _} _ _ := shore_ext W (Z := Z) fun _ => rfl

end OAI.CategoryTheory.Langlands.Dock
