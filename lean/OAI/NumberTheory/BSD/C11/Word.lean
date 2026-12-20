module

public import OAI.NumberTheory.BSD.Cat.Tensor
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C11

/-- Nonempty finite word positions; axes over the position set. -/
structure Shape (ι : Type) where
  idx : Type
  [fintypeIdx : Fintype idx]
  [decEqIdx : DecidableEq idx]
  [nonemptyIdx : Nonempty idx]
  axis : Type
  [fintypeAxis : Fintype axis]
  [decEqAxis : DecidableEq axis]
  coord : axis ≃ idx × ι

attribute [instance] Shape.fintypeIdx Shape.decEqIdx Shape.nonemptyIdx Shape.fintypeAxis
  Shape.decEqAxis

variable {ι κ : Type} {β R : Type*}

namespace Shape

/-- Insert one letter's coordinates. -/
def pick (s : Shape ι) (i : s.idx) (a : ι) : s.axis :=
  s.coord.symm (i, a)

@[simp] theorem coord_pick (s : Shape ι) (i : s.idx) (a : ι) :
    s.coord (s.pick i a) = (i, a) := s.coord.apply_symm_apply _

@[simp] theorem pick_coord (s : Shape ι) (a : s.axis) :
    s.pick (s.coord a).1 (s.coord a).2 = a := s.coord.symm_apply_apply _

theorem exists_pick (s : Shape ι) (a : s.axis) : ∃ i b, s.pick i b = a :=
  ⟨_, _, s.pick_coord a⟩

@[simp] theorem pick_inj (s : Shape ι) (i j : s.idx) (a b : ι) :
    s.pick i a = s.pick j b ↔ i = j ∧ a = b := by simp [pick]

theorem sum_axis (s : Shape ι) [Fintype ι] [AddCommMonoid R] (f : s.axis → R) :
    ∑ a, f a = ∑ i, ∑ a, f (s.pick i a) := by
  rw [← Equiv.sum_comp s.coord.symm, Fintype.sum_prod_type]
  rfl


/-- Restrict a probe to one letter. -/
def localize (s : Shape ι) (x : Matrix s.axis β R) (i : s.idx) : Matrix ι β R :=
  x.submatrix (s.pick i) id

/-- Assemble probes. -/
def pack (s : Shape ι) (x : s.idx → Matrix ι β R) : Matrix s.axis β R :=
  Matrix.of fun i => x (s.coord i).1 (s.coord i).2

@[simp] theorem localize_apply (s : Shape ι) (x : Matrix s.axis β R) (i a b) :
    s.localize x i a b = x (s.pick i a) b := rfl

@[simp] theorem pack_pick (s : Shape ι) (x : s.idx → Matrix ι β R) (i a b) :
    s.pack x (s.pick i a) b = x i a b := by simp [pack]

@[simp] theorem localize_pack (s : Shape ι) (x : s.idx → Matrix ι β R) :
    s.localize (s.pack x) = x :=
  funext fun _ => Matrix.ext fun _ _ => s.pack_pick x ..

@[simp] theorem pack_localize (s : Shape ι) (x : Matrix s.axis β R) :
    s.pack (s.localize x) = x := Matrix.ext fun _ _ => by simp [pack]

theorem localize_ext (s : Shape ι) {x y : Matrix s.axis β R}
    (h : ∀ i, s.localize x i = s.localize y i) : x = y :=
  (s.pack_localize x).symm.trans ((congrArg s.pack (funext h)).trans (s.pack_localize y))

/-- Shape change over reindexing the positions. -/
def permAxis (s t : Shape ι) (e : s.idx ≃ t.idx) : s.axis ≃ t.axis :=
  s.coord.trans ((e.prodCongr (.refl ι)).trans t.coord.symm)

@[simp] theorem permAxis_pick (s t : Shape ι) (e : s.idx ≃ t.idx) (i a) :
    s.permAxis t e (s.pick i a) = t.pick (e i) a := by simp [permAxis, pick]

theorem permAxis_ext (s t : Shape ι) (e : s.idx ≃ t.idx) (p : s.axis ≃ t.axis)
    (h : ∀ i a, p (s.pick i a) = t.pick (e i) a) : s.permAxis t e = p := by
  refine Equiv.ext fun x => ?_
  obtain ⟨i,a,rfl⟩ := s.exists_pick x
  rw [permAxis_pick, h]

@[simp] theorem permAxis_refl (s : Shape ι) :
    s.permAxis s (.refl _) = .refl _ :=
  permAxis_ext _ _ _ _ fun _ _ => rfl

theorem permAxis_trans (s t u : Shape ι) (e : s.idx ≃ t.idx) (f : t.idx ≃ u.idx) :
    s.permAxis u (e.trans f) = (s.permAxis t e).trans (t.permAxis u f) :=
  permAxis_ext _ _ _ _ fun _ _ => by simp

@[simp] theorem symm_permAxis (s t : Shape ι) (e : s.idx ≃ t.idx) :
    (s.permAxis t e).symm = t.permAxis s e.symm :=
  (permAxis_ext _ _ _ _ fun _ _ => (s.permAxis t e).injective (by simp)).symm

@[simp] theorem localize_perm (s t : Shape ι) (e : s.idx ≃ t.idx)
    (x : Matrix t.axis β R) (i : s.idx) :
    s.localize (x.submatrix (s.permAxis t e) id) i = t.localize x (e i) :=
  Matrix.ext fun _ _ => by simp

section
variable (ι) [Fintype ι] [DecidableEq ι]

abbrev of (j : Type) [Fintype j] [DecidableEq j] [Nonempty j] :
    Shape ι where
  idx := j
  axis := j × ι
  coord := .refl _

@[simp] theorem of_pick (j : Type) [Fintype j] [DecidableEq j] [Nonempty j] (i : j) (a : ι) :
    (of ι j).pick i a = (i, a) := rfl

abbrev one : Shape ι where
  idx := Unit
  axis := ι
  coord := (Equiv.punitProd ι).symm

@[simp] theorem one_pick (i : Unit) (a : ι) :
    (one ι).pick i a = a := rfl

@[simp] theorem one_localize (x : Matrix ι β R) (i : Unit) : (one ι).localize x i = x := rfl

end

/-- Concatenate over shared alphabet. -/
abbrev add (s t : Shape ι) : Shape ι where
  idx := s.idx ⊕ t.idx
  axis := s.axis ⊕ t.axis
  coord := (s.coord.sumCongr t.coord).trans (Equiv.sumProdDistrib _ _ _).symm

@[simp] theorem add_pick_inl (s t : Shape ι) (i : s.idx) (a : ι) :
    (s.add t).pick (Sum.inl i) a = Sum.inl (s.pick i a) := rfl

@[simp] theorem add_pick_inr (s t : Shape ι) (i : t.idx) (a : ι) :
    (s.add t).pick (Sum.inr i) a = Sum.inr (t.pick i a) := rfl


@[simp] theorem add_localize_inl (s t : Shape ι) (x : Matrix (s.axis ⊕ t.axis) β R) (i : s.idx) :
    (s.add t).localize x (Sum.inl i) = s.localize (x.submatrix Sum.inl id) i := rfl

@[simp] theorem add_localize_inr (s t : Shape ι) (x : Matrix (s.axis ⊕ t.axis) β R) (i : t.idx) :
    (s.add t).localize x (Sum.inr i) = t.localize (x.submatrix Sum.inr id) i := rfl

@[simp] theorem add_permAxis (s t s' t' : Shape ι) (e : s.idx ≃ s'.idx) (f : t.idx ≃ t'.idx) :
    (s.add t).permAxis (s'.add t') (e.sumCongr f) =
      ((s.permAxis s' e).sumCongr (t.permAxis t' f)) :=
  permAxis_ext _ _ _ _ fun i a => by cases i <;> simp

/-- Splice an inner word into each position of the outer word. -/
abbrev bind (s : Shape ι) (t : Shape s.axis) : Shape ι where
  idx := t.idx × s.idx
  axis := t.axis
  coord := t.coord.trans (((Equiv.refl _).prodCongr s.coord).trans (Equiv.prodAssoc ..).symm)

@[simp] theorem bind_pick (s : Shape ι) (t : Shape s.axis) (i : t.idx × s.idx) (a : ι) :
    (s.bind t).pick i a = t.pick i.1 (s.pick i.2 a) := rfl

@[simp] theorem bind_localize (s : Shape ι) (t : Shape s.axis) (x : Matrix t.axis β R)
    (i : t.idx × s.idx) :
    (s.bind t).localize x i = s.localize (t.localize x i.1) i.2 := rfl

@[simp] theorem bind_permAxis (s : Shape ι) (t t' : Shape s.axis) (e : t.idx ≃ t'.idx) :
    (s.bind t).permAxis (s.bind t') (e.prodCongr (.refl _)) = t.permAxis t' e :=
  permAxis_ext _ _ _ _ fun _ _ => by simp

@[simp] theorem bind_one_permAxis (s : Shape ι) :
    (s.bind (.one _)).permAxis s (Equiv.punitProd _) = Equiv.refl s.axis :=
  permAxis_ext _ _ _ _ fun _ _ => rfl

@[simp] theorem bind_add_permAxis (s : Shape ι) (t t' : Shape s.axis) :
    (s.bind (t.add t')).permAxis ((s.bind t).add (s.bind t')) (Equiv.sumProdDistrib ..) =
      Equiv.refl (t.axis ⊕ t'.axis) :=
  permAxis_ext _ _ _ _ fun i _ => by obtain ⟨_ | _, _⟩ := i <;> rfl

/-- Forgetting coordinate notation, to test at letter coordinates of a different kind. -/
abbrev rebase (s : Shape ι) (κ : Type) [Fintype κ] [DecidableEq κ] : Shape κ :=
  .of κ s.idx

@[simp] theorem rebase_permAxis (κ : Type) [Fintype κ] [DecidableEq κ] (s t : Shape ι)
    (e : s.idx ≃ t.idx) :
    (s.rebase κ).permAxis (t.rebase κ) e = e.prodCongr (.refl κ) :=
  permAxis_ext _ _ _ _ fun _ _ => rfl

/-- Rectangular coordinate substitution lifted letterwise. -/
def up [Zero R] (s : Shape ι) (A : Matrix κ ι R) : Matrix (s.idx × κ) s.axis R :=
  Matrix.of fun i j => if i.1 = (s.coord j).1 then A i.2 (s.coord j).2 else 0

@[simp] theorem up_pick [Zero R] (s : Shape ι) (A : Matrix κ ι R) (i j a) :
    s.up A i (s.pick j a) = if i.1 = j then A i.2 a else 0 := by simp [up]

section
variable [Fintype ι] [NonUnitalNonAssocSemiring R]

theorem up_mul_apply (s : Shape ι) (A : Matrix κ ι R) (x : Matrix s.axis β R) (i b) :
    (s.up A * x) i b = (A * s.localize x i.1) i.2 b := by
  rw [Matrix.mul_apply, s.sum_axis, Finset.sum_eq_single i.1]
  · simp [Matrix.mul_apply]
  · intro j _ h; simp [Ne.symm h]
  · simp

@[simp] theorem localize_up_mul [Fintype κ] [DecidableEq κ]
    (s : Shape ι) (A : Matrix κ ι R) (x : Matrix s.axis β R) (i : s.idx) :
    (s.rebase κ).localize (s.up A * x) i = A * s.localize x i :=
  Matrix.ext fun a b => s.up_mul_apply A x (i,a) b

theorem up_mul_perm (s t : Shape ι) (e : s.idx ≃ t.idx)
    (A : Matrix κ ι R) (x : Matrix t.axis β R) :
    s.up A * x.submatrix (s.permAxis t e) id =
      (t.up A * x).submatrix (e.prodCongr (.refl κ)) id :=
  Matrix.ext fun _ _ => by simp [up_mul_apply]

end
end Shape

variable {G : Stage} [G.Tensor] {X : G.Obj}

/-- A word on X with tensor product realization (`repr` identifies it with a standard one). -/
structure Word (X : G.Obj) (ι : Type) extends Shape ι where
  obj : G.Obj
  repr : obj ≅ₒ tensor (fun _ : idx => X)

instance : CoeOut (Word X ι) (Shape ι) := ⟨Word.toShape⟩

/-- Attach bare tensor. -/
abbrev Shape.word (s : Shape ι) (X : G.Obj) : Word X ι where
  toShape := s
  obj := tensor (fun _ : s.idx => X)
  repr := Iso.refl _

namespace Word

abbrev of (X : G.Obj) (ι : Type) [Fintype ι] [DecidableEq ι]
    (j : Type) [Fintype j] [DecidableEq j] [Nonempty j] :
    Word X ι := (Shape.of ι j).word X

abbrev rebase (w : Word X ι) (κ : Type) [Fintype κ] [DecidableEq κ] : Word X κ where
  toShape := w.toShape.rebase κ
  obj := w.obj
  repr := w.repr

/-- Realize the same tensor product in a new object. -/
abbrev on (w : Word X ι) {Y : G.Obj} (e : Y ≅ₒ w.obj) : Word X ι where
  toShape := w.toShape
  obj := Y
  repr := e.trans w.repr

end Word
end OAI.NumberTheory.BSD.C11
