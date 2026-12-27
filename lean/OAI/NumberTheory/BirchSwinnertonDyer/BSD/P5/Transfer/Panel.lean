module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cost

/-!
# Families of depth matrices

The category here organizes precision arguments. A `Panel` is a family of
depth sequences of uniform format; arrows are families of propagators
with uniform estimates (`PWt` for some choice of labels). The base category
is the supported ink category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] {I : Type}

/-- Horizon and working size. -/
structure Profile (I : Type) where
  t : I → ℝ
  nonneg : ∀ i, 0 ≤ t i
  size : I → ℝ
  lin : Lin size t

instance : CoeFun (Profile I) (fun _ => I → ℝ) := ⟨Profile.size⟩

namespace Profile
variable {J : Type} (T : Profile I)

abbrev reindex (e : J → I) : Profile J :=
  ⟨_,fun _ => T.nonneg _,_,T.lin.comp e⟩

/-- Size linear in horizon. -/
abbrev Trim := Lin T.t T

end Profile

/-- Price on every subfamily with size linear in horizon. -/
structure Soft (T : Profile I) {X Y : I → C} (f : ∀ i, X i ⟶ Y i) : Prop where
  test {J : Type} (e : J → I) (h : (T.reindex e).Trim) :
    SubQ (T.reindex e).t (fun j => f (e j))

theorem Soft.subQ {T : Profile I} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (h : Soft T f) (ht : T.Trim) : SubQ T.t f :=
  h.test id ht

theorem Soft.of {T : Profile I} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (h : SubQ T.t f) : Soft T f :=
  ⟨fun e _ => h.reindex e⟩

/-- Family of streams. -/
structure Panel (C : Type*) [Category* C] [Preadditive C] [CostCat C] (T : Profile I) where
  atI : I → PropCat C
  format : Format T (fun i => (atI i).seq.toShape)

namespace Panel

variable {T : Profile I}

/-- An arrow simultaneously tame. -/
structure Hom (X Y : Panel C T) where
  atI : ∀ i, X.atI i ⟶ Y.atI i
  bound : ∃ l, PWt T l (fun _ => 0) (fun i => (atI i).mat)

variable {X Y Z : Panel C T}

theorem Hom.ext {f g : Hom X Y} (h : ∀ i, f.atI i = g.atI i) : f = g := by
  cases f; cases g
  congr; exact funext h

instance : Category (Panel C T) where
  Hom := Hom
  id X := ⟨fun _ => 𝟙 _, _, DWt.id X.format⟩
  comp f g := ⟨fun i => f.atI i ≫ g.atI i, by
    obtain ⟨_, h⟩ := f.bound
    obtain ⟨_, k⟩ := g.bound
    exact ⟨_, (h.comp k).of_le (fun _ => (zero_add _).le)⟩⟩
  id_comp _ := Hom.ext (fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (fun _ => Category.assoc ..)

/-! Evaluation and constructors. -/

@[ext] theorem ext {f g : X ⟶ Y} (h : ∀ i, f.atI i = g.atI i) : f = g := Hom.ext h

abbrev eval (i : I) : Panel C T ⥤ PropCat C where
  obj X := X.atI i
  map f := f.atI i

@[simp] theorem id_atI (X : Panel C T) (i : I) :
    (𝟙 X : X ⟶ X).atI i = 𝟙 _ := rfl

@[simp] theorem comp_atI (f : X ⟶ Y) (g : Y ⟶ Z) (i : I) :
    (f ≫ g).atI i = f.atI i ≫ g.atI i := rfl

abbrev seq (X : Panel C T) (i : I) : DSeq C := (X.atI i).seq

abbrev of (T : Profile I) (X : I → DSeq C) (h : Format T (fun i => (X i).toShape)) :
    Panel C T := ⟨fun i => (X i).prop, h⟩

abbrev Hom.mat (f : X ⟶ Y) (i : I) : Mat (X.seq i) (Y.seq i) := (f.atI i).mat

abbrev mkHom (f : ∀ i, Mat (X.seq i) (Y.seq i)) {l : I → Label}
    (h : PWt T l (fun _ => 0) f) : X ⟶ Y :=
  ⟨fun i => ⟨f i, (h.pbound i).isPropagator⟩, _, h⟩

/-! Additive. -/
instance : Preadditive (Panel C T) where
  homGroup X Y :=
    letI : Zero (X ⟶ Y) := ⟨⟨fun _ => 0, fun _ => Label.basic, DWt.zero X.format Y.format (.const ..)⟩⟩
    letI : Add (X ⟶ Y) := ⟨fun f g => ⟨fun i => f.atI i + g.atI i, by
      obtain ⟨_,h⟩ := f.bound
      obtain ⟨_,k⟩ := g.bound
      exact ⟨_,h.add_sup k⟩⟩⟩
    letI : Neg (X ⟶ Y) := ⟨fun f => ⟨fun i => -f.atI i, by
      obtain ⟨_,h⟩ := f.bound
      exact ⟨_,h.neg⟩⟩⟩
    {
      zero_add := fun _ => ext (fun _ => zero_add _)
      add_zero := fun _ => ext (fun _ => add_zero _)
      add_assoc := fun _ _ _ => ext (fun _ => add_assoc ..)
      add_comm := fun _ _ => ext (fun _ => add_comm ..)
      neg_add_cancel := fun _ => ext (fun _ => neg_add_cancel _)
      nsmul := nsmulRec
      zsmul := zsmulRec
    }
  add_comp _ _ _ _ _ _ := ext (fun _ => Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := ext (fun _ => Preadditive.comp_add ..)

instance (i : I) : (eval (C := C) (T := T) i).Additive where
  map_add := by intros; rfl

@[simp] theorem zero_atI (i : I) : (0 : X ⟶ Y).atI i = 0 := rfl

@[simp] theorem add_atI (f g : X ⟶ Y) (i : I) :
    (f + g).atI i = f.atI i + g.atI i := rfl

@[simp] theorem neg_atI (f : X ⟶ Y) (i : I) :
    (-f).atI i = - f.atI i := rfl

@[simp] theorem sub_atI (f g : X ⟶ Y) (i : I) :
    (f - g).atI i = f.atI i - g.atI i := (eval i).map_sub

@[simp] theorem sum_atI {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (i : I) :
    (∑ a ∈ s, f a).atI i = ∑ a ∈ s, (f a).atI i := (eval i).map_sum ..

variable {J : Type}

/-- Reindex a family; does not change the size. -/
@[instance_reducible] def pull (e : J → I) : Panel C T ⥤ Panel C (T.reindex e) where
  obj X := ⟨fun j => X.atI (e j), X.format.comp e⟩
  map f := ⟨fun j => f.atI (e j), by
    obtain ⟨_,h⟩ := f.bound
    exact ⟨_, h.reindex e⟩⟩

instance (e : J → I) : (pull (C := C) (T := T) e).Additive where
  map_add := by intros; rfl

/-! Singletons. -/

/-- Family of singleton streams sitting at depth zero. -/
abbrev dot (T : Profile I) (A : I → C) : Panel C T :=
  of T (fun i => .single 0 (A i)) (.single _ _)

variable {A B D : I → C}

namespace Hom

abbrev cell (f : dot T A ⟶ dot T B) (i : I) : A i ⟶ B i := f.mat i () ()

theorem cell_ext {f g : dot T A ⟶ dot T B} (h : ∀ i, f.cell i = g.cell i) : f = g :=
  ext fun i => MatSystem.hom_ext (Mat.ext (fun _ _ => h i))

@[simp] theorem cell_id (A : I → C) (i : I) :
    cell (𝟙 (dot T A)) i = 𝟙 (A i) :=
  Mat.id_self (X := DSeq.single 0 (A i)) ()

@[simp] theorem cell_zero (i : I) :
    cell (0 : dot T A ⟶ dot T B) i = 0 := rfl

@[simp] theorem cell_add (f g : dot T A ⟶ dot T B) (i : I) :
    (f+g).cell i = f.cell i + g.cell i := rfl

@[simp] theorem cell_neg (f : dot T A ⟶ dot T B) (i : I) :
    (-f).cell i = -f.cell i := rfl

@[simp] theorem cell_comp (f : dot T A ⟶ dot T B) (g : dot T B ⟶ dot T D) (i : I) :
    (f ≫ g).cell i = f.cell i ≫ g.cell i := by
  change (Mat.comp (f.mat i) (g.mat i)) () () = _
  rw [Mat.comp_apply, tsum_fintype, Fintype.sum_unique]

theorem cell_weight_aux (f : dot T A ⟶ dot T B) {l : I → Label} {w : I → ℝ}
    (h : PWt T l w f.mat) : Weight T w f.cell :=
  ((h.entry (fun _ => ()) (fun _ => ()) (.const T (0:ℤ)) (.const T (0:ℤ))).weight.of_le
    (fun _ => add_le_of_nonpos_right (Label.phi_nonpos ..)))

theorem cell_weight (f : dot T A ⟶ dot T B) : Weight T (fun _ => 0) f.cell := by
  obtain ⟨_,h⟩ := f.bound; exact cell_weight_aux _ h

end Hom

abbrev dotMat (f : ∀ i, A i ⟶ B i) (i : I) :
    Mat (.single 0 (A i)) (.single 0 (B i)) :=
  .of (fun _ _ => f i)

theorem dotMat_weight {f : ∀ i, A i ⟶ B i} {l : I → Label} {w : I → ℝ}
    (h : Weight T w f) (hl : Regular T l) :
    PWt T l w (dotMat f) where
  source := .single _ _
  target := .single _ _
  regular := hl
  entries := by
    apply of_weight
    refine ((h.reindex Entry.i).mono (Entry.poly T)).of_le ?_
    intro e
    change w e.i ≤ _ + (l e.i).phi ↑(0:ℤ) ↑(0:ℤ)
    simp [Label.phi]

/-- Include an ordinary family. -/
abbrev dotMap (f : ∀ i, A i ⟶ B i) (h : Weight T (fun _ => 0) f) :
    dot T A ⟶ dot T B :=
  mkHom _ (dotMat_weight h (.const _ Label.basic))

/-! Prices. -/

/-- Subquadratic price on avatars between dots. -/
def Good (f : dot T A ⟶ dot T B) : Prop := Soft T f.cell

namespace Good

variable {f g : dot T A ⟶ dot T B} {h : dot T B ⟶ dot T D}

theorem zero : Good (0 : dot T A ⟶ dot T B) := .of Affordable.zero
theorem id : Good (𝟙 (dot T A)) :=
  .of ((Affordable.id _).congr (fun _ => (Hom.cell_id ..).symm))
theorem add (hf : Good f) (hg : Good g) : Good (f + g) := ⟨fun e t => (hf.test e t).add (hg.test e t)⟩
theorem neg (hf : Good f) : Good (-f) := ⟨fun e t => (hf.test e t).neg⟩
theorem sub (hf : Good f) (hg : Good g) : Good (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
theorem comp (hf : Good f) (hh : Good h) : Good (f ≫ h) :=
  ⟨fun e t => ((hf.test e t).comp (hh.test e t)).congr (fun _ => (Hom.cell_comp ..).symm)⟩
theorem reindex (hf : Good f) (e : J → I) : Good ((pull e).map f) :=
  ⟨fun d t => hf.test (e ∘ d) t⟩

end Good

/-- Satisfies the price test even sandwiched between arbitrary
arrows. We'll use this as the consequence we need of negligible rank.
(Separately, the precision quotient kills errors of exponentially
negative weight.) -/
structure Soot (f : X ⟶ Y) : Prop where
  probe : ∀ {J : Type} (e : J → I) {A B : J → C}
    (g : dot (T.reindex e) A ⟶ (pull e).obj X)
    (h : (pull e).obj Y ⟶ dot (T.reindex e) B), Good (g ≫ (pull e).map f ≫ h)

namespace Soot

variable {f g : X ⟶ Y}

theorem zero : Soot (0 : X ⟶ Y) := by
  constructor
  intros _ _ _ _ _ _
  rw [Functor.map_zero, Limits.zero_comp, Limits.comp_zero]; exact Good.zero

theorem add (hf : Soot f) (hg : Soot g) : Soot (f + g) := by
  constructor
  intro _ e _ _ p q
  rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  exact (hf.probe e p q).add (hg.probe e p q)

theorem neg (hf : Soot f) : Soot (-f) := by
  constructor
  intro _ e _ _ p q
  simpa using (hf.probe e p q).neg

theorem post (hf : Soot f) (g : Y ⟶ Z) : Soot (f ≫ g) := by
  constructor
  intro _ e _ _ p q
  rw [Functor.map_comp, Category.assoc]
  exact hf.probe e p _

theorem pre (hf : Soot f) (g : Z ⟶ X) : Soot (g ≫ f) := by
  constructor
  intro _ e _ _ p q
  simpa using hf.probe e (p ≫ (pull e).map g) q

theorem reindex (hf : Soot f) (e : J → I) : Soot ((pull e).map f) :=
  ⟨fun r _ _ p q => hf.probe (e ∘ r) p q⟩

theorem good {f : dot T A ⟶ dot T B} (hf : Soot f) : Good f := by
  have h : Good (𝟙 _ ≫ f ≫ 𝟙 _) := hf.probe id (𝟙 (dot T A)) (𝟙 (dot T B))
  simpa using h

end Soot

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
