module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v u

namespace BSD.Depth

/-!
# Matrix systems

This is infrastructure for various categories of depth matrices. Example
usage pattern:

* `abbrev sys ... : MatSystem C (DSeq C) := ⟨(fun X => X), @Good ...⟩`
* `abbrev MyCat ... := (sys ...).Cat` -- quiver of good matrices
* `instance ... : (sys ...).Law where ...` -- makes a preadditive category

Keep `sys`, its `seq` and `MyCat` reducible (but `Good` a `def`).
For `X : MyCat ...`, `X.out` gives the underlying object. For
`f : X ⟶ Y`, use `f.mat` (raw matrix), `f i j` (entry), `f.good`.
-/

universe w

structure MatSystem (C : Type u) (O : Type w) [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] where
  seq : O → DSeq C
  good {X Y : O} : Mat (seq X) (seq Y) → Prop

namespace MatSystem

variable {C : Type u} {O : Type w} [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)]

variable (S : MatSystem C O)

class Law : Prop where
  isTop : IsTopCat C
  id (X : O) : S.good (Mat.id (S.seq X))
  zero (X Y : O) : S.good (0 : Mat (S.seq X) (S.seq Y))
  add {X Y : O} {F G : Mat (S.seq X) (S.seq Y)} : S.good F → S.good G → S.good (F + G)
  neg {X Y : O} {F : Mat (S.seq X) (S.seq Y)} : S.good F → S.good (-F)
  comp {X Y Z : O} {F : Mat (S.seq X) (S.seq Y)} {G : Mat (S.seq Y) (S.seq Z)} :
    S.good F → S.good G → S.good (F.comp G)
  pair {X Y Z : O} {F : Mat (S.seq X) (S.seq Y)} {G : Mat (S.seq Y) (S.seq Z)} :
    S.good F → S.good G → F.Pair G
  triple {X Y Z W : O} {F : Mat (S.seq X) (S.seq Y)} {G : Mat (S.seq Y) (S.seq Z)}
      {H : Mat (S.seq Z) (S.seq W)} :
    S.good F → S.good G → S.good H → F.Triple G H

class LawLinear (R : Type*) [Semiring R] [Linear R C] : Prop where
  smul (r : R) {X Y : O} {F : Mat (S.seq X) (S.seq Y)} : S.good F → S.good (r • F)

structure Cat (S : MatSystem C O) where
  out : O

variable {S}

abbrev Cat.seq (X : S.Cat) : DSeq C := S.seq X.out
abbrev Cat.toShape (X : S.Cat) : Shape := X.seq.toShape
abbrev Cat.ι (X : S.Cat) : Type := X.seq.ι
abbrev Cat.d (X : S.Cat) : X.ι → ℤ := X.seq.d
abbrev Cat.obj (X : S.Cat) : X.ι → C := X.seq.obj

structure Hom (X Y : S.Cat) where
  mat : Mat X.seq Y.seq
  good : S.good mat

instance : Quiver S.Cat where
  Hom := Hom

variable {X Y Z W : S.Cat}

instance : CoeFun (X ⟶ Y) (fun _ => ∀ (i : Y.ι) (j : X.ι), X.obj j ⟶ Y.obj i) :=
  ⟨fun f => f.mat⟩

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; cases h; rfl

@[simp] theorem mat_mk (F : Mat X.seq Y.seq) (h : S.good F) :
    (⟨F,h⟩ : X ⟶ Y).mat = F := rfl

variable [S.Law]

theorem Hom.pair (f : X ⟶ Y) (g : Y ⟶ Z) : f.mat.Pair g.mat :=
  Law.pair f.good g.good

theorem Hom.triple (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) : f.mat.Triple g.mat h.mat :=
  Law.triple f.good g.good h.good

instance : Category S.Cat where
  id X := ⟨Mat.id X.seq, Law.id _⟩
  comp f g := ⟨_, Law.comp f.good g.good⟩
  id_comp f := hom_ext (Mat.id_comp f.mat)
  comp_id f := hom_ext (Mat.comp_id f.mat)
  assoc f g h := by
    have := Law.isTop S
    exact hom_ext ((f.triple g h).assoc (f.pair g) (g.pair h))

@[simp] theorem mat_id : (𝟙 X : X ⟶ X).mat = Mat.id X.seq := rfl

@[simp] theorem mat_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).mat = f.mat.comp g.mat := rfl

theorem Hom.hasSum (f : X ⟶ Y) (g : Y ⟶ Z) (i j) :
    HasSum (fun k => f k j ≫ g i k) ((f ≫ g) i j) :=
  (f.pair g).hasComp i j

def goodSubgroup (S : MatSystem C O) [S.Law] (X Y : O) : AddSubgroup (Mat (S.seq X) (S.seq Y)) where
  carrier := {F | S.good F}
  zero_mem' := Law.zero X Y
  add_mem' := Law.add
  neg_mem' := Law.neg

section

local instance homGroup : AddCommGroup (X ⟶ Y) := by
  letI : Zero (X ⟶ Y) := ⟨⟨_, Law.zero _ _⟩⟩
  letI : Add (X ⟶ Y) := ⟨fun f g => ⟨_, Law.add f.good g.good⟩⟩
  letI : Neg (X ⟶ Y) := ⟨fun f => ⟨_, Law.neg f.good⟩⟩
  let G := S.goodSubgroup X.out Y.out
  letI : Sub (X ⟶ Y) := ⟨fun f g => ⟨_, G.sub_mem f.good g.good⟩⟩
  letI : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨_, G.nsmul_mem f.good n⟩⟩
  letI : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨_, G.zsmul_mem f.good n⟩⟩
  exact Function.Injective.addCommGroup Hom.mat (fun {_ _} => hom_ext)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive S.Cat where
  add_comp _ _ _ f f' g := by
    have := Law.isTop S
    exact hom_ext (Mat.add_comp (f.pair g) (f'.pair g))
  comp_add _ _ _ f g g' := by
    have := Law.isTop S
    exact hom_ext (Mat.comp_add (f.pair g) (f.pair g'))

end

@[simp] theorem mat_zero : (0 : X ⟶ Y).mat = 0 := rfl

@[simp] theorem mat_add (f g : X ⟶ Y) : (f + g).mat = f.mat + g.mat := rfl

@[simp] theorem mat_neg (f : X ⟶ Y) : (-f).mat = -f.mat := rfl

@[simp] theorem mat_sub (f g : X ⟶ Y) : (f - g).mat = f.mat - g.mat := rfl

def matAddHom : (X ⟶ Y) →+ Mat X.seq Y.seq where
  toFun := Hom.mat
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem matAddHom_apply (f : X ⟶ Y) : matAddHom f = f.mat := rfl

@[simp] theorem mat_sum {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat :=
  map_sum matAddHom _ _

instance : S.LawLinear ℕ where
  smul n _ _ _ hf := (S.goodSubgroup _ _).nsmul_mem hf n

instance : S.LawLinear ℤ where
  smul n _ _ _ hf := (S.goodSubgroup _ _).zsmul_mem hf n

@[simp] theorem mat_nsmul (n : ℕ) (f : X ⟶ Y) : (n • f).mat = n • f.mat := rfl

@[simp] theorem mat_zsmul (n : ℤ) (f : X ⟶ Y) : (n • f).mat = n • f.mat := rfl

variable {R : Type*} [Semiring R] [Linear R C] [S.LawLinear R]

section

local instance homModule : Module R (X ⟶ Y) := by
  letI : SMul R (X ⟶ Y) := ⟨fun r f => ⟨_, LawLinear.smul r f.good⟩⟩
  exact Function.Injective.module R matAddHom (fun {_ _} => hom_ext) (fun _ _ => rfl)

instance (priority := 900) : Linear R S.Cat where
  smul_comp _ _ _ r f g := by
    have := Law.isTop S
    exact hom_ext (Mat.smul_comp r (f.pair g))
  comp_smul _ _ _ f r g := by
    have := Law.isTop S
    exact hom_ext (Mat.comp_smul r (f.pair g))

end

@[simp] theorem mat_smul (r : R) (f : X ⟶ Y) : (r • f).mat = r • f.mat := rfl

end MatSystem
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
