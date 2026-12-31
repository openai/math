module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Blot
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Polynomial category
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac
namespace Paper

variable {C : Ac.{0}} {X Y Z W : C}

open Blot Finsupp

abbrev Hom (X Y : C) := Blot (Mor X Y)

def seq (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ink (bil Mor.seq Mor.add_seq Mor.seq_add) f g

@[simp] lemma zero_seq (g : Hom Y Z) : seq (0 : Hom X Y) g = 0 := zero_ink ..
@[simp] lemma seq_zero (f : Hom X Y) : seq f (0 : Hom Y Z) = 0 := ink_zero ..

lemma add_seq (f f' : Hom X Y) (g : Hom Y Z) :
    seq (f + f') g = seq f g + seq f' g := add_ink ..

lemma seq_add (f : Hom X Y) (g g' : Hom Y Z) :
    seq f (g + g') = seq f g + seq f g' := ink_add ..

lemma single_seq_single (c d) (f : Mor X Y) (g : Mor Y Z) :
    seq (single c f) (single d g) = single (c * d) (f ≫ₐ g) :=
  single_ink_single (bil Mor.seq Mor.add_seq Mor.seq_add) ..

@[simp] lemma old_seq_old (f : Mor X Y) (g : Mor Y Z) :
    seq (old f) (old g) = old (f ≫ₐ g) :=
  old_ink_old (bil Mor.seq Mor.add_seq Mor.seq_add) ..

@[simp] lemma old_seq (f : Mor X Y) (g : Hom Y Z) (c) :
    seq (old f) g c = f ≫ₐ g c :=
  old_ink (bil Mor.seq Mor.add_seq Mor.seq_add) ..

@[simp] lemma seq_old (f : Hom X Y) (g : Mor Y Z) (c) :
    seq f (old g) c = f c ≫ₐ g :=
  ink_old (bil Mor.seq Mor.add_seq Mor.seq_add) ..

lemma assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    seq (seq f g) h = seq f (seq g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all only [add_seq]
  | single =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add => simp_all only [seq_add, add_seq]
    | single =>
      induction h using Finsupp.induction_linear with
      | zero => simp
      | add => simp_all only [seq_add]
      | single => simp [single_seq_single, mul_assoc]

def poly (C : Ac.{0}) : Ac.{0} where
  Carrier := C
  Hom := Hom
  id X := old (aid X)
  seq := seq
  id_seq f := by ext; simp
  seq_id f := by ext; simp
  seq_assoc := assoc
  add_seq := add_seq
  seq_add := seq_add
  zero := 0
  id_zero := by rw [Mor.aid_zero, old_zero]
  plus := bip
  fst := old bip.fst
  snd := old bip.snd
  inl := old bip.inl
  inr := old bip.inr
  inl_fst X Y := by simp
  inl_snd X Y := by simp
  inr_fst X Y := by simp
  inr_snd X Y := by simp
  total X Y := by rw [old_seq_old, old_seq_old, ←old_add, bip.total]

def take (C : Ac.{0}) : AF C (poly C) where
  obj X := X
  map := old
  map_aid _ := rfl
  map_seq f g := (old_seq_old f g).symm
  map_add := old_add

lemma shift_seq (c) (f : Hom X Y) (g : Hom Y Z) :
    seq (shift c f) g = shift c (seq f g) := shift_ink ..

lemma seq_shift (c) (f : Hom X Y) (g : Hom Y Z) :
    seq f (shift c g) = shift c (seq f g) := ink_shift ..

def block (f : Hom X Y) (g : Hom Z W) : Hom (bip X Z) (bip Y W) :=
  seq (seq (old bip.fst) f) (old bip.inl) + seq (seq (old bip.snd) g) (old bip.inr)

@[simp] lemma block_apply (f : Hom X Y) (g : Hom Z W) (c) :
    block f g c = bip.map (f c) (g c) := by
  simp [block, bip.map, bip.lift]

@[simp] lemma id_seq (f : Hom X Y) : seq (old (aid X)) f = f := by ext; simp
@[simp] lemma seq_id (f : Hom X Y) : seq f (old (aid Y)) = f := by ext; simp

variable [Tensor C] {U V : C}

def ten (f : Hom X Y) (g : Hom Z W) : Hom (X ⊗ₒ Z) (Y ⊗ₒ W) :=
  ink (bil tMap add_tMap tMap_add) f g

@[simp] lemma zero_ten (g : Hom Z W) : ten (0 : Hom X Y) g = 0 := zero_ink ..
@[simp] lemma ten_zero (f : Hom X Y) : ten f (0 : Hom Z W) = 0 := ink_zero ..

lemma add_ten (f f' : Hom X Y) (g : Hom Z W) :
    ten (f + f') g = ten f g + ten f' g := add_ink ..

lemma ten_add (f : Hom X Y) (g g' : Hom Z W) :
    ten f (g + g') = ten f g + ten f g' := ink_add ..

lemma single_ten_single (c d) (f : Mor X Y) (g : Mor Z W) :
    ten (single c f) (single d g) = single (c * d) (f ⊗ₐ g) :=
  single_ink_single (bil tMap add_tMap tMap_add) ..

@[simp] lemma old_ten_old (f : Mor X Y) (g : Mor Z W) :
    ten (old f) (old g) = old (f ⊗ₐ g) :=
  old_ink_old (bil tMap add_tMap tMap_add) ..

@[simp] lemma old_ten (f : Mor X Y) (g : Hom Z W) (c) :
    ten (old f) g c = f ⊗ₐ g c :=
  old_ink (bil tMap add_tMap tMap_add) ..

@[simp] lemma ten_old (f : Hom X Y) (g : Mor Z W) (c) :
    ten f (old g) c = f c ⊗ₐ g :=
  ink_old (bil tMap add_tMap tMap_add) ..

lemma shift_ten (c) (f : Hom X Y) (g : Hom Z W) :
    ten (shift c f) g = shift c (ten f g) := shift_ink ..

lemma ten_shift (c) (f : Hom X Y) (g : Hom Z W) :
    ten f (shift c g) = shift c (ten f g) := ink_shift ..

lemma interchange (f : Hom X Y) (f' : Hom Y U) (g : Hom Z W) (g' : Hom W V) :
    ten (seq f f') (seq g g') = seq (ten f g) (ten f' g') := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all only [add_ten, add_seq]
  | single =>
    induction f' using Finsupp.induction_linear with
    | zero => simp
    | add => simp_all only [add_ten, seq_add]
    | single =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add => simp_all only [ten_add, add_seq]
      | single =>
        induction g' using Finsupp.induction_linear with
        | zero => simp
        | add => simp_all only [ten_add, seq_add]
        | single =>
          simp only [single_seq_single, single_ten_single]
          rw [mul_mul_mul_comm, tMap_seq]

lemma reassociate (f : Hom X Y) (g : Hom Z W) (h : Hom U V) :
    seq (ten (ten f g) h) (old (tAssoc _ _ _).hom) =
      seq (old (tAssoc _ _ _).hom) (ten f (ten g h)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all only [add_ten, add_seq, seq_add]
  | single =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add => simp_all only [add_ten, ten_add, add_seq, seq_add]
    | single =>
      induction h using Finsupp.induction_linear with
      | zero => simp
      | add => simp_all only [ten_add, add_seq, seq_add]
      | single => simp [old, single_ten_single, single_seq_single, tAssoc_nat, mul_assoc]

lemma braid (f : Hom X Y) (g : Hom Z W) :
    seq (ten f g) (old (tBraid _ _).hom) = seq (old (tBraid _ _).hom) (ten g f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all only [add_ten, ten_add, add_seq, seq_add]
  | single =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add => simp_all only [ten_add, add_ten, add_seq, seq_add]
    | single =>
      rw [old, old, single_ten_single, single_ten_single, single_seq_single, single_seq_single,
        mul_one, one_mul, mul_comm, tBraid_nat]

abbrev seed (C : Ac.{0}) [Tensor C] : Hom (tUnit C) (tUnit C) :=
  old (aid _)

lemma left (f : Hom X Y) :
    seq (ten (seed C) f) (old (tLUnit _).hom) = seq (old (tLUnit _).hom) f := by
  ext; simp [seed, tLUnit_nat]

lemma right (f : Hom X Y) :
    seq (ten f (seed C)) (old (tRUnit _).hom) = seq (old (tRUnit _).hom) f := by
  ext; simp [seed, tRUnit_nat]

lemma pentagon (W X Y Z : C) :
    seq (ten (old (tAssoc W X Y).hom) (old (aid Z)))
      (seq (old (tAssoc W _ Z).hom) (ten (old (aid W)) (old (tAssoc X Y Z).hom))) =
    seq (old (tAssoc _ Y Z).hom) (old (tAssoc W X _).hom) := by
  simp [tPentagon]

lemma hexagon (X Y Z : C) :
    seq (old (tAssoc X Y Z).hom)
      (seq (old (tBraid X _).hom) (old (tAssoc Y Z X).hom)) =
    seq (ten (old (tBraid X Y).hom) (old (aid Z)))
      (seq (old (tAssoc Y X Z).hom) (ten (old (aid Y)) (old (tBraid X Z).hom))) := by
  simp [tHexagon]

lemma symmetry (X Y : C) :
    seq (old (tBraid X Y).hom) (old (tBraid Y X).hom) = old (aid _) := by simp

lemma triangle (X Y : C) :
    seq (old (tAssoc X _ Y).hom) (ten (old (aid X)) (old (tLUnit Y).hom)) =
      ten (old (tRUnit X).hom) (old (aid Y)) := by simp [tTriangle]

lemma ten_id (X Y : C) :
    ten (old (aid X)) (old (aid Y)) = old (aid _) := by simp

instance : Tensor (poly C) where
  tObj := tObj (C := C)
  tMap := ten (C := C)
  tMap_aid := ten_id (C := C)
  tMap_seq := interchange (C := C)
  add_tMap := add_ten (C := C)
  tMap_add := ten_add (C := C)
  tAssoc := fun _ _ _ => (take C).iso (tAssoc _ _ _)
  tAssoc_nat := reassociate (C := C)
  tPentagon := pentagon (C := C)
  tBraid := fun _ _ => (take C).iso (tBraid _ _)
  tBraid_nat := braid (C := C)
  tHexagon := hexagon (C := C)
  tSymmetry := symmetry (C := C)
  tUnit := tUnit C
  tLUnit := fun _ => (take C).iso (tLUnit _)
  tRUnit := fun _ => (take C).iso (tRUnit _)
  tLUnit_nat := left (C := C)
  tRUnit_nat := right (C := C)
  tTriangle := triangle (C := C)

def embed (C : Ac.{0}) [Tensor C] : TFun C (poly C) where
  toAF := take C
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := by
    change seq (ten (old f) (old g)) (old (aid _)) = seq (old (aid _)) (old (f ⊗ₐ g))
    simp
  braid X Y := by
    change seq (old (aid _)) (old (tBraid X Y).hom) =
      seq (old (tBraid X Y).hom) (old (aid _))
    simp
  assoc X Y Z := by
    change seq (ten (old (aid (X ⊗ₒ Y))) (old (aid Z)))
      (seq (old (aid _)) (old (tAssoc X Y Z).hom)) =
      seq (old (tAssoc X Y Z).hom)
        (seq (ten (old (aid X)) (old (aid (Y ⊗ₒ Z)))) (old (aid _)))
    simp
  lunit X := by
    change seq (ten (old (aid (tUnit C))) (old (aid X)))
      (seq (old (aid _)) (old (tLUnit X).hom)) = old (tLUnit X).hom
    simp
  runit X := by
    change seq (ten (old (aid X)) (old (aid (tUnit C))))
      (seq (old (aid _)) (old (tRUnit X).hom)) = old (tRUnit X).hom
    simp

end Paper

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
