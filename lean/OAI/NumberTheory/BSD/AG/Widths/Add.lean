module

public import OAI.NumberTheory.BSD.AG.Widths.Sq

/-!
# Additive API for widths, rows and matrices
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

variable {s t : Bool} {c : Color} {J : Scope} {ι : Type*} {u : Finset ι}

namespace RealMatrix

variable {x y : Width}

lemma zero : RealMatrix 0 :=
  fun _ _ => rfl

lemma add (h : RealMatrix x) (g : RealMatrix y) : RealMatrix (x + y) :=
  fun i j => by
    rw [FMat.add_apply, Complex.add_im, h i j, g i j, add_zero]

lemma neg (h : RealMatrix x) : RealMatrix (-x) :=
  fun i j => by
    rw [FMat.neg_apply, Complex.neg_im, h i j, neg_zero]

lemma sub (h : RealMatrix x) (g : RealMatrix y) : RealMatrix (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup : AddSubgroup Width where
  carrier := {z | RealMatrix z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : RealMatrix x) (n : ℕ) : RealMatrix (n • x) :=
  addSubgroup.nsmul_mem h n

lemma zsmul (h : RealMatrix x) (n : ℤ) : RealMatrix (n • x) :=
  addSubgroup.zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, RealMatrix (f i)) :
    RealMatrix (∑ i ∈ u, f i) :=
  addSubgroup.sum_mem h

end RealMatrix

namespace Block

variable {x y : Width}

lemma zero : Block 0 where
  cross := fun _ _ _ => rfl
  real := fun _ _ _ => rfl

lemma add (h : Block x) (g : Block y) : Block (x + y) where
  cross := fun i j e => by
    rw [FMat.add_apply, @h.cross i j e, @g.cross i j e, add_zero]
  real := fun i j e => by
    rw [FMat.add_apply, Complex.add_im, @h.real i j e, @g.real i j e, add_zero]

lemma neg (h : Block x) : Block (-x) where
  cross := fun i j e => by
    rw [FMat.neg_apply, @h.cross i j e, neg_zero]
  real := fun i j e => by
    rw [FMat.neg_apply, Complex.neg_im, @h.real i j e, neg_zero]

lemma sub (h : Block x) (g : Block y) : Block (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup : AddSubgroup Width where
  carrier := {z | Block z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : Block x) (n : ℕ) : Block (n • x) :=
  addSubgroup.nsmul_mem h n

lemma zsmul (h : Block x) (n : ℤ) : Block (n • x) :=
  addSubgroup.zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, Block (f i)) :
    Block (∑ i ∈ u, f i) :=
  addSubgroup.sum_mem h

end Block

namespace RatBlock

variable {x y : Width}

lemma zero : RatBlock 0 where
  toBlock := .zero
  rat := fun _ _ => QI.zero_mem

lemma add (h : RatBlock x) (g : RatBlock y) : RatBlock (x + y) where
  toBlock := h.toBlock.add g.toBlock
  rat := fun i j => QI.add_mem (h.rat i j) (g.rat i j)

lemma neg (h : RatBlock x) : RatBlock (-x) where
  toBlock := h.toBlock.neg
  rat := fun i j => QI.neg_mem (h.rat i j)

lemma sub (h : RatBlock x) (g : RatBlock y) : RatBlock (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup : AddSubgroup Width where
  carrier := {z | RatBlock z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : RatBlock x) (n : ℕ) : RatBlock (n • x) :=
  addSubgroup.nsmul_mem h n

lemma zsmul (h : RatBlock x) (n : ℤ) : RatBlock (n • x) :=
  addSubgroup.zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, RatBlock (f i)) :
    RatBlock (∑ i ∈ u, f i) :=
  addSubgroup.sum_mem h

end RatBlock

namespace BlockWidth

variable {x y : Width}

lemma zero : BlockWidth 0 where
  toBlock := .zero
  herm := star_zero _

lemma add (h : BlockWidth x) (g : BlockWidth y) : BlockWidth (x + y) where
  toBlock := h.toBlock.add g.toBlock
  herm := by rw [star_add, h.herm, g.herm]

lemma neg (h : BlockWidth x) : BlockWidth (-x) where
  toBlock := h.toBlock.neg
  herm := by rw [star_neg, h.herm]

lemma sub (h : BlockWidth x) (g : BlockWidth y) : BlockWidth (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup : AddSubgroup Width where
  carrier := {z | BlockWidth z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : BlockWidth x) (n : ℕ) : BlockWidth (n • x) :=
  addSubgroup.nsmul_mem h n

lemma zsmul (h : BlockWidth x) (n : ℤ) : BlockWidth (n • x) :=
  addSubgroup.zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, BlockWidth (f i)) :
    BlockWidth (∑ i ∈ u, f i) :=
  addSubgroup.sum_mem h

end BlockWidth

namespace RealWidth

variable {x y : Width}

lemma zero : RealWidth 0 where
  toBlockWidth := .zero
  ordinary := fun _ _ _ _ => rfl

lemma add (h : RealWidth x) (g : RealWidth y) : RealWidth (x + y) where
  toBlockWidth := h.toBlockWidth.add g.toBlockWidth
  ordinary := fun i j hi ne => by
    rw [FMat.add_apply, @h.ordinary i j hi ne, @g.ordinary i j hi ne, add_zero]

lemma neg (h : RealWidth x) : RealWidth (-x) where
  toBlockWidth := h.toBlockWidth.neg
  ordinary := fun i j hi ne => by
    rw [FMat.neg_apply, @h.ordinary i j hi ne, neg_zero]

lemma sub (h : RealWidth x) (g : RealWidth y) : RealWidth (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup : AddSubgroup Width where
  carrier := {z | RealWidth z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : RealWidth x) (n : ℕ) : RealWidth (n • x) :=
  addSubgroup.nsmul_mem h n

lemma zsmul (h : RealWidth x) (n : ℤ) : RealWidth (n • x) :=
  addSubgroup.zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, RealWidth (f i)) :
    RealWidth (∑ i ∈ u, f i) :=
  addSubgroup.sum_mem h

end RealWidth

namespace RawWidth

variable {x y : Width}

lemma zero : RawWidth t 0 where
  toBlockWidth := .zero
  rat := fun _ _ => QI.zero_mem
  int := fun _ _ _ _ => ZI.zero_mem

lemma add (h : RawWidth t x) (g : RawWidth t y) : RawWidth t (x + y) where
  toBlockWidth := h.toBlockWidth.add g.toBlockWidth
  rat := fun i j => QI.add_mem (h.rat i j) (g.rat i j)
  int := fun i j hi hj => ZI.add_mem (@h.int i j hi hj) (@g.int i j hi hj)

lemma neg (h : RawWidth t x) : RawWidth t (-x) where
  toBlockWidth := h.toBlockWidth.neg
  rat := fun i j => QI.neg_mem (h.rat i j)
  int := fun i j hi hj => ZI.neg_mem (@h.int i j hi hj)

lemma sub (h : RawWidth t x) (g : RawWidth t y) : RawWidth t (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (t : Bool) : AddSubgroup Width where
  carrier := {z | RawWidth t z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : RawWidth t x) (n : ℕ) : RawWidth t (n • x) :=
  (addSubgroup t).nsmul_mem h n

lemma zsmul (h : RawWidth t x) (n : ℤ) : RawWidth t (n • x) :=
  (addSubgroup t).zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, RawWidth t (f i)) :
    RawWidth t (∑ i ∈ u, f i) :=
  (addSubgroup t).sum_mem h

end RawWidth

namespace AGWidth

variable {x y : Width}

lemma zero : AGWidth t 0 where
  toRawWidth := .zero
  evenM := fun _ _ _ _ _ => by simp

lemma add (h : AGWidth t x) (g : AGWidth t y) : AGWidth t (x + y) where
  toRawWidth := h.toRawWidth.add g.toRawWidth
  evenM := fun i j hi hj e => by
    rw [FMat.add_apply, add_div]
    exact ZI.add_mem (@h.evenM i j hi hj e) (@g.evenM i j hi hj e)

lemma neg (h : AGWidth t x) : AGWidth t (-x) where
  toRawWidth := h.toRawWidth.neg
  evenM := fun i j hi hj e => by
    rw [FMat.neg_apply, neg_div]
    exact ZI.neg_mem (@h.evenM i j hi hj e)

lemma sub (h : AGWidth t x) (g : AGWidth t y) : AGWidth t (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (t : Bool) : AddSubgroup Width where
  carrier := {z | AGWidth t z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : AGWidth t x) (n : ℕ) : AGWidth t (n • x) :=
  (addSubgroup t).nsmul_mem h n

lemma zsmul (h : AGWidth t x) (n : ℤ) : AGWidth t (n • x) :=
  (addSubgroup t).zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, AGWidth t (f i)) :
    AGWidth t (∑ i ∈ u, f i) :=
  (addSubgroup t).sum_mem h

end AGWidth

namespace GoodWidth

variable {x y : Width}

lemma zero : GoodWidth 0 where
  toRealWidth := .zero
  rat := fun _ _ => QI.zero_mem
  even := fun _ _ => by simp

lemma add (h : GoodWidth x) (g : GoodWidth y) : GoodWidth (x + y) where
  toRealWidth := h.toRealWidth.add g.toRealWidth
  rat := fun i j => QI.add_mem (h.rat i j) (g.rat i j)
  even := fun i hi => by
    rw [FMat.add_apply, add_div]
    exact ZI.add_mem (@h.even i hi) (@g.even i hi)

lemma neg (h : GoodWidth x) : GoodWidth (-x) where
  toRealWidth := h.toRealWidth.neg
  rat := fun i j => QI.neg_mem (h.rat i j)
  even := fun i hi => by
    rw [FMat.neg_apply, neg_div]
    exact ZI.neg_mem (@h.even i hi)

lemma sub (h : GoodWidth x) (g : GoodWidth y) : GoodWidth (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup : AddSubgroup Width where
  carrier := {z | GoodWidth z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : GoodWidth x) (n : ℕ) : GoodWidth (n • x) :=
  addSubgroup.nsmul_mem h n

lemma zsmul (h : GoodWidth x) (n : ℤ) : GoodWidth (n • x) :=
  addSubgroup.zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, GoodWidth (f i)) :
    GoodWidth (∑ i ∈ u, f i) :=
  addSubgroup.sum_mem h

end GoodWidth

namespace AGSubst

variable {x y : Width}

lemma zero : AGSubst s t 0 where
  toRatBlock := .zero
  int := fun _ _ _ => ZI.zero_mem
  lower := fun _ _ _ _ => rfl

lemma add (h : AGSubst s t x) (g : AGSubst s t y) : AGSubst s t (x + y) where
  toRatBlock := h.toRatBlock.add g.toRatBlock
  int := fun i j hj => ZI.add_mem (@h.int i j hj) (@g.int i j hj)
  lower := fun i j hi hj => by
    rw [FMat.add_apply, @h.lower i j hi hj, @g.lower i j hi hj, add_zero]

lemma neg (h : AGSubst s t x) : AGSubst s t (-x) where
  toRatBlock := h.toRatBlock.neg
  int := fun i j hj => ZI.neg_mem (@h.int i j hj)
  lower := fun i j hi hj => by
    rw [FMat.neg_apply, @h.lower i j hi hj, neg_zero]

lemma sub (h : AGSubst s t x) (g : AGSubst s t y) : AGSubst s t (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (s : Bool) (t : Bool) : AddSubgroup Width where
  carrier := {z | AGSubst s t z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : AGSubst s t x) (n : ℕ) : AGSubst s t (n • x) :=
  (addSubgroup s t).nsmul_mem h n

lemma zsmul (h : AGSubst s t x) (n : ℤ) : AGSubst s t (n • x) :=
  (addSubgroup s t).zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, AGSubst s t (f i)) :
    AGSubst s t (∑ i ∈ u, f i) :=
  (addSubgroup s t).sum_mem h

end AGSubst

namespace BlockRow

variable {x y : MarkRow}

lemma zero : BlockRow c 0 where
  cross := fun _ _ => rfl
  real := fun _ _ => rfl

lemma add (h : BlockRow c x) (g : BlockRow c y) : BlockRow c (x + y) where
  cross := fun i e => by
    rw [Finsupp.add_apply, @h.cross i e, @g.cross i e, add_zero]
  real := fun e i => by
    rw [Finsupp.add_apply, Complex.add_im, h.real e i, g.real e i, add_zero]

lemma neg (h : BlockRow c x) : BlockRow c (-x) where
  cross := fun i e => by
    rw [Finsupp.neg_apply, @h.cross i e, neg_zero]
  real := fun e i => by
    rw [Finsupp.neg_apply, Complex.neg_im, h.real e i, neg_zero]

lemma sub (h : BlockRow c x) (g : BlockRow c y) : BlockRow c (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (c : Color) : AddSubgroup MarkRow where
  carrier := {z | BlockRow c z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : BlockRow c x) (n : ℕ) : BlockRow c (n • x) :=
  (addSubgroup c).nsmul_mem h n

lemma zsmul (h : BlockRow c x) (n : ℤ) : BlockRow c (n • x) :=
  (addSubgroup c).zsmul_mem h n

lemma sum {f : ι → MarkRow} (h : ∀ i ∈ u, BlockRow c (f i)) :
    BlockRow c (∑ i ∈ u, f i) :=
  (addSubgroup c).sum_mem h

end BlockRow

namespace RatRow

variable {x y : MarkRow}

lemma zero : RatRow c 0 where
  toBlockRow := .zero
  rat := fun _ => QI.zero_mem

lemma add (h : RatRow c x) (g : RatRow c y) : RatRow c (x + y) where
  toBlockRow := h.toBlockRow.add g.toBlockRow
  rat := fun i => QI.add_mem (h.rat i) (g.rat i)

lemma neg (h : RatRow c x) : RatRow c (-x) where
  toBlockRow := h.toBlockRow.neg
  rat := fun i => QI.neg_mem (h.rat i)

lemma sub (h : RatRow c x) (g : RatRow c y) : RatRow c (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (c : Color) : AddSubgroup MarkRow where
  carrier := {z | RatRow c z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : RatRow c x) (n : ℕ) : RatRow c (n • x) :=
  (addSubgroup c).nsmul_mem h n

lemma zsmul (h : RatRow c x) (n : ℤ) : RatRow c (n • x) :=
  (addSubgroup c).zsmul_mem h n

lemma sum {f : ι → MarkRow} (h : ∀ i ∈ u, RatRow c (f i)) :
    RatRow c (∑ i ∈ u, f i) :=
  (addSubgroup c).sum_mem h

end RatRow

namespace RealRow

variable {x y : MarkRow}

lemma zero : RealRow c 0 where
  toBlockRow := .zero
  divided := fun _ _ => rfl

lemma add (h : RealRow c x) (g : RealRow c y) : RealRow c (x + y) where
  toBlockRow := h.toBlockRow.add g.toBlockRow
  divided := fun i hi => by
    rw [Finsupp.add_apply, @h.divided i hi, @g.divided i hi, add_zero]

lemma neg (h : RealRow c x) : RealRow c (-x) where
  toBlockRow := h.toBlockRow.neg
  divided := fun i hi => by
    rw [Finsupp.neg_apply, @h.divided i hi, neg_zero]

lemma sub (h : RealRow c x) (g : RealRow c y) : RealRow c (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (c : Color) : AddSubgroup MarkRow where
  carrier := {z | RealRow c z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : RealRow c x) (n : ℕ) : RealRow c (n • x) :=
  (addSubgroup c).nsmul_mem h n

lemma zsmul (h : RealRow c x) (n : ℤ) : RealRow c (n • x) :=
  (addSubgroup c).zsmul_mem h n

lemma sum {f : ι → MarkRow} (h : ∀ i ∈ u, RealRow c (f i)) :
    RealRow c (∑ i ∈ u, f i) :=
  (addSubgroup c).sum_mem h

end RealRow

namespace GoodRow

variable {x y : MarkRow}

lemma zero : GoodRow c 0 where
  toRealRow := .zero
  rat := fun _ => QI.zero_mem

lemma add (h : GoodRow c x) (g : GoodRow c y) : GoodRow c (x + y) where
  toRealRow := h.toRealRow.add g.toRealRow
  rat := fun i => QI.add_mem (h.rat i) (g.rat i)

lemma neg (h : GoodRow c x) : GoodRow c (-x) where
  toRealRow := h.toRealRow.neg
  rat := fun i => QI.neg_mem (h.rat i)

lemma sub (h : GoodRow c x) (g : GoodRow c y) : GoodRow c (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (c : Color) : AddSubgroup MarkRow where
  carrier := {z | GoodRow c z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : GoodRow c x) (n : ℕ) : GoodRow c (n • x) :=
  (addSubgroup c).nsmul_mem h n

lemma zsmul (h : GoodRow c x) (n : ℤ) : GoodRow c (n • x) :=
  (addSubgroup c).zsmul_mem h n

lemma sum {f : ι → MarkRow} (h : ∀ i ∈ u, GoodRow c (f i)) :
    GoodRow c (∑ i ∈ u, f i) :=
  (addSubgroup c).sum_mem h

end GoodRow

namespace AGRow

variable {x y : MarkRow}

lemma zero : AGRow t c 0 where
  toBlockRow := .zero
  rat := fun _ => QI.zero_mem
  int := fun _ _ => ZI.zero_mem

lemma add (h : AGRow t c x) (g : AGRow t c y) : AGRow t c (x + y) where
  toBlockRow := h.toBlockRow.add g.toBlockRow
  rat := fun i => QI.add_mem (h.rat i) (g.rat i)
  int := fun i hi => ZI.add_mem (@h.int i hi) (@g.int i hi)

lemma neg (h : AGRow t c x) : AGRow t c (-x) where
  toBlockRow := h.toBlockRow.neg
  rat := fun i => QI.neg_mem (h.rat i)
  int := fun i hi => ZI.neg_mem (@h.int i hi)

lemma sub (h : AGRow t c x) (g : AGRow t c y) : AGRow t c (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (t : Bool) (c : Color) : AddSubgroup MarkRow where
  carrier := {z | AGRow t c z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : AGRow t c x) (n : ℕ) : AGRow t c (n • x) :=
  (addSubgroup t c).nsmul_mem h n

lemma zsmul (h : AGRow t c x) (n : ℤ) : AGRow t c (n • x) :=
  (addSubgroup t c).zsmul_mem h n

lemma sum {f : ι → MarkRow} (h : ∀ i ∈ u, AGRow t c (f i)) :
    AGRow t c (∑ i ∈ u, f i) :=
  (addSubgroup t c).sum_mem h

end AGRow

namespace GoodWidthIn

variable {x y : Width}

lemma zero : GoodWidthIn J 0 := ⟨.zero, .zero⟩

lemma add (h : GoodWidthIn J x) (g : GoodWidthIn J y) : GoodWidthIn J (x + y) :=
  ⟨h.1.add g.1, h.2.add g.2⟩

lemma neg (h : GoodWidthIn J x) : GoodWidthIn J (-x) :=
  ⟨h.1.neg, h.2.neg⟩

lemma sub (h : GoodWidthIn J x) (g : GoodWidthIn J y) : GoodWidthIn J (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (J : Scope) : AddSubgroup Width where
  carrier := {z | GoodWidthIn J z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : GoodWidthIn J x) (n : ℕ) : GoodWidthIn J (n • x) :=
  (addSubgroup J).nsmul_mem h n

lemma zsmul (h : GoodWidthIn J x) (n : ℤ) : GoodWidthIn J (n • x) :=
  (addSubgroup J).zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, GoodWidthIn J (f i)) :
    GoodWidthIn J (∑ i ∈ u, f i) :=
  (addSubgroup J).sum_mem h

end GoodWidthIn

namespace RealWidthIn

variable {x y : Width}

lemma zero : RealWidthIn J 0 := ⟨.zero, .zero⟩

lemma add (h : RealWidthIn J x) (g : RealWidthIn J y) : RealWidthIn J (x + y) :=
  ⟨h.1.add g.1, h.2.add g.2⟩

lemma neg (h : RealWidthIn J x) : RealWidthIn J (-x) :=
  ⟨h.1.neg, h.2.neg⟩

lemma sub (h : RealWidthIn J x) (g : RealWidthIn J y) : RealWidthIn J (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (J : Scope) : AddSubgroup Width where
  carrier := {z | RealWidthIn J z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : RealWidthIn J x) (n : ℕ) : RealWidthIn J (n • x) :=
  (addSubgroup J).nsmul_mem h n

lemma zsmul (h : RealWidthIn J x) (n : ℤ) : RealWidthIn J (n • x) :=
  (addSubgroup J).zsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, RealWidthIn J (f i)) :
    RealWidthIn J (∑ i ∈ u, f i) :=
  (addSubgroup J).sum_mem h

end RealWidthIn

namespace GoodRowIn

variable {x y : MarkRow}

lemma zero : GoodRowIn J c 0 := ⟨.zero, by simp⟩

lemma add (h : GoodRowIn J c x) (g : GoodRowIn J c y) : GoodRowIn J c (x + y) :=
  ⟨h.1.add g.1, Finsupp.support_add.trans (Finset.union_subset h.2 g.2)⟩

lemma neg (h : GoodRowIn J c x) : GoodRowIn J c (-x) :=
  ⟨h.1.neg, by simpa using h.2⟩

lemma sub (h : GoodRowIn J c x) (g : GoodRowIn J c y) : GoodRowIn J c (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (J : Scope) (c : Color) : AddSubgroup MarkRow where
  carrier := {z | GoodRowIn J c z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : GoodRowIn J c x) (n : ℕ) : GoodRowIn J c (n • x) :=
  (addSubgroup J c).nsmul_mem h n

lemma zsmul (h : GoodRowIn J c x) (n : ℤ) : GoodRowIn J c (n • x) :=
  (addSubgroup J c).zsmul_mem h n

lemma sum {f : ι → MarkRow} (h : ∀ i ∈ u, GoodRowIn J c (f i)) :
    GoodRowIn J c (∑ i ∈ u, f i) :=
  (addSubgroup J c).sum_mem h

end GoodRowIn

namespace RealRowIn

variable {x y : MarkRow}

lemma zero : RealRowIn J c 0 := ⟨.zero, by simp⟩

lemma add (h : RealRowIn J c x) (g : RealRowIn J c y) : RealRowIn J c (x + y) :=
  ⟨h.1.add g.1, Finsupp.support_add.trans (Finset.union_subset h.2 g.2)⟩

lemma neg (h : RealRowIn J c x) : RealRowIn J c (-x) :=
  ⟨h.1.neg, by simpa using h.2⟩

lemma sub (h : RealRowIn J c x) (g : RealRowIn J c y) : RealRowIn J c (x - y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

def addSubgroup (J : Scope) (c : Color) : AddSubgroup MarkRow where
  carrier := {z | RealRowIn J c z}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (h : RealRowIn J c x) (n : ℕ) : RealRowIn J c (n • x) :=
  (addSubgroup J c).nsmul_mem h n

lemma zsmul (h : RealRowIn J c x) (n : ℤ) : RealRowIn J c (n • x) :=
  (addSubgroup J c).zsmul_mem h n

lemma sum {f : ι → MarkRow} (h : ∀ i ∈ u, RealRowIn J c (f i)) :
    RealRowIn J c (∑ i ∈ u, f i) :=
  (addSubgroup J c).sum_mem h

end RealRowIn

variable {I : Scope} {x : MarkRow} {W V : Width}

lemma GoodWidth.toRawWidth (h : GoodWidth W) : RawWidth true W := h.toAGWidth.toRawWidth

lemma GoodWidthIn.toRealWidthIn (h : GoodWidthIn J W) : RealWidthIn J W :=
  ⟨h.1.toRealWidth, h.2⟩

lemma GoodRowIn.toRealRowIn (h : GoodRowIn J c x) : RealRowIn J c x :=
  ⟨h.1.toRealRow, h.2⟩

lemma GoodWidthIn.mono (h : GoodWidthIn I W) (sub : I ⊆ J) : GoodWidthIn J W :=
  ⟨h.1, h.2.mono sub⟩

lemma GoodRowIn.mono (h : GoodRowIn I c x) (sub : I ⊆ J) : GoodRowIn J c x :=
  ⟨h.1, h.2.trans sub⟩

lemma RealWidthIn.mono (h : RealWidthIn I W) (sub : I ⊆ J) : RealWidthIn J W :=
  ⟨h.1, h.2.mono sub⟩

lemma RealRowIn.mono (h : RealRowIn I c x) (sub : I ⊆ J) : RealRowIn J c x :=
  ⟨h.1, h.2.trans sub⟩

namespace DiagonalWidth

lemma zero : DiagonalWidth 0 := ⟨.zero, fun _ _ _ => rfl, le_rfl⟩

lemma add (h : DiagonalWidth W) (g : DiagonalWidth V) : DiagonalWidth (W + V) where
  toGoodWidth := h.toGoodWidth.add g.toGoodWidth
  off := fun _ _ e => by rw [FMat.add_apply, h.off e, g.off e, add_zero]
  nonneg := add_nonneg h.nonneg g.nonneg

def addSubmonoid : AddSubmonoid Width where
  carrier := {W | DiagonalWidth W}
  add_mem' := add
  zero_mem' := zero

lemma nsmul (h : DiagonalWidth W) (n : ℕ) : DiagonalWidth (n • W) :=
  addSubmonoid.nsmul_mem h n

lemma sum {f : ι → Width} (h : ∀ i ∈ u, DiagonalWidth (f i)) :
    DiagonalWidth (∑ i ∈ u, f i) :=
  addSubmonoid.sum_mem h

end DiagonalWidth

end OAI.NumberTheory.BSD
