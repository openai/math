module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesCell
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Products of cells

We use `CellProd I J` instead of the ordinary product type to avoid the diamond between
the preorder category structure and the product category structure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe w w' v u

namespace BSD.SharedCat

/-- Product of preorders as a fresh type, with its preorder category structure. -/
@[ext] structure CellProd (I J : Type*) where
  fst : I
  snd : J

variable {I J K : Type*}

namespace CellProd

@[simps]
def equiv : CellProd I J ≃ I × J where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1,x.2⟩

instance [Finite I] [Finite J] : Finite (CellProd I J) :=
  Finite.of_equiv _ equiv.symm

instance [Fintype I] [Fintype J] : Fintype (CellProd I J) :=
  Fintype.ofEquiv _ equiv.symm

instance [Preorder I] [Preorder J] : Preorder (CellProd I J) :=
  Preorder.lift equiv

instance [PartialOrder I] [PartialOrder J] : PartialOrder (CellProd I J) :=
  PartialOrder.lift equiv equiv.injective

variable [Preorder I] [Preorder J] [Preorder K]

lemma le_iff (x y : CellProd I J) : x ≤ y ↔ x.fst ≤ y.fst ∧ x.snd ≤ y.snd := Iff.rfl

@[simp] lemma mk_le_mk (i k : I) (j l : J) :
    (⟨i,j⟩ : CellProd I J) ≤ ⟨k,l⟩ ↔ i ≤ k ∧ j ≤ l := Iff.rfl

@[simps!]
def swap : CellProd I J ≃o CellProd J I where
  toFun x := ⟨x.snd,x.fst⟩
  invFun x := ⟨x.snd,x.fst⟩
  map_rel_iff' := and_comm

@[simps!]
def assoc : CellProd (CellProd I J) K ≃o CellProd I (CellProd J K) where
  toFun x := ⟨x.fst.fst,⟨x.fst.snd,x.snd⟩⟩
  invFun x := ⟨⟨x.fst,x.snd.fst⟩,x.snd.snd⟩
  map_rel_iff' := and_assoc.symm

def toProd : CellProd I J ⥤ I × J where
  obj := equiv
  map f := ⟨homOfLE (leOfHom f).1, homOfLE (leOfHom f).2⟩

def ofProd : I × J ⥤ CellProd I J where
  obj := equiv.symm
  map f := homOfLE ⟨leOfHom f.1, leOfHom f.2⟩

def equivalence : CellProd I J ≌ I × J where
  functor := toProd
  inverse := ofProd
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

variable {C : Type*} [Category* C]

def currying : (I ⥤ J ⥤ C) ≌ (CellProd I J ⥤ C) :=
  Functor.currying.trans equivalence.symm.congrLeft

abbrev uncurry (X : I ⥤ J ⥤ C) : CellProd I J ⥤ C := currying.functor.obj X

abbrev curry (X : CellProd I J ⥤ C) : I ⥤ J ⥤ C := currying.inverse.obj X

@[simp] lemma uncurry_obj (X : I ⥤ J ⥤ C) (x : CellProd I J) :
    (uncurry X).obj x = (X.obj x.fst).obj x.snd := rfl

lemma uncurry_map (X : I ⥤ J ⥤ C) {x y : CellProd I J} (f : x ⟶ y) :
    (uncurry X).map f =
      (X.map (homOfLE (leOfHom f).1)).app x.snd ≫
        (X.obj y.fst).map (homOfLE (leOfHom f).2) := rfl

@[simp] lemma curry_obj_obj (X : CellProd I J ⥤ C) (i j) :
    ((curry X).obj i).obj j = X.obj ⟨i,j⟩ := rfl

lemma curry_obj_map (X : CellProd I J ⥤ C) (i) {j j' : J} (f : j ⟶ j') :
    ((curry X).obj i).map f = X.map (homOfLE (show (⟨i,j⟩ : CellProd I J) ≤ ⟨i,j'⟩ from
      ⟨le_rfl,leOfHom f⟩)) := rfl

lemma curry_map_app (X : CellProd I J ⥤ C) {i i' : I} (f : i ⟶ i') (j) :
    ((curry X).map f).app j = X.map (homOfLE (show (⟨i,j⟩ : CellProd I J) ≤ ⟨i',j⟩ from
      ⟨leOfHom f,le_rfl⟩)) := rfl

end CellProd

namespace Cell

variable [Preorder I] [Preorder J] (c : Cell I) (d : Cell J)

open Classical

namespace prod

def horiz (x z : CellProd I J) : ℤ :=
  if x.snd = z.snd then c.inc x.fst z.fst else 0

def vert (x z : CellProd I J) : ℤ :=
  if x.fst = z.fst then ((c.deg x.fst).negOnePow : ℤ) * d.inc x.snd z.snd else 0

omit [Preorder J] in
lemma finite_horiz (z : CellProd I J) : Function.HasFiniteSupport (fun x => horiz c x z) :=
  ((c.finite z.fst).image (fun i => (⟨i,z.snd⟩ : CellProd I J))).subset (by
    rintro ⟨i,j⟩ h
    simp [Function.mem_support, horiz] at h
    exact ⟨i,h.2,by rw [h.1]⟩)

lemma finite_vert (z : CellProd I J) : Function.HasFiniteSupport (fun x => vert c d x z) :=
  ((d.finite z.snd).image (fun j => (⟨z.fst,j⟩ : CellProd I J))).subset (by
    rintro ⟨i,j⟩ h
    simp [Function.mem_support, vert] at h
    exact ⟨j,h.2,by rw [h.1]⟩)

def inc (x z : CellProd I J) := horiz c x z + vert c d x z

lemma finsum {M : Type*} [AddCommGroup M] (g : CellProd I J → M) (k l) :
    ∑ᶠ y, inc c d y ⟨k,l⟩ • g y =
      ∑ i ∈ c.faces k, c.inc i k • g ⟨i,l⟩ +
        ∑ j ∈ d.faces l, (((c.deg k).negOnePow : ℤ) * d.inc j l) • g ⟨k,j⟩ := by
  have aux (f : CellProd I J → ℤ) (hf : Function.HasFiniteSupport f) :
      Function.HasFiniteSupport (fun x => f x • g x) :=
    Set.Finite.subset hf (fun x h he => h (by simp [he]))
  simp only [inc,add_smul]
  rw [finsum_add_distrib (aux _ (finite_horiz ..)) (aux _ (finite_vert ..))]
  congr 1
  · rw [← finsum_emb _ (fun i => ⟨i,l⟩) (fun _ _ h => congrArg CellProd.fst h)]
    · simp only [horiz, ↓reduceIte]
      apply finsum_eq_sum_of_support_subset
      intro i hi
      exact c.mem_faces.mpr (fun h => hi (by simp [h]))
    · rintro ⟨i,j⟩ h
      have : j = l := by by_contra e; simp [horiz, e] at h
      exact ⟨i, by rw [this]⟩
  · rw [← finsum_emb _ (fun j => ⟨k,j⟩) (fun _ _ h => congrArg CellProd.snd h)]
    · simp only [vert, ↓reduceIte]
      apply finsum_eq_sum_of_support_subset
      intro j hj
      exact d.mem_faces.mpr (fun h => hj (by simp [h]))
    · rintro ⟨i,j⟩ h
      have : i = k := by by_contra e; simp [vert, e] at h
      exact ⟨j, by rw [this]⟩

lemma sum_horiz (i j k l) :
    ∑ a ∈ c.faces k, c.inc a k * inc c d ⟨i,j⟩ ⟨a,l⟩ =
    c.inc i k * (((c.deg i).negOnePow : ℤ) * d.inc j l) := by
  by_cases h : j = l
  · subst l
    simp only [inc,horiz,vert,inc_self,mul_zero,ite_self,add_zero, ↓reduceIte]
    simp only [mul_comm (c.inc _ k)]
    exact c.sum_inc_mul_inc i k _ (by rfl)
  simp only [inc,horiz,vert,h, ↓reduceIte, zero_add,mul_ite,mul_zero, Finset.sum_ite_eq]
  simp
  exact Or.inl

lemma sum_vert (i j k l) :
    ∑ b ∈ d.faces l, d.inc b l * inc c d ⟨i,j⟩ ⟨k,b⟩ =
    d.inc j l * c.inc i k := by
  by_cases h : i = k
  · subst k
    simp only [inc,horiz,vert,inc_self,mul_zero,ite_self,zero_add, ↓reduceIte]
    simp only [mul_comm (d.inc _ l), mul_assoc]
    rw [← Finset.mul_sum, d.sum_inc_mul_inc j l _ (by rfl), mul_zero]
  simp only [inc,horiz,vert,h, ↓reduceIte, add_zero,mul_ite,mul_zero, Finset.sum_ite_eq]
  simp
  exact Or.inl

lemma sq (x z) : ∑ᶠ y, inc c d x y * inc c d y z = 0 := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := z
  refine Eq.trans (finsum_congr (fun y => mul_comm _ _)) ?_
  refine (finsum c d (inc c d ⟨i,j⟩) k l).trans ?_
  simp only [smul_eq_mul, mul_assoc]
  rw [sum_horiz, ← Finset.mul_sum, sum_vert]
  by_cases h : c.inc i k = 0
  · simp [h]
  rw [← c.step h, Int.negOnePow_add]
  simp
  rw [mul_comm (d.inc j l), mul_left_comm (c.inc i k), add_neg_cancel]

end prod

open prod in
/-- Product cell, horizontal then vertical differential. -/
def prod : Cell (CellProd I J) where
  deg x := c.deg x.fst + d.deg x.snd
  inc := prod.inc c d
  sq := prod.sq c d
  finite z := ((Set.Finite.union (finite_horiz c z) (finite_vert c d z))).subset
    (Function.support_add _ _)
  le := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    by_cases hij : j = l
    · subst l
      simp [prod.inc,horiz,vert] at h
      exact ⟨c.le h, le_rfl⟩
    · simp [prod.inc,horiz,vert,hij] at h
      exact ⟨h.1.le,d.le h.2⟩
  step := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    dsimp
    by_cases hij : j = l
    · subst l
      simp [prod.inc,horiz,vert] at h
      rw [add_right_comm, c.step h]
    · simp [prod.inc,horiz,vert,hij] at h
      rw [h.1, add_assoc, d.step h.2]

@[simp] lemma prod_deg (x) : (c.prod d).deg x = c.deg x.fst + d.deg x.snd := rfl

lemma prod_inc (x y) :
    (c.prod d).inc x y =
    (if x.snd = y.snd then c.inc x.fst y.fst else 0) +
    (if x.fst = y.fst then ((c.deg x.fst).negOnePow : ℤ) * d.inc x.snd y.snd else 0) := rfl

@[simp] lemma prod_inc_horiz (i k j) : (c.prod d).inc ⟨i,j⟩ ⟨k,j⟩ = c.inc i k := by simp [prod_inc]

@[simp] lemma prod_inc_vert (i j l) :
    (c.prod d).inc ⟨i,j⟩ ⟨i,l⟩ = ((c.deg i).negOnePow : ℤ) * d.inc j l := by simp [prod_inc]

lemma prod_inc_ne {i k j l} (h : i ≠ k) (h' : j ≠ l) :
    (c.prod d).inc ⟨i,j⟩ ⟨k,l⟩ = 0 := by simp [prod_inc,h,h']

lemma prod_assoc_inc [Preorder K] (e : Cell K) (x y) :
    ((c.prod d).prod e).inc x y =
      (c.prod (d.prod e)).inc (CellProd.assoc x) (CellProd.assoc y) := by
  obtain ⟨⟨i,j⟩,k⟩ := x
  obtain ⟨⟨i',j'⟩,k'⟩ := y
  change _ = (c.prod (d.prod e)).inc ⟨i,⟨j,k⟩⟩ ⟨i',⟨j',k'⟩⟩
  by_cases h : i = i' <;> by_cases h' : j = j' <;> by_cases h'' : k = k' <;>
    simp [prod_inc,h,h',h'',Int.negOnePow_add,mul_assoc]

/-- Koszul sign. -/
def prodSign (x : CellProd I J) : ℤˣ := (c.deg x.fst * d.deg x.snd).negOnePow

lemma prod_swap_inc (x y) :
    (c.prod d).inc x y * (c.prodSign d y : ℤ) =
      (c.prodSign d x : ℤ) * (d.prod c).inc (CellProd.swap x) (CellProd.swap y) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  change _ = _ * (d.prod c).inc ⟨j,i⟩ ⟨l,k⟩
  dsimp only [prodSign]
  by_cases h : j = l
  · subst l
    rw [prod_inc_horiz,prod_inc_vert]
    by_cases z : c.inc i k = 0
    · simp [z]
    rw [← c.step z, add_mul, one_mul, Int.negOnePow_add, Units.val_mul]
    ac_rfl
  by_cases h' : i = k
  · subst k
    rw [prod_inc_vert,prod_inc_horiz]
    by_cases z : d.inc j l = 0
    · simp [z]
    rw [← d.step z, mul_add, mul_one, Int.negOnePow_add, Units.val_mul]
    rw [mul_comm _ ((c.deg i).negOnePow : ℤ),
      mul_mul_mul_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul, mul_comm]
  simp [prod_inc,h,h']

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
