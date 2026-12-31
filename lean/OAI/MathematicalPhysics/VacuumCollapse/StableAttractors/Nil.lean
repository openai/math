module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset

/-!
# Squarefree list algebra

`Nil ι R` is the commutative ring of formal sums over squarefree monomials indexed
by `ι`, each variable squaring to zero. Thus `ι` indexes *labelled* slots, even repeated
inputs need different labels. Coefficient extraction, ring maps and functoriality.
Used for mixed coefficients (and first variations using a single slot).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Commutative squarefree algebra. Variables commute and square to zero. -/
structure Nil (ι R : Type*) where
  coeff : Finset ι → R

namespace Nil

open Finset
open scoped Classical

variable {ι κ R S T : Type*}

@[ext] lemma ext {x y : Nil ι R} (h : ∀ s, x.coeff s = y.coeff s) : x = y :=
  congrArg mk (funext h)

lemma coeff_injective : Function.Injective (coeff (ι := ι) (R := R)) :=
  fun _ _ h => congrArg mk h

@[simp] lemma coeff_mk (x : Finset ι → R) : (mk x).coeff = x := rfl

instance [Zero R] : Zero (Nil ι R) := ⟨⟨0⟩⟩
instance [Add R] : Add (Nil ι R) := ⟨fun x y => ⟨x.coeff + y.coeff⟩⟩
instance [Neg R] : Neg (Nil ι R) := ⟨fun x => ⟨-x.coeff⟩⟩
instance [Sub R] : Sub (Nil ι R) := ⟨fun x y => ⟨x.coeff - y.coeff⟩⟩
instance [SMul S R] : SMul S (Nil ι R) := ⟨fun a x => ⟨a • x.coeff⟩⟩

variable (x y z : Nil ι R) (s t : Finset ι)

@[simp] lemma coeff_zero [Zero R] : (0 : Nil ι R).coeff s = 0 := rfl
@[simp] lemma coeff_add [Add R] : (x + y).coeff s = x.coeff s + y.coeff s := rfl
@[simp] lemma coeff_neg [Neg R] : (-x).coeff s = -x.coeff s := rfl
@[simp] lemma coeff_sub [Sub R] : (x - y).coeff s = x.coeff s - y.coeff s := rfl
@[simp] lemma coeff_smul [SMul S R] (a : S) : (a • x).coeff s = a • x.coeff s := rfl

instance [AddCommGroup R] : AddCommGroup (Nil ι R) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddCommGroup R] [Semiring S] [Module S R] : Module S (Nil ι R) :=
  Function.Injective.module S
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ => rfl }
    coeff_injective (fun _ _ => rfl)

/-- Single supported term. -/
def single [Zero R] (s : Finset ι) (r : R) : Nil ι R :=
  ⟨fun t => if t = s then r else 0⟩

@[simp] lemma coeff_single [Zero R] [DecidableEq ι] (r : R) :
    (single s r).coeff t = if t = s then r else 0 := by
  unfold single
  by_cases h : t = s <;> simp [h]

variable [CommRing R]

instance : One (Nil ι R) := ⟨single ∅ 1⟩

/-- Keep the convolution opaque to avoid expensive reductions in products of products. -/
opaque mulBundle :
    {m : Nil ι R → Nil ι R → Nil ι R //
      m = fun x y => ⟨fun s => ∑ t ∈ s.powerset, x.coeff t * y.coeff (s \ t)⟩} :=
  ⟨_, rfl⟩

instance : Mul (Nil ι R) := ⟨mulBundle.val⟩

@[simp] lemma coeff_one [DecidableEq ι] :
    (1 : Nil ι R).coeff s = if s = ∅ then 1 else 0 :=
  coeff_single _ _ _

lemma coeff_mul [DecidableEq ι] :
    (x * y).coeff s = ∑ t ∈ s.powerset, x.coeff t * y.coeff (s \ t) := by
  rename_i d
  change (mulBundle.val x y).coeff s = _
  rw [mulBundle.property, Subsingleton.elim d (Classical.typeDecidableEq ι)]
  rfl

lemma comm : x * y = y * x := by
  ext s
  rw [coeff_mul, coeff_mul]
  refine sum_bij' (fun t _ => s \ t) (fun t _ => s \ t) ?_ ?_ ?_ ?_ ?_
    <;> intro t ht
  · exact mem_powerset.mpr sdiff_subset
  · exact mem_powerset.mpr sdiff_subset
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  · rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht), mul_comm]

lemma assoc : x * y * z = x * (y * z) := by
  ext s
  simp only [coeff_mul, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩)
    (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨u, v⟩ huv
    simp only [mem_sigma, mem_powerset] at huv ⊢
  · exact ⟨huv.2.trans huv.1, sdiff_subset_sdiff huv.1 Subset.rfl⟩
  · exact ⟨union_subset huv.1 (huv.2.trans sdiff_subset), subset_union_left⟩
  · simp only [union_sdiff_of_subset huv.2]
  · have h : v \ u = v := Subset.antisymm sdiff_subset
      (fun _ hv => mem_sdiff.mpr ⟨hv, (mem_sdiff.mp (huv.2 hv)).2⟩)
    simp only [union_comm u v, Finset.union_sdiff_self, h]
  · rw [Finset.sdiff_sdiff_left', ← sdiff_union_distrib, union_sdiff_of_subset huv.2, mul_assoc]

lemma coeff_single_mul [DecidableEq ι] (a : R) :
    (single t a * x).coeff s = if t ⊆ s then a * x.coeff (s \ t) else 0 := by
  simp [coeff_mul]

lemma one_mul' : 1 * x = x := by
  change single ∅ 1 * x = x
  ext s; simp [coeff_single_mul]

instance : CommRing (Nil ι R) where
  mul_assoc x y z := assoc x y z
  mul_comm x y := comm x y
  one_mul x := one_mul' x
  mul_one _ := by rw [comm, one_mul']
  zero_mul _ := by ext; simp [coeff_mul]
  mul_zero _ := by ext; simp [coeff_mul]
  left_distrib _ _ _ := by ext; simp [coeff_mul, mul_add, sum_add_distrib]
  right_distrib _ _ _ := by ext; simp [coeff_mul, add_mul, sum_add_distrib]
  natCast n := single ∅ n
  natCast_zero := by ext; simp
  natCast_succ _ := by ext t; by_cases h : t = ∅ <;> simp [h]
  intCast z := single ∅ z
  intCast_ofNat n := by change _ = single ∅ (n : R); simp
  intCast_negSucc n := by
    change _ = -single ∅ (↑(n+1) : R)
    ext t; by_cases h : t = ∅ <;> simp [h]

/-- Scalars included in empty degree. -/
def C : R →+* Nil ι R where
  toFun := single ∅
  map_one' := rfl
  map_zero' := by ext; simp
  map_add' _ _ := by ext t; by_cases h : t = ∅ <;> simp [h]
  map_mul' _ _ := by ext; simp [coeff_single_mul]

@[simp] lemma coeff_C [DecidableEq ι] (a : R) :
    (C a).coeff s = if s = ∅ then a else 0 := coeff_single _ _ _

@[simp] lemma coeff_C_mul (a : R) : (C a * x).coeff s = a * x.coeff s := by
  change (single ∅ a * x).coeff _ = _
  simp [coeff_single_mul]

instance [CommSemiring S] [Algebra S R] : Algebra S (Nil ι R) where
  algebraMap := C.comp (algebraMap S R)
  commutes' _ _ := mul_comm _ _
  smul_def' a x := by ext; rw [RingHom.comp_apply, coeff_C_mul, coeff_smul, Algebra.smul_def]

lemma algebraMap_apply [CommSemiring S] [Algebra S R] (a : S) :
    algebraMap S (Nil ι R) a = C (algebraMap S R a) := rfl

@[simp] lemma coeff_sum (u : Finset κ) (f : κ → Nil ι R) :
    (∑ k ∈ u, f k).coeff s = ∑ k ∈ u, (f k).coeff s := by
  induction u using Finset.induction_on <;> simp_all

/-- Empty-degree projection. -/
def base : Nil ι R →+* R where
  toFun x := x.coeff ∅
  map_one' := by simp
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := by simp [coeff_mul]

lemma base_apply : base x = x.coeff ∅ := rfl

@[simp] lemma base_C (a : R) : base (C a : Nil ι R) = a := by simp [base_apply]

/-- Functoriality in coefficient ring. -/
def map [CommRing S] (f : R →+* S) : Nil ι R →+* Nil ι S where
  toFun x := ⟨fun s => f (x.coeff s)⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp [coeff_mul]

@[simp] lemma coeff_map [CommRing S] (f : R →+* S) :
    (map f x).coeff s = f (x.coeff s) := rfl

/-- Independent scaling in the slots. -/
def rescale (r : ι → R) : Nil ι R →+* Nil ι R where
  toFun x := ⟨fun s => (∏ i ∈ s, r i) * x.coeff s⟩
  map_zero' := by ext; simp
  map_one' := by ext s; by_cases h : s = ∅ <;> simp [h]
  map_add' _ _ := by ext; simp [mul_add]
  map_mul' x y := by
    ext s
    simp only [coeff_mul, mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [← prod_sdiff (mem_powerset.mp ht)]
    ac_rfl

@[simp] lemma coeff_rescale (r : ι → R) :
    (rescale r x).coeff s = (∏ i ∈ s, r i) * x.coeff s := rfl

/-- Set variables outside a given finset to zero. -/
def cut (s : Finset ι) : Nil ι R →+* Nil ι R :=
  rescale (fun i => if i ∈ s then 1 else 0)

@[simp] lemma coeff_cut [DecidableEq ι] :
    (cut t x).coeff s = if s ⊆ t then x.coeff s else 0 := by
  rw [cut, coeff_rescale]
  split
  · rename_i h
    rw [prod_eq_one, one_mul]
    exact fun i hi => ite_eq_left (h hi)
  · rename_i h
    obtain ⟨i, hi, hi'⟩ := not_subset.mp h
    rw [prod_eq_zero hi (ite_eq_right hi'), zero_mul]

lemma sum_powerset_map [AddCommMonoid S] (e : κ ↪ ι) (s : Finset κ) (f : Finset ι → S) :
    ∑ t ∈ (s.map e).powerset, f t = ∑ t ∈ s.powerset, f (t.map e) := by
  have p : (s.map e).powerset = s.powerset.map (mapEmbedding e).toEmbedding := by
    ext; simp [subset_map_iff, eq_comm]
  rw [p, sum_map]; rfl

/-- Restrict or rename slots along an embedding. -/
def restrict (e : κ ↪ ι) : Nil ι R →+* Nil κ R where
  toFun x := ⟨fun s => x.coeff (s.map e)⟩
  map_zero' := rfl
  map_one' := by ext; simp
  map_add' _ _ := rfl
  map_mul' _ _ := by ext; simp [coeff_mul, sum_powerset_map, map_sdiff]

@[simp] lemma coeff_restrict (e : κ ↪ ι) (s : Finset κ) :
    (restrict e x).coeff s = x.coeff (s.map e) := rfl

lemma pow_coeff_eq_zero (h : base x = 0) (n : ℕ) (hs : s.card < n) :
    (x ^ n).coeff s = 0 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, coeff_mul]
    apply sum_eq_zero
    intro t ht
    by_cases e : t = s
    · rw [e, Finset.sdiff_self, ← base_apply, h, mul_zero]
    · have a : t.card < s.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, e⟩)
      rw [ih t (by omega), zero_mul]

lemma pow_eq_zero [Fintype ι] (h : base x = 0) :
    x ^ (Fintype.card ι + 1) = 0 := by
  ext s
  exact pow_coeff_eq_zero _ _ h _ (Nat.lt_succ_of_le (card_le_univ s))

lemma isUnit_iff [Finite ι] : IsUnit x ↔ IsUnit (base x) := by
  let := Fintype.ofFinite ι
  refine ⟨(·.map _), fun h => ?_⟩
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
  let z := 1 - x * C b
  have hz : base z = 0 := by simp [z, hb]
  have e : x * C b = 1 - z := by simp [z]
  refine isUnit_iff_exists_inv.mpr ⟨C b * (∑ i ∈ range (Fintype.card ι + 1), z ^ i), ?_⟩
  rw [← mul_assoc, e, mul_comm, geom_sum_mul_neg, pow_eq_zero _ hz, sub_zero]

lemma coeff_mul_singleton (i : ι) :
    (x * y).coeff {i} = base x * y.coeff {i} + x.coeff {i} * base y := by
  have h : powerset {i} = {∅, {i}} := by ext; simp [Finset.subset_singleton_iff]
  simp [coeff_mul, base_apply, h]

end Nil

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
