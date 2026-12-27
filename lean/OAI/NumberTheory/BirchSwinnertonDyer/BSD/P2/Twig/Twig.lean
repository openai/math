module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Concrete
public import Mathlib.Algebra.DualNumber

/-!
# Leaf differences of Riemann–Roch

The star determinant neatly factors over dual numbers, one factor
per leaf. Taking a slot along a leaf simply differences its leaf
factor (also adjust the root by an infinitesimal scale). This file:
general finite-difference formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twig

open SharedCat TrivSqZeroExt

abbrev Coin := DualNumber ℝ

def pack (x y : ℝ) : Coin := ⟨x,y⟩

@[simp] lemma pack_fst (x y) : (pack x y).fst = x := rfl
@[simp] lemma pack_snd (x y) : (pack x y).snd = y := rfl

def root (x : ℝ) := pack 1 x

lemma root_add (x y) : root (x+y) = root x * root y := by ext <;> simp [root,add_comm]

variable {I : Type*}

lemma fst_prod (s : Finset I) (f : I → Coin) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
  map_prod (fstHom ℝ ℝ ℝ) _ _

variable [DecidableEq I]

lemma split (p q : Coin) : (p*q).snd = p.fst*q.snd + p.snd*q.fst := rfl

lemma snd_prod (s : Finset I) (f : I → Coin) :
    (∏ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd * ∏ j ∈ s.erase i, (f j).fst := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s n ih =>
    rw [Finset.prod_insert n, split, ih, fst_prod, add_comm, Finset.mul_sum,
      Finset.sum_insert n, Finset.erase_insert n]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj n).symm,
      Finset.prod_insert (mt Finset.mem_of_mem_erase n), mul_left_comm]

lemma weighted (x) (s : Finset I) (f : I → Coin) :
    (root x * ∏ i ∈ s, f i).snd =
      x * ∏ i ∈ s, (f i).fst + ∑ i ∈ s, (f i).snd * ∏ j ∈ s.erase i, (f j).fst := by
  rw [split,fst_prod,snd_prod,root,pack_snd,pack_fst,one_mul,add_comm]

variable {P : Type*} [AddCommGroup P] [PartialOrder P] [Mass P ℝ]

def leaf (D : Twist I P Seam) (r i : I) :=
  pack (D.width i) (-rrEnergy (D.seam i r))

lemma rrStar (D : Twist I P Seam) (s : Finset I) (r : I) (hr : r ∈ s) :
    D.rrStar s r = (root (D.width r) * ∏ i ∈ s.erase r, leaf D r i).snd := by
  rw [Twist.rrStar,weighted]
  simp only [leaf, pack_fst, pack_snd,neg_mul,Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  · exact (Finset.mul_prod_erase s _ hr).symm
  · refine Finset.sum_congr ?_ (fun i _ => ?_)
    · congr!
    rw [D.seam.rrEnergy_symm]
    congr!

def dropCoin (D : Twist I P Seam) (r i : I) (q : Seam) :=
  root (-mass (rev q)) * pack (D.width i - mass q) (-rrEnergy (D.seam i r - q))

variable (r : I) (w : I → Cut Seam)

def chip (L : List I) (D : Twist I P Seam) (i : I) :=
  leaf D r i - (if i ∈ L then dropCoin D r i (w i) else 0)

variable [Fintype I] (L : List I) (D : Twist I P Seam)

def value :=
  root (D.width r) * ∏ i ∈ Finset.univ.erase r, chip r w L D i

lemma value_nil : (value r w [] D).snd = D.rrStar Finset.univ r := by
  simp [value,chip,rrStar D _ r (Finset.mem_univ _)]

variable {r} {i : I}

lemma value_split (n : i ≠ r) :
    value r w L D = root (D.width r) * chip r w L D i *
      ∏ j ∈ (Finset.univ.erase r).erase i, chip r w L D j := by
  rw [value, mul_assoc, Finset.mul_prod_erase _ _ (by simp [n])]

lemma drop_pair (n : i ≠ r) (q : Seam) :
    root ((D - Twist.pair i r q).width r) * leaf (D - Twist.pair i r q) r i =
      root (D.width r) * dropCoin D r i q := by
  simp [leaf, Twist.width_pair n,n,n.symm,dropCoin,sub_eq_add_neg,
    root_add, mul_assoc]

lemma chip_other (n : i ≠ r) {j : I} (hj : j ≠ r) (h : j ≠ i) (q : Seam) :
    chip r w L (D - Twist.pair i r q) j = chip r w L D j := by
  simp [chip,dropCoin,leaf,Twist.width_pair n,n.symm,hj,h,SeamTuple.pair_apply]

lemma value_cons (n : i ≠ r) (h : i ∉ L) :
    value r w (i :: L) D =
      value r w L D - value r w L (D - Twist.pair i r (w i).val) := by
  let s := (Finset.univ.erase r).erase i
  have e : ∏ j ∈ s, chip r w (i :: L) D j = ∏ j ∈ s, chip r w L D j :=
    Finset.prod_congr rfl fun _ hj => by simp [chip,(Finset.mem_erase.mp hj).1]
  have e' : ∏ j ∈ s, chip r w L (D - Twist.pair i r (w i).val) j = ∏ j ∈ s, chip r w L D j :=
    Finset.prod_congr rfl fun _ hj => by
      obtain ⟨h,hj⟩ := Finset.mem_erase.mp hj
      exact chip_other _ _ _ n (Finset.mem_erase.mp hj).1 h _
  rw [value_split _ _ _ n,value_split _ _ _ n,value_split _ _ _ n,e,e',← sub_mul]
  congr 1
  simp [chip,h,drop_pair _ n,mul_sub, -Twist.width_sub]

variable [IsOrderedAddMonoid P]
variable {b : SlotStat (Twist I P Seam)} {ps} {c}
variable (hb : b.Agrees Finset.univ ps c)
include hb

lemma euler (hs : D.seam.StarOn (Finset.univ : Finset I) r)
    (nd : (r :: L).Nodup) :
    b.euler (L.map (fun i => seamCut i r (w i)) ++ ps) D =
      c * (value r w L D).snd := by
  induction L generalizing D with
  | nil =>
    rw [value_nil]
    exact hb.rr_star (Finset.mem_univ _) hs
  | cons i L ih =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    obtain ⟨⟨n,n'⟩,m,nd⟩ := nd
    have nd' := List.nodup_cons.mpr ⟨n',nd⟩
    rw [List.map_cons,List.cons_append,hb.isLES.euler_cons, coe_seamCut,
      ih D hs nd',value_cons _ _ _ (Ne.symm n) m, snd_sub,mul_sub, ih _ _ nd']
    intro x hx y hy
    simpa [SeamTuple.pair_apply,show y ≠ r from hy.2, show x ≠ r from hx.2] using hs x hx y hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twig
