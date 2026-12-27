module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Chart
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Toric chart certificates used in local calculations

Binomial initial relations are enough if we can orient them, decreasing a
cost, such that the remaining monomials are determined by weight and location.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

variable {R : Type*} [CommRing R] {W : Weight R}

lemma Weight.pow {x : R} {n : ℕ} (h : x ∈ W n) (k : ℕ) :
    x^k ∈ W (k*n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact W.mul ih h

structure Cone (m d : ℕ) where
  w : Fin m → ℕ
  c : Fin d → Fin m → ℤ
  first : Fin d
  bound : ∀ i j, |c i j| ≤ 10 * w j
  price : Fin m → ℕ

namespace Cone

variable {m d : ℕ} (T : Cone m d)

abbrev Mono (m) := Fin m → ℕ

def wt (a : Mono m) := ∑ i, a i * T.w i
def loc (a : Mono m) (j) := ∑ i, (a i : ℤ) * T.c j i
def cost (a : Mono m) := ∑ i, a i * T.price i
def val (x : Fin m → R) (a : Mono m) := ∏ i, x i ^ a i

@[simp] lemma wt_add (a b) : T.wt (a+b) = T.wt a + T.wt b := by
  simp [wt,add_mul,Finset.sum_add_distrib]
@[simp] lemma loc_add (a b) : T.loc (a+b) = T.loc a + T.loc b := by
  funext; simp [loc,add_mul,Finset.sum_add_distrib]
@[simp] lemma cost_add (a b) : T.cost (a+b) = T.cost a + T.cost b := by
  simp [cost,add_mul,Finset.sum_add_distrib]
@[simp] lemma val_add (x : Fin m → R) (a b) :
    val x (a+b) = val x a * val x b := by
  simp [val,pow_add,Finset.prod_mul_distrib]

def X (i : Fin m) : Mono m := Pi.single i 1

@[simp] lemma wt_X (i) : T.wt (X i) = T.w i := by
  simp [wt,X,Pi.single_apply]
@[simp] lemma loc_X (i) : T.loc (X i) = fun j => T.c j i := by
  funext; simp [loc,X,Pi.single_apply]
@[simp] lemma cost_X (i) : T.cost (X i) = T.price i := by
  simp [cost,X,Pi.single_apply]
@[simp] lemma val_X (x : Fin m → R) (i) : val x (X i) = x i := by
  unfold val
  rw [Fintype.prod_eq_single i]
  · simp [X]
  · intro j e; simp [X,e]

variable {x : Fin m → R} (hx : ∀ i, x i ∈ W (T.w i))

include hx

def chart : Chart W where
  Dir := Fin d
  Word := Mono m
  wt := T.wt
  loc := T.loc
  pri a := T.loc a T.first
  val := val x
  bound a j := by
    simp only [wt,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (T.bound ..) (Int.natCast_nonneg _)
  mem a := by
    unfold wt val
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.sum_insert h, Finset.prod_insert h]
      exact W.mul (Weight.pow (hx i) _) ih
  one := 0
  wt_one := by simp [wt]
  val_one := by simp [val]
  mul := (·+·)
  wt_mul := T.wt_add
  loc_mul := T.loc_add
  pri_mul _ _ := congrFun (T.loc_add ..) _
  val_mul := val_add _

def high (a : Mono m) : Ideal R :=
  (T.chart hx).later (T.wt a) (T.loc a T.first)

lemma high_mul {a b : Mono m} {r : R} (h : r ∈ T.high hx b) :
    val x a * r ∈ T.high hx (a+b) := by
  unfold high
  rw [wt_add,loc_add]
  refine (T.chart hx).mul_span (T.chart hx).le_span ((T.chart hx).mem a) h ?_
  intro c e p
  change val x a * val x c ∈ _
  rw [← val_add]
  refine (T.chart hx).mem_span ((T.wt_add ..).trans (congrArg₂ (·+·) rfl e)) ?_
  change Mono m at c
  change _ < T.loc (a+c) T.first
  rw [loc_add]
  exact add_lt_add_right p _

lemma high_le {a : Mono m} : W (T.wt a + 1) ≤ T.high hx a :=
  (T.chart hx).le_span

lemma high_word {a b : Mono m} (h : T.wt a = T.wt b) (p : T.loc b T.first < T.loc a T.first) :
    val x a ∈ T.high hx b :=
  (T.chart hx).mem_span h p

def std (a : Mono m) : Prop := ¬∃ b, T.wt b = T.wt a ∧ T.loc b = T.loc a ∧
  T.cost b < T.cost a ∧ val x a - val x b ∈ T.high hx a

lemma forbidden {a : Mono m} (ha : T.std hx a) {l r : Mono m}
    (hw : T.wt r = T.wt l) (he : T.loc r = T.loc l) (hc : T.cost r < T.cost l)
    (hd : val x l - val x r ∈ T.high hx l) : ¬l ≤ a := by
  intro le
  obtain ⟨b,rfl⟩ : ∃ b, a = b + l := ⟨fun i => a i - l i, funext fun i => (Nat.sub_add_cancel (le i)).symm⟩
  apply ha
  refine ⟨b+r, by simp [hw], by simp [he], by simpa, ?_⟩
  rw [val_add,val_add,← mul_sub]
  exact T.high_mul hx hd

omit hx in
lemma clash {a : Mono m} {i j : Fin m} (hij : i ≠ j) (h : ¬ X i + X j ≤ a) :
    a i = 0 ∨ a j = 0 := by
  by_contra! hh
  apply h
  intro k
  simp only [X,Pi.add_apply,Pi.single_apply]
  split_ifs with h1 h2 h2
  · exact (hij (h1.symm.trans h2)).elim
  · subst k; omega
  · subst k; omega
  · omega

omit hx in
lemma clash_self {a : Mono m} {i : Fin m} (h : ¬ X i + X i ≤ a) : a i < 2 := by
  by_contra! hh
  apply h
  intro k
  simp only [X,Pi.add_apply,Pi.single_apply]
  split
  · subst k; omega
  · omega

lemma reduce (a : Mono m) : ∃ b, T.std hx b ∧ T.wt b = T.wt a ∧ T.loc b = T.loc a ∧
    val x a - val x b ∈ T.high hx a := by
  induction n : T.cost a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h : T.std hx a
    · exact ⟨a,h,rfl,rfl,by simp⟩
    obtain ⟨z, hw, hl, lt, hz⟩ := not_not.mp h
    obtain ⟨b,std,w,l,hb⟩ := ih _ (n ▸ lt) z rfl
    rw [high,hw,hl] at hb
    exact ⟨b,std,w.trans hw,l.trans hl, by
      rw [← sub_add_sub_cancel _ (val x z)]; exact add_mem hz hb⟩

def Unique := ∀ a b, T.std hx a → T.std hx b →
  T.wt a = T.wt b → T.loc a = T.loc b → a = b

lemma sound (h : T.Unique hx) : (T.chart hx).Sound := by
  intro a b hw hl
  refine ⟨congrFun hl T.first, ?_⟩
  obtain ⟨u,su,wu,lu,hu⟩ := T.reduce hx a
  obtain ⟨v,sv,wv,lv,hv⟩ := T.reduce hx b
  have := h u v su sv (wu.trans (hw.trans wv.symm)) (lu.trans (hl.trans lv.symm))
  subst v
  change T.wt a = T.wt b at hw
  change T.loc a = T.loc b at hl
  rw [high,← hw,← hl] at hv
  change val x a - val x b ∈ T.high hx a
  rw [← sub_sub_sub_cancel_right _ _ (val x u)]
  exact sub_mem hu hv

def cover (h : T.Unique hx) : Cover W d :=
  ⟨T.chart hx,T.sound hx h,(Nat.card_fin d).le⟩

lemma fill (h : T.Unique hx) (i) : x i ∈ (T.cover hx h).fill (T.w i) := by
  rw [← val_X x i, ← wt_X]
  exact (T.chart hx).mem_fill _

end Cone
open Cone

private def quad : Cone 4 2 where
  w := ![2,10,2,10]
  c := ![![1,-1,0,0], ![0,1,0,1]]
  first := 0
  bound := by decide
  price := ![0,1,0,0]

lemma Cover.quadric (x y v z : R) (hx : x ∈ W 2) (hy : y ∈ W 10)
    (hv : v ∈ W 2) (hz : z ∈ W 10)
    (rel : x*y - v*z ∈ W 13) :
    ∃ C : Cover W 2, x ∈ C.fill 2 ∧ y ∈ C.fill 10 ∧ v ∈ C.fill 2 ∧ z ∈ C.fill 10 := by
  have h (i) : ![x,y,v,z] i ∈ W (quad.w i) := by fin_cases i <;> assumption
  have step (a) (ha : quad.std h a) : a 0 = 0 ∨ a 1 = 0 := by
    apply clash (by decide)
    refine quad.forbidden h ha (r := X 2 + X 3) (by decide) (by decide) (by decide) ?_
    apply quad.high_le
    rw [val_add,val_add,val_X,val_X,val_X,val_X]
    exact rel
  have u : quad.Unique h := by
    intro a b ha hb w e
    have := step a ha; have := step b hb
    simp [quad,wt,loc,funext_iff,Fin.sum_univ_succ,Fin.forall_fin_succ] at e w
    simp [funext_iff,Fin.forall_fin_succ]
    omega
  exact ⟨_,quad.fill h u 0,quad.fill h u 1,quad.fill h u 2,quad.fill h u 3⟩

private def cubic : Cone 5 3 where
  w := ![3,10,2,1,10]
  c := ![![1,-1,0,0,0], ![0,1,0,1,0], ![0,1,0,0,1]]
  first := 0
  bound := by decide
  price := ![0,1,0,0,0]

lemma Cover.cube (x y p v z : R) (hx : x ∈ W 3) (hy : y ∈ W 10)
    (hp : p ∈ W 2) (hv : v ∈ W 1) (hz : z ∈ W 10)
    (rel : x*y - p*v*z ∈ W 14) :
    ∃ C : Cover W 3, x ∈ C.fill 3 ∧ y ∈ C.fill 10 ∧ p ∈ C.fill 2 ∧
      v ∈ C.fill 1 ∧ z ∈ C.fill 10 := by
  have h (i) : ![x,y,p,v,z] i ∈ W (cubic.w i) := by fin_cases i <;> assumption
  have step (a) (ha : cubic.std h a) : a 0 = 0 ∨ a 1 = 0 := by
    apply clash (by decide)
    refine cubic.forbidden h ha (r := X 2 + X 3 + X 4) (by decide) (by decide) (by decide) ?_
    apply cubic.high_le
    simp only [val_add,val_X]
    exact rel
  have u : cubic.Unique h := by
    intro a b ha hb w e
    have := step a ha; have := step b hb
    simp [cubic,wt,loc,funext_iff,Fin.sum_univ_succ,Fin.forall_fin_succ] at e w
    simp [funext_iff,Fin.forall_fin_succ]
    omega
  have f := cubic.fill h u
  exact ⟨_,f 0,f 1,f 2,f 3,f 4⟩

private def pairModel : Cone 7 4 where -- x y v z u p t
  w := ![2,10,2,10,1,2,1]
  c := ![![1,-1,0,0,0,0,0], ![0,1,1,0,-1,0,0], ![0,1,0,1,0,0,0], ![0,0,0,0,1,0,1]]
  first := 0
  bound := by decide
  price := ![0,1,0,0,1,0,0]

private lemma pairModel_unique {a b : Mono 7}
    (ha : a 0 = 0 ∨ a 1 = 0) (hb : b 0 = 0 ∨ b 1 = 0)
    (ha' : a 2 = 0 ∨ a 4 = 0) (hb' : b 2 = 0 ∨ b 4 = 0)
    (w : pairModel.wt a = pairModel.wt b) (e : pairModel.loc a = pairModel.loc b) :
    a = b := by
  simp [pairModel,wt,loc,funext_iff,Fin.sum_univ_succ,Fin.forall_fin_succ] at e w
  have : a 1 = b 1 := by omega
  clear ha hb
  have : a 4 = b 4 := by omega
  clear ha' hb'
  simp [funext_iff,Fin.forall_fin_succ]
  omega

lemma Cover.paired (x y v z u p t : R) (hx : x ∈ W 2) (hy : y ∈ W 10)
    (hv : v ∈ W 2) (hz : z ∈ W 10) (hu : u ∈ W 1) (hp : p ∈ W 2) (ht : t ∈ W 1)
    (rel : x*y - v*z ∈ W 13) (rel' : v*u - p*t + x*t ∈ W 4) :
    ∃ C : Cover W 4, x ∈ C.fill 2 ∧ y ∈ C.fill 10 ∧ v ∈ C.fill 2 ∧ z ∈ C.fill 10 ∧
      u ∈ C.fill 1 ∧ p ∈ C.fill 2 ∧ t ∈ C.fill 1 := by
  have h (i) : ![x,y,v,z,u,p,t] i ∈ W (pairModel.w i) := by fin_cases i <;> assumption
  have step (a) (ha : pairModel.std h a) : a 0 = 0 ∨ a 1 = 0 := by
    apply clash (by decide)
    refine pairModel.forbidden h ha (r := X 2 + X 3) (by decide) (by decide) (by decide) ?_
    apply pairModel.high_le
    simp only [val_add,val_X]
    exact rel
  have aux := pairModel.high_word h (a := X 0 + X 6) (b := X 2 + X 4)
    (by decide) (by decide)
  simp only [val_add,val_X] at aux
  have step' (a) (ha : pairModel.std h a) : a 2 = 0 ∨ a 4 = 0 := by
    apply clash (by decide)
    refine pairModel.forbidden h ha (r := X 5 + X 6) (by decide) (by decide) (by decide) ?_
    simp only [val_add,val_X]
    change v*u - p*t ∈ _
    rw [← add_sub_cancel_right (v*u - p*t) (x*t)]
    exact sub_mem (pairModel.high_le h rel') aux
  have f := pairModel.fill h (fun a b ha hb =>
    pairModel_unique (step _ ha) (step _ hb) (step' _ ha) (step' _ hb))
  exact ⟨_,f 0,f 1,f 2,f 3,f 4,f 5,f 6⟩

private def ver : Cone 6 3 where
  w := ![1,1,1,1,1,1]
  c := ![![1,1,1,0,0,0], ![0,0,0,1,1,1], ![0,1,2,0,1,2]]
  first := 0
  bound := by decide
  price := ![0,1,0,0,4,6]

private lemma ver_pure {a b} (h : ver.loc a = ver.loc b) : ver.wt a = ver.wt b := by
  simp [ver,wt,loc,funext_iff,Fin.sum_univ_succ,Fin.forall_fin_succ] at *
  omega

private def sorted (a : Mono 6) := a 1 < 2 ∧ a 4 < 2 ∧
  ((a 0 = 0 ∧ a 1 = 0) ∨ (a 4 = 0 ∧ a 5 = 0))

private lemma ver_unique {a b} (sa : sorted a) (sb : sorted b)
    (h : ver.loc a = ver.loc b) : a = b := by
  obtain ⟨_,_,pa⟩ := sa
  obtain ⟨_,_,pb⟩ := sb
  simp [ver,loc,funext_iff,Fin.sum_univ_succ,Fin.forall_fin_succ] at h
  have : a 1 + 2*a 2 = b 1 + 2*b 2 := by omega
  clear pa pb
  simp [funext_iff,Fin.forall_fin_succ]
  omega

private lemma vfor {x : Fin 6 → R} (h : ∀ i, x i ∈ W (ver.w i)) {a} (ha : ver.std h a)
    (i j k l : Fin 6)
    (hw : ∀ t, ver.c t k + ver.c t l = ver.c t i + ver.c t j)
    (hc : ver.price k + ver.price l < ver.price i + ver.price j)
    (hd : x i * x j - x k * x l ∈ W 3) :
    ¬X i + X j ≤ a := by
  have e : ver.loc (X k + X l) = ver.loc (X i + X j) := by funext; simp [hw]
  refine ver.forbidden h ha (ver_pure e) e (by simpa) (ver.high_le h ?_)
  have p (n) : ver.w n = 1 := by fin_cases n <;> rfl
  simpa [p]

lemma Cover.veronese (x y z a b c : R) (hx : x ∈ W 1) (hy : y ∈ W 1) (hz : z ∈ W 1)
    (ha : a ∈ W 1) (hb : b ∈ W 1) (hc : c ∈ W 1)
    (r : y*y - x*z ∈ W 3) (s : b*b - a*c ∈ W 3)
    (g : x*b - y*a ∈ W 3) (i : x*c - y*b ∈ W 3)
    (j : y*b - z*a ∈ W 3) (k : y*c - z*b ∈ W 3) :
    ∃ C : Cover W 3, C.Pure ∧ x ∈ C.fill 1 ∧ y ∈ C.fill 1 ∧ z ∈ C.fill 1 ∧
      a ∈ C.fill 1 ∧ b ∈ C.fill 1 ∧ c ∈ C.fill 1 := by
  have h (i) : ![x,y,z,a,b,c] i ∈ W (ver.w i) := by fin_cases i <;> assumption
  have step (m) (p : ver.std h m) : sorted m := by
    refine ⟨clash_self (vfor h p 1 1 0 2 (by decide) (by decide) r),
      clash_self (vfor h p 4 4 3 5 (by decide) (by decide) s), ?_⟩
    have := clash (by decide) (vfor h p 0 4 1 3 (by decide) (by decide) g)
    have := clash (by decide) (vfor h p 0 5 1 4 (by decide) (by decide) i)
    have := clash (by decide) (vfor h p 1 4 2 3 (by decide) (by decide) j)
    have := clash (by decide) (vfor h p 1 5 2 4 (by decide) (by decide) k)
    omega
  have u : ver.Unique h := fun _ _ p q _ => ver_unique (step _ p) (step _ q)
  have f := ver.fill h u
  exact ⟨ver.cover h u, fun _ _ => ver_pure, f 0, f 1, f 2, f 3, f 4, f 5⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
