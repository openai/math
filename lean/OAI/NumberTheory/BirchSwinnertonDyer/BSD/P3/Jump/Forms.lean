module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Secondary

/-! # Rod and bow forms

Most uses of the chart calculus are in one variable or two.
This file constructs the form grammars and their triangles.
A `Rod` is an expression for an integral monic polynomial (varying with n)
in one variable. A `Bow` plays the first slot in a triangular basis in two
variables: in addition to a rod in the first variable, it can be a graph
form X^d − aY^e − b or a form lifting an Artin-Schreier difference.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

variable {p : Nat.Primes}


/-- Secondary integral centers. -/
def centers (p : Nat.Primes) : Subring (ℕ → Cp p) where
  carrier := {c | ∀ n, Bound 0 (c n)}
  zero_mem' := fun _ => .zero
  one_mem' := fun _ => .one
  add_mem' hx hy := fun n => Bound.add (hx n) (hy n)
  neg_mem' hx := fun n => Bound.neg (hx n)
  mul_mem' hx hy := fun n => (Bound.mul (hx n) (hy n)).mono (by simp)

abbrev Center (p : Nat.Primes) := ↥(centers p)

lemma Center.bound (a : Center p) (n) : Bound 0 (a.val n) := a.prop n
lemma Center.norm (a : Center p) (n) : ‖a.val n‖ ≤ 1 := Bound.norm.mp (a.bound n)

abbrev Expo := ℕ → ℕ+

inductive Rod (p : Nat.Primes) where
  | power (d : Expo) (a : Center p)
  | mul (R S : Rod p)

inductive Bow (p : Nat.Primes) where
  | rod (R : Rod p)
  | graph (d : Expo) (e : ℕ) (a b : Center p)
  | comb (a b c : Center p)

/-- Pair as a Boolean tuple. -/
def xy {α : Type*} (x y : α) (i : Bool) := cond i y x

@[simp] lemma xy_false {α : Type*} (x y : α) : xy x y false = x := rfl
@[simp] lemma xy_true {α : Type*} (x y : α) : xy x y true = y := rfl

open MvPolynomial

namespace Rod

def root (a : Center p) := power 1 a

def d : Rod p → ℕ → ℕ
  | .power m _ => fun n => (m n).val
  | .mul R S => fun n => R.d n + S.d n


variable {ι : Type}

lemma pos (R : Rod p) (n) : 0 < R.d n := by
  induction R with
  | power d _ => exact (d n).prop
  | mul _ _ hr hs => exact add_pos hr hs

def poly : Rod p → ℕ → ι → MvPolynomial ι (Cp p)
  | .power m a => fun n i => X i ^ (m n).val - C (a.val n)
  | .mul R S => fun n i => R.poly n i * S.poly n i

def apply : Rod p → ℕ → Cp p → Cp p
  | .power m a => fun n x => x ^ (m n).val - a.val n
  | .mul R S => fun n x => R.apply n x * S.apply n x

lemma eval_poly (R : Rod p) (n) (i : ι) (x) :
    eval x (R.poly n i) = R.apply n (x i) := by
  induction R <;> simp [poly, apply, *]

@[simp] lemma root_d (a : Center p) (n) : (root a).d n = 1 := rfl
@[simp] lemma root_apply (a : Center p) (n x) :
    (root a).apply n x = x - a.val n := by
  change x ^ 1 - _ = _
  rw [pow_one]

end Rod

namespace Bow

def d : Bow p → ℕ → ℕ
  | .rod R => R.d
  | .graph m .. => fun n => (m n).val
  | .comb .. => fun _ => p

def e : Bow p → ℕ
  | .rod _ => 0
  | .graph _ e .. => e
  | .comb .. => p

lemma pos (B : Bow p) (n) : 0 < B.d n := by
  cases B with
  | rod R => exact R.pos n
  | graph d => exact (d n).prop
  | comb => exact p.prop.pos


def poly : Bow p → ℕ → MvPolynomial Bool (Cp p)
  | .rod R => fun n => R.poly n false
  | .graph m e a b => fun n =>
      X false ^ (m n).val - (C (b.val n) + C (a.val n) * X true ^ e)
  | .comb a b c => fun n =>
      X false ^ (p : ℕ) - (X false ^ 1 + (C (c.val n) +
        C (a.val n) * X true ^ (p : ℕ) + C (b.val n) * X true ^ 1))

def apply : Bow p → ℕ → Cp p → Cp p → Cp p
  | .rod R => fun n x _ => R.apply n x
  | .graph m e a b => fun n x y =>
      x ^ (m n).val - (b.val n + a.val n * y ^ e)
  | .comb a b c => fun n x y =>
      x ^ (p : ℕ) - (x + (c.val n + a.val n * y ^ (p : ℕ) + b.val n * y))

lemma eval_poly (B : Bow p) (n x) :
    eval x (B.poly n) = B.apply n (x false) (x true) := by
  cases B <;> simp [poly, apply, Rod.eval_poly]

end Bow

variable {ι : Type}

def Coated (f : MvPolynomial ι (Cp p)) : Prop := ∀ k, Bound 0 (AddMonoidAlgebra.coeff f k)

lemma Coated.add {f g : MvPolynomial ι (Cp p)} (hf : Coated f) (hg : Coated g) :
    Coated (f + g) := fun k => Bound.add (hf k) (hg k)
lemma Coated.sub {f g : MvPolynomial ι (Cp p)} (hf : Coated f) (hg : Coated g) :
    Coated (f - g) := fun k => by rw [coeff_sub]; exact Bound.sub (hf k) (hg k)
lemma Coated.mul {f g : MvPolynomial ι (Cp p)} (hf : Coated f) (hg : Coated g) :
    Coated (f * g) := by
  classical
  intro k
  rw [coeff_mul]
  exact Bound.sum fun _ _ => ((hf _).mul (hg _)).mono (by simp)


lemma coat_C (a : Center p) (n) : Coated (ι := ι) (C (a.val n)) := by
  classical
  intro k; rw [coeff_C]; split
  · exact a.bound _
  · exact .zero

lemma coat_X (i : ι) (r : ℕ) : Coated (p := p) (X i ^ r) := by
  classical
  intro k; rw [coeff_X_pow]; split
  · exact .one
  · exact .zero

lemma coat_rod (R : Rod p) (n) (i : ι) : Coated (R.poly n i) := by
  induction R with
  | power => exact (coat_X _ _).sub (coat_C _ _)
  | mul _ _ hr hs => exact hr.mul hs

lemma coat_bow (B : Bow p) (n) : Coated (B.poly n) := by
  cases B with
  | rod => exact coat_rod _ _ _
  | graph => exact (coat_X _ _).sub ((coat_C _ _).add ((coat_C _ _).mul (coat_X _ _)))
  | comb =>
    exact (coat_X _ _).sub ((coat_X _ _).add
      (((coat_C _ _).add ((coat_C _ _).mul (coat_X _ _))).add
        ((coat_C _ _).mul (coat_X _ _))))

lemma const_shape {a : Cp p} {k : ι →₀ ℕ} (h : k ∈ (C a).support) : k = 0 := by
  classical
  rw [support_C] at h; split at h
  · simp at h
  · simpa using h

lemma coat_shape {c : Cp p} {i : ι} {r : ℕ} {k : ι →₀ ℕ}
    (h : k ∈ (C c * X i ^ r).support) : k = Finsupp.single i r := by
  classical
  obtain ⟨_,ha,_,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
  rw [const_shape ha, zero_add]
  rwa [support_X_pow, Finset.mem_singleton] at hb

lemma shape_lead {f : MvPolynomial ι (Cp p)} {k} (hk : k ∈ f.support)
    (i : ι) (r : ℕ) :
    k = Finsupp.single i r ∨ k ∈ (f - X i ^ r).support := by
  classical
  have : k ∈ (X i ^ r + (f - X i ^ r)).support := by simpa using hk
  simpa [support_X_pow] using support_add this


lemma Rod.shape (R : Rod p) (n) (i : ι) (k)
    (hk : k ∈ (R.poly n i - X i ^ R.d n).support) :
    ∃ l < R.d n, k = Finsupp.single i l := by
  classical
  induction R generalizing k with
  | power m a =>
    rw [poly,d, sub_sub_cancel_left, support_neg] at hk
    exact ⟨0,(m n).prop,by simp [const_shape hk]⟩
  | mul R S hr hs =>
    have e : (R.mul S).poly n i - X i ^ (R.mul S).d n =
        (R.poly n i - X i ^ R.d n) * S.poly n i +
        X i ^ R.d n * (S.poly n i - X i ^ S.d n) := by
      rw [poly,d,pow_add]; ring
    rw [e] at hk
    rw [d]
    rcases Finset.mem_union.mp (support_add hk) with h|h
    · obtain ⟨_,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
      obtain ⟨l,hl,rfl⟩ := hr _ hx
      rcases shape_lead hy i (S.d n) with rfl|hy
      · exact ⟨_,Nat.add_lt_add_right hl _,(Finsupp.single_add ..).symm⟩
      obtain ⟨m,hm,rfl⟩ := hs _ hy
      exact ⟨_,Nat.add_lt_add hl hm,(Finsupp.single_add ..).symm⟩
    · obtain ⟨x,hx,_,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
      rw [support_X_pow, Finset.mem_singleton] at hx; subst x
      obtain ⟨m,hm,rfl⟩ := hs _ hy
      exact ⟨_,Nat.add_lt_add_left hm _,(Finsupp.single_add ..).symm⟩


lemma Bow.shape (B : Bow p) (n k)
    (hk : k ∈ (B.poly n - X false ^ B.d n).support) :
    (∃ l < B.d n, k = Finsupp.single false l) ∨ ∃ l ≤ B.e, k = Finsupp.single true l := by
  cases B with
  | rod R => exact Or.inl (R.shape _ _ _ hk)
  | graph m e a b =>
    rw [poly,d, sub_sub_cancel_left, support_neg] at hk
    rcases Finset.mem_union.mp (support_add hk) with h|h
    · exact Or.inl ⟨0,(m n).prop,by simp [const_shape h]⟩
    exact Or.inr ⟨_,le_rfl,coat_shape h⟩
  | comb a b c =>
    rw [poly,d, sub_sub_cancel_left, support_neg] at hk
    rcases Finset.mem_union.mp (support_add hk) with h|h
    · rw [support_X_pow, Finset.mem_singleton] at h
      exact Or.inl ⟨_,p.prop.one_lt,h⟩
    rcases Finset.mem_union.mp (support_add h) with h|h
    · rcases Finset.mem_union.mp (support_add h) with h|h
      · exact Or.inl ⟨0,p.prop.pos,by simp [const_shape h]⟩
      exact Or.inr ⟨_,le_rfl,coat_shape h⟩
    exact Or.inr ⟨_,p.prop.one_lt.le,coat_shape h⟩

def Rod.tri (R : Rod p) (n : ℕ) : Tri Unit (Cp p) where
  F := R.poly n
  d := fun _ => R.d n
  height := 0
  pos _ := R.pos n
  integral i k := Bound.norm.mp (coat_rod R n i k)
  shape i k hk := by
    obtain ⟨l,h,rfl⟩ := R.shape n i k hk
    simpa


def Bow.tri (B : Bow p) (R : Rod p) (n : ℕ) : Tri Bool (Cp p) where
  F := xy (B.poly n) (R.poly n true)
  d := xy (B.d n) (R.d n)
  height := xy 0 1
  pos i := by cases i; exact B.pos n; exact R.pos n
  integral i k := by
    cases i
    · exact Bound.norm.mp (coat_bow B n k)
    · exact Bound.norm.mp (coat_rod R n true k)
  shape i k hk := by
    cases i
    · rcases B.shape n k hk with ⟨l,h,rfl⟩|⟨l,h,rfl⟩
      · simpa
      · simp [B.pos n]
    · obtain ⟨l,h,rfl⟩ := R.shape n true k hk
      simpa

lemma Rod.valid (R : Rod p) (n : ℕ) {w} (hw : 0 ≤ w) :
    (R.tri n).Valid w := by
  intro i k hk
  rcases shape_lead hk i (R.d n) with rfl|h
  · rw [Tri.weight_single]; exact le_rfl
  obtain ⟨l,hl,rfl⟩ := R.shape n i k h
  rw [Tri.weight_single]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl.le) (hw i)


lemma Bow.valid (B : Bow p) (R : Rod p) (n : ℕ) {w : Bool → ℝ} (hw : 0 ≤ w)
    (he : w true * B.e ≤ w false * B.d n) : (B.tri R n).Valid w := by
  intro i k hk
  rcases shape_lead hk i ((B.tri R n).d i) with rfl|h
  · rw [Tri.weight_single]
  cases i
  · rcases B.shape n k h with ⟨l,hl,rfl⟩|⟨l,hl,rfl⟩
    · rw [Tri.weight_single]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl.le) (hw _)
    · rw [Tri.weight_single]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (hw _)).trans he
  obtain ⟨l,hl,rfl⟩ := R.shape n true k h
  rw [Tri.weight_single]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl.le) (hw _)


lemma Rod.region (R : Rod p) (n w x) :
    x ∈ (R.tri n).region w ↔ Bound (w () * R.d n) (R.apply n (x ())) := by
  simp [Tri.region,tri,Bound,R.eval_poly]
  exact ⟨fun h => h (),fun h _ => h⟩

lemma Bow.region (B : Bow p) (R : Rod p) (n w x) :
    x ∈ (B.tri R n).region w ↔
      Bound (w false * B.d n) (B.apply n (x false) (x true)) ∧
      Bound (w true * R.d n) (R.apply n (x true)) := by
  simp [Tri.region,tri,Bound,B.eval_poly,R.eval_poly]

namespace Bound

variable {a b : ℝ} {x y : Cp p}

lemma sub_iff (hy : Bound a y) : Bound a (x - y) ↔ Bound a x :=
  ⟨fun h => by simpa using h.add hy, fun h => h.sub hy⟩

lemma not_mul (hx : ¬Bound a x) (hy : ¬Bound b y) : ¬Bound (a+b) (x*y) := by
  rw [Bound,AddValuation.map_mul,WithTop.coe_add]
  exact (WithTop.add_lt_add (lt_of_not_ge hx) (lt_of_not_ge hy)).not_ge

lemma pow_iff {n : ℕ} (hn : 0 < n) : Bound (a * n) (x ^ n) ↔ Bound a x := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    refine ⟨?_, fun h => by rw [mul_comm]; exact h.pow _⟩
    contrapose!
    intro hx
    rw [pow_succ, Nat.cast_succ,mul_add,mul_one]
    exact not_mul (ih.not.mpr hx) hx

end Bound


lemma Rod.big (R : Rod p) (n : ℕ) {a : ℝ} (ha : a ≤ 0) (x) :
    Bound (a * R.d n) (R.apply n x) ↔ Bound a x := by
  induction R with
  | power m c =>
    rw [d, apply, Bound.sub_iff ((c.bound n).mono
      (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)))]
    exact Bound.pow_iff (m n).prop
  | mul R S hr hs =>
    rw [d, apply,Nat.cast_add,mul_add]
    exact ⟨not_imp_not.mp (fun h => Bound.not_mul (hr.not.mpr h) (hs.not.mpr h)),
      fun h => (hr.mpr h).mul (hs.mpr h)⟩

lemma Bow.big (B : Bow p) (n : ℕ) {a b : ℝ} (ha : a ≤ 0)
    (he : a * B.d n ≤ b * B.e) (x) {y} (hy : Bound b y) :
    Bound (a * B.d n) (B.apply n x y) ↔ Bound a x := by
  cases B with
  | rod R => exact R.big n ha x
  | graph m e c d =>
    rw [apply, Bound.sub_iff]
    exact Bound.pow_iff (m n).prop
    refine ((d.bound n).mono (mul_nonpos_of_nonpos_of_nonneg ha (by positivity))).add
      (((c.bound n).mul (hy.pow e)).mono ?_)
    rw [zero_add,mul_comm (e : ℝ)]
    exact he
  | comb u v w =>
    have hab : a ≤ b :=
      (mul_le_mul_iff_left₀ (by exact_mod_cast p.prop.pos : 0 < (p : ℝ))).mp he
    have haa : a * p ≤ a := by
      simpa using mul_le_mul_of_nonpos_left
        (show (1 : ℝ) ≤ p by exact_mod_cast p.prop.one_lt.le) ha
    simp only [apply,d]
    rw [sub_add_eq_sub_sub,Bound.sub_iff]
    · let m : Expo := fun _ => ⟨p - 1,Nat.sub_pos_of_lt p.prop.one_lt⟩
      let R : Rod p := .mul (.power m 1) (.root 0)
      have hd : R.d n = p := Nat.sub_add_cancel p.prop.pos
      convert R.big n ha x using 2
      · rw [hd]
      simp only [R,Rod.apply,Rod.root_apply]
      change _ = (_ - 1) * (x - 0)
      rw [sub_zero,sub_mul,one_mul,← pow_succ]
      change _ = x ^ ((p : ℕ)-1+1) - x
      rw [Nat.sub_add_cancel p.prop.pos]
    · refine (((w.bound n).mono (haa.trans ha)).add
        (((u.bound n).mul (hy.pow p)).mono ?_)).add (((v.bound n).mul hy).mono ?_)
      · rw [zero_add,mul_comm (p : ℝ)]
        exact he
      rw [zero_add]
      exact haa.trans hab


@[simp] lemma Rod.unit (R : Rod p) (n x) : Bound 0 (R.apply n x) ↔ Bound 0 x := by
  simpa using R.big n le_rfl x

lemma Bow.unit (B : Bow p) (n x) {y} (hy : Bound 0 y) :
    Bound 0 (B.apply n x y) ↔ Bound 0 x := by
  simpa using B.big n le_rfl (by simp) x hy

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
