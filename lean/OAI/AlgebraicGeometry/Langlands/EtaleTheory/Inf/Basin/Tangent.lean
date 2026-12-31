module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Basin

/-!
# Maps of relative forms, including non-differential maps
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Basin

open Forms
variable {P Q S : Basin}

/-- A morphism on degree zero together with a specified derivation to
degree-one forms. It induces a graded map of forms. -/
structure Tangent (P Q : Basin) where
  u : P.T →+* Q.T
  d : P.T →+ Q.FormsQ
  bound : Q.n ≤ P.n
  ideal {a} : a ∈ P.I → u a ∈ Q.I
  d_bit (a) : d a ∈ Q.bit 1
  zero (b) : d (P.f b) = 0
  deriv (a b) : d (a*b) = Q.c (u a) * d b + Q.c (u b) * d a

lemma commute (P : Basin) (a) (x y) :
    x * (P.c a * y) = P.c a * (x * y) := by
  rw [← mul_assoc, ← mul_assoc,central P a x]

namespace Tangent
variable (t : Tangent P Q)

def term (a : P.T) (l : List P.T) := Q.c (t.u a) * (l.map t.d).prod

lemma ok : Good P.f t.term where
  add := by simp [term,add_mul]
  sum := by simp [term,add_mul,mul_add]
  prod a l x y r := by
    simp only [term,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
      t.deriv,add_mul,mul_add,map_mul,mul_assoc]
    rw [commute _ (t.u x),commute _ (t.u y)]
  const := by simp [term,t.zero]
  alt a l x r := by simp [term,← mul_assoc (t.d x),bit_sq (t.d_bit x)]

def act := Forms.lift P.f _ t.ok

lemma act_sym (a l) : t.act (sym P.f a l) = t.term a l := lift_sym ..

lemma act_C (a) : t.act (C P.f a) = Q.c (t.u a) := by
  rw [← sym_nil,act_sym]
  simp [term]

lemma act_D (a) : t.act (D P.f a) = t.d a := by
  change t.act (sym P.f 1 [a]) = _
  rw [act_sym]
  simp [term]

lemma act_mul (x y) : t.act (x*y) = t.act x * t.act y := by
  induction x using Forms.induction with
  | add _ _ i j => rw [add_mul,map_add,i,j,map_add,add_mul]
  | sym =>
    induction y using Forms.induction with
    | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
    | sym b _ =>
      rw [sym_mul_sym,act_sym,act_sym,act_sym]
      simp only [term,map_mul,List.map_append,List.prod_append,mul_assoc]
      congr 1
      exact (commute ..).symm

lemma act_high {k x} (h : P.Weight k x) : t.act x ∈ Q.high k := by
  induction h with
  | any => exact high_any _
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | add _ _ i j => rw [map_add]; exact AddSubgroup.add_mem _ i j
  | cmul h _ i =>
    rw [act_mul,act_C,add_comm _ 1]
    exact high_mul (high_c (t.ideal h)) i
  | dmul _ _ i =>
    rw [act_mul,act_D,add_comm _ 1]
    exact high_mul (bit_high (t.d_bit _)) i

def map : P.FormsQ →+* Q.FormsQ :=
  P.lift
    { t.act with
      map_mul' := t.act_mul
      map_one' := show t.act (C P.f 1) = 1 by rw [act_C,map_one,map_one] }
    (fun _ h => high_zero (t.act_high h) t.bound)

lemma map_c (a) : t.map (P.c a) = Q.c (t.u a) := t.act_C a

lemma map_D (a) : t.map (P.slope (P.c a)) = t.d a := by
  rw [slope_c]
  exact t.act_D a

end Tangent

@[elab_as_elim]
lemma induction {p : P.FormsQ → Prop} (z)
    (base : ∀ a, p (P.c a))
    (head : ∀ a x, p x → p (P.slope (P.c a) * x))
    (add : ∀ x y, p x → p y → p (x+y)) :
    p z := by
  obtain ⟨x,rfl⟩ := P.surj z
  induction x using Forms.induction with
  | add _ _ i j => rw [map_add]; exact add _ _ i j
  | sym a l =>
    induction l with
    | nil => exact base _
    | cons b l i => rw [← D_sym,map_mul,← slope_c]; exact head _ _ i

lemma bit_head (a) {k x} (h : x ∈ P.bit k) :
    P.slope (P.c a) * x ∈ P.bit (k+1) := by
  rw [add_comm]
  exact bit_mul (slope_bit (P.c_bit a)) h

@[elab_as_elim]
lemma bit_induction {p : ∀ k x, x ∈ P.bit k → Prop} (k z) (hz : z ∈ P.bit k)
    (base : ∀ a, p 0 _ (P.c_bit a))
    (head : ∀ a k x h, p k x h → p (k+1) _ (bit_head a h))
    (add : ∀ k x y h g, p k x h → p k y g → p k _ ((P.bit k).add_mem h g)) :
    p k z hz := by
  obtain ⟨x,hx,rfl⟩ := bit_iff.mp hz
  suffices ∀ x (h : x ∈ Forms.grade P.f k), p k (P.q x) ⟨_,h,rfl⟩ from this _ hx
  intro x h
  induction x,h using grade_induction with
  | add x y _ _ i j => simpa only [map_add] using add _ _ _ _ _ i j
  | sym a l e =>
    clear hz hx
    subst k
    induction l with
    | nil => exact base _
    | cons b l i => simpa only [List.length_cons,← D_sym,map_mul,← slope_c] using head b _ _ _ i

lemma slope_head (P : Basin) (a x) :
    P.slope (P.slope (P.c a) * x) = -(P.slope (P.c a) * P.slope x) := by
  rw [slope_mul (slope_bit (P.c_bit _)),slope_slope,zero_mul,zero_add,
    show (0:ℕ)+1 = 1 from rfl,pow_one,neg_smul,one_smul]

lemma Tangent.map_bit (t : Tangent P Q) {k x} (h : x ∈ P.bit k) :
    t.map x ∈ Q.bit k := by
  induction k,x,h using bit_induction with
  | add _ _ _ _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | base => rw [t.map_c]; exact Q.c_bit _
  | head _ _ _ _ i => rw [add_comm,map_mul,t.map_D]; exact bit_mul (t.d_bit _) i

structure Hom (P Q : Basin) where
  u : P.T →+* Q.T
  bound : Q.n ≤ P.n
  ideal {a} : a ∈ P.I → u a ∈ Q.I
  zero (b) : Q.slope (Q.c (u (P.f b))) = 0

namespace Hom

variable (t : Hom P Q)

def tangent : Tangent P Q where
  u := t.u
  d := Q.slope.comp (Q.c.comp t.u).toAddMonoidHom
  bound := t.bound
  ideal := t.ideal
  d_bit _ := slope_bit (Q.c_bit _)
  zero := t.zero
  deriv a b := by
    change Q.slope (Q.c (t.u _)) = _
    rw [map_mul,map_mul,slope_c_mul, ← Q.central (t.u b), add_comm]
    rfl

def map := t.tangent.map

lemma map_c (a) : t.map (P.c a) = Q.c (t.u a) := t.tangent.map_c a

lemma map_D (a) : t.map (P.slope (P.c a)) = Q.slope (Q.c (t.u a)) := t.tangent.map_D a

lemma map_bit {k x} (h : x ∈ P.bit k) : t.map x ∈ Q.bit k := t.tangent.map_bit h

lemma map_slope (x) : t.map (P.slope x) = Q.slope (t.map x) := by
  induction x using Basin.induction with
  | add _ _ i j => simp only [map_add,i,j]
  | base => rw [map_D,map_c]
  | head _ _ i =>
    rw [slope_head,map_neg,map_mul,map_D,i,map_mul,map_D,slope_head]

lemma comp (r : Hom Q S) (s : Hom P S) (h : ∀ a, r.u (t.u a) = s.u a)
    (x) : r.map (t.map x) = s.map x := by
  induction x using Basin.induction with
  | add _ _ i j => simp only [map_add,i,j]
  | base => rw [map_c,map_c,map_c,h]
  | head _ _ i => rw [map_mul,map_mul,map_mul,map_D,map_D,map_D,h,i]

lemma cancel (r : Hom Q P) (h : ∀ a, r.u (t.u a) = a)
    (x) : r.map (t.map x) = x := by
  induction x using Basin.induction with
  | add _ _ i j => simp only [map_add,i,j]
  | base => rw [map_c,map_c,h]
  | head _ _ i => rw [map_mul,map_mul,map_D,map_D,h,i]

lemma self (t : Hom P P) (h : ∀ a, t.u a = a) (x) : t.map x = x := by
  induction x using Basin.induction with
  | add _ _ i j => simp only [map_add,i,j]
  | base => rw [map_c,h]
  | head _ _ i => rw [map_mul,map_D,h,i]

end Hom

@[instance_reducible]
def plain {B T : Type} [CommRing B] [CommRing T] (n : ℕ) (f : B →+* T) : Basin where
  n := n
  B := B
  T := T
  f := f
  I := ⊥

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Basin
