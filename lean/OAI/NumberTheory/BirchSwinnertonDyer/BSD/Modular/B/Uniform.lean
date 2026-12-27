module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Power

/-!
# Monomial calculus for finite jets

Uniform here means at level m we have d generators of exponent dividing
p^m, powerful commutators and at least p^(md) elements.
On shallow vectors words of the top relevant degree commute.
We work directly on the vectors (no associated graded objects).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


structure Uniform (p : Primes) (m : ℕ) (G I : Type*) [Group G] where
  gen : I → G
  generates (H : Subgroup G) : (∀ i, gen i ∈ H) → ∀ x, x ∈ H
  exponent (x : G) : x^((p:ℕ)^m) = 1
  powerful (H : Subgroup G) : (∀ x, x^((p:ℕ)^2) ∈ H) →
    ∀ x y, (x*y)⁻¹ * (y*x) ∈ H
  card_lower : ((p:ℕ)^m)^Nat.card I ≤ Nat.card G

section Deck

variable {p : Primes} {m : ℕ} {Q : Type*} [Finite Q]

lemma diamond_gen (H : Subgroup (Deck p m Q))
    (h : ∀ q, diamond p m q ∈ H) (d : Diamonds p m Q) :
    (1,d) ∈ H := by

  classical
  cases nonempty_fintype Q
  have e : ∏ q, (diamond p m q).2^(d q).toAdd.val = d := by
    funext i
    rw [Finset.prod_apply,Finset.prod_eq_single i]
    · simp only [Pi.pow_apply,diamond,Pi.mulSingle_eq_same]
      change (d i).toAdd.val • (1 : ZMod ((p:ℕ)^m)) = (d i).toAdd
      rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    · intro q _ hq
      simp only [Pi.pow_apply,diamond,Pi.mulSingle_eq_of_ne hq.symm,one_pow]
    · simp
  let K := H.comap (MonoidHom.inr _ _)
  show d ∈ K
  rw [← e]
  exact K.prod_mem fun q _ => K.pow_mem (h q) _

variable (p m Q)

def Deck.uniform : Uniform p m (Deck p m Q) (Fin 3 ⊕ Q) where
  gen := Sum.elim (fun i => (Jet.gen p m i, 1)) (diamond p m)
  generates H h := by
    rintro ⟨x,d⟩
    rw [show (x,d) = ((x,1) : Deck p m Q)*(1,d) by simp]
    exact H.mul_mem (Jet.generates (H.comap (MonoidHom.inl (Jet p m) (Diamonds p m Q)))
      (fun i => h (.inl i)) x) (diamond_gen _ (fun q => h (.inr q)) _)
  exponent := Deck.exponent
  powerful H h := by
    rintro ⟨x,c⟩ ⟨y,d⟩
    simp [mul_comm c]
    rw [← mul_inv_rev]
    exact Jet.powerful (H.comap (MonoidHom.inl (Jet p m) (Diamonds p m Q))) (fun x => by
      rw [Subgroup.mem_comap,map_pow]; exact h _) x y
  card_lower := by
    rw [Nat.card_sum,Nat.card_fin,pow_add,Nat.card_prod,Nat.card_fun]
    exact Nat.mul_le_mul (Jet.card_lower p m) (by simp)

end Deck

namespace Uniform

variable {p : Primes} {m : ℕ} {G I V : Type*} [Group G] [AddCommGroup V]
  (u : Uniform p m G I)

include u in
lemma pGroup : IsPGroup p.val G := fun x => ⟨_, u.exponent x⟩

def letter (a : G →* AddMonoid.End V) : Option I → AddMonoid.End V := diff p (a ∘ u.gen)

def word (a : G →* AddMonoid.End V) (w : List (Option I)) : AddMonoid.End V :=
  (w.map (u.letter a)).prod

variable {a : G →* AddMonoid.End V} {x : V} {n : ℕ}

lemma shallow_step :
    Shallow p a (n+1) x ↔ ∀ i, Shallow p a n (u.letter a i x) := by
  rw [shallow_succ,Option.forall]
  refine ⟨fun ⟨hp,h⟩ => ⟨hp,fun i => h (u.gen i)⟩, fun ⟨hp,h⟩ => ⟨hp,?_⟩⟩
  exact u.generates (stabilizer p a n x) h

lemma letter_shallow (i) (h : Shallow p a (n+1) x) :
    Shallow p a n (u.letter a i x) :=
  u.shallow_step.mp h i

lemma word_nil : u.word a [] = 1 := rfl

lemma word_cons (i w) : u.word a (i::w) = u.letter a i * u.word a w := rfl

lemma word_append (l r) : u.word a (l++r) = u.word a l * u.word a r := by simp [word]

lemma word_last (w i) : u.word a (w++[i]) = u.word a w * u.letter a i := by
  rw [word_append,word_cons,word_nil,mul_one]


lemma word_shallow (w : List (Option I)) (h : Shallow p a (n+w.length) x) :
    Shallow p a n (u.word a w x) := by
  induction w generalizing n with
  | nil => exact h
  | cons i w ih =>
    rw [word_cons,end_mul]
    exact u.letter_shallow _ (ih (h.mono (by simp; omega)))

lemma shallow_of_word (h : ∀ w : List (Option I), w.length = n → u.word a w x = 0) :
    Shallow p a n x := by
  induction n generalizing x with
  | zero => exact shallow_zero.mpr (h [] rfl)
  | succ n ih =>
    refine u.shallow_step.mpr (fun i => ih fun w hw => ?_)
    rw [← end_mul,← word_last]
    exact h _ (by simp [hw])

lemma swap (i j) (h : Shallow p a (n+3) x) :
    Shallow p a n (u.letter a i (u.letter a j x) - u.letter a j (u.letter a i x)) := by
  have hp (x) : u.letter a none x = (p:ℕ) • x := rfl
  cases i with | none => simp [hp] | some i =>
  cases j with | none => simp [hp] | some j =>
  let f := u.gen i
  let g := u.gen j
  have hw : (g*f)⁻¹*(f*g) ∈ stabilizer p a n x :=
    u.powerful _ (fun y => h.delta_power y) _ _
  have hs := Shallow.act hw (g*f)
  rw [map_sub,← end_mul,← map_mul,mul_inv_cancel_left] at hs
  convert hs using 1
  simp only [letter,diff,end_sub,Function.comp_apply,AddMonoid.End.one_apply,map_sub,
    map_mul,end_mul,f,g]
  abel


lemma perm_shallow {l r : List (Option I)} (e : l.Perm r)
    (h : Shallow p a (n+l.length+1) x) :
    Shallow p a n (u.word a l x - u.word a r x) := by
  induction e generalizing n with
  | nil => simp
  | cons i _ ih =>
    rw [word_cons,word_cons,end_mul,end_mul, ← map_sub]
    exact u.letter_shallow _ (ih (h.mono (by simp; omega)))
  | swap i j w =>
    simp only [word_cons, end_mul]
    exact u.swap _ _ (u.word_shallow w (h.mono (by simp; omega)))
  | @trans l w r hl _ ih jh =>
    rw [← sub_add_sub_cancel _ (u.word a w x)]
    exact (ih h).add (jh (by rwa [← hl.length_eq]))

lemma perm {l r : List (Option I)} (e : l.Perm r) (h : Shallow p a (l.length+1) x) :
    u.word a l x = u.word a r x := by
  rw [← sub_eq_zero,← shallow_zero (p := p) (a := a)]
  exact u.perm_shallow e (by simpa)

section Vectors

open scoped Classical

variable {J : Type*}

def shape (w : List J) (i : J) : ℕ := w.count i

def single (i : J) (k : ℕ) (j : J) : ℕ := if i = j then k else 0

@[simp] lemma single_self (i : J) (k) : single i k i = k := by simp [single]

lemma single_le {v : J → ℕ} {i : J} {k} (h : k ≤ v i) : single i k ≤ v := by
  intro j
  by_cases e : i = j
  · subst j; simpa
  · simp [single,e]


lemma perm_of_shape {l r : List J} (e : shape l = shape r) : l.Perm r :=
  List.perm_iff_count.mpr (congrFun e)

lemma shape_append (l r : List J) : shape (l++r) = shape l + shape r := by
  ext; simp [shape]

lemma shape_replicate (i : J) (k) : shape (List.replicate k i) = single i k := by
  ext; simp [shape,single,List.count_replicate]

lemma shape_nil : shape ([] : List J) = 0 := by ext; simp [shape]

lemma shape_cons (i : J) (w) : shape (i::w) = single i 1 + shape w := by
  rw [← shape_replicate, ← shape_append]; rfl

variable [Fintype J]

def wt (v : J → ℕ) := ∑ i, v i

@[simp] lemma wt_zero : wt (0 : J → ℕ) = 0 := by simp [wt]

@[simp] lemma wt_add (v w : J → ℕ) : wt (v+w) = wt v + wt w := by
  simp [wt,Finset.sum_add_distrib]

@[simp] lemma wt_single (i : J) (k) : wt (single i k) = k := by simp [wt,single]

lemma le_wt (v : J → ℕ) (i) : v i ≤ wt v :=
  Finset.single_le_sum (f := v) (by simp) (Finset.mem_univ i)

lemma wt_mono {v w : J → ℕ} (h : v ≤ w) : wt v ≤ wt w :=
  Finset.sum_le_sum (fun i _ => h i)

lemma wt_shape (w : List J) : wt (shape w) = w.length := by
  induction w with
  | nil => simp [shape_nil]
  | cons i w ih => simp [shape_cons,ih,add_comm]


lemma shape_surj : Function.Surjective (shape (J := J)) := by
  intro v
  induction v using (measure (wt (J := J))).wf.induction with
  | h v ih =>
    by_cases hv : ∀ i, v i = 0
    · exact ⟨[],shape_nil.trans (funext hv).symm⟩
    push Not at hv
    obtain ⟨i,hi⟩ := hv
    obtain ⟨w,rfl⟩ := exists_add_of_le (single_le (show 1 ≤ v i by omega))
    obtain ⟨l,rfl⟩ := ih w (show wt w < wt (single i 1 + w) by simp)
    exact ⟨_,shape_cons i l⟩

def order (v : J → ℕ) := Function.surjInv shape_surj v

@[simp] lemma shape_order (v : J → ℕ) : shape (order v) = v := Function.surjInv_eq _ _

@[simp] lemma length_order (v : J → ℕ) : (order v).length = wt v := by
  rw [← wt_shape,shape_order]

end Vectors

variable [Fintype I] {v : Option I → ℕ}

/-- A monomial with fixed choice of order. -/
def op (a : G →* AddMonoid.End V) (v : Option I → ℕ) := u.word a (order v)

lemma op_shallow (v : Option I → ℕ) (h : Shallow p a (n + wt v) x) :
    Shallow p a n (u.op a v x) :=
  u.word_shallow _ (by simpa)

lemma symbol (v : Option I → ℕ) (h : Shallow p a (wt v + 1) x) :
    Shallow p a 1 (u.op a v x) :=
  u.op_shallow v (by rwa [add_comm])


lemma op_word (w) (e : shape w = v) (h : Shallow p a (wt v + 1) x) :
    u.op a v x = u.word a w x :=
  u.perm (perm_of_shape (by rw [shape_order,e])) (by simpa)

lemma op_add (v w : Option I → ℕ) (h : Shallow p a (wt (v+w) + 1) x) :
    u.op a (v+w) x = u.op a v (u.op a w x) := by
  rw [u.op_word (order v ++ order w) (by simp [shape_append]) h, word_append]
  rfl

lemma op_single (i k) : u.op a (single i k) = (u.letter a i)^k := by
  have h : order (single i k) = List.replicate k i :=
    List.perm_replicate.mp (perm_of_shape (by rw [shape_order,shape_replicate]))
  simp [op,h,word]

lemma detect (h : Shallow p a (n+1) x)
    (e : ∀ v : Option I → ℕ, wt v = n → u.op a v x = 0) : Shallow p a n x := by
  apply u.shallow_of_word
  intro w hw
  rw [← u.op_word w rfl (by rwa [wt_shape,hw])]
  exact e _ ((wt_shape w).trans hw)

/-- To prove a depth bound assuming exhaustiveness, enough to rule out any
    deeper symbol. -/
lemma bound (h : ∃ k, Shallow p a k x)
    (kill : ∀ v : Option I → ℕ, n ≤ wt v → Shallow p a (wt v+1) x → u.op a v x = 0) :
    Shallow p a n x := by
  obtain ⟨k,h⟩ := h
  induction k with
  | zero => exact h.mono (Nat.zero_le _)

  | succ k ih =>
    rcases le_or_gt n k with hn|hn
    · exact ih (u.detect h fun v hv => kill v (by omega) (by rwa [hv]))
    · exact h.mono hn

lemma op_map {W : Type*} [AddCommGroup W] (a' : G →* AddMonoid.End W) (f : V →+ W)
    (hf : ∀ g x, f (a g x) = a' g (f x)) (v : Option I → ℕ) (x : V) :
    f (u.op a v x) = u.op a' v (f x) := by
  have hl (i y) : f (u.letter a i y) = u.letter a' i (f y) := by
    cases i
    · exact map_nsmul _ _ _
    · change f (_ - _) = _ - _
      rw [map_sub]; exact congrArg (· - _) (hf _ _)
  unfold op
  induction order v with
  | nil => rfl
  | cons i l ih => rw [word_cons,word_cons,end_mul,end_mul,hl,ih]

lemma op_mem (H : AddSubgroup V) (h : ∀ g, ∀ y ∈ H, a g y ∈ H)
    (v : Option I → ℕ) (hx : x ∈ H) : u.op a v x ∈ H := by
  unfold op
  induction order v with
  | nil => exact hx
  | cons i l ih =>
    rw [word_cons,end_mul]
    cases i
    · exact H.nsmul_mem ih _
    · exact H.sub_mem (h _ _ ih) ih

end Uniform

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
