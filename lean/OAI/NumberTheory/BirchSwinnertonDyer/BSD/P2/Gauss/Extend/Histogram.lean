module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend.Token
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend.Refine

/-!
# Uniform bit bound by grouping the expansion of a power
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend

open CategoryTheory Limits MonoidalCategory SharedCat Format
open scoped Classical

universe u v

-- Uniform blocks of assumptions in this proof.

variable {d : Type} {C : Type u} [Category.{v} C] [Abelian C]

def Bits : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

instance bitsFinite : ∀ n, Fintype (Bits n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := bitsFinite n
           inferInstanceAs (Fintype (Bool × Bits n))

def heads : ∀ {n}, Bits n → ℕ
  | 0, _ => 0
  | _+1, (i,w) => if i then heads w + 1 else heads w

section
variable {p : SVal d} {s : Finset (Point d)} {n : ℕ}

lemma heads_le (w : Bits n) : heads w ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨i,w⟩ := w
    specialize ih w
    rw [heads]; split <;> omega

lemma card_bits (n) : Fintype.card (Bits n) = 2^n := by
  induction n with
  | zero => simp [Bits]
  | succ n ih => change Fintype.card (Bool × Bits n) = _; simp [ih,pow_succ']

lemma toll_bits (hp : Scalar p) (hs : OK s) (n) :
    toll p s (Bits n) = toll p s Bool ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact toll_unit hp hs
  | succ n ih => rw [pow_succ', ← ih]; exact toll_prod (D:=Bool) (D':=Bits n) hp hs

lemma sole {M : Type*} [AddCommMonoid M] (f : Bits 0 → M) : ∑ w, f w = f () :=
  Fintype.sum_unique (ι:=Unit) f

lemma stage {M : Type*} [AddCommMonoid M] (f : Bits (n+1) → M) :
    ∑ w, f w = (∑ w, f (true,w)) + ∑ w, f (false,w) :=
  (Fintype.sum_prod_type (α₁:=Bool) (α₂:=Bits n) f).trans (Fintype.sum_bool _)

end

/-- Balanced binary sum bound. -/
lemma Quasi.sum [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]
    {I : Type} {F : Format (Point d) I} {Y Z : C} {s : Finset (Point d)}
    {q : Term d C → ℝ} {a k : ℝ} {n : ℕ} (h : Quasi q s k) (pos : 0 ≤ k)
    (hf : F.On s) (A : Bits n → I → (Y ⟶ Z)) (ha : ∀ w, q (term F (A w)) ≤ a) :
    q (term F (∑ w, A w)) ≤ k^n * a := by
  induction n with
  | zero => rw [sole,pow_zero, one_mul]; exact ha _
  | succ n ih =>
    rw [stage,pow_succ',mul_assoc]
    exact (h (.mk hf ..)).trans (mul_le_mul_of_nonneg_left
      (max_le (ih _ (fun _ => ha _)) (ih _ (fun _ => ha _))) pos)

/-- Expand a power as a sum of words, with term depending only
on the histogram. -/
lemma words [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]
    {s : Finset (Point d)} {x y z : Term d C} (e : SumHere s x y z) (n : ℕ) :
    ∃ (I : Type) (F : Format (Point d) I) (Y Z : C) (A : Bits n → I → (Y ⟶ Z)),
      F.On s ∧ term F (∑ w, A w) = z^n ∧
        ∀ w, term F (A w) = x^heads w * y^(n-heads w) := by
  induction n with
  | zero =>
    refine ⟨_, leg Gauss.e Unit,_,_, fun _ _ => 𝟙 (𝟙_ C),
      fun _ hx => (hx (by simp)).elim, by rw [sole,pow_zero]; rfl, ?_⟩
    intro
    rw [heads, Nat.sub_zero,pow_zero,pow_zero,mul_one]; rfl
  | succ n ih =>
    obtain ⟨J,G,U,V,W,hg,r,w⟩ := ih
    obtain @⟨I,F,hf,Y,Z,A,B⟩ := e
    refine ⟨_,F.prod G,_,_,fun (i,u) => prodArr (if i then A else B) (W u), hf.prod hg, ?_, ?_⟩
    · rw [stage,pow_succ',← r,term_mul,add_prodArr]
      congr 1
      ext
      simp [prodArr,tensor_sum]
    · rintro ⟨i,u⟩
      rw [← term_mul,w,heads]
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [mul_left_comm, ← pow_succ', Nat.succ_sub (heads_le _)]
      · simp only [↓reduceIte]
        rw [pow_succ',Nat.succ_sub_succ_eq_sub,mul_assoc]

lemma Good.zero [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]
    {p : SVal d} {I : Type} {F : Format (Point d) I} {Y Z : C}
    {s : Finset (Point d)} {q : Term d C → ℝ} {k : ℝ}
    (hp : Scalar p) (h : Good p s k q) (hf : F.On s) :
    q (term F (0 : I → (Y ⟶ Z))) = 0 := by
  simpa [hp.zero] using! h.price (.mk hf _) (.mk F 0 (0 : Y ⟶ Z))

lemma Good.toll [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]
    {p : SVal d} {s t : Finset (Point d)} {q : Term d C → ℝ} {k : ℝ}
    (h : Good p s k q) (sub : t ⊆ s) (D : Type) [Fintype D] :
    q (token C t D) = Extend.toll p t D :=
  h.price (.mk (pi_on fun x => sub x.2) _) (.unit ..)

variable [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]
variable {p : SVal d} {I J : Type} {F : Format (Point d) I} {G : Format (Point d) J}
  {Y Z U V : C} {s t : Finset (Point d)}
  {x y z : Term d C} {q : Term d C → ℝ} {a b c r k : ℝ}
variable {n m : ℕ}

section

variable (hp : Scalar p) (h : Good p s k q) (ht : OK t) (sub : t ⊆ s)
include hp h ht sub

/-- One group of words that all represent the same term. -/
lemma group {D : Type} [Fintype D] (hf : F.On t)
    (B : D → I → (Y ⟶ Z)) (sim : ∀ i j, term F (B i) = term F (B j))
    (bound : ∀ i, q (term F (B i)) ≤ a) (ha : 0 ≤ a) (code : D ↪ Bits n) :
    q (term F (∑ i, B i)) ≤ toll p t Bool ^ n * a := by
  have pos : 0 ≤ toll p t Bool ^ n := pow_nonneg (hp.nonneg ..) _
  cases isEmpty_or_nonempty D with
  | inl =>
    rw [Finset.univ_eq_empty,Finset.sum_empty,h.zero hp (fun _ k => sub (hf k))]
    exact mul_nonneg pos ha
  | inr ex =>
    obtain ⟨j⟩ := ex
    refine (h.yields (controlled j ht hf B (fun i => sim i j))).trans ((h.mul ..).trans ?_)
    refine mul_le_mul ?_ (bound _) (h.nonneg _) pos
    rw [h.toll sub, ← toll_bits hp ht]
    exact toll_embedding hp ht code

lemma histogram (pos : 0 ≤ k) (e : SumHere t x y z) (width : n < 2^m) :
    q (z^n) ≤ k^m * (toll p t Bool * max (q x) (q y)) ^ n := by
  obtain ⟨I,F,Y,Z,A,hf,total,word⟩ := words e n
  obtain ⟨f⟩ : Nonempty (Fin (n+1) ↪ Bits m) :=
    Function.Embedding.nonempty_of_card_le (by simpa [card_bits] using width)
  let count (w : Bits n) := f ⟨heads w,Nat.lt_succ_of_le (heads_le w)⟩
  have c : 0 ≤ max (q x) (q y) := (h.nonneg x).trans (le_max_left ..)
  rw [mul_pow, ← total, ← Fintype.sum_fiberwise count]
  refine h.triangle.sum pos (fun _ i => sub (hf i)) _ (fun _ => ?_)
  refine group hp h ht sub hf _ ?_ ?_ (pow_nonneg c _) (Function.Embedding.subtype _)
  · intro i j
    have : heads i.val = heads j.val :=
      congrArg Fin.val (f.injective (i.property.trans j.property.symm))
    rw [word, word, this]
  · rintro ⟨w,_⟩
    rw [word]
    refine (h.mul ..).trans ?_
    conv_rhs => rw [← Nat.add_sub_of_le (heads_le w),pow_add]
    refine mul_le_mul ((h.toScale.pow ..).trans ?_) ((h.toScale.pow ..).trans ?_)
      (h.nonneg _) (pow_nonneg c _)
    · exact pow_le_pow_left₀ (h.nonneg _) (le_max_left ..) _
    · exact pow_le_pow_left₀ (h.nonneg _) (le_max_right ..) _

end

private lemma room {m : ℕ} (hm : 5 ≤ m) : m*m < 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

open Filter

private lemma root_bound (hb : 0 ≤ b) (hk : 0 ≤ k)
    (h : ∀ m : ℕ, 5 ≤ m → a^(m*m) ≤ k^m * b^(m*m)) : a ≤ b := by
  by_contra! lt
  obtain ⟨u,bu,ua⟩ := exists_between lt
  have hu := hb.trans_lt bu
  obtain ⟨m,hm,e⟩ := ((eventually_ge_atTop (5:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hu).mpr ua)).eventually
    (eventually_gt_atTop k))).exists
  rw [div_pow,lt_div_iff₀ (pow_pos hu _)] at e
  have f : k*b^m < a^m := lt_of_le_of_lt (by gcongr) e
  specialize h m hm
  rw [pow_mul,pow_mul, ← mul_pow] at h
  exact h.not_gt (pow_lt_pow_left₀ f (by positivity) (by omega))

theorem sharp (hp : Scalar p) (h : Good p s k q) (ht : OK t) (sub : t ⊆ s)
    (hom : ∀ x n, q (x^n) = q x ^ (n:ℕ)) (pos : 0 ≤ k) :
    Quasi q t (toll p t Bool) := by
  intro x y z e
  refine root_bound (mul_nonneg (hp.nonneg ..)
    ((h.nonneg x).trans (le_max_left ..))) pos ?_
  intro m hm
  rw [← hom]
  exact histogram hp h ht sub pos e (room hm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend
