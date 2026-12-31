module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Cap costs in a filtered algebra
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

variable {R : Type} [CommRing R]
variable {S T U : AddSubgroup R} {P Q : Mat R}

/-- All entries belong. -/
def In (S : AddSubgroup R) (P : Mat R) : Prop := ∀ i j, P i j ∈ S

namespace In

lemma zero (S : AddSubgroup R) : In S 0 := fun _ _ => S.zero_mem

lemma mono (h : In S P) (hs : S ≤ T) : In T P := fun i j => hs (h i j)

lemma neg (h : In S P) : In S (-P) := fun i j => S.neg_mem (h i j)

lemma add (h : In S P) (k : In S Q) : In S (P + Q) :=
  fun i j => S.add_mem (h i j) (k i j)

lemma sub (h : In S P) (k : In S Q) : In S (P - Q) :=
  fun i j => S.sub_mem (h i j) (k i j)

lemma mul (h : In S P) (k : In T Q) (rule : ∀ ⦃x y⦄, x ∈ S → y ∈ T → x * y ∈ U) :
    In U (P * Q) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => rule (h i l) (k l j)

lemma one (h : 1 ∈ S) : In S 1 := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact h
  · exact S.zero_mem

lemma inf (h : In S P) (k : In T P) : In (S ⊓ T) P := fun i j => ⟨h i j, k i j⟩

lemma entries (h : In S P) : entries P ⊆ S := by
  rintro _ ⟨i, j, rfl⟩
  exact h i j

end In

variable [Algebra K0 R]

/-- Multiplicative filtration on nonnegative reals.
Parameter is unbundled to allow direct arithmetic. -/
structure Cost (F : ℝ → AddSubgroup R) : Prop where
  scalar (x : K0) : algebraMap K0 R x ∈ F 0
  mono {a b} : 0 ≤ a → a ≤ b → F a ≤ F b
  mul {a b} : 0 ≤ a → 0 ≤ b → ∀ ⦃x y⦄, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)

variable {F : ℝ → AddSubgroup R} {a b : ℝ}

namespace Cost

lemma built (C : Cost F) (ha : 0 ≤ a) {s : Set R} (hs : s ⊆ F a)
    {x : R} {d : ℕ} (hx : Built s d x) : x ∈ F (d * a) := by
  have h (n : ℕ) : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg n) ha
  induction hx with
  | const d x => exact C.mono le_rfl (h d) (C.scalar x)
  | var hx => simpa using hs hx
  | add _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul _ _ h₁ h₂ =>
    rw [Nat.cast_add, add_mul]
    exact C.mul (h _) (h _) h₁ h₂

lemma inf {G : ℝ → AddSubgroup R} (cf : Cost F) (cg : Cost G) :
    Cost (fun a => F a ⊓ G a) where
  scalar _ := ⟨cf.scalar _, cg.scalar _⟩
  mono ha hab := inf_le_inf (cf.mono ha hab) (cg.mono ha hab)
  mul ha hb _ _ hx hy := ⟨cf.mul ha hb hx.1 hy.1, cg.mul ha hb hx.2 hy.2⟩

lemma const (S : AddSubgroup R) (h : ∀ x, algebraMap K0 R x ∈ S)
    (m : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x * y ∈ S) : Cost (fun _ => S) where
  scalar := h
  mono _ _ := le_rfl
  mul _ _ := @m

lemma scale (C : Cost F) {t : ℝ} (ht : 0 ≤ t) : Cost (fun a => F (a * t)) where
  scalar x := by rw [zero_mul]; exact C.scalar _
  mono ha hab := C.mono (mul_nonneg ha ht) (mul_le_mul_of_nonneg_right hab ht)
  mul ha hb _ _ hx hy := by
    rw [add_mul]
    exact C.mul (mul_nonneg ha ht) (mul_nonneg hb ht) hx hy

lemma one_mem (C : Cost F) (ha : 0 ≤ a) : 1 ∈ F a :=
  C.mono le_rfl ha (by simpa using C.scalar 1)

lemma mat_mul (C : Cost F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : In (F a) P) (k : In (F b) Q) : In (F (a + b)) (P * Q) :=
  h.mul k (C.mul ha hb)

variable [Quartic] [Package]

lemma plus (C : Cost F) (ha : 0 ≤ a)
    (h : In (F a) P) (k : In (F a) Q) :
    In (F (10 * a)) (plus P Q) := by
  intro i j
  simpa only [Nat.cast_ofNat] using
    C.built ha (Set.union_subset h.entries k.entries) (plus_built P Q i j)

lemma times (C : Cost F) (ha : 0 ≤ a) (n : ℤ) (h : In (F a) P) :
    In (F ((2 * (n : ℝ) ^ 2 + 1) * a)) (times n P) := by
  intro i j
  simpa using C.built ha h.entries (times_built P n i j)

lemma indicator (C : Cost F) (ha : 0 ≤ a) (n : ℕ) (x : DeckMod)
    (h : In (F a) P) : indicator n x P ∈ F ((n : ℝ) ^ 2 * a) := by
  simpa only [Nat.cast_pow] using C.built ha h.entries (indicator_built P n x)

end Cost

variable [Quartic] [Package]

/-- The point has a cap at these costs. -/
def Under (S : AddSubgroup R) (x : Line R) : Prop :=
  ∃ P, Caps P x ∧ In S P

namespace Under

variable {x y : Line R}

lemma mono (h : Under S x) (hs : S ≤ T) : Under T x := by
  obtain ⟨_, h, hp⟩ := h
  exact ⟨_, h, hp.mono hs⟩

lemma add (h : Under (F a) x) (k : Under (F a) y) (C : Cost F) (ha : 0 ≤ a) :
    Under (F (10 * a)) (x + y) := by
  obtain ⟨_, h, hp⟩ := h
  obtain ⟨_, k, hq⟩ := k
  exact ⟨_, h.plus k, C.plus ha hp hq⟩

lemma zsmul (h : Under (F a) x) (C : Cost F) (ha : 0 ≤ a) (n : ℤ) :
    Under (F ((2 * (n : ℝ) ^ 2 + 1) * a)) (n • x) := by
  obtain ⟨_, h, hp⟩ := h
  exact ⟨_, h.times n, C.times ha _ hp⟩

lemma nsmul (h : Under (F a) x) (C : Cost F) (ha : 0 ≤ a) (n : ℕ) :
    Under (F ((2 * (n : ℝ) ^ 2 + 1) * a)) (n • x) := by
  simpa using h.zsmul C ha n

lemma neg (h : Under (F a) x) (C : Cost F) (ha : 0 ≤ a) :
    Under (F (3 * a)) (-x) := by
  convert h.zsmul C ha (-1) using 1 <;> norm_num

lemma sub (h : Under (F a) x) (k : Under (F a) y) (C : Cost F) (ha : 0 ≤ a) :
    Under (F (30 * a)) (x - y) := by
  rw [sub_eq_add_neg, show (30 : ℝ) = 10 * 3 by norm_num, mul_assoc]
  exact (h.mono (C.mono ha (by linarith))).add (k.neg C ha) C (by positivity)

lemma zero (C : Cost F) (ha : 0 ≤ a) : Under (F a) 0 := by
  obtain ⟨P, hP⟩ := exists_caps (0 : Line K0)
  have hm := hP.map (Algebra.ofId K0 R)
  rw [map_zero] at hm
  exact ⟨_, hm, fun i j => C.mono le_rfl ha (C.scalar (P i j))⟩

lemma sum (C : Cost F) (ha : 0 ≤ a) {ι : Type*} {s : Finset ι} (x : ι → Line R)
    (h : ∀ i ∈ s, Under (F a) (x i)) :
    Under (F (10 ^ s.card * a)) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero C ha
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, pow_succ', mul_assoc]
    have hp : 1 ≤ (10 : ℝ) ^ s.card := one_le_pow₀ (by norm_num)
    exact ((h _ (Finset.mem_insert_self ..)).mono
      (C.mono ha (le_mul_of_one_le_left ha hp))).add
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj))) C (by positivity)

lemma map {R' : Type} [CommRing R'] [Algebra K0 R'] {S' : AddSubgroup R'}
    (h : Under S x) (f : R →ₐ[K0] R') (hf : ∀ ⦃r⦄, r ∈ S → f r ∈ S') :
    Under S' (map f x) := by
  obtain ⟨_, h, hp⟩ := h
  exact ⟨_, h.map _, fun i j => hf (hp i j)⟩

end Under
end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
