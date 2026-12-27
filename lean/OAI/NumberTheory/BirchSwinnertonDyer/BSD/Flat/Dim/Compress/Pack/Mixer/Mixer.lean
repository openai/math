module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A common binary lane shear

A family of tables f(t,y) undergoes a common linear shear y ↦ y + m t
and is summed along t. We exhibit a short list of shears such that,
for the shear minimizing the total sum of squares of the resulting
tables, the total *centered* sum of squares is controlled by the input
sum of squares (constant 3).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack.Mixer

open Finset
open scoped Classical

local notation "𝔽" => ZMod 2

variable {V T Y : Type}
variable [AddCommGroup V] [Module 𝔽 V] [Fintype V]
variable [AddCommGroup T] [Module 𝔽 T] [Fintype T]
variable [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]

@[expose] public section

def block (f : T → Y → ℝ) (m : T →ₗ[𝔽] Y) (y : Y) : ℝ :=
  ∑ t, f t (y + m t)

def center (f : T → Y → ℝ) : ℝ :=
  (∑ t, ∑ y, f t y) / Fintype.card Y

/-- List specification; the consequence holds for any minimizing index. -/
def Good {J : Type} (m : J → T →ₗ[𝔽] Y) : Prop :=
  ∀ {I : Type} [Fintype I] (f : I → T → Y → ℝ) (j : J),
    (∀ j', ∑ i, ∑ y, block (f i) (m j) y ^ 2 ≤
      ∑ i, ∑ y, block (f i) (m j') y ^ 2) →
    ∑ i, ∑ y, (block (f i) (m j) y - center (f i)) ^ 2 ≤
      3 * ∑ i, ∑ t, ∑ y, f i t y ^ 2

end

/-! ## Walsh orthogonality -/

local instance : Fintype (T →ₗ[𝔽] Y) :=
  Fintype.ofInjective (fun m => (m : T → Y)) DFunLike.coe_injective

local notation "D" V:max => V →ₗ[𝔽] 𝔽

lemma card_dual : Fintype.card (D V) = Fintype.card V :=
  Fintype.card_congr (Module.finBasis 𝔽 V).toDualEquiv.symm.toEquiv

def sign (x : 𝔽) : ℝ := if x = 0 then 1 else -1

lemma sign_add (x y : 𝔽) : sign (x + y) = sign x * sign y := by
  have dichotomy : ∀ z : 𝔽, z = 0 ∨ z = 1 := by decide
  have h : (1 : 𝔽) + 1 = 0 := by decide
  rcases dichotomy x with rfl | rfl <;> rcases dichotomy y with rfl | rfl <;> simp [sign, h]

lemma sign_sub (x y : 𝔽) : sign (x - y) = sign x * sign y := by
  rw [sub_eq_add_neg, sign_add]
  simp [sign]

lemma sum_sign (x : V) : ∑ a : D V, sign (a x) = if x = 0 then (Fintype.card V : ℝ) else 0 := by
  split
  · subst x
    simp [sign, card_dual]
  · rename_i hx
    obtain ⟨b, hb⟩ := Module.Projective.exists_dual_eq_one 𝔽 hx
    change D V at b
    have h := Equiv.sum_comp (Equiv.addRight b) (fun a => sign (a x))
    change ∑ a : D V, sign (a x + b x) = _ at h
    simp [sign_add, hb, show sign 1 = -1 by simp [sign]] at h
    linarith

def walsh (f : V → ℝ) (a : D V) := ∑ x, f x * sign (a x)

lemma walsh_zero (f : V → ℝ) : walsh f 0 = ∑ x, f x := by simp [walsh, sign]

lemma walsh_inversion (f : V → ℝ) (x : V) :
    ∑ a, walsh f a * sign (a x) = f x * Fintype.card V := by
  simp only [walsh, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← sign_sub, ← map_sub, ← mul_sum, sum_sign]
  simp [sub_eq_zero]

lemma parseval (f : V → ℝ) :
    ∑ a, walsh f a ^ 2 = Fintype.card V * ∑ x, f x ^ 2 := by
  calc
    _ = ∑ a : D V, ∑ x, f x * (walsh f a * sign (a x)) := by
      apply sum_congr rfl
      intro a _
      rw [sq]
      conv => lhs; rhs; rw [walsh]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm ..
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum, walsh_inversion]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring

/-! ## Centered variance -/

variable (f : T → Y → ℝ) (m : T →ₗ[𝔽] Y)

lemma mass : ∑ y, block f m y = ∑ t, ∑ y, f t y := by
  unfold block
  rw [sum_comm]
  exact sum_congr rfl fun t _ => Equiv.sum_comp (Equiv.addRight (m t)) (f t)

def variance : ℝ := ∑ y, (block f m y - center f) ^ 2

lemma variance_mass :
    variance f m = (∑ y, block f m y ^ 2) - (∑ t, ∑ y, f t y) ^ 2 / Fintype.card Y := by
  have hy : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  simp only [variance, sub_sq, sum_add_distrib, sum_sub_distrib]
  rw [← sum_mul, ← mul_sum, mass, sum_const, card_univ, nsmul_eq_mul]
  unfold center
  field_simp
  ring

def spectrum (b : D Y) (a : D T) : ℝ :=
  walsh (fun t => walsh (f t) b) a

lemma block_spectrum (b : D Y) : walsh (block f m) b = spectrum f b (b.comp m) := by
  unfold walsh block spectrum
  simp only [walsh, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  conv => rhs; rw [← Equiv.sum_comp (Equiv.addRight (m t))]
  apply sum_congr rfl
  intro y _
  rw [mul_assoc, LinearMap.comp_apply, ← sign_sub, ← map_sub]
  simp

lemma variance_spectrum :
    Fintype.card Y * variance f m =
      ∑ b : D Y, if b = 0 then 0 else spectrum f b (b.comp m) ^ 2 := by
  rw [variance_mass, mul_sub, ← parseval,
    mul_div_cancel₀ _ (show (Fintype.card Y : ℝ) ≠ 0 by positivity),
    ← mass f m, ← walsh_zero (block f m)]
  rw [← add_sum_erase _ _ (mem_univ 0), add_sub_cancel_left]
  conv => rhs; rw [← add_sum_erase _ _ (mem_univ 0), _root_.ite_eq_left rfl, zero_add]
  exact sum_congr rfl fun b hb => by rw [_root_.ite_eq_right (mem_erase.mp hb).1, block_spectrum]

lemma spectrum_energy :
    ∑ b, ∑ a, spectrum f b a ^ 2 =
      Fintype.card T * (Fintype.card Y * ∑ t, ∑ y, f t y ^ 2) := by
  simp only [spectrum, parseval, ← mul_sum]
  rw [sum_comm]
  simp only [parseval, ← mul_sum]

/-- If no one pair of characters has too many hits, the list variance bound. -/
lemma variance_bound (d : ℕ) (ms : Fin (Fintype.card T * d) → T →ₗ[𝔽] Y)
    (hits : ∀ (b : D Y), b ≠ 0 → ∀ (a : D T),
      #{j | b.comp (ms j) = a} ≤ 3 * d) :
    ∑ j, variance f (ms j) ≤
      (Fintype.card T * d : ℝ) * (3 * ∑ t, ∑ y, f t y ^ 2) := by
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Y : ℝ) by positivity)
  simp only [mul_sum (a := (Fintype.card Y : ℝ)), variance_spectrum]
  rw [sum_comm]
  calc
    _ ≤ (3 * d : ℝ) * ∑ b, ∑ a, spectrum f b a ^ 2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro b _
      by_cases hb : b = 0
      · simp only [_root_.ite_eq_left hb, sum_const_zero]
        positivity
      simp only [_root_.ite_eq_right hb]
      rw [← sum_fiberwise univ (fun j => b.comp (ms j)), mul_sum]
      apply sum_le_sum
      intro a _
      rw [sum_congr rfl (g := fun _ => spectrum f b a ^ 2)
        (fun j hj => by rw [(mem_filter.mp hj).2]), sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast hits b hb a
    _ = _ := by rw [spectrum_energy]; ring

lemma good_of_hits (d : ℕ) (hd : 0 < d) (ms : Fin (Fintype.card T * d) → T →ₗ[𝔽] Y)
    (hits : ∀ (b : D Y), b ≠ 0 → ∀ (a : D T),
      #{j | b.comp (ms j) = a} ≤ 3 * d) :
    Good ms := by
  intro I _ fs j hj
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card T * d : ℝ) by positivity)
  calc
    _ = ∑ _j' : Fin (Fintype.card T * d), ∑ i, variance (fs i) (ms j) := by
      simp [variance]
    _ ≤ ∑ j', ∑ i, variance (fs i) (ms j') := by
      apply sum_le_sum
      intro j' _
      simp only [variance_mass, sum_sub_distrib]
      exact sub_le_sub (hj j') le_rfl
    _ ≤ _ := by
      rw [sum_comm, ← mul_assoc, mul_sum]
      exact sum_le_sum fun i _ => by rw [mul_assoc]; exact variance_bound (fs i) d ms hits

/-! ## Sampling -/

/-- Short-list union bound by exponential moment (the factor
for each hit is 2). -/
lemma sample {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (p : A → B → Prop) [DecidableRel p] (r d : ℕ) (hr : 0 < r)
    (ha : Fintype.card A ≤ 2 ^ d)
    (prob : ∀ a, (∑ b, if p a b then (1 : ℝ) else 0) ≤ Fintype.card B / (r : ℝ)) :
    ∃ bs : Fin (r*d) → B, ∀ a, #{j | p a (bs j)} ≤ 3 * d := by
  have exp_bound : (1 / (r : ℝ) + 1)^r ≤ 4 := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one_div_cancel (by positivity)]
    exact Real.exp_one_lt_three.le.trans (by norm_num)
  let w (a : A) (b : B) := if p a b then (2 : ℝ) else 1
  have nn (a b) : 0 ≤ w a b := by unfold w; split <;> norm_num
  have mgf (a) : ∑ b, w a b ≤ (Fintype.card B : ℝ) * (1/r + 1) := by
    calc
      _ = (∑ b, if p a b then (1 : ℝ) else 0) + ∑ _ : B, (1 : ℝ) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun b _ => by unfold w; split <;> norm_num
      _ ≤ _ := by
        rw [mul_add, mul_one_div]
        simpa using prob a
  have mass :
      ∑ bs : Fin (r*d) → B, ∑ a, ∏ j, w a (bs j) ≤
        ∑ _bs : Fin (r*d) → B, (2 : ℝ) ^ (3*d) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : A, (Fintype.card B : ℝ) ^ (r*d) * 4 ^ d := by
        apply sum_le_sum
        intro a _
        rw [← Fintype.prod_sum (fun _ : Fin (r*d) => w a), prod_const, card_univ, Fintype.card_fin]
        refine (pow_le_pow_left₀ (sum_nonneg fun b _ => nn a b) (mgf a) _).trans ?_
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) exp_bound d
      _ ≤ _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow]
        rw [mul_left_comm, pow_mul (2 : ℝ), show (2 : ℝ)^3 = 2*4 by norm_num, mul_pow]
        gcongr
        exact_mod_cast ha
  obtain ⟨bs, _, h⟩ := exists_le_of_sum_le univ_nonempty mass
  use bs
  intro a
  have ha' := (single_le_sum (f := fun a => ∏ j, w a (bs j))
    (fun a _ => prod_nonneg fun _ _ => nn a _) (mem_univ a)).trans h
  unfold w at ha'
  rw [← prod_filter, prod_const] at ha'
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ha'

lemma uniform {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    [DecidableEq A] (g : B → A) (add : ∀ b b', g (b+b') = g b + g b')
    (surj : Function.Surjective g) (a₀ : A) :
    (∑ b, if g b = a₀ then (1 : ℝ) else 0) = Fintype.card B / (Fintype.card A : ℝ) := by
  rw [eq_div_iff (by positivity), mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  calc
    _ = ∑ a : A, ∑ b, if g b = a then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro a _
      obtain ⟨x, hx⟩ := surj (a - a₀)
      conv => rhs; rw [← Equiv.sum_comp (Equiv.addRight x)]
      apply sum_congr rfl
      intro b _
      change _ = if g (b+x) = a then 1 else 0
      simp only [add, ← eq_sub_iff_add_eq, hx, sub_sub_cancel]
    _ = _ := by rw [sum_comm]; simp

omit [Fintype T] [Fintype Y] in
lemma surjective_comp (b : D Y) (hb : b ≠ 0) :
    Function.Surjective (fun m : T →ₗ[𝔽] Y => b.comp m) := by
  have dichotomy : ∀ z : 𝔽, z = 0 ∨ z = 1 := by decide
  obtain ⟨y, hy⟩ : ∃ y, b y = 1 := by
    by_contra! h
    exact hb (LinearMap.ext fun y => (dichotomy _).resolve_right (h y))
  intro a
  refine ⟨a.smulRight y, LinearMap.ext fun t => ?_⟩
  change b (a t • y) = a t
  rw [map_smul, hy, smul_eq_mul, mul_one]

/-- A short fixed list suffices via the exponential moment method.
Take d to be one plus total lane-bit count. -/
public theorem exists_good (d : ℕ) (hd : 0 < d)
    (bound : Fintype.card T * Fintype.card Y ≤ 2 ^ d) :
    ∃ m : Fin (Fintype.card T * d) → T →ₗ[𝔽] Y, Good m := by
  have count : Fintype.card ({b : D Y // b ≠ 0} × (D T)) ≤ 2 ^ d := by
    refine le_trans ?_ bound
    rw [Fintype.card_prod, mul_comm, card_dual, ← card_dual (V := Y)]
    exact Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)
  obtain ⟨ms, hits⟩ := sample
    (fun p : {b : D Y // b ≠ 0} × (D T) => fun m => p.1.val.comp m = p.2)
    (Fintype.card T) d Fintype.card_pos count (by
      rintro ⟨⟨b,hb⟩,a⟩
      have h := uniform (fun m => b.comp m) (fun m n => LinearMap.ext fun t => map_add b (m t) (n t))
        (surjective_comp b hb) a
      rw [card_dual] at h
      exact h.le)
  exact ⟨ms, good_of_hits d hd ms (fun b hb a => hits (⟨b,hb⟩,a))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Pack.Mixer
