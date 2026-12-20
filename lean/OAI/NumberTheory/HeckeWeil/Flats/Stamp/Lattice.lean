module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Block
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference

/-!
# Transference from short dual obstructions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence
open scoped Classical

variable {X I : Type} [Fintype I]

/-- Short annihilators also kill g. -/
def Test [Fintype X] (h : ℕ) (w : I → X → ℚ) (g : X → ℚ) : Prop :=
  ∀ f : X → ℚ, (∀ x, Coeff h (f x)) → (∀ i, f ⬝ᵥ w i = 0) → f ⬝ᵥ g = 0

namespace Lattice

/-- Span of the networks and the 2^h lattice. -/
def lattice (h : ℕ) (w : I → X → ℚ) : Submodule ℤ (X → ℝ) where
  carrier := {z | ∃ a : I → ℤ, ∀ x, ∃ b : ℤ, z x = ∑ i, a i * (w i x : ℝ) + 2 ^ h * b}
  zero_mem' := ⟨0, fun x => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro y z ⟨a, p⟩ ⟨a', q⟩
    refine ⟨a + a', fun x => ?_⟩
    obtain ⟨b, e⟩ := p x
    obtain ⟨b', e'⟩ := q x
    exact ⟨b + b', by simp [e, e', add_mul, Finset.sum_add_distrib]; ring⟩
  smul_mem' := by
    rintro n y ⟨a, p⟩
    refine ⟨fun i => n * a i, fun x => ?_⟩
    obtain ⟨b, e⟩ := p x
    exact ⟨n * b, by simp [e, mul_assoc, ← Finset.mul_sum]; ring⟩

variable {w : I → X → ℚ} {h : ℕ}

lemma single (x : X) : Pi.single x (2 ^ h) ∈ lattice h w :=
  ⟨0, fun i => ⟨if i = x then 1 else 0, by by_cases e : i = x <;> simp [e]⟩⟩

lemma basic (i : I) : (fun x => ↑(w i x)) ∈ lattice h w :=
  ⟨Pi.single i 1, fun x => ⟨0, by simp [Pi.single_apply]⟩⟩

variable {g : X → ℚ} {p q : ℕ}

lemma dual [Fintype X] (hx : Fintype.card X ≤ 2 ^ p) (hb : ∀ i x, Coeff q (w i x))
    (ht : Test h w g) (y : X → ℝ)
    (hy : ∀ x, |y x| ≤ (2 ^ (p + q + 1))⁻¹)
    (hyz : ∀ z ∈ lattice h w, ∃ n : ℤ, y ⬝ᵥ z = n) :
    y ⬝ᵥ (fun x => (g x : ℝ)) = 0 := by
  choose z hz using fun x => hyz _ (single x)
  simp only [dotProduct_single] at hz
  let f (x) := (z x : ℚ)
  have eqn (x) : 2 ^ h * y x = ↑(f x) := by rw [mul_comm, hz]; simp [f]
  have pair (t : X → ℚ) : 2 ^ h * (y ⬝ᵥ fun x => (t x : ℝ)) = ↑(f ⬝ᵥ t) := by
    simp [dotProduct, Finset.mul_sum, ← mul_assoc, eqn]
  apply (mul_eq_zero.mp (show (2 : ℝ) ^ h * _ = 0 from ?_)).resolve_left (by positivity)
  rw [pair, ht f, Rat.cast_zero]
  · intro x
    refine ⟨⟨_, rfl⟩, ?_⟩
    have le : |(f x : ℝ)| ≤ 2 ^ h := by
      rw [← eqn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ h)]
      exact mul_le_of_le_one_right (by positivity)
        ((hy x).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
    exact_mod_cast le
  · intro i
    obtain ⟨n, hn⟩ := hyz _ (basic i)
    have lt : |(n : ℝ)| < 1 := by
      rw [← hn, dotProduct]
      calc
        _ ≤ ∑ _x : X, ((2 : ℝ) ^ (p + q + 1))⁻¹ * 2 ^ q :=
          (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ => by
            rw [abs_mul]; gcongr
            · exact hy x
            · exact_mod_cast (hb i x).bound)
        _ < 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm,
            inv_mul_lt_iff₀ (by positivity), mul_one]
          refine (mul_le_mul_of_nonneg_right (show (Fintype.card X : ℝ) ≤ 2 ^ p
            by exact_mod_cast hx) (by positivity)).trans_lt ?_
          rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have zz : |n| < 1 := by exact_mod_cast lt
    apply Rat.cast_injective (α := ℝ)
    rw [← pair, hn, show n = 0 by rw [abs_lt] at zz; omega]; simp

lemma reduce (hb : ∀ i x, Coeff q (w i x)) {z : X → ℝ} (hz : z ∈ lattice h w) :
    ∃ (a : I → ℚ) (b : X → ℤ), (∀ i, Coeff h (a i)) ∧
      ∀ x, z x = ↑(∑ i, a i * w i x + 2 ^ h * b x : ℚ) := by
  obtain ⟨u, hu⟩ := hz
  choose b e using hu
  let a i := u i % 2 ^ h
  let d i := u i / 2 ^ h
  choose v hv using fun i x => (hb i x).whole
  refine ⟨fun i => a i, fun x => b x + ∑ i, d i * v i x, ?_, ?_⟩
  · intro i
    refine ⟨⟨_, rfl⟩, ?_⟩
    have : |a i| ≤ 2 ^ h := by
      rw [abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
      exact (Int.emod_lt_of_pos _ (by positivity)).le
    change |(a i : ℚ)| ≤ _; exact_mod_cast this
  · intro x
    have eq (i) : u i = a i + 2 ^ h * d i := (Int.emod_add_mul_ediv ..).symm
    rw [e]
    simp only [eq, hv]; push_cast
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

lemma pow_coeff (d : ℕ) : Coeff d (2 ^ d) :=
  ⟨⟨2 ^ d, by simp⟩, by rw [abs_of_pos (by positivity : (0 : ℚ) < 2 ^ d)]⟩

lemma sub_coeff {x y} (hx : Coeff p x) (hy : Coeff p y) : Coeff (p + 1) (x - y) := by
  obtain ⟨a, rfl⟩ := hx.whole
  obtain ⟨b, rfl⟩ := hy.whole
  exact ⟨⟨a - b, by simp⟩, (abs_sub _ _).trans (by rw [pow_succ]; linarith [hx.bound, hy.bound])⟩

/-- Approximate 2^d g entrywise by a network combination plus 2^h multiples. -/
lemma transfer [Fintype X] {d : ℕ}
    (hx : Fintype.card X ≤ 2 ^ p) (hi : Fintype.card I ≤ 2 ^ p)
    (hg : ∀ x, Coeff 0 (g x))
    (hb : ∀ i x, Coeff q (w i x)) (ht : Test h w g)
    (hd : 3 * p + q + 1 ≤ d) :
    ∃ (lo up : X → ℚ) (a : I → ℚ),
      (∀ x, Coeff (3 * p + q + 1) (lo x)) ∧
      (∀ x, Coeff (d + h + 2) (up x)) ∧
      (∀ i, Coeff h (a i)) ∧
      ∀ x, lo x + 2 ^ h * up x + ∑ i, a i * w i x = 2 ^ d * g x := by
  let t : X → ℝ := (2 ^ d : ℝ) • (fun x => (g x : ℝ))
  let := Arith.TransferLaws.assemblyStep
  obtain ⟨z, hz, err⟩ := Arith.TransferLaws.real (lattice h w) t
    ((2 ^ (p + q + 1))⁻¹) (by positivity) (by
      intro y hy hyz
      exact ⟨0, by unfold t; rw [dotProduct_smul, dual hx hb ht y hy hyz]; norm_num⟩)
  obtain ⟨a, b, ha, e⟩ := reduce hb hz
  let sum (x) := ∑ i, a i * w i x
  have cs (x) : Coeff (d + h) (sum x) :=
    Coeff.sum (fun i => (ha i).mul (hb i x)) (by
      rw [Nat.card_eq_fintype_card]
      have : Nat.clog 2 (Fintype.card I) ≤ p := (Nat.clog_le_iff_le_pow (by decide)).mpr hi
      omega)
  have gt (x) : Coeff (d + h) (2 ^ d * g x) :=
    ((pow_coeff d).mul (hg x)).mono (by omega)
  let lo (x) := 2 ^ d * g x - (sum x + 2 ^ h * b x)
  have low (x) : Coeff (3 * p + q + 1) (lo x) := by
    constructor
    · obtain ⟨i, ei⟩ := (cs x).whole
      obtain ⟨j, ej⟩ := (gt x).whole
      exact ⟨j - (i + 2 ^ h * b x), by unfold lo; rw [ei, ej]; simp⟩
    have le : |(lo x : ℝ)| ≤ 2 ^ (3 * p + q + 1) := by
      have eq : ↑(lo x) = (t - z) x := by simp [lo, t, e, sum]
      rw [eq, ← Real.norm_eq_abs]
      refine (norm_le_pi_norm ..).trans ?_
      rw [norm_sub_rev]
      refine err.trans ?_
      rw [div_inv_eq_mul, show 3 * p + q + 1 = p * 2 + (p + q + 1) by omega,
        pow_add _ (p * 2), pow_mul]
      gcongr; exact_mod_cast hx
    exact_mod_cast le
  refine ⟨lo, fun x => b x, a, low, ?_, ha, fun x => by unfold lo sum; ring⟩
  intro x
  have bnd : Coeff (d + h + 2) (2 ^ h * b x) := by
    rw [show (2 : ℚ) ^ h * b x = (2 ^ d * g x - sum x) - lo x by unfold lo; ring]
    exact sub_coeff (sub_coeff (gt x) (cs x)) ((low x).mono (by omega))
  exact ⟨⟨_, rfl⟩, le_trans (by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ h)]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))) bnd.bound⟩

end Lattice

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
