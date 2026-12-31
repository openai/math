module

public import OAI.ArithmeticGeometry.Langlands.Packing
public import OAI.SetTheory.Langlands.Few

/-!
# Few carries

Each digit operation has few additive errors, uniformly in word lengths.
Moreover recoding between two places at comparable lengths gives approximate
mutual inverses; and scalar multiplications approximately intertwine.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Codec

open NumberTheory.Langlands SetTheory.Langlands

open Module NumberField

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

variable (c : Codec E K) (d : Codec E L)
variable {X : Type*} {T : ℝ} {n b : ℕ}

/-- Bound on number of carries for an input of house at most `T` times radius. -/
def carryBound (T : ℝ) : ℕ := ⌊(2 * (c.C + T) + 1) ^ finrank ℚ E⌋₊

lemma few_τ_red {f : X → 𝓞 E}
    (h : ∀ x, house (f x : E) ≤ T * c.base ^ n) :
    Few (c.carryBound T) (fun x => c.τ (c.red n (f x)) - f x) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Few.of_subset (S := ∅) (fun x => isEmptyElim x) (by simp)
  have hT : 0 ≤ T := nonneg_of_mul_nonneg_left
    ((house_nonneg _).trans (h hX.some)) (pow_pos c.base_pos _)
  rw [Few.iff_finite_ncard]
  exact (c.packing (add_nonneg c.C_pos.le hT) (0 : Word K n) (by
    rintro _ ⟨x, rfl⟩
    constructor
    · simp
    · rw [add_mul]
      exact (House.house_sub_le ..).trans (add_le_add (c.house_τ _) (h x))
    )).imp_right Nat.le_floor

lemma few_move_red (m : ℕ) {f : X → 𝓞 E}
    (h : ∀ x, house (f x : E) ≤ T * c.base ^ n) :
    Few (c.carryBound T) (fun x => c.move d m (c.red n (f x)) - d.red m (f x)) :=
  ((c.few_τ_red h).map (d.red m)).congr (fun _ => map_sub ..)

lemma few_high_red (hle : b ≤ n) {f : X → 𝓞 E}
    (h : ∀ x, house (f x : E) ≤ T * c.base ^ b) :
    Few (c.carryBound T) (fun x => c.high hle (c.red n (f x))) :=
  (c.few_move_red c n h).neg.congr (fun _ => by
    rw [neg_sub, high, low, reduce_red]
    rfl)

lemma few_move_move {m : ℕ} (h : c.base ^ n ≤ T * d.base ^ m) :
    Few (d.carryBound (c.C * T))
      (fun x : Word K n => d.move c n (c.move d m x) - x) := by
  have hs (x : Word K n) : house (c.τ x : E) ≤ c.C * T * d.base ^ m := by
    rw [mul_assoc]
    exact (c.house_τ x).trans (mul_le_mul_of_nonneg_left h c.C_pos.le)
  exact (d.few_move_red c n hs).congr (fun x => by rw [red_τ]; rfl)

/-- Bound on additive errors, uniform in word lengths. -/
def carry : ℕ := c.carryBound (2 * c.C)

lemma carry_pos : 0 < c.carry := by
  have h := c.C_pos
  exact Nat.le_floor (by push_cast; exact one_le_pow₀ (by linarith))

lemma fewAdd_τ (n : ℕ) :
    FewAdd c.carry (fun x : Word K n => c.τ x) := by
  have hs (p : Word K n × Word K n) :
      house ((c.τ p.1 + c.τ p.2 : 𝓞 E) : E) ≤ 2 * c.C * c.base ^ n := by
    rw [two_mul, add_mul]
    exact (house_add_le ..).trans (add_le_add (c.house_τ _) (c.house_τ _))
  exact (c.few_τ_red hs).congr (fun p => by rw [map_add, red_τ, red_τ, sub_add_eq_sub_sub])

lemma fewAdd_move (n m : ℕ) :
    FewAdd c.carry (fun x : Word K n => c.move d m x) :=
  (c.fewAdd_τ n).postcomp (d.red m)

lemma fewAdd_shift (n m : ℕ) :
    FewAdd c.carry (fun x : Word K n => c.shift m x) :=
  c.fewAdd_move c n m

lemma fewAdd_low (h : b ≤ n) : FewAdd c.carry (c.low h) :=
  (c.fewAdd_shift b n).precomp (Word.reduce h)

lemma fewAdd_high (h : b ≤ n) : FewAdd c.carry (c.high h) := by
  have hi : FewAdd 1 (fun x : Word K n => x) := FewAdd.one fun _ _ => rfl
  simpa only [one_mul] using! hi.sub (c.fewAdd_low h)

lemma few_τ_mul {a : X → 𝓞 E} (ha : ∀ t, house (a t : E) ≤ T) (x : X → Word K n) :
    Few (c.carryBound (T * c.C))
      (fun t => c.τ (c.red n (a t) * x t) - a t * c.τ (x t)) := by
  have hs (t : X) :
      house ((a t * c.τ (x t) : 𝓞 E) : E) ≤ T * c.C * c.base ^ n := by
    rw [mul_assoc]
    exact (house_mul_le ..).trans (mul_le_mul (ha t) (c.house_τ _) (house_nonneg _)
      ((house_nonneg _).trans (ha t)))
  exact (c.few_τ_red hs).congr (fun _ => by rw [map_mul, red_τ])

lemma few_move_mul (m : ℕ)
    {a : X → 𝓞 E} (ha : ∀ t, house (a t : E) ≤ T) (x : X → Word K n) :
    Few (c.carryBound (T * c.C)) (fun t =>
      c.move d m (c.red n (a t) * x t) - d.red m (a t) * c.move d m (x t)) :=
  ((c.few_τ_mul ha x).map (d.red m)).congr (fun _ => by rw [map_sub, map_mul]; rfl)

lemma few_low_mul (h : b ≤ n)
    {a : X → 𝓞 E} (ha : ∀ t, house (a t : E) ≤ T) (x : X → Word K n) :
    Few (c.carryBound (T * c.C)) (fun t =>
      c.low h (c.red n (a t) * x t) - c.red n (a t) * c.low h (x t)) :=
  (c.few_move_mul c n ha (fun t => Word.reduce h (x t))).congr
    (fun _ => by simp [low, move, shift])

lemma few_high_mul (h : b ≤ n)
    {a : X → 𝓞 E} (ha : ∀ t, house (a t : E) ≤ T) (x : X → Word K n) :
    Few (c.carryBound (T * c.C)) (fun t =>
      c.high h (c.red n (a t) * x t) - c.red n (a t) * c.high h (x t)) :=
  (c.few_low_mul h ha x).neg.congr (fun _ => by
    rw [high, high, mul_sub]
    abel)

end OAI.ArithmeticGeometry.Langlands.Codec
