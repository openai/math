module

public import OAI.Combinatorics.Langlands.LogSize
public import Mathlib.Data.Nat.PrimeFin

/-!
# Digit losses and matching

Params kept explicit for finite-stage statements of packing theorems.
-/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands

/-- Largest prime factor (default 1). -/
def digitMax (Ω : Type*) : ℕ := max 1 ((Nat.card Ω).primeFactors.sup id)

def matchLoss (Ω : Type*) : ℝ := 1 + Real.log (1 + Real.log (Nat.card Ω))

/-- Basic cost for packing mixed-radix digits and correcting by matching. -/
def digitLoss (Ω : Type*) : ℝ := matchLoss Ω + Real.log (digitMax Ω)

/-- Interface: Lemma G:match in *global-weights* (relaxed exponent).
A function with low multiplicity can be corrected to a bijection using a
small list of shifts. -/
def SparseMatching : Prop :=
  ∀ {Ω W : Type} [Finite Ω] [AddCommGroup W] [Finite W]
    (f : Ω → W) (_ : Nat.card Ω = Nat.card W)
    (c : ℝ) (_ : ∀ y, logSize {x | f x = y} ≤ c),
    ∃ e : Ω ≃ W, logSize (Set.range fun x => e x - f x) ≤ 1000 * (matchLoss W + c)

theorem one_le_matchLoss (Ω : Type*) : 1 ≤ matchLoss Ω :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (log_nat_nonneg _)))

theorem matchLoss_le_digitLoss (Ω : Type*) : matchLoss Ω ≤ digitLoss Ω :=
  le_add_of_nonneg_right (log_nat_nonneg _)

theorem one_le_digitLoss (Ω : Type*) : 1 ≤ digitLoss Ω :=
  (one_le_matchLoss Ω).trans (matchLoss_le_digitLoss Ω)

theorem log_digitMax_le_digitLoss (Ω : Type*) : Real.log (digitMax Ω) ≤ digitLoss Ω :=
  le_add_of_nonneg_left (zero_le_one.trans (one_le_matchLoss Ω))

theorem digitMax_pos (Ω : Type*) : 0 < digitMax Ω := show 1 ≤ digitMax Ω from le_max_left ..

theorem digitMax_spec (Ω : Type*) :
    digitMax Ω = 1 ∨ ((digitMax Ω).Prime ∧ digitMax Ω ∣ Nat.card Ω) := by
  unfold digitMax
  rcases (Nat.card Ω).primeFactors.eq_empty_or_nonempty with h|h
  · left; simp [h]
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup _ h id
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [he, id_eq, max_eq_right hp.one_le]
  exact .inr ⟨hp,hd⟩

variable {Ω Ω' : Type*}

theorem le_digitMax [Finite Ω] [Nonempty Ω] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card Ω) :
    p ≤ digitMax Ω :=
  le_max_of_le_right (Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp,hd,Nat.card_pos.ne'⟩))

theorem digitMax_le {m : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card Ω → p ≤ m) :
    digitMax Ω ≤ m := by
  rcases digitMax_spec Ω with he | ⟨hp,hd⟩
  · rw [he]; exact hm
  · exact h _ hp hd

theorem log_digitMax_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card Ω → Real.log p ≤ c) :
    Real.log (digitMax Ω) ≤ c := by
  rcases digitMax_spec Ω with he | ⟨hp,hd⟩
  · simpa [he] using hc
  · exact h _ hp hd

theorem digitMax_mono [Finite Ω'] [Nonempty Ω'] (h : Nat.card Ω ∣ Nat.card Ω') :
    digitMax Ω ≤ digitMax Ω' :=
  digitMax_le (digitMax_pos _) (fun _ hp hd => le_digitMax hp (hd.trans h))

theorem matchLoss_mono (h : Nat.card Ω ≤ Nat.card Ω') :
    matchLoss Ω ≤ matchLoss Ω' := by
  have h₀ := log_nat_nonneg (Nat.card Ω)
  unfold matchLoss
  exact add_le_add le_rfl (Real.log_le_log (by positivity) (add_le_add le_rfl (log_nat_mono h)))

theorem digitLoss_mono [Finite Ω'] [Nonempty Ω'] (h : Nat.card Ω ∣ Nat.card Ω') :
    digitLoss Ω ≤ digitLoss Ω' :=
  add_le_add (matchLoss_mono (Nat.le_of_dvd Nat.card_pos h))
    (log_nat_mono (digitMax_mono h))

theorem digitLoss_congr (e : Ω ≃ Ω') : digitLoss Ω = digitLoss Ω' := by
  unfold digitLoss digitMax matchLoss
  rw [Nat.card_congr e]

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

theorem digitMax_prod : digitMax (Ω × Ω') = max (digitMax Ω) (digitMax Ω') := by
  apply le_antisymm
  · apply digitMax_le ((digitMax_pos _).trans_le (le_max_left ..))
    intro p hp hd
    rw [Nat.card_prod] at hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · exact le_max_of_le_left (le_digitMax hp hd)
    · exact le_max_of_le_right (le_digitMax hp hd)
  · exact max_le (digitMax_mono (by simp [Nat.card_prod]))
      (digitMax_mono (by simp [Nat.card_prod]))

theorem digitLoss_prod_le : digitLoss (Ω × Ω') ≤ digitLoss Ω + digitLoss Ω' := by
  have h₁ := log_nat_nonneg (Nat.card Ω)
  have h₂ := log_nat_nonneg (Nat.card Ω')
  have h₃ := log_nat_nonneg (digitMax Ω)
  have h₄ := log_nat_nonneg (digitMax Ω')
  have h : Real.log (1 + Real.log (Nat.card (Ω × Ω'))) ≤
      Real.log (1 + Real.log (Nat.card Ω)) + Real.log (1 + Real.log (Nat.card Ω')) := by
    rw [← Real.log_mul (by positivity) (by positivity), log_card_prod]
    apply Real.log_le_log (by positivity)
    linarith only [mul_nonneg h₁ h₂]
  unfold digitLoss matchLoss
  rw [digitMax_prod]
  rcases max_choice (digitMax Ω) (digitMax Ω') with he|he <;> rw [he] <;> linarith

theorem digitMax_fun : digitMax (Ω' → Ω) = digitMax Ω := by
  apply le_antisymm
  · apply digitMax_le (digitMax_pos _)
    intro p hp hd
    rw [Nat.card_fun] at hd
    exact le_digitMax hp (hp.dvd_of_dvd_pow hd)
  · apply digitMax_mono
    rw [Nat.card_fun]
    exact dvd_pow_self _ Nat.card_pos.ne'

theorem digitLoss_fun_le : digitLoss (Ω' → Ω) ≤ digitLoss Ω + Real.log (Nat.card Ω') := by
  have h₀ : 1 ≤ (Nat.card Ω' : ℝ) := by exact_mod_cast Nat.card_pos
  have h₁ := log_nat_nonneg (Nat.card Ω)
  have h : Real.log (1 + Real.log (Nat.card (Ω' → Ω))) ≤
      Real.log (1 + Real.log (Nat.card Ω)) + Real.log (Nat.card Ω') := by
    rw [← Real.log_mul (by positivity) (by positivity), Nat.card_fun,
      Nat.cast_pow, Real.log_pow]
    apply Real.log_le_log (by positivity)
    linarith
  unfold digitLoss matchLoss
  rw [digitMax_fun]
  linarith only [h]

end OAI.Combinatorics.Langlands
