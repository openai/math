module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Pack
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Discrepancy

/-! The uncentered quadratic score suffices to pick a mix. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable {D B : Type} {n h k l : ℕ}

/-- Load or width, from local pin widths. -/
def sample (w : Port D → ℕ) [Fintype D] : Option (Port D) → ℕ
  | none => ∑ p, w p
  | some p => w p

lemma sample_le [Fintype D] (w : Port D → ℕ) (p) :
    sample w p ≤ ∑ q, w q := by
  cases p
  · exact le_rfl
  · exact single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ _)

variable [Fintype D]

/-- Score per pack. -/
def score (w : Vec k → Port D → ℕ) : ℕ :=
  ∑ p, ∑ u ∈ range (k + 1), ∑ r ∈ heads k u, (∑ i ∈ packet u r, sample (w i) p) ^ 2

lemma score_bound (w : Vec k → Port D → ℕ) (c : ℕ) (hw : ∀ i, (∑ p, w i p) ≤ c) :
    score w ≤ Fintype.card (Option (Port D)) * ((k + 1) * (2 ^ k * (2 ^ k * c) ^ 2)) := by
  have bound {I : Type} (s : Finset I) (m b : ℕ) (f : I → ℕ) (hc : #s ≤ m)
      (h : ∀ i, f i ≤ b) : ∑ i ∈ s, f i ≤ m * b := calc
    _ ≤ ∑ _ ∈ s, b := sum_le_sum fun i _ => h i
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; gcongr
  have card (s : Finset (Vec k)) : #s ≤ 2 ^ k := card_vec ▸ card_le_univ s
  refine bound _ _ _ _ (by simp) fun p => bound _ _ _ _ (by simp) fun u =>
    bound _ _ _ _ (card _) fun r => ?_
  gcongr
  exact bound _ _ _ _ (card _) fun i => (sample_le ..).trans (hw i)

namespace Mix

open Walsh

variable (m m' : Mix n h k l)

/-- Centering doesn't affect comparisons (zero mode penalty same). -/
lemma diff (f : Lane n l → ℝ) :
    m.dispersion f - m'.dispersion f = m.variance f - m'.variance f := by
  have pos : 0 < (Fintype.card (Lane n l) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ pos.ne'
  simp_rw [variance, mul_sub, dispersion_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w = 0
  · subst w; simp [total, loss, ch_symm 0]
  · have eq : cf (center f) w = cf f w := by
      simp only [cf, center, mul_sub, sum_sub_distrib, ← sum_mul, ch_vanish hw, zero_mul, sub_zero]
    rw [eq]

end Mix

namespace Fabric

variable (f : Fabric D B (Lane n l)) (m : Mix n h k l)

/-- Score per base. -/
def bank (b : B) : ℕ := ∑ y, score fun i => f.w (b, m.get (y, i))

/-- Load or width stream indexed by base and role. -/
def streams (s : B × Option (Port D)) (x : Lane n l) : ℝ := f.vol (s.1, x) s.2

lemma sample_eq (z p) : sample (f.w z) p = f.vol z p := by cases p <;> rfl

variable [Fintype B]

lemma sum_bank : ((∑ b, f.bank m b : ℕ) : ℝ) = ∑ a, m.dispersion (f.streams a) := by
  rw [Fintype.sum_prod_type]
  simp only [bank, score, sample_eq]; push_cast
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

lemma loss_pack : (f.pack m.get).loss = ∑ a, m.variance (f.streams a) := by
  rw [Fintype.sum_prod_type]
  simp only [loss, err, rate_pack, vol_pack, f.rate_eq, Nat.cast_sum]
  rfl

lemma stream_energy : ∑ a, ∑ x, f.streams a x ^ 2 ≤ 2 * f.energy := by
  rw [Fintype.sum_prod_type, energy, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Fintype.sum_option, two_mul]
  apply add_le_add le_rfl
  simp only [streams, vol, sq]
  nth_rewrite 1 [load]; rw [Nat.cast_sum, sum_mul]
  exact sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast f.load_one ..) (by positivity)

/-- Pick mixer minimizing total score within short deck; this minimizes summed variance, so
meets mixing target. -/
theorem mixed_pack (he : n = h + k) (best : ∀ i, (∑ b, f.bank m b) ≤
    ∑ b, f.bank (Mix.deck he l i) b) : (f.pack m.get).Mixed := by
  rw [Mixed, loss_pack, energy_pack]
  refine (m.best_variance he f.streams ?_).trans ?_
  · intro i
    rw [← sub_nonpos]
    simp only [← sum_sub_distrib, ← Mix.diff]
    rw [sum_sub_distrib, ← sum_bank, ← sum_bank, sub_nonpos]
    exact_mod_cast best i
  · linear_combination (4 * (k + 1 : ℝ)) * f.stream_energy

end OAI.NumberTheory.HeckeWeil.Flats.Press.Fabric
