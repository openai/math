module

public import OAI.NumberTheory.EllipticRank.Star.Power.Balance
public import OAI.NumberTheory.RankCircuits.Fan.Trim

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Pump

open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S X Y : Type}

/-- Available letter (prior to requesting a restriction kernel). -/
def Letter (M : Layout S Y) (u : Y → ℤ) (L : Layout S X) (w : X → ℚ) : Prop :=
  ∃ d : ℕ, ∃ z : X → ℤ, (∀ x, w x = z x / (2:ℚ)^d) ∧
    (M.Res u L z ∨ ∃ x : X, ∀ x' ≠ x, z x' = 0)

/-- Train with available letters. -/
structure Book (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℤ) (prec : ℕ) where
  I : Type
  [fin : Fintype I]
  w : I → X → ℚ
  bits : ℕ
  train : Train bits prec t w
  valid : ∀ i, Letter M u L (w i)

attribute [instance] Book.fin

variable {L : Layout S X} {M : Layout S Y} {t : X → ℤ} {u : Y → ℤ}

section Slot

variable {I : Type}

private def alphabet (z : I → X → ℤ) (low high : X → ℤ) (d : ℕ) :
    (I ⊕ X ⊕ X) → X → ℚ :=
  fun i x => (Sum.elim (fun j => z j x)
    (Sum.elim (fun y => if x = y then low x else 0)
              (fun y => if x = y then high x else 0)) i : ℤ) / (2:ℚ)^d

private def lo (a : ℕ) : (I ⊕ X ⊕ X) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => a) (fun _ => 0))

private def hi (a : ℕ) : (I ⊕ X ⊕ X) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => a))

private theorem alphabet_valid (z : I → X → ℤ) (low high : X → ℤ) (d : ℕ)
    (hz : ∀ i, M.Res u L (z i)) (i) :
    Letter M u L (alphabet z low high d i) := by
  rcases i with i|(y|y)
  · exact ⟨d, z i, fun _ => rfl, .inl (hz i)⟩
  · exact ⟨d, fun x => if x = y then low x else 0, fun _ => rfl,
      .inr ⟨y, fun x h => ite_eq_right h⟩⟩
  · exact ⟨d, fun x => if x = y then high x else 0, fun _ => rfl,
      .inr ⟨y, fun x h => ite_eq_right h⟩⟩

variable [Fintype X] [Fintype I]
variable {d : ℕ} {z : I → X → ℤ} {low high : X → ℤ}

private theorem tally_test
    (e : ∀ x, 2 ^ d * t x = (∑ i, z i x) + high x + low x)
    (a : ℕ) (f : ℕ → ℚ) (x : X) :
    ∑ i, f (lo a i) * alphabet z low high d i x =
      f 0 * t x + (f a - f 0) * low x / 2 ^ d := by
  have g := congrArg (Int.cast (R := ℚ)) (e x)
  push_cast at g
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [alphabet, lo, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, ← Finset.sum_div,
    apply_ite Int.cast, Int.cast_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp
  rw [mul_assoc (f 0) (2 ^ d), g]
  ring

private theorem alphabet_balanced {a D m A B : ℕ}
    (e : ∀ x, 2 ^ d * t x = (∑ i, z i x) + high x + low x)
    (hc : Fintype.card I ≤ 2 ^ m)
    (hx : Fintype.card X ≤ 2 ^ a)
    (ht : ∀ x, |t x| ≤ 2 ^ a)
    (hl : ∀ x, |low x| ≤ 2 ^ D)
    (hh : ∀ x, (2:ℤ) ^ (B * a) ∣ high x)
    (hd : A*a + D ≤ d) :
    Balanced A B (m+2) d (a+2) (lo a) (hi a) (alphabet z low high d) where
  kraft := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [lo, hi, Sum.elim_inl, Sum.elim_inr, zero_add, add_zero,
      pow_zero, inv_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h₁ : (Fintype.card X : ℚ) * (2 ^ a)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast hx
    have h₂ : (Fintype.card I : ℚ) ≤ 2 ^ m := by exact_mod_cast hc
    have h₃ : (1:ℚ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    rw [pow_add _ m]
    linarith only [h₁,h₂,h₃]
  high i x := by
    rw [alphabet, div_mul_cancel₀ _ (by positivity)]
    rcases i with i|(y|y)
    · simp only [hi, Sum.elim_inl, mul_zero, pow_zero, div_one]
      exact ⟨_, rfl⟩
    · simp only [hi, Sum.elim_inr, Sum.elim_inl, mul_zero, pow_zero, div_one]
      exact ⟨_, rfl⟩
    · simp only [hi, Sum.elim_inr]
      split
      · obtain ⟨c,g⟩ := hh x
        refine ⟨c, (div_eq_iff (by positivity)).mpr ?_⟩
        rw [mul_comm]
        exact_mod_cast g
      · simpa using Whole.zero
  low x s f hf := by
    rw [tally_test e]
    have h₀ : |f 0| ≤ 2 ^ s := by simpa using hf 0
    have h₁ : |f 0 * t x| ≤ 2 ^ (s+a) := by
      rw [abs_mul, pow_add]
      exact mul_le_mul h₀ (by exact_mod_cast ht x) (abs_nonneg _) (by positivity)
    have h₂ : |f a - f 0| ≤ 2 ^ (s + A*a + 1) := by
      rw [pow_succ, mul_two]
      exact (abs_sub ..).trans (add_le_add (hf _) (h₀.trans
        (pow_le_pow_right₀ one_le_two (by omega))))
    rw [show s + (a+2) = (s+a+1)+1 by omega, pow_succ, mul_two]
    refine (abs_add_le ..).trans (add_le_add (h₁.trans
      (pow_le_pow_right₀ one_le_two (by omega))) ?_)
    rw [abs_div, abs_of_pos (show (0:ℚ) < 2 ^ d by positivity), abs_mul,
      div_le_iff₀ (by positivity)]
    refine (mul_le_mul h₂ (show |(low x : ℚ)| ≤ 2 ^ D by exact_mod_cast hl x)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)

end Slot

private theorem slot [Fintype S] [Fintype X] [Fintype Y]
    {m a A B d prec dep : ℕ}
    (P : Expansion L t M u dep) (hc : Fintype.card P.I ≤ 2 ^ m)
    (hx : Fintype.card X ≤ 2 ^ a) (hy : Fintype.card Y ≤ 2 ^ a)
    (ht : ∀ x, |t x| ≤ 2 ^ a) (hu : ∀ y, |u y| ≤ 2 ^ a)
    (hd : A*a + (a+a+m) ≤ d)
    (hA : a+2 + prec ≤ A * (m+2))
    (hB : d + prec ≤ B * (m+2))
    (hd' : d ≤ dep) (hh : B*a ≤ dep) :
    ∃ Q : Book L (fun x => (t x : ℚ)) M u prec, Q.bits = 3 * (m+2) := by
  obtain ⟨z,high,low,hz,e,hl⟩ := P.clipped hc (P.z_abs hu hy) hd' hh
  let v x := 2 ^ (d+B*a) * high x
  have hh' (x) : 2 ^ (B*a) ∣ v x :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have g (x) : (t x : ℚ) = ∑ i, alphabet z low v d i x := by
    simpa only [one_mul, sub_self, zero_mul, zero_div, add_zero] using
      (tally_test (high := v) e a (fun _ => 1) x).symm
  have hb := alphabet_balanced e hc hx ht hl hh' hd
  exact ⟨{
    I := _
    w := alphabet z low v d
    bits := _
    train := balancedTrain g hb hA hB
    valid := alphabet_valid _ _ _ _ hz
  }, rfl⟩

open Filter

theorem fit [Fintype X] (t : X → ℤ) :
    ∀ᶠ c : ℕ in atTop, ∀ n,
      Fintype.card (Fin n → X) ≤ 2 ^ (c*n) ∧ ∀ x, |tpow t n x| ≤ 2 ^ (c*n) := by
  obtain ⟨b,h⟩ := bound_exists (fun x => (t x : ℚ))
  filter_upwards [eventually_ge_atTop (Fintype.card X), eventually_ge_atTop b] with c hc hb n
  refine ⟨(card_words _ n).trans (pow_le_pow_right₀ one_le_two
    (Nat.mul_le_mul_right n hc)), fun x => ?_⟩
  rw [pow_mul]
  exact tpow_abs (fun i => (show |t i| ≤ 2 ^ b by exact_mod_cast h i).trans
    (pow_le_pow_right₀ one_le_two hb)) n x

/-- Arbitrary large slot sizes (all sufficiently large, in fact). -/
theorem punch [Fintype S] [Fintype X] [Fintype Y]
    (cmp : Comparison L (fun x => (t x : ℚ)) M (fun y => (u y : ℚ)))
    (prec rate : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∃ Q :
      Book (L.pow q) (tpow (fun x => (t x : ℚ)) q)
        (M.pow q) (tpow u q) (prec * q),
      rate * Q.bits ≤ q := by
  obtain ⟨c,ht,hu⟩ := ((fit t).and (fit u)).exists
  let r := 6 * (rate + 1)
  have hr : 0 < r := by unfold r; omega
  let A := (c+prec+2)*r
  let D := A*c + (c+c+1)
  let B := (D+prec)*r
  obtain ⟨_,h⟩ := cmp.expansion (D+B*c) hr
  filter_upwards [h, eventually_ge_atTop (2*r)] with q hq hqr
  obtain ⟨P,hc,-⟩ := hq
  rw [← cast_tpow]
  have g : q ≤ r * (q/r + 2) :=
    (Nat.lt_mul_div_succ q hr).le.trans (Nat.mul_le_mul_left _ (by omega))
  have hd : A*(c*q) + (c*q + c*q + q/r) ≤ D*q := by
    unfold D
    rw [add_mul, add_mul, add_mul, mul_assoc A, one_mul]
    gcongr
    exact Nat.div_le_self ..
  have hA : c*q+2+prec*q ≤ A * (q/r+2) := by
    unfold A
    rw [mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left _ g)
    rw [add_mul, add_mul]; omega
  have hB : D*q+prec*q ≤ B * (q/r+2) := by
    unfold B
    rw [mul_assoc, ← add_mul]
    exact Nat.mul_le_mul_left _ g
  obtain ⟨Q,he⟩ := slot P hc (ht q).1 (hu q).1 (ht q).2 (hu q).2 hd hA hB
    (by rw [add_mul D]; omega) (by rw [add_mul, mul_assoc B]; omega)
  have q₂ : 2 ≤ q/r := (Nat.le_div_iff_mul_le hr).mpr hqr
  refine ⟨Q, ?_⟩
  rw [he]
  calc
    _ ≤ (rate+1) * (3 * (2 * (q/r))) := by gcongr <;> omega
    _ = q/r * r := by unfold r; ring
    _ ≤ q := Nat.div_mul_le_self ..

end Pump
end OAI.NumberTheory.EllipticRank.Star
