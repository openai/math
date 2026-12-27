module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Direct (value) estimates for `grow`. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Flat.Dim.Growth
namespace L

@[expose] public section

def Upper (f : Fn) (x : Lin) := ∀ᶠ n in large, (f n:ℚ) ≤ x n
def Lower (f : Fn) (x : Lin) := ∀ᶠ n in large, x n ≤ (f n:ℚ)

def Less (f g : Fn) := ∀ᶠ n in large, f n ≤ g n
def Strict (f g : Fn) := ∀ᶠ n in large, f n < g n

def Dyad (f : Fn) := ∀ᶠ n in large, ∃ k : ℕ, f n = 2^k
def Dvd (f g : Fn) := ∀ᶠ n in large, f n ∣ g n

end

public section

lemma upper_val (f : Fn) : Upper f (val f) := Eventually.of_forall fun _ => le_rfl
lemma lower_val (f : Fn) : Lower f (val f) := Eventually.of_forall fun _ => le_rfl

lemma upper_con (c : ℕ) : Upper (fun _ => c) (con c) := upper_val _
lemma lower_con (c : ℕ) : Lower (fun _ => c) (con c) := lower_val _

lemma lower_zero (f : Fn) : Lower f (con 0) := Eventually.of_forall fun _ => Nat.cast_nonneg _

lemma less_val (f g : Fn) (x y : Lin) (h : Upper f x) (k : Lower g y) (l : Le x y) :
    Less f g := by
  filter_upwards [h,k,l.ev] with n a b c
  exact_mod_cast a.trans (c.trans b)

lemma strict_val (f g : Fn) (x y : Lin) (h : Upper f x) (k : Lower g y) (l : Lt x y) :
    Strict f g := by
  filter_upwards [h,k,l.ev] with n a b c
  exact_mod_cast lt_of_le_of_lt a (lt_of_lt_of_le c b)

lemma both (f g : Fn) (h : Less f g) (k : Less g f) : ∀ᶠ n in large, f n = g n := by
  filter_upwards [h,k] with _ a b
  exact le_antisymm a b

lemma less_refl (f : Fn) : Less f f := Eventually.of_forall fun _ => le_rfl

lemma less_trans (f g a : Fn) (h : Less f g) (k : Less g a) : Less f a := by
  filter_upwards [h,k] with _ h k
  exact h.trans k

lemma dvd_dyad (f g : Fn) (h : Dyad f) (k : Dyad g) (l : Less f g) : Dvd f g := by
  filter_upwards [h,k,l] with n a b c
  obtain ⟨i,A⟩ := a
  obtain ⟨j,B⟩ := b
  rw [A,B] at c ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c)

lemma dyad_num (c k : ℕ) (h : decide (c = 2^k) = true) : Dyad (fun _ => c) :=
  Eventually.of_forall fun _ => ⟨_,of_decide_eq_true h⟩

lemma dyad_two_pow (f : Fn) : Dyad (fun n => 2^f n) :=
  Eventually.of_forall fun _ => ⟨_,rfl⟩

lemma dyad_pow (f g : Fn) (h : Dyad f) : Dyad (fun n => f n ^ g n) := by
  filter_upwards [h] with n a
  obtain ⟨i,A⟩ := a
  rw [A]; exact ⟨_,(pow_mul ..).symm⟩

lemma dyad_mul (f g : Fn) (h : Dyad f) (k : Dyad g) :
    Dyad (fun n => f n * g n) := by
  filter_upwards [h,k] with n a b
  obtain ⟨i,A⟩ := a
  obtain ⟨j,B⟩ := b
  rw [A,B]; exact ⟨_,(pow_add ..).symm⟩

lemma dyad_div (f g : Fn) (h : Dyad f) (k : Dyad g) (l : Less g f) :
    Dyad (fun n => f n / g n) := by
  filter_upwards [h,k,l] with n a b c
  obtain ⟨i,A⟩ := a
  obtain ⟨j,B⟩ := b
  rw [A,B] at c ⊢
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c)
  exact ⟨p, by rw [pow_add, Nat.mul_div_cancel_left _ (by positivity)]⟩

lemma upper_pass (f g : Fn) (x : Lin) (fg : Less f g) (h : Upper g x) : Upper f x := by
  filter_upwards [fg,h] with n a b
  exact le_trans (by exact_mod_cast a) b

lemma lower_pass (f g : Fn) (x : Lin) (gf : Less g f) (h : Lower g x) : Lower f x := by
  filter_upwards [gf,h] with n a b
  exact b.trans (by exact_mod_cast a)

lemma upper_add (f g : Fn) (x y : Lin) (h : Upper f x) (k : Upper g y) :
    Upper (fun n => f n + g n) (add x y) := by
  filter_upwards [h,k] with n a b
  rw [Nat.cast_add]; exact add_le_add a b

lemma lower_add (f g : Fn) (x y : Lin) (h : Lower f x) (k : Lower g y) :
    Lower (fun n => f n + g n) (add x y) := by
  filter_upwards [h,k] with n a b
  rw [Nat.cast_add]; exact add_le_add a b

lemma upper_sub (f g : Fn) (x y : Lin) (h : Upper f x) (k : Lower g y) (l : Less g f) :
    Upper (fun n => f n - g n) (sub x y) := by
  filter_upwards [h,k,l] with n a b c
  rw [Nat.cast_sub c]; exact sub_le_sub a b

lemma lower_sub (f g : Fn) (x y : Lin) (h : Lower f x) (k : Upper g y) :
    Lower (fun n => f n - g n) (sub x y) := by
  filter_upwards [h,k] with n a b
  refine (sub_le_sub a b).trans ?_
  rw [sub_le_iff_le_add]
  exact_mod_cast (show f n ≤ f n - g n + g n by omega)

lemma upper_cancel (f g : Fn) (l : Less f g) :
    Upper (fun n => f n - g n) (con 0) := by
  filter_upwards [l] with n a
  simp [Nat.sub_eq_zero_of_le a, con]

lemma upper_mul_left (c : ℕ) (f : Fn) (x : Lin) (h : Upper f x) :
    Upper (fun n => c * f n) (scl c x) := by
  filter_upwards [h] with n a
  rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left a (by positivity)

lemma upper_mul_right (c : ℕ) (f : Fn) (x : Lin) (h : Upper f x) :
    Upper (fun n => f n * c) (scl c x) := by
  simpa only [mul_comm c] using upper_mul_left c f x h

lemma lower_mul_left (c : ℕ) (f : Fn) (x : Lin) (h : Lower f x) :
    Lower (fun n => c * f n) (scl c x) := by
  filter_upwards [h] with n a
  rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left a (by positivity)

lemma lower_mul_right (c : ℕ) (f : Fn) (x : Lin) (h : Lower f x) :
    Lower (fun n => f n * c) (scl c x) := by
  simpa only [mul_comm c] using lower_mul_left c f x h

lemma upper_div (f : Fn) (c : ℕ) (x : Lin) (h : Upper f x) :
    Upper (fun n => f n / c) (scl (c:ℚ)⁻¹ x) := by
  rcases c.eq_zero_or_pos with e|p
  · subst c; exact Eventually.of_forall fun _ => by simp [scl]
  filter_upwards [h] with n a
  rw [scl, le_inv_mul_iff₀ (by positivity)]
  exact le_trans (by exact_mod_cast Nat.mul_div_le ..) a

lemma lower_div (f : Fn) (c : ℕ) (x : Lin) (h : Lower f x) :
    Lower (fun n => f n / c) (sub (scl (c:ℚ)⁻¹ x) (con 1)) := by
  rcases c.eq_zero_or_pos with e|p
  · subst c; exact Eventually.of_forall fun _ => by simp [sub,scl,con]
  filter_upwards [h] with n a
  rw [sub, scl, con, sub_le_iff_le_add, inv_mul_le_iff₀ (by positivity)]
  refine a.trans ?_
  exact_mod_cast (show f n ≤ c * (f n / c + 1) by
    rw [mul_add, mul_one]
    have := Nat.mod_lt (f n) p
    have := Nat.mod_add_div (f n) c
    omega)

lemma lower_div_exact (f : Fn) (c : ℕ) (x : Lin) (h : Lower f x)
    (d : Dvd (fun _ => c) f) :
    Lower (fun n => f n / c) (scl (c:ℚ)⁻¹ x) := by
  rcases c.eq_zero_or_pos with e|p
  · subst c; exact Eventually.of_forall fun _ => by simp [scl]
  filter_upwards [h,d] with n a d
  rw [scl, inv_mul_le_iff₀ (by positivity), ← Nat.cast_mul, Nat.mul_div_cancel' d]
  exact a

-- logS value expansion
@[expose] def expansion (a : ℤ) (b c d : ℚ) :=
  add (add (add (scl (a:ℚ) (val (fun n => 2^n)))
      (scl b (val (fun n => n^4)))) (scl c (val (fun n => n^2))))
    (scl d (val (fun n => n)))

private lemma logS_floor (a : ℤ) (b c d : ℚ) (n : ℕ) :
    logS n a b c d = ⌊expansion a b c d n⌋₊ := by
  simp [logS_def, expansion, add, scl, val]

private lemma int_multiple (r : ℚ) {n : ℕ} (h : r.den ∣ n) :
    ∃ z : ℤ, r*n = z := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨r.num*k,?_⟩
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

private lemma expansion_int (a : ℤ) (b c d : ℚ) :
    ∀ᶠ n in large, ∃ z : ℤ, expansion a b c d n = z := by
  filter_upwards [large_dvd b.den_pos, large_dvd c.den_pos, large_dvd d.den_pos]
    with n hb hc hd
  obtain ⟨u,hu⟩ := int_multiple b (n := n^4) (hb.trans (dvd_pow_self n (by decide)))
  obtain ⟨v,hv⟩ := int_multiple c (n := n^2) (hc.trans (dvd_pow_self n (by decide)))
  obtain ⟨w,hw⟩ := int_multiple d hd
  refine ⟨a*↑((2:ℕ)^n)+u+v+w, ?_⟩
  simp only [expansion,add,scl,val,hu,hv,hw]
  push_cast
  rfl

lemma upper_s (a : ℤ) (b c d : ℚ) (x : Lin) (hx : NN x)
    (h : Le (expansion a b c d) x) :
    Upper (fun n => logS n a b c d) x := by
  filter_upwards [hx,h.ev] with n hn g
  rw [logS_floor]
  exact (Nat.cast_le.mpr (Nat.floor_mono g)).trans (Nat.floor_le hn)

lemma lower_s (a : ℤ) (b c d : ℚ) :
    Lower (fun n => logS n a b c d) (expansion a b c d) := by
  filter_upwards [expansion_int a b c d] with n h
  obtain ⟨z,e⟩ := h
  rw [logS_floor,e]
  rcases le_total z 0 with h | h
  · exact le_trans (by exact_mod_cast h : (z:ℚ) ≤ 0) (by positivity)
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, z = m := ⟨z.toNat,(Int.toNat_of_nonneg h).symm⟩
  simp

lemma le_refl_lin (x : Lin) : Le x x :=
  Eventually.of_forall fun _ => sub_nonneg.mpr le_rfl

end
end L
end BSD.Flat.Dim.Growth

end OAI.NumberTheory.BirchSwinnertonDyer
