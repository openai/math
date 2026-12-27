module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.L.Value
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Base-2 exponential upper and lower bounds for `grow`. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Flat.Dim.Growth.L

private noncomputable def E (x : ℚ) := (2:ℝ)^(x:ℝ)

public def Top (f : Fn) (x : Lin) : Prop :=
  ∀ᶠ n in large, (f n:ℝ) ≤ E (x n)
public def Bot (f : Fn) (x : Lin) : Prop :=
  ∀ᶠ n in large, E (x n) ≤ (f n:ℝ)

section
variable {x y : ℚ}

private lemma ep (x : ℚ) : 0 < E x := Real.rpow_pos_of_pos (by norm_num) _

private lemma emono : StrictMono E := fun _ _ h =>
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by exact_mod_cast h)

private lemma em (h : x ≤ y) : E x ≤ E y := emono.monotone h

private lemma e_add (x y : ℚ) : E (x+y) = E x * E y := by
  rw [E, E, E, Rat.cast_add, Real.rpow_add (by norm_num)]

private lemma e_zero : E 0 = 1 := by simp [E]
private lemma e_one : E 1 = 2 := by simp [E]
private lemma e_nat (n : ℕ) : E n = 2 ^ n := by simp [E]

private lemma e_mul (x : ℚ) (n : ℕ) : E (x*n) = E x ^ n := by
  simp only [E,Rat.cast_mul,Rat.cast_natCast]
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma self_lt_E (x : ℚ) : (x:ℝ) < E x := by
  rcases le_total x 0 with h | h
  · exact lt_of_le_of_lt (by exact_mod_cast h) (ep _)
  refine lt_of_lt_of_le ?_ (em (Nat.floor_le h))
  rw [e_nat]
  have g := Nat.lt_floor_add_one x
  have k : ⌊x⌋₊ + 1 ≤ 2 ^ ⌊x⌋₊ := Nat.lt_two_pow_self
  exact lt_of_lt_of_le (by exact_mod_cast g : (x:ℝ) < ⌊x⌋₊ + (1:ℝ)) (by exact_mod_cast k)

private lemma shift (x y : ℚ) : (x:ℝ) * E y < E (y+x) := by
  rw [add_comm, e_add]
  exact mul_lt_mul_of_pos_right (self_lt_E x) (ep _)

end

public section

lemma less_log (f g : Fn) (x y : Lin) (h : Top f x) (k : Bot g y) (l : Le x y) :
    Less f g := by
  filter_upwards [h,k,l.ev] with n a b c
  exact_mod_cast a.trans ((em c).trans b)

lemma strict_log (f g : Fn) (x y : Lin) (h : Top f x) (k : Bot g y) (l : Lt x y) :
    Strict f g := by
  filter_upwards [h,k,l.ev] with n a b c
  exact_mod_cast lt_of_le_of_lt a (lt_of_lt_of_le (emono c) b)

lemma strict_zero (f : Fn) (x : Lin) (h : Bot f x) :
    Strict (fun _ => 0) f := by
  filter_upwards [h] with n a
  exact_mod_cast lt_of_lt_of_le (ep _) a

lemma little_log (f g : Fn) (x y : Lin)
    (h : Top f x) (k : Bot g y) (l : Big (sub y x)) :
    Little f g := by
  intro c
  rcases le_total c 0 with hc|hc
  · filter_upwards [strict_zero _ _ k] with n a
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hc (by positivity))
      (by exact_mod_cast a)
  filter_upwards [h,k,l.unbounded c] with n a b d
  have : (c:ℝ)*f n < g n := calc
    _ ≤ (c:ℝ) * E (x n) := mul_le_mul_of_nonneg_left a (by exact_mod_cast hc)
    _ < E (x n + c) := shift ..
    _ ≤ E (y n) := em (lt_sub_iff_add_lt'.mp d).le
    _ ≤ _ := b
  exact_mod_cast this

lemma big_log (f : Fn) (x : Lin) (h : Bot f x) (k : Big x) : Big (val f) := by
  obtain ⟨r,hr,k⟩ := k
  refine ⟨_,hr,?_⟩
  filter_upwards [k,h] with n a b
  have s : (x n:ℝ) ≤ f n := (self_lt_E _).le.trans b
  exact a.trans (by exact_mod_cast s)

/-- A shift and rescaling trick to see log n is negligible. -/
lemma littleLn (f : Fn) (x : Lin) (h : Bot f x) (k : Big x) :
    Little Nat.log2 f := by
  intro c
  obtain ⟨r,hr,hx⟩ := k
  let s := r/2
  have hs : 0 < s := by unfold s; positivity
  let d := max c 0 / s
  have hd : 0 ≤ d := by unfold d; positivity
  filter_upwards [h,hx,bigLn.unbounded (d/s)] with n a b k
  let u := (n.log2:ℚ)
  have e : c ≤ d*s := by
    rw [show d = _ from (rfl : d = max c 0 / s), div_mul_cancel₀ _ hs.ne']
    exact le_max_left ..
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right e (by positivity)) ?_
  have i : (d:ℝ) * (↑(s*u):ℝ) < f n := calc
    _ ≤ (d:ℝ) * E (s*u) :=
      mul_le_mul_of_nonneg_left (self_lt_E _).le (by exact_mod_cast hd)
    _ < E (s*u+d) := shift ..
    _ ≤ E (x n) := by
      have kn : d < s*u := (div_lt_iff₀' hs).mp k
      apply em; refine le_trans ?_ b
      change s*u+d ≤ r*u
      unfold s at *; linarith
    _ ≤ _ := a
  rw [mul_assoc]
  exact_mod_cast i

-- Derive a log bound via a value bound and a comparison function a.
lemma top_linear (f : Fn) (x : Lin) (a : Fn) (y : Lin) (c : ℚ)
    (h : Upper f x) (k : Top a y)
    (l : Le x (scl c (val a))) (p : 0 ≤ c) :
    Top f (add y (con c)) := by
  filter_upwards [h,k,l.ev] with n b d e
  have he : (f n:ℝ) ≤ (c:ℝ)*a n := by
    change x n ≤ c * a n at e
    exact_mod_cast b.trans e
  exact he.trans ((mul_le_mul_of_nonneg_left d (by exact_mod_cast p)).trans (shift _ _).le)

lemma bot_linear (f : Fn) (x : Lin) (a : Fn) (y : Lin) (c : ℚ)
    (h : Lower f x) (k : Bot a y)
    (l : Le (scl c (val a)) x) (p : 0 < c) :
    Bot f (sub y (con c⁻¹)) := by
  filter_upwards [h,k,l.ev] with n b d e
  have he : (c:ℝ)*a n ≤ f n := by
    change c * a n ≤ x n at e
    exact_mod_cast e.trans b
  refine le_trans ?_ he
  rw [← inv_mul_le_iff₀ (by exact_mod_cast p : (0:ℝ) < c), ← Rat.cast_inv]
  have := shift c⁻¹ (y n - c⁻¹)
  rw [sub_add_cancel] at this
  exact this.le.trans d

lemma top_num (c k : ℕ) (h : decide (c ≤ 2^k) = true) :
    Top (fun _ => c) (con k) := by
  apply Eventually.of_forall; intro n; rw [con,e_nat]
  exact_mod_cast of_decide_eq_true h
lemma bot_num (c k : ℕ) (h : decide (2^k ≤ c) = true) :
    Bot (fun _ => c) (con k) := by
  apply Eventually.of_forall; intro n; rw [con,e_nat]
  exact_mod_cast of_decide_eq_true h

lemma top_self (f : Fn) (x : Lin) (h : Upper f x) : Top f x := by
  filter_upwards [h] with n a
  exact le_trans (by exact_mod_cast a) (self_lt_E _).le

lemma bot_zero (f : Fn) (h : Strict (fun _ => 0) f) : Bot f (con 0) := by
  filter_upwards [h] with n a
  rw [con,e_zero]
  exact_mod_cast (show 1 ≤ f n from a)

lemma topN : Top (fun n => n) (add (val Nat.log2) (con 1)) := by
  apply Eventually.of_forall; intro n
  have e := e_nat (n.log2+1)
  push_cast at e
  rw [add,val,con,e]
  exact_mod_cast (@Nat.lt_log2_self n).le

lemma botN : Bot (fun n => n) (val Nat.log2) := by
  filter_upwards [(eventually_gt_atTop 0).filter_mono large_le_atTop] with n h
  rw [val,e_nat]
  exact_mod_cast Nat.log2_self_le h.ne'

lemma top_pass (f g : Fn) (x : Lin) (fg : Less f g) (h : Top g x) : Top f x := by
  filter_upwards [fg,h] with n a b
  exact le_trans (by exact_mod_cast a) b

lemma bot_pass (f g : Fn) (x : Lin) (gf : Less g f) (h : Bot g x) : Bot f x := by
  filter_upwards [gf,h] with n a b
  exact b.trans (by exact_mod_cast a)

lemma top_add (f g : Fn) (x y z : Lin)
    (h : Top f x) (k : Top g y) (l : Le x z) (m : Le y z) :
    Top (fun n => f n + g n) (add z (con 1)) := by
  filter_upwards [h,k,l.ev,m.ev] with n a b c d
  rw [Nat.cast_add,add,con,e_add,e_one,mul_two]
  exact add_le_add (a.trans (em c)) (b.trans (em d))

lemma top_mul (f g : Fn) (x y : Lin)
    (h : Top f x) (k : Top g y) :
    Top (fun n => f n * g n) (add x y) := by
  filter_upwards [h,k] with n a b
  rw [Nat.cast_mul,add,e_add]
  exact mul_le_mul a b (by positivity) (ep _).le

lemma bot_mul (f g : Fn) (x y : Lin)
    (h : Bot f x) (k : Bot g y) :
    Bot (fun n => f n * g n) (add x y) := by
  filter_upwards [h,k] with n a b
  rw [Nat.cast_mul,add,e_add]
  exact mul_le_mul a b (ep _).le (by positivity)

private lemma e_sub (x y : ℚ) : E (x-y) * E y = E x := by
  rw [← e_add,sub_add_cancel]

lemma top_div (f g : Fn) (x y : Lin)
    (h : Top f x) (k : Bot g y) :
    Top (fun n => f n / g n) (sub x y) := by
  filter_upwards [h,k] with n a b
  rw [sub, ← mul_le_mul_iff_left₀ (ep (y n)), e_sub]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans (le_trans ?_ a)
  exact_mod_cast Nat.div_mul_le_self ..

lemma bot_div_exact (f g : Fn) (x y : Lin)
    (h : Bot f x) (k : Top g y) (d : Dvd g f) :
    Bot (fun n => f n / g n) (sub x y) := by
  filter_upwards [h,k,d] with n a b c
  rw [sub, ← mul_le_mul_iff_left₀ (ep (y n)), e_sub]
  refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity)))
  rw [← Nat.cast_mul, Nat.div_mul_cancel c]

lemma bot_div (f g : Fn) (x y : Lin)
    (h : Bot f x) (k : Top g y) (p : Strict (fun _ => 0) g) (l : Less g f) :
    Bot (fun n => f n / g n) (sub (sub x y) (con 1)) := by
  filter_upwards [h,k,p,l] with n a b c d
  rw [sub, sub, con, ← mul_le_mul_iff_left₀ (ep 1), e_sub, e_one]
  rw [← mul_le_mul_iff_left₀ (ep (y n)), e_sub]
  refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity)))
  have hd : 1 ≤ f n / g n := (Nat.le_div_iff_mul_le c).mpr (by simpa)
  exact_mod_cast (calc
    f n = f n % g n + f n / g n * g n := by rw [mul_comm, Nat.mod_add_div]
    _ ≤ f n / g n * g n + f n / g n * g n := by
      exact Nat.add_le_add_right ((Nat.mod_lt _ c).le.trans (by simpa using Nat.mul_le_mul_right _ hd)) _
    _ = f n / g n * 2 * g n := by ring)

lemma bot_sub (f g : Fn) (x y : Lin)
    (h : Bot f x) (k : Top g y)
    (l : Le (add y (con 1)) x) :
    Bot (fun n => f n - g n) (sub x (con 1)) := by
  filter_upwards [h,k,l.ev] with n a b c
  have d := em c
  rw [add,con,e_add,e_one] at d
  rw [sub,con, ← mul_le_mul_iff_left₀ (ep 1), e_sub,e_one]
  have s : (f n:ℝ) ≤ (↑(f n - g n):ℝ) + g n := by
    -- explicit Nat subtraction
    exact_mod_cast (show f n ≤ f n - g n + g n by omega)
  linarith

lemma top_pow (f : Fn) (x : Lin) (c : ℕ) (h : Top f x) :
    Top (fun n => f n ^ c) (scl c x) := by
  filter_upwards [h] with n a
  rw [scl,mul_comm,e_mul,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) a _

lemma bot_pow (f : Fn) (x : Lin) (c : ℕ) (h : Bot f x) :
    Bot (fun n => f n ^ c) (scl c x) := by
  filter_upwards [h] with n a
  rw [scl,mul_comm,e_mul,Nat.cast_pow]
  exact pow_le_pow_left₀ (ep _).le a _

-- Base with constant log bound b. x=v exponent bound
lemma top_pow_base (f g : Fn) (y : Lin) (b : ℚ) (x : Lin)
    (h : Top f y) (k : y = con b) (p : 0 ≤ b) (l : Upper g x) :
    Top (fun n => f n ^ g n) (scl b x) := by
  subst y
  filter_upwards [h,l] with n a d
  rw [Nat.cast_pow]
  rw [con] at a
  refine (pow_le_pow_left₀ (by positivity) a _).trans ?_
  rw [← e_mul]
  exact em (mul_le_mul_of_nonneg_left d p)

lemma bot_pow_base (f g : Fn) (y : Lin) (b : ℚ) (x : Lin)
    (h : Bot f y) (k : y = con b) (p : 0 ≤ b) (l : Lower g x) :
    Bot (fun n => f n ^ g n) (scl b x) := by
  subst y
  filter_upwards [h,l] with n a d
  rw [Nat.cast_pow]
  rw [con] at a
  refine le_trans ?_ (pow_le_pow_left₀ (ep _).le a _)
  rw [← e_mul]
  exact em (mul_le_mul_of_nonneg_left d p)

-- Fast path
lemma top_two (g : Fn) (x : Lin) (h : Upper g x) :
    Top (fun n => 2 ^ g n) x := by
  filter_upwards [h] with n a
  have := em a; rw [e_nat] at this; simpa using this

lemma bot_two (g : Fn) (x : Lin) (h : Lower g x) :
    Bot (fun n => 2 ^ g n) x := by
  filter_upwards [h] with n a
  have := em a; rw [e_nat] at this; simpa using this

lemma upper_log (f : Fn) (x y : Lin)
    (h : Top f x) (l : Le x y) (p : NN y) :
    Upper (fun n => (f n).log2) y := by
  filter_upwards [h,l.ev,p] with n a b c
  by_cases e : f n = 0
  · simpa [e] using c
  apply le_trans _ b
  apply emono.le_iff_le.mp
  rw [e_nat]
  exact le_trans (by exact_mod_cast Nat.log2_self_le e) a

lemma lower_log (f : Fn) (x : Lin) (h : Bot f x) :
    Lower (fun n => (f n).log2) (sub x (con 1)) := by
  filter_upwards [h] with n a
  rw [sub,con,sub_le_iff_le_add, ← Nat.cast_add_one]
  apply emono.le_iff_le.mp
  rw [e_nat]
  exact le_trans a (by exact_mod_cast (@Nat.lt_log2_self (f n)).le)

lemma lower_log_exact (f : Fn) (x : Lin) (h : Bot f x) (d : Dyad f) :
    Lower (fun n => (f n).log2) x := by
  filter_upwards [h,d] with n a b
  obtain ⟨k,e⟩ := b
  rw [e] at a ⊢
  rw [Nat.log2_two_pow]
  apply emono.le_iff_le.mp
  rw [e_nat]
  simpa using a

lemma top_max (f g : Fn) (x y z : Lin)
    (h : Top f x) (k : Top g y) (l : Le x z) (m : Le y z) :
    Top (fun n => max (f n) (g n)) z := by
  filter_upwards [h,k,l.ev,m.ev] with n a b c d
  rw [Nat.cast_max]
  exact max_le (a.trans (em c)) (b.trans (em d))

lemma bot_min (f g : Fn) (x y z : Lin)
    (h : Bot f x) (k : Bot g y) (l : Le z x) (m : Le z y) :
    Bot (fun n => min (f n) (g n)) z := by
  filter_upwards [h,k,l.ev,m.ev] with n a b c d
  rw [Nat.cast_min]
  exact le_min ((em c).trans a) ((em d).trans b)

lemma max_left (f g : Fn) : Less f (fun n => max (f n) (g n)) :=
  Eventually.of_forall fun _ => le_max_left ..
lemma max_right (f g : Fn) : Less g (fun n => max (f n) (g n)) :=
  Eventually.of_forall fun _ => le_max_right ..
lemma min_left (f g : Fn) : Less (fun n => min (f n) (g n)) f :=
  Eventually.of_forall fun _ => min_le_left ..
lemma min_right (f g : Fn) : Less (fun n => min (f n) (g n)) g :=
  Eventually.of_forall fun _ => min_le_right ..
lemma add_left (f g : Fn) : Less f (fun n => f n + g n) :=
  Eventually.of_forall fun _ => Nat.le_add_right ..
lemma add_right (f g : Fn) : Less g (fun n => f n + g n) :=
  Eventually.of_forall fun _ => Nat.le_add_left ..

lemma sub_left (f g : Fn) : Less (fun n => f n - g n) f :=
  Eventually.of_forall fun _ => Nat.sub_le ..
lemma div_left (f g : Fn) : Less (fun n => f n / g n) f :=
  Eventually.of_forall fun _ => Nat.div_le_self ..

end
end BSD.Flat.Dim.Growth.L

end OAI.NumberTheory.BirchSwinnertonDyer
