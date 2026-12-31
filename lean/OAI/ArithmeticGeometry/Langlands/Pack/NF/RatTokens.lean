module

public import OAI.ArithmeticGeometry.Langlands.Pack.Locale
public import OAI.ArithmeticGeometry.Langlands.Pack.Height

/-!
# Rational denominator tokens

We keep track of finite poles at each coordinate directly, avoiding
any need for primes of number fields. This file includes a local
unit criterion for use in recognizing shifts via phases.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.NF

open Real Finset

abbrev Bill := Tokens Nat.Primes

def tariff : Tariff Nat.Primes where
  rate := stamp
  floor := stamp_half

def pay (d : Bill) : ℕ := coin (fun p ↦ p.val) d

def due (q : ℚ) : Bill :=
  q.den.factorization.subtypeDomain Nat.Prime

theorem pay_pos (d : Bill) : 0 < pay d :=
  prod_pos (fun p _ ↦ pow_pos p.prop.pos _)

@[simp] theorem pay_single (p : Nat.Primes) (e : ℕ) :
    pay (Finsupp.single p e) = p.val^e :=
  coin_single ..

theorem pay_add (d e : Bill) : pay (d+e) = pay d * pay e :=
  coin_add ..

theorem pay_dvd {d e : Bill} (h : d ≤ e) : pay d ∣ pay e :=
  coin_dvd _ h

set_option backward.isDefEq.respectTransparency.types false in
theorem log_pay (d : Bill) : log (pay d) = tariff.cost d := by
  rw [pay, coin, Finsupp.prod, Nat.cast_prod, log_prod, tariff.cost_eq]
  · simp only [Nat.cast_pow, log_pow, tariff]
    rfl
  · intro p _; have := p.prop.pos; positivity

theorem exp_cost (d : Bill) : exp (tariff.cost d) = pay d := by
  rw [← log_pay, exp_log]
  exact_mod_cast pay_pos d

theorem pay_due (q : ℚ) : pay (due q) = q.den := by
  apply Eq.trans _ (Nat.prod_factorization_pow_eq_self q.den_pos.ne')
  unfold pay coin Finsupp.prod
  apply prod_bij (fun (p : Nat.Primes) _ ↦ p.val)
  · intro p hp
    rw [Finsupp.mem_support_iff] at hp ⊢
    exact hp
  · intro p _ x _; exact fun h ↦ Subtype.ext h
  · intro p hp
    have g := hp
    rw [Nat.support_factorization] at g
    refine ⟨⟨p,Nat.prime_of_mem_primeFactors g⟩,?_,rfl⟩
    erw [Finsupp.mem_support_iff] at hp ⊢
    exact hp
  · intro _ _; rfl

theorem cost_due (q : ℚ) : tariff.cost (due q) ≤ ht q := by
  rw [← exp_le_exp, exp_cost, pay_due]; exact ht.den q

theorem due_divides {q : ℚ} {d : Bill} (h : due q ≤ d) : q.den ∣ pay d := by
  rw [← pay_due]; exact pay_dvd h

theorem due_clear {q : ℚ} {d : Bill} (h : due q ≤ d) :
    ∃ z : ℤ, pay d * q = z := by
  obtain ⟨z,e,-⟩ := ht.lift (due_divides h)
  exact ⟨z,e⟩

theorem due_localize {q : ℚ} {d u a : Bill} (hu : due q ≤ u)
    (ha : ∀ x ∈ d.support, due q x ≤ a x) :
    ∃ z : ℤ, pay a * ((pay (outside d u) : ℚ) * q) = z := by
  obtain ⟨z,e⟩ := due_clear (localize_tokens hu ha)
  rw [pay_add,Nat.cast_mul] at e
  exact ⟨z,by rw [← mul_assoc,mul_comm _ (Nat.cast _),e]⟩

theorem due_away {q : ℚ} {d u : Bill} (hu : due q ≤ u)
    (h : Disjoint d.support (due q).support) :
    ∃ z : ℤ, (pay (outside d u) : ℚ) * q = z :=
  due_clear (localize_zero hu h)

theorem pay_coprime {d e : Bill} (h : Disjoint d.support e.support) :
    IsCoprime (pay d : ℤ) (pay e : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast]
  apply Nat.coprime_iff_isRelPrime.mpr
  apply coin_rel _ _ h
  intro x y ne
  exact Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes x.prop y.prop).mpr (fun e ↦ ne (Subtype.ext e)))

theorem num_coprime (q : ℚ) : IsCoprime q.num (q.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd, Nat.Coprime] using q.reduced

/-- At the packet letters, the localized coordinate has exactly the
packet as denominator. Thus multiplying by the packet yields an
integer unit mod the packet. -/
theorem due_unit {q : ℚ} {d u : Bill} (hu : due q ≤ u) (h : Packet d (due q)) :
    ∃ z : ℤ, pay d * ((pay (outside d u) : ℚ) * q) = z ∧ IsCoprime z (pay d : ℤ) := by
  obtain ⟨k,hk⟩ := pay_dvd (outside_mono d hu)
  have de : pay d * pay (outside d (due q)) = q.den := by
    rw [← pay_add, outside_add h, pay_due]
  refine ⟨q.num * k, ?_, ?_⟩
  · rw [hk]
    push_cast
    rw [← q.den_mul_eq_num, ← de, Nat.cast_mul]
    ring
  · have cp := pay_coprime (outside_disjoint d u).symm
    have cn := num_coprime q
    rw [hk,Nat.cast_mul] at cp
    rw [← de,Nat.cast_mul] at cn
    exact cn.of_mul_right_left.mul_left cp.of_mul_left_right

variable {E : Type} [Field E] [NumberField E]

theorem coord_cost (x : E) (i : Axis E) :
    tariff.cost (due (coord x i)) ≤ htE x :=
  (cost_due _).trans (le_htE ..)

theorem integral_paid {x : E} {d : Bill} (h : ∀ i, due (coord x i) ≤ d) :
    IsIntegral ℤ (pay d * x) :=
  (clear_iff _).mpr fun i ↦ due_divides (h i)

theorem fits_paid {x : E} {d : Bill} (h : ∀ i, due (coord x i) ≤ d) :
    Fits (pay d * x) (htE x + tariff.cost d) :=
  Fits.cleared (wide_htE _) (integral_paid h) (exp_cost d).ge

end OAI.ArithmeticGeometry.Langlands.Pack.NF
