module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Move.Car
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Move.Seats

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
open BSD.Common

namespace Move
open Filter
open scoped Topology
open Real (exp)
set_option autoImplicit false
set_option maxHeartbeats 40000
variable {K : Climate} {M : Dyad} {N k S : ℕ} {b c : ℝ}

def η (N : ℕ) := ((N:ℝ)^6)⁻¹
def pinch (N : ℕ) := exp (-((N:ℝ)^24))
def test (N : ℕ) := (depth N : ℝ) * (1 + η N)

/-- A muted loss factor; up to eight losses still leave rate ≤ 1. -/
def loss₁ (k : ℕ) := exp ((k:ℝ) / 8)

theorem pinch_pos : 0 < pinch N := Real.exp_pos _

theorem pinch_le : pinch N ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem loss_pos : 0 < loss₁ k := Real.exp_pos _

theorem loss_one : 1 ≤ loss₁ k := Real.one_le_exp (by positivity)

theorem loss_le {n : ℕ} (h : n ≤ 8) : loss₁ k ^ n ≤ exp k := by
  calc
    _ ≤ loss₁ k ^ 8 := pow_le_pow_right₀ loss_one h
    _ = _ := by rw [loss₁, ← Real.exp_nat_mul]; congr 1; push_cast; ring

def miss (b : ℝ) := scale * (b + (1 + scale))

/-- Uniform size thresholds, only depending on fixed constants. -/
structure Large (K : Climate) (b c : ℝ) (N : ℕ) : Prop where
  big : 100 ≤ N
  weather : 100 * K.C ≤ N
  lens : 100 * b^4 ≤ N
  echo : 100 * c ≤ N
  error : 100 * miss b ≤ N

theorem large (K : Climate) (b c : ℝ) : ∀ᶠ N in atTop, Large K b c N := by
  have e (D : ℝ) : ∀ᶠ N : ℕ in atTop, 100 * D ≤ N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 100, e K.C, e (b^4), e c, e (miss b)]
    with _ h hc hb hc' hm
  exact ⟨h, hc, hb, hc', hm⟩

theorem depth_pos (h : 100 ≤ N) : 0 < depth N := by
  have : 0 < N := by omega
  unfold depth
  positivity

/-- Split power S exactly; all depth products we use are integral as well. -/
structure Split (N k S : ℕ) where
  big : 100 ≤ N
  pos : 0 < S
  t : ℕ
  size : S = N^6 * t
  width : k * (depth N : ℝ) = 2 * S

theorem split (h : 100 ≤ N) (g : Pipe M) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Split N n.factorial (g.S (depth N) n.factorial)) := by
  have : 0 < N := by omega
  have h₀ := depth_pos h
  filter_upwards [g.eventual_dvd h₀ (N^6) (by positivity), g.eventual_S h₀,
    (g.tendsto_S h₀).eventually (eventually_gt_atTop 0)] with n hdiv hS hpos
  obtain ⟨t, ht⟩ := hdiv
  exact ⟨h, hpos, t, ht, hS.symm⟩

namespace Split

variable (s : Split N k S)

def p (_s : Split N k S) := N^6 - 1
def a := s.p * s.t
def ℓ := S + 5 * s.t
def J := 2 * s.ℓ

include s

theorem n1 : 1 ≤ (N:ℝ) := by
  have := s.big
  exact_mod_cast (show 1 ≤ N by omega)

theorem n0 : 0 < (N:ℝ) := zero_lt_one.trans_le s.n1

theorem length : (k:ℝ) = 2 * S * (N:ℝ)^5 := by
  have h := s.width
  unfold depth at h
  push_cast at h
  rw [mul_one_div, div_eq_iff (pow_pos s.n0 5).ne'] at h
  exact h

theorem n6 : 6 ≤ N^6 :=
  (show 6 ≤ 100^6 by norm_num).trans (Nat.pow_le_pow_left s.big 6)

theorem sum : s.a + s.t = S := by
  have hp : s.p + 1 = N^6 := Nat.succ_pred_eq_of_pos ((by decide : 0 < 6).trans_le s.n6)
  rw [a, ← add_one_mul, hp, ← s.size]

theorem a_pos : 0 < s.a := by
  apply mul_pos
  · have := s.n6
    unfold p
    omega
  · exact Nat.pos_of_ne_zero fun e => s.pos.ne' (s.size.trans (by rw [e, mul_zero]))

theorem ℓ_le (M : Dyad) : s.ℓ ≤ M.m^2 * s.a := by
  have ht : 6*s.t ≤ S := (Nat.mul_le_mul_right _ s.n6).trans s.size.ge
  have hm : 3 ≤ M.m^2 := (show 3 ≤ 16^2 by decide).trans (Nat.pow_le_pow_left M.m_ge _)
  apply le_trans _ (Nat.mul_le_mul_right _ hm)
  have := s.sum
  unfold ℓ
  omega

theorem t_eq : η N * S = s.t := by
  conv_lhs => rw [η, s.size, Nat.cast_mul, Nat.cast_pow, inv_mul_cancel_left₀ (pow_pos s.n0 6).ne']

theorem test_le : test N ≤ 3 * (depth N : ℝ) := by
  have h : η N ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ s.n1)
  rw [test, mul_comm]
  have := depth_pos s.big
  gcongr
  linarith

theorem floor : ⌊k * test N⌋₊ = 2 * (S + s.t) := by
  rw [test, ← mul_assoc, s.width]
  have e : 2 * (S:ℝ) * (1 + η N) = ((2 * (S + s.t) : ℕ):ℝ) := by
    push_cast
    rw [← s.t_eq]
    ring
  rw [e, Nat.floor_natCast]

private theorem pay (x A : ℝ) (hA : 100 * A ≤ N) (hx : 0 ≤ x)
    (hx' : x ≤ 4 * S * (N:ℝ)^4) :
    exp (A * x) ≤ loss₁ k := by
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (N:ℝ)/16 * (4 * S * (N:ℝ)^4) := by
      gcongr; linarith [s.n1]
    _ = _ := by rw [s.length]; ring

private theorem four : 4 * (S:ℝ) ≤ 4 * S * (N:ℝ)^4 :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ s.n1)

theorem expS : exp S ≤ loss₁ k := by
  rw [← one_mul (S:ℝ)]
  exact s.pay _ 1 (by rw [mul_one]; exact_mod_cast s.big) (by positivity)
    (le_trans (by linarith) s.four)

theorem car_fee (h : 100 * K.C ≤ N) (r : Car K M S s.a s.t s.p)
    (x : ℂ) (hx : ‖x‖ ≤ 1 / N) :
    exp (r.toll x) ≤ loss₁ k ∧ exp (K.C * s.a + r.toll x) ≤ loss₁ k := by
  refine and_iff_right_of_imp (fun h' => le_trans (Real.exp_le_exp.mpr
    (le_add_of_nonneg_left (mul_nonneg K.C0 (by positivity)))) h') |>.mpr ?_
  rw [Car.toll, ← mul_add, ← add_assoc, ← Nat.cast_add, r.sum]
  apply s.pay _ _ h (by positivity)
  have hn := s.n0
  have hp : (s.p:ℝ) ≤ (N:ℝ)^6 := by exact_mod_cast Nat.sub_le (N^6) 1
  have hv : s.p * (S:ℝ) * ‖x‖^2 ≤ S * (N:ℝ)^4 := by
    calc
      _ ≤ (N:ℝ)^6 * S * (1/(N:ℝ))^2 := by gcongr
      _ = _ := by field_simp
  linarith [s.four]

theorem decay_fee (h : 100 * K.C ≤ N) :
    exp (2 * K.C * S) ≤ loss₁ k := by
  rw [mul_assoc, mul_left_comm]
  exact s.pay _ _ h (by positivity) (by linarith [s.four])

theorem echo_fee (h : 100 * c ≤ N) :
    exp (k * (depth N : ℝ) * c) ≤ loss₁ k := by
  rw [s.width, mul_comm]
  exact s.pay _ _ h (by positivity) (by linarith [s.four])

private theorem pay_pow (n : ℕ) (hn : n ≤ 4 * S) (A : ℝ) (hA : 0 ≤ A)
    (h : 100 * A ≤ N) : A ^ n ≤ loss₁ k := by
  calc
    _ ≤ exp A ^ n := by gcongr; linarith [Real.add_one_le_exp A]
    _ = exp (A*n) := by rw [← Real.exp_nat_mul, mul_comm]
    _ ≤ _ := s.pay _ _ h (by positivity) (le_trans (by exact_mod_cast hn) s.four)

theorem lens_fee (h : 100 * b^4 ≤ N) : (b^4)^S ≤ loss₁ k :=
  s.pay_pow _ (by omega) _ (by positivity) h

theorem miss_fee (hb : 0 ≤ b) (h : 100 * miss b ≤ N) :
    miss b ^ s.J ≤ loss₁ k := by
  have := scale_pos
  refine s.pay_pow _ ?_ _ (by unfold miss; positivity) h
  have ht : 6*s.t ≤ S := (Nat.mul_le_mul_right _ s.n6).trans s.size.ge
  unfold J ℓ
  omega

/-- Echo recovers at the test depth; input order leaves a deep reserve.
This absorbs all costs and still beats rate `-100 * N^12`. -/
theorem suppressed :
    loss₁ k ^ 5 * pinch N ^ s.J / pinch N ^ ⌊k * test N⌋₊ ≤
      exp (k * (-(100 * (N:ℝ)^12))) := by
  have e : s.J = 8 * s.t + ⌊k * test N⌋₊ := by rw [s.floor, J, ℓ]; ring
  have := pinch_pos (N := N)
  rw [e, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (loss_le (by decide))
    (by positivity)) ?_
  have h₁ : (pinch N) ^ (8 * s.t) = exp (-(k * (4*N*N^12:ℝ))) := by
    rw [pinch, ← Real.exp_nat_mul, s.length]
    conv_rhs => rw [s.size]
    push_cast
    congr 1
    ring
  have hn : 100 ≤ (N:ℝ) := by exact_mod_cast s.big
  have hp : 1 ≤ (N:ℝ)^12 := one_le_pow₀ s.n1
  rw [h₁, ← Real.exp_add, Real.exp_le_exp, ← sub_eq_add_neg, ← mul_one_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ (N:ℝ)^12 from by positivity)]

theorem seats_fee {W : Set (Cell M.m)}
    (h : 8 * M.m^2 ≤ S) (A : Seats M s.a s.J W) :
    A.dim ≤ loss₁ k := by
  have ha : s.a ≤ S := by have := s.sum; omega
  calc
    (A.dim : ℝ) ≤ 2 * ((M.m:ℝ)^2 * S) := by
      exact_mod_cast A.small.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
    _ ≤ (S/2:ℝ) ^ 2 := by
      have h1 : 8 * (M.m:ℝ)^2 ≤ S := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) S)]
    _ ≤ exp (S/2) ^ 2 := by gcongr; linarith [Real.add_one_le_exp (S/2:ℝ)]
    _ = exp S := by rw [sq, ← Real.exp_add, add_halves]
    _ ≤ _ := s.expS

theorem many {W : Set (Cell M.m)}
    (A : Seats M s.a s.J W) (B : Seats M s.a s.J Wᶜ) :
    (1 - 7 * η N) * ((2 * (M.m^2 * S) : ℕ):ℝ) ≤ A.dim + (B.dim:ℝ) := by
  classical
  have hw : Nat.card W + Nat.card ↥(Wᶜ) = M.m^2 := by
    rw [← card_cell, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl W)
  have h : 2 * (2 * (M.m^2 * s.a)) ≤ A.dim + B.dim + M.m^2 * s.J := by
    calc
      _ ≤ (A.dim + Nat.card W*s.J) + (B.dim + Nat.card ↥(Wᶜ)*s.J) :=
        (two_mul _).trans_le (add_le_add A.large B.large)
      _ = _ := by rw [add_add_add_comm, ← add_mul, hw]
  have h' : 2 * (2 * ((M.m:ℝ)^2 * s.a)) ≤ (A.dim:ℝ) + B.dim + M.m^2 * (2*(S+5*s.t)) :=
    by exact_mod_cast h
  have ha : (s.a:ℝ) + s.t = S := by exact_mod_cast s.sum
  have ha' := congrArg ((M.m:ℝ)^2 * ·) ha
  have ht := congrArg ((M.m:ℝ)^2 * ·) s.t_eq
  push_cast
  linarith

end Split
end Move
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
