module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage.Coins

/-!
# Purchasing packets

Each contribution to the charge is paid by the leading rate,
a small rate correction for grid spacing, and a coin.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage

open Real (exp log)

variable (p : Stage)

def α (j) := alpha p.J j

def K := p.d * log p.N - p.q * p.ℓ

def bill (i : ℕ) (Y : Report) :=
  Y.height + p.R * (p.I * p.q * p.z (i+1)) * (p.K - Y.entropy)

def desired (j i) :=
  p.S.pack (p.z i) (p.z (i+1)) p.q
    (p.α j * p.a / p.z (i+1)) (p.α j * p.b / p.z i) p.N

def booked := (p.g + (exp p.δ - 1)) * log p.N

theorem booked_nonneg : 0 ≤ p.booked :=
  mul_nonneg (add_nonneg p.g0.le (sub_nonneg.mpr (Real.one_le_exp p.δ0.le))) p.W0

theorem α0 (j) : 0 < p.α j := alpha_pos ..

theorem α_sq_le {j} (hj : j < p.J) : p.α j ^ 2 ≤ 4 :=
  (pow_le_pow_left₀ (p.α0 _).le (alpha_lt_two hj).le 2).trans (by norm_num)

private def cell (base i : ℕ) := p.room base (Nat.lt_succ_self (base+i))


private theorem endpoints (base j i) (hi : i < p.J) :
    let x := p.start (p.offset j i)
    (p.cell base i).freq p.q x = p.α j * p.a / p.z (base+i+1) ∧
    (p.cell base i).freq p.q (x+p.t) = p.α j * p.b / p.z (base+i) := by
  intro x
  have he : x = p.δ*j - p.δ*(i+1) := by
    dsimp [x, start, offset]
    rw [Nat.cast_add, Nat.cast_sub hi, Nat.cast_succ]
    ring
  have := p.q0
  have := p.ha
  have := p.hb
  have := p.M0
  have fac : p.q * (p.cell base i).u = p.a / p.z base := by
    change (_:ℝ) * (p.a / p.q / p.z base) = _
    field_simp
  rw [Room.freq, Room.freq, fac, α, p.alpha_eq, p.z_eq base]
  constructor
  · rw [he, p.z_eq, Nat.add_assoc, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      mul_add p.δ (base:ℝ), Real.exp_add, Real.exp_sub]
    field_simp
  · rw [show x+p.t = p.δ*j - p.δ*i + p.ℓ by rw [he, t]; ring, p.z_eq, Nat.cast_add,
      mul_add, Real.exp_add, Real.exp_sub, Real.exp_add, p.len, Real.exp_log (by positivity)]
    field_simp


private theorem leading (base j i) (hi : i < p.J) :
    let x := p.start (p.offset j i)
    p.α j * p.z base * ((p.cell base i).p x (x+p.t) * ((p.cell base i).d * log p.N)) =
      p.booked * p.z (base+i) := by
  intro x
  have := p.α0 j
  have := p.q0
  have := p.ha
  have := p.hb
  have := p.z0 base
  have := p.z0 (base+i)
  obtain ⟨a, b⟩ := p.endpoints base j i hi
  rw [← mul_assoc ((p.cell base i).p ..), ← (p.cell base i).diff_freq p.hq, a, b,
    p.z_step, booked, g, show (p.cell base i).u = p.a / p.q / p.z base from rfl]
  field_simp
  ring

private theorem cap (base i) (hi : i < p.J) :
    p.u base * (p.R * (p.I * p.q * p.z (base+i+1))) ≤ p.s := by
  have hz : p.z (base+i+1) ≤ 2*p.z base :=
    (p.z_strict.monotone (by omega)).trans_eq (p.z_double base)
  have := p.R0
  have := p.I0
  have := p.q0
  have := p.z0 base
  have := p.u_pos base
  calc
    _ ≤ p.u base * (p.R * (p.I * p.q * (2*p.z base))) := by gcongr
    _ = 2*p.a*p.R*p.I := by unfold u; field_simp
    _ ≤ _ := p.sRI


private theorem pay (base i) (hi : i < p.J) (x : ℝ) :
    let r := p.cell base i
    let allowance := p.price base (Nat.lt_succ_self (base+i)) x + 2*p.q
    ∃ Y, r.packet p.q x (x+p.t) p.N Y ∧
      p.u base * p.bill (base+i) Y ≤
        r.p x (x+p.t) * (r.d * log p.N) + allowance := by
  intro r allowance
  let h := p.tx x
  obtain ⟨Y, hy, c⟩ := r.near_B p.hq h p.hN p.s zero_lt_one
  refine ⟨Y, hy, ?_⟩
  have e : p.K - Y.entropy = r.D p.q x (x+p.t) p.N Y + p.q*p.δ := by
    unfold K Room.D t; change p.d * _ - _ - _ = p.d * _ - _ - _ + _; ring
  have := r.D_nonneg p.hq h p.hN (.inl rfl) (p.tx_log _) p.dvd hy
  have := r.p_nonneg h
  have := p.δ0
  change r.F p.q x (x+p.t) p.N Y p.s ≤
    p.price base (Nat.lt_succ_self (base+i)) x + 1 at c
  unfold Room.F at c
  rw [show r.u = p.u base from rfl] at c
  rw [bill, e]
  unfold allowance
  linear_combination c + r.p x (x+p.t) * r.ent_le p.hq h p.hN hy +
    (r.D p.q x (x+p.t) p.N Y + p.q*p.δ)*p.cap base i hi +
    (p.q:ℝ)*p.s_prec + p.q1


private theorem buy_local (base j i) (hj : j < p.J) (hi : i < p.J) :
    ∃ Y, p.desired j (base+i) Y ∧
      (p.a / p.q) * p.α j ^ 2 *
        (p.bill (base+i) Y * p.weight (base+i) (base+i+1)) ≤
        p.α j * p.booked * ((1/p.z (base+i) - 1/p.z (base+i+1))/2) +
          p.localCoin base j i := by
  let x := p.start (p.offset j i)
  obtain ⟨Y, hy, c⟩ := p.pay base i hi x
  obtain ⟨a, b⟩ := p.endpoints base j i hi
  unfold Room.packet at hy
  rw [a, b] at hy
  refine ⟨Y, hy, ?_⟩
  let w := p.weight (base+i) (base+i+1)
  let k := p.price base (Nat.lt_succ_self (base+i)) x + 2*p.q
  have : 0 ≤ k := add_nonneg (p.price_nonneg ..) (by positivity)
  have : 0 < w := p.weight_pos (Nat.lt_succ_self _)
  have := p.z0 base
  have := p.α0 j
  have := p.booked_nonneg
  have gap : p.z (base+i)*w ≤ _ :=
    mul_aperture_le (p.z0 _) (p.z_strict (Nat.lt_succ_self _))
  rw [← p.z_mul_u base]
  change _ ≤ _ + 4*p.z base*(k*w)
  linear_combination
    (p.z base * p.α j^2 * w)*c + (p.α j * w)*p.leading base j i hi +
    (p.z base * k * w)*p.α_sq_le hj + (p.α j * p.booked)*gap


/-- Local bill reimbursement, in the global index. -/
def Reimbursed (j i : ℕ) (Y : Report) : Prop :=
  p.desired j i Y ∧
    (p.a / p.q) * p.α j ^ 2 * (p.bill i Y * p.weight i (i+1)) ≤
      p.α j * p.booked * ((1/p.z i - 1/p.z (i+1))/2) + p.coin j i

theorem buy (j i) (hj : j < p.J) : ∃ Y, p.Reimbursed j i Y := by
  have h := p.buy_local (p.J*(i/p.J)) j (i%p.J) hj (Nat.mod_lt _ p.hJ)
  rw [Nat.div_add_mod] at h
  exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage
