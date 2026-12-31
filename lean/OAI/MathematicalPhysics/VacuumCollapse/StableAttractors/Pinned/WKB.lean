module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Score
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Tuning
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Receipt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ground
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack

/-!
# The WKB launch theorem ([V] I2 and M3–4)

We complete the construction of the launch rule (`Ride.Scored.sends`).

We prove the `Extension` property isolated in
`Tuning`. Recall the fast operator on profiles,

    A z = k * σ * wheel z + τ * wave z,

where `σ` is slow and close to the geometric mixed symbol
`gap`, `τ = -i b` is power-small, and `k` is the large carrier.
`wave` includes a rank-one potential at a potentially much larger
scale than `τ⁻¹`.

We construct approximate null vectors of `A` with any prescribed
slow leading term, to *positive* order: extending a vector of order
q, the residual has family order q+δ whereas a priori the large
potential (even times `τ`) could cost most of an order.

Key ingredients:

* In the direct orientation the rank-one term is along
  `V = k * wheel hum`. And `hum`, supplied by background circle
  shift, is itself an approximate null vector of the direct wave
  operator. In the wave image of `scalar * hum` (slow scalar),
  the only possible family power loss is therefore from the flux
  times derivatives of the scalar. Its singular part is again
  along `V`.
* Both orientations will encounter a scalar operator
  `σ + τ ∑ F_i ∂ᵢ` or a divergence variant. The transport term
  is weak but must have the right conormal derivative weights.
* For direct launches we modify the slow amplitude by adding a
  slow multiple of `hum`. A short recursion solving the scalar
  equation suffices to fix that multiple.
* For adjoint launches we correct to suppress the oscillating
  residual, then test against `hum` to get a scalar equation
  controlling the singular potential in the mean. The last steps
  of this case ignore conormal orders since the adjoint is for
  smooth passages only (`B.Flat`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

noncomputable section

open ER Germ Engine

namespace Gear
open scoped Est TensRing

variable (B : Gear) [B.Sound]

/-! ## Flux splittings -/

def V (n) := B.k * wheel (B.hum n)

/-- Drift coefficient of the singular scalar equation. -/
def F (i) := avg (2 * ∑ j, B.a i j * B.φ j)

/-- Regular mass. -/
def μ (n m) := B.mass n m - B.V n * avg (B.β m)

/-- Regular flux of `hum`. -/
def J (i n) :=
  ((2 * ∑ j, B.a i j * B.D j (B.hum n)) + ∑ m, B.drift i n m * B.hum m)
    - B.F i * B.V n

@[local est] theorem bill_V (n) : Bill B.G (B.V n) (B.δ-1) (B.level+3) (B.level+3) := by
  unfold V; cash [B.rate]

omit [B.Sound] in
theorem off_V (n) : Off B.still (B.V n) :=
  (wheel_still _).mul_left _

omit [B.Sound] in
@[local est] theorem slow_F (i) : Slow (B.F i) := slow_avg _

@[local est] theorem bill_F (i) : Bill B.G (B.F i) 0 (B.wt i-1) (B.wt i-1) := by
  unfold F; cash

omit [B.Sound] in
theorem m_split (n m) : B.mass n m = B.μ n m + B.V n * avg (B.β m) :=
  (sub_add_cancel _ _).symm

@[local est] theorem bill_μ (n m) : Bill B.G (B.μ n m) 0 (B.level+1) 0 := by
  rw [μ, mass_eq, add_sub_assoc, V, ← mul_sub, ← osc_eq, ← anti_wheel]
  cash

@[local est] theorem bill_J (i n) :
    Bill B.G (B.J i n) B.δ (B.level+2) (B.level+2) := by
  have h : Bill B.G (osc (2 * ∑ j, B.a i j * B.φ j)) 1 (-1) (-1) := by
    have z (j) : wheel (B.φ j) = 0 := B.slow_φ j
    rw [← anti_wheel, wheel_mul, show wheel (2 : B.R) = 0 from dif_ofNat ..]
    simp only [zero_mul, zero_add, wheel_sum, wheel_mul, z, mul_zero, add_zero]
    cash
  rw [show B.J i n =
      (2 * ∑ j, B.a i j * dx j (B.hum n)) +
      (∑ m, B.drift i n m * B.hum m) +
      osc (2 * ∑ j, B.a i j * B.φ j) * B.V n by
    simp only [J, D, F, V, osc_eq]
    tens_ring]
  cash [B.rate]

/-! ## Direct orientation: scalar inversion -/

variable {σ : B.R} {q : ℝ}

/-- Weak differential part. -/
def L (σ x : B.R) :=
  (σ - B.gap) * x + B.τ * ∑ i, B.F i * dx i x

omit [B.Sound] in
theorem L_sub (σ x y : B.R) : B.L σ (x-y) = B.L σ x - B.L σ y := by
  simp only [L, dx, dif_sub]; tens_ring

theorem L_off {x : B.R} (hx : Off B.dark x) : Off B.dark (B.L σ x) :=
  (hx.mul_left _).add
    ((Off.sum _ _ (fun _ => (hx.dif B.open_dark _).mul_left _)).mul_left _)

/-- Solve `gap*x + L x + f ≈ 0` where needed, by a
Neumann recursion after multiplying by `key`. -/
theorem scalar
    (hs : Slow σ) (near : Bill B.G (σ - B.gap) B.δ (-1) (-1))
    {f : B.R} (fs : Slow f) (hf : Bill B.G f q (-2) (-2)) (off : Off B.dark f) :
    ∃ x, Slow x ∧ Bill B.G x q (-1) (-1) ∧ Off B.dark x ∧
      ∀ n, Bill B.G (B.V n * (B.gap * x + (B.L σ x + f))) (q+B.δ) (B.level-1) 0 := by
  let R (x : B.R) := x + B.key * (B.L σ x + f)
  obtain ⟨x, slow, bx, ox, res⟩ := arch_up
    (fun d => ∃ x, Slow x ∧ Bill B.G x q (-1) (-1) ∧ Off B.dark x ∧
      Bill B.G (R x) d (-1) (-1))
    (show q ≤ q+1 by ledger) B.rate.1
    ⟨0, .zero, .zero, .zero, by
      simp only [R, L, dx, dif_zero, mul_zero, Finset.sum_const_zero, zero_add]
      cash⟩
    (by
      rintro d d' h _ _ le ⟨x, slow, bx, ox, res⟩
      refine ⟨x - R x, ?_, by cash, ?_, ?_⟩
      · unfold R L; cash
      · exact ox.sub (ox.add (((B.L_off ox).add off).mul_left _))
      · have step : R (x-R x) = -(B.key * B.L σ (R x)) := by
          unfold R; rw [L_sub]; ring
        rw [step]
        unfold L; cash)
  refine ⟨x, slow, bx, ox, fun n => ?_⟩
  rw [show B.V n * (B.gap * x + (B.L σ x + f)) = B.V n * B.gap * R x by
    unfold R
    tens_ring [B.key_turns (B.off_V n)]]
  cash

/-- Singular term seen by slow data. -/
def source (u : B.Vec) := B.τ * ∑ m, avg (B.β m) * u m

/-- Cost of the residual on slow amplitudes, subtracting
the singular term. -/
theorem slow_error (tr : B.transpose = false) (u : B.Vec)
    (s : ∀ n, Slow (u n)) (hu : ∀ n, Bill B.G (u n) q B.level 0) (n) :
    Bill B.G (B.A σ u n - B.V n * B.source u) (q+B.δ) (B.level-1) 0 := by
  have d (j i n) : B.D i (B.D j (u n)) = dx i (dx j (u n)) := by
    rw [B.D_slow j (s n), B.D_slow i ((s n).dx _)]
  rw [A, s n, mul_zero, zero_add]
  rw [show B.τ * B.wave u n - B.V n * B.source u =
      B.τ * ((∑ i, ∑ j, B.a i j * dx i (dx j (u n))) +
        (∑ i, ∑ m, B.drift i n m * dx i (u m)) +
        ∑ m, B.μ n m * u m) by
    simp only [wave, first, potential, tr, Bool.false_eq_true, ite_false, m_split, d]
    simp only [source, fun i n => B.D_slow i (s n)]
    tens_ring]
  cash

/-- Ansatz for changing the singular term. -/
def mode (x : B.R) : B.Vec := fun n => B.hum n * x

theorem mode_error (tr : B.transpose = false)
    {x : B.R} (s : Slow x) (hx : Bill B.G x q (-1) (-1)) (n) :
    Bill B.G (B.A σ (B.mode x) n - B.V n * (B.gap * x + B.L σ x))
      (q+B.δ) (B.level-1) 0 := by
  rw [show B.A σ (B.mode x) n - B.V n * (B.gap * x + B.L σ x) =
      B.τ * (B.op B.hum n * x +
        (∑ i, ∑ j, B.a i j * B.hum n * dx i (dx j x)) + ∑ i, B.J i n * dx i x) by
    have dd (i j) : B.D i (dx j x) = dx i (dx j x) :=
      B.D_slow i (s.dx j)
    simp only [A, mode, wheel_mul, show wheel x = 0 from s, mul_zero, add_zero,
      wave, first, potential, tr, Bool.false_eq_true, ite_false, D_mul, D_add,
      fun i => B.D_slow i s, dd]
    unfold op L J V
    tens_ring [B.a_symm]]
  cash [B.rate]

theorem direct (tr : B.transpose = false) : B.Extension := by
  intro σ hs near q u slow hu off
  have s : Slow (B.source u) := by unfold source; cash
  have f : Bill B.G (B.source u) q (-2) (-2) := by unfold source; cash [B.rate]
  have o : Off B.dark (B.source u) :=
    (Off.sum _ _ (fun m => (off m).mul_left _)).mul_left _
  obtain ⟨x, sx, hx, ox, res⟩ := B.scalar hs near s f o
  refine ⟨u + B.mode x, fun n => (off n).add (ox.mul_left _), ?_, ?_⟩
  · intro n; rw [Pi.add_apply, add_sub_cancel_left, mode]; cash [B.rate]
  · intro n
    rw [A_add, Pi.add_apply]
    have a := B.slow_error (σ := σ) tr u slow hu n
    have b := B.mode_error (σ := σ) tr sx hx n
    rw [show B.A σ u n + B.A σ (B.mode x) n =
        (B.A σ u n - B.V n * B.source u) +
        (B.A σ (B.mode x) n - B.V n * (B.gap * x + B.L σ x)) +
        B.V n * (B.gap * x + (B.L σ x + B.source u)) by ring]
    exact (a.add b).add (res n)

/-! ## Adjoint orientation: the oscillating equation -/

/-- Find an extension with small oscillating residual. No control
of the mean residual at this point. -/
theorem oscillate
    (near : Bill B.G (σ - B.gap) B.δ (-1) (-1))
    (u : B.Vec) (slow : ∀ n, Slow (u n))
    (hu : ∀ n, Bill B.G (u n) q B.level 0)
    (off : ∀ n, Off B.dark (u n)) :
    ∃ z : B.Vec,
      (∀ n, Off B.dark (z n)) ∧
      (∀ n, Bill B.G (z n - u n) (q+B.δ) B.level 0) ∧
      (∀ n, Bill B.G (osc (B.A σ z n)) (q+B.δ) (B.level-1) 0) := by
  refine arch_up
    (fun d => ∃ z : B.Vec, (∀ n, Off B.dark (z n)) ∧
      (∀ n, Bill B.G (z n - u n) (q+B.δ) B.level 0) ∧
      (∀ n, Bill B.G (osc (B.A σ z n)) d (B.level-1) 0))
    (show q+B.δ-1 ≤ q+B.δ by ledger) B.rate.1 ?_ ?_
  · refine ⟨u, off, fun n => by rw [sub_self]; exact Bill.zero, ?_⟩
    intro n; rw [A, slow n, mul_zero, zero_add]
    cash [B.wave_loss hu n]
  rintro d d' h _ _ le ⟨z, oz, hz, err⟩
  obtain ⟨y, oy, hy, e⟩ :=
    B.ripple (q := d) (f := fun n => -osc (B.A σ z n)) near
      (fun n => (B.A_off σ oz n).osc.neg) (fun n => (err n).neg)
  simp only [osc_neg, osc_osc, sub_neg_eq_add] at e
  refine ⟨y+z, fun n => (oy n).add (oz n), ?_, ?_⟩
  · intro n; rw [Pi.add_apply, add_sub_assoc]; cash
  · intro n
    rw [A_add, Pi.add_apply, osc_add]
    rw [← osc_osc (B.A σ z n), ← osc_add]
    cash

/-! ## Flux identities and averaged scalar equation -/

theorem Dsymm (i j r) : B.D r (B.a i j) = B.D r (B.a j i) :=
  congrArg _ (B.a_symm i j)

theorem divergence (tr : B.transpose = true) (z : B.Vec) (n) :
    B.wave z n =
      (∑ i, ∑ j, B.D i (B.D j (B.a i j * z n))) -
      (∑ i, B.D i (∑ m, B.drift i m n * z m)) +
      ∑ m, B.mass m n * z m := by
  simp only [wave, first, potential, tr, ite_true, add_mul, sub_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, D_sum, D_mul, D_add]
  tens_ring [B.Dsymm]

/-- The scalar coupling to the singular potential, before averaging. -/
def moment (z : B.Vec) := ∑ n, B.V n * z n

/-- The part of the flux identity directly containing only good terms
after averaging. -/
def regular (z : B.Vec) :=
  (∑ n, B.op B.hum n * z n) +
  (∑ i, ∑ j, B.D i (B.D j (∑ n, B.a i j * B.hum n * z n))) -
  ∑ i, B.D i (∑ n, B.J i n * z n)

/-- Green identity testing against `hum`. -/
theorem green (tr : B.transpose = true) (z : B.Vec) :
    (∑ n, B.hum n * B.wave z n) =
      B.regular z - ∑ i, B.D i (B.F i * B.moment z) := by
  have two (i) : B.D i 2 = 0 := by rw [← Germ.c_ofNat, D_c]
  simp only [B.divergence tr, regular, J, moment, op, D_sum, D_mul, D_add, D_sub]
  tens_ring [B.a_symm, B.Dsymm, two]

/-- Scalar differential part in divergence form. -/
def Rd (σ x : B.R) :=
  (σ - B.gap) * x + B.τ * ∑ i, dx i (B.F i * x)

/-- Mean of the coupling. -/
def U (z : B.Vec) := avg (B.moment z)

/-- Scalar equation obtained after averaging. -/
theorem mean (tr : B.transpose = true) (hs : Slow σ) (z : B.Vec) :
    B.gap * B.U z + B.Rd σ (B.U z) =
      B.τ * avg (B.regular z) - avg (∑ n, B.hum n * B.A σ z n) := by
  have h :
      (∑ n, B.hum n * B.A σ z n) =
      (B.k * σ * wheel (∑ n, B.hum n * z n) - σ * B.moment z) +
      B.τ * (∑ n, B.hum n * B.wave z n) := by
    simp only [A, wheel_sum, wheel_mul, moment, V]
    tens_ring
  rw [h, B.green tr, avg_add, avg_sub, avg_scale (B.slow_k.mul hs), avg_wheel,
    mul_zero, avg_scale hs, avg_scale B.slow_τ, avg_sub, avg_sum]
  simp only [avg_D, fun i => avg_scale (B.slow_F i)]
  unfold Rd U
  ring

theorem mean_hum (x : B.Vec) :
    avg (∑ n, B.hum n * x n) = avg (∑ n, B.hum n * osc (x n)) := by
  rw [avg_sum, avg_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  obtain ⟨v, e⟩ := B.stock.primitive n
  rw [osc_eq, mul_sub, avg_sub, avg_scale' _ (slow_avg _), ← e, avg_wheel,
    zero_mul, sub_zero]

theorem regular_avg (tr : B.transpose = true)
    {z : B.Vec} (hz : ∀ n, Bill B.G (z n) q B.level 0) :
    Bill B.G (avg (B.regular z)) q 0 0 := by
  have := B.stock.flat tr
  simp only [regular, avg_sub, avg_add, avg_sum, avg_D]
  cash [B.rate]

/-- Improve the moment bound until the singular potential is harmless. -/
theorem moment_bound (tr : B.transpose = true) (hs : Slow σ)
    (near : Bill B.G (σ - B.gap) B.δ (-1) (-1))
    {z : B.Vec} (hz : ∀ n, Bill B.G (z n) q B.level 0)
    (err : ∀ n, Bill B.G (osc (B.A σ z n)) (q+B.δ) (B.level-1) 0) :
    Bill B.G (B.U z) q 0 0 := by
  have := B.stock.flat tr
  have off : Off B.still (B.U z) :=
    (Off.sum _ _ (fun n => (B.off_V n).mul _)).avg
  have good : Bill B.G (B.gap * B.U z + B.Rd σ (B.U z)) q 0 0 := by
    rw [B.mean tr hs, mean_hum]
    -- Uses err: only the oscillatory part of the residual pairs with hum.
    cash [B.rate, B.regular_avg tr hz]
  apply arch_up (fun d => Bill B.G (B.U z) d 0 0) (show q-1 ≤ q by ledger) B.rate.1
  · unfold U moment; cash [B.rate]
  · intro d d' h _ _ le k
    have r : Bill B.G (B.Rd σ (B.U z)) d' 0 0 := by unfold Rd; cash
    rw [← B.key_turns off, mul_assoc, ← add_sub_cancel_right (B.gap * B.U z) (B.Rd σ (B.U z))]
    cash

theorem wave_mean (tr : B.transpose = true)
    {z : B.Vec} (hz : ∀ n, Bill B.G (z n) q B.level 0)
    (hU : Bill B.G (B.U z) q 0 0) (n) :
    Bill B.G (avg (B.wave z n)) q 0 0 := by
  have := B.stock.flat tr
  have e :
      avg (∑ m, B.mass m n * z m) =
      avg (∑ m, B.μ m n * z m) + avg (B.β n) * B.U z := by
    rw [U, ← avg_scale (slow_avg _), ← avg_add]
    apply congrArg avg
    simp only [m_split, moment]
    tens_ring
  rw [B.divergence tr, avg_add, e]
  simp only [avg_sub, avg_sum, avg_D]
  cash

theorem adjoint (tr : B.transpose = true) : B.Extension := by
  have := B.stock.flat tr
  intro σ hs near q u slow hu off
  obtain ⟨z, oz, dz, err⟩ := B.oscillate near u slow hu off
  have hz (n) : Bill B.G (z n) q B.level 0 := by
    rw [← sub_add_cancel (z n) (u n)]
    cash [B.rate]
  have hU := B.moment_bound tr hs near hz err
  refine ⟨z, oz, dz, fun n => ?_⟩
  rw [← sub_add_cancel (B.A σ z n) (avg _), ← osc_eq]
  apply (err n).add
  rw [A, avg_add, avg_scale (B.slow_k.mul hs), avg_wheel, mul_zero, zero_add, avg_scale B.slow_τ]
  cash [B.wave_mean tr hz hU n]

/-! ## Completing the launch rule -/

theorem part : ∃ p z, B.Part p z := by
  apply B.of_extension
  cases h : B.transpose with
  | false => exact B.direct h
  | true => exact B.adjoint h

end Gear

/-- Launch from a scored ride. `Receipt` assembles the
background ingredients, `Ground` realizes the WKB construction
after evaluation. -/
public theorem Ride.Scored.sends {R : Ride} {K : Scale} {area : Set (X 4)}
    {calm : ℋ (Set Base)} {L : ℋ (Wave.LinearEq IdS)} {r : Burst} {tr : Bool} {k : ℕ∞}
    (h : R.Scored K area calm L r tr k) (hr : r.Fast K) :
    ∃ u : ℋ Field, R.Sends K area calm L r tr k u := by
  obtain ⟨B, rfl, rfl, hs, rfl, rfl, f, s, g⟩ := h.receipt hr
  obtain ⟨_⟩ := B.sound f s g
  obtain ⟨_, _, hp⟩ := B.part
  have e : (@Book.still B.toBook) = @calm := funext hs
  rw [← e]
  exact f.sound hp

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
