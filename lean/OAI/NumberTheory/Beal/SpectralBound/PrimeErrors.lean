module

public import OAI.NumberTheory.Beal.SpectralBound.MarkerError
public import OAI.NumberTheory.Beal.Calibration.StateBounds
public import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

namespace Echo

/-- Primes in a half-open range, logarithmic units. -/
def primes (u w : ℝ) : Finset Nat.Primes :=
  (PrimeEstimate.primes w).filter (fun p => u ≤ log p.val ∧ log p.val < w)

theorem mem_primes {u w : ℝ} {p : Nat.Primes} :
    p ∈ primes u w ↔ u ≤ log p.val ∧ log p.val < w := by
  rw [primes, Finset.mem_filter, PrimeEstimate.mem_primes]
  exact ⟨And.right, fun h => ⟨h.2.le,h⟩⟩

/-- Uniform availability of a PNT estimate above u. -/
def Clear (u ε : ℝ) : Prop :=
  ∀ x y : ℝ, u ≤ x → x ≤ y →
    |(∑ p ∈ primes x y, log p.val / p.val) - (y-x)| ≤ ε

theorem eventually_clear (hp : PrimeEstimate.Result) :
    ∃ c > 0, ∀ᶠ u : ℝ in atTop, ∀ ε ≥ exp (-c * √u), Clear u ε := by
  obtain ⟨c,hc,h⟩ := hp.mertens
  refine ⟨c,hc, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr h] with u hu ε he x y hx hxy
  refine (hu x hx y hxy _
    (fun _ a b => mem_primes.mpr ⟨a.le,b⟩)
    (fun _ h => ⟨(mem_primes.mp h).1, (mem_primes.mp h).2.le⟩)).trans ?_
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hx)
    (neg_nonpos.mpr hc.le))).trans he

variable {u w ε : ℝ} (D : Band)

theorem Clear.sum_depth (h : Clear u ε) (hle : u ≤ w) :
    ∑ p ∈ primes u w, depth D p ≤ (2 / D.lo) * (w-u+ε) := by
  simp only [depth, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos zero_lt_two D.pos).le
  exact sub_le_iff_le_add'.mp (le_of_abs_le (h u w le_rfl hle))

private theorem mem_log {E : Band} (p : Nat.Primes) {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t) :
    p.val * (κ*t) ∈ E ↔
      log E.lo - (log κ + log t) ≤ log p.val ∧ log p.val < log E.hi - (log κ + log t) := by
  have hx := mul_pos (p_pos p) (mul_pos hk ht)
  rw [Band.mem_iff, ← log_le_log_iff E.pos hx, ← log_lt_log_iff hx E.hi_pos,
    log_mul (p_pos p).ne' (mul_pos hk ht).ne', log_mul hk.ne' ht.ne',
    sub_le_iff_le_add, lt_sub_iff_add_lt]

theorem Clear.sum_amount (h : Clear u ε) {κ : ℝ} (hk : 0 < κ) (E : Band)
    (hlo : u ≤ log (E.lo/κ) - log D.hi)
    (hhi : log (E.lo/κ) - log D.lo + E.len ≤ w) :
    (E.len - ε) * (2 * D.width) ≤ ∑ p ∈ primes u w, amount D κ E p := by
  apply Echo.sum_amount D hk
  intro t ht
  let x := log E.lo - (log κ + log t)
  let y := log E.hi - (log κ + log t)
  have he : y-x = E.len := by rw [E.len_eq]; dsimp [x,y]; ring
  have ht0 := D.mem_pos ht
  rw [log_div E.pos.ne' hk.ne'] at hlo hhi
  rw [E.len_eq] at hhi
  have hx : u ≤ x := by dsimp [x]; linarith [log_le_log ht0 ht.2.le]
  have hy : y ≤ w := by dsimp [y]; linarith [log_le_log D.pos ht.1]
  rw [show ((primes u w).filter (fun p => p.val * (κ*t) ∈ E)) = primes x y by
    ext p
    rw [Finset.mem_filter, mem_log p hk ht0, mem_primes, mem_primes]
    exact ⟨And.right, fun H => ⟨⟨hx.trans H.1, H.2.trans_le hy⟩,H⟩⟩, ← he]
  have hxy : x ≤ y := sub_nonneg.mp (he.ge.trans' E.len_pos.le)
  apply sub_le_comm.mp
  exact le_of_abs_le (by rw [abs_sub_comm]; exact h x y hx hxy)

end Echo

namespace Calibration.State

open Spectral
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

/-- Echo savings target at a prime, system normalization.
Each old slot saves its resonance amount on exactly one chosen packet
letter, on each of its two leaves. -/
def rebate (p : Nat.Primes) : ℝ :=
  2 * 𝔼 x : A, ∑ z : S.old x, Echo.amount s.band S.κ z.1.band p

theorem Regular.sum_rebate {S : State s q A} {g : Rate} {δ : ℝ}
    (hr : S.Regular g δ) {u w ε : ℝ} (hc : Echo.Clear u ε)
    (hlo : u ≤ g.r 49000 - log s.band.hi)
    (hhi : g.r 70000 - log s.band.lo + s.band.len ≤ w) :
    4 * s.band.width * (s.band.len - ε) * S.h ≤
      ∑ p ∈ Echo.primes u w, S.rebate p := by
  let m := (s.band.len - ε) * (2 * s.band.width)
  rw [show 4 * s.band.width * (s.band.len - ε) * S.h = 2 * (S.h * m) by dsimp [m]; ring]
  simp only [rebate, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [h, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [Finset.sum_comm, ← Multiset.card_coe, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  have hl := hr.len x z Multiset.coe_mem
  obtain ⟨ha,hb⟩ := hr.freq x z Multiset.coe_mem
  have hp := div_pos z.1.band.pos S.κ_pos
  rw [← le_log_iff_exp_le hp] at ha
  rw [← log_le_iff_le_exp hp] at hb
  dsimp only [m]
  rw [← hl]
  apply hc.sum_amount _ S.κ_pos
  · exact hlo.trans (sub_le_sub_right ha _)
  · rw [hl]
    exact (add_le_add (sub_le_sub_right hb _) le_rfl).trans hhi

end Calibration.State
end OAI.NumberTheory.Beal
