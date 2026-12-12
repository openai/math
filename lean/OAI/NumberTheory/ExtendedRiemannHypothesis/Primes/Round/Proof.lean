module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.BandLift
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Numerics

/-!
Prime rounding proof. Apply finite sampling to the shifted logs of relevant primes.
The resulting lifts give the two bands `L` and `core`. This finishes the transition
from smooth weights to a single fundamental domain, uniform throughout the dilation
band `H`.

* `Round.Statement` states the passage from `Smoothed` to `BandExcess`.
* `Round.Choice` is the finite exponential moment rounding step (`choose_options`).
* `Round.Mesh` builds the mesh in log coordinates. We derandomize cut placement: avoid
  cut differences nearly aligned with log-sample differences.
* `Round.Sampling` proves `Mesh.sample`: choose one lift per mesh cell so as to
  approximately capture the smoothed mass simultaneously at many shifts.
* `Round.BandLift` exponentiates mesh cells and transfers mass bounds to band weights.
* `Round.Numerics` supplies parameter choices, including checking the concentration
  exponent.
* This module puts the steps together.

As in the manuscript the concentration step uses the strict inequality
`(exponent of m relative to X) < 1/2`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real

namespace Round

open Finset

private theorem primeWindow {b X : ℝ} (hb : 0 < b) (hX : 0 < X) :
    ∃ P : Finset Nat.Primes, P.card ≤ X * b ^ 2 ∧
      ∀ p : Nat.Primes, p ∈ P ↔ X / b ^ 2 ≤ p.val ∧ p.val ≤ X * b ^ 2 := by
  let s := Icc 1 ⌊X * b ^ 2⌋₊
  refine ⟨(s.preimage (fun p : Nat.Primes ↦ p.val) Nat.Primes.coe_nat_injective.injOn).filter
    (fun p ↦ X / b ^ 2 ≤ p.val), ?_, ?_⟩
  · apply le_trans _ (Nat.floor_le (by positivity))
    rw [Nat.cast_le]
    have hc : s.card = ⌊X * b ^ 2⌋₊ := by simp [s]
    refine le_trans ?_ hc.le
    exact card_le_card_of_injOn (fun p : Nat.Primes ↦ p.val)
      (fun _ hp ↦ mem_preimage.mp (mem_filter.mp hp).1) Nat.Primes.coe_nat_injective.injOn
  · intro p
    have hp : 1 ≤ p.val := p.property.pos
    erw [mem_filter, mem_preimage]
    simp [s, hp, Nat.le_floor_iff (by positivity : 0 ≤ X * b ^ 2), and_comm]

private theorem log_separation {U : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpu : p ≤ U) (hqu : q ≤ U) (hne : p ≠ q) :
    1 / U ≤ |log p - log q| := by
  wlog h : q < p
  · rw [abs_sub_comm]
    exact this hq hp hqu hpu hne.symm ((not_lt.mp h).lt_of_ne hne)
  have hp' : 0 < (p : ℝ) := by positivity
  calc
    _ ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp' hpu
    _ ≤ 1 - (p / (q : ℝ))⁻¹ := by
      rw [inv_div, one_sub_div hp'.ne']
      exact div_le_div_of_nonneg_right (le_sub_iff_add_le'.mpr (by exact_mod_cast h)) hp'.le
    _ ≤ log (p / (q : ℝ)) := one_sub_inv_le_log_of_pos (by positivity)
    _ ≤ _ := by rw [log_div hp'.ne' (by positivity)]; exact le_abs_self _

private theorem smooth_support {b X t v : ℝ} (hb : 1 < b) (hX : 0 < X) (ht : |t| ≤ log b)
    (hv : 0 < v) (hs : |log v - log X + t| ≤ log b / 2) :
    X / b ^ 2 ≤ v ∧ v ≤ X * b ^ 2 := by
  have hb' : 0 < b := zero_lt_one.trans hb
  obtain ⟨ht₀, ht₁⟩ := abs_le.mp ht
  obtain ⟨hs₀, hs₁⟩ := abs_le.mp hs
  constructor
  · rw [← log_le_log_iff (by positivity) hv, log_div hX.ne' (by positivity), log_pow]
    push_cast; linarith
  · rw [← log_le_log_iff hv (by positivity), log_mul hX.ne' (by positivity), log_pow]
    push_cast; linarith

private theorem weight_bound {b X v : ℝ} (hb : 0 < b) (hX : 0 < X)
    (hlog : log (X * b ^ 2) ≤ b) (h : X / b ^ 2 ≤ v ∧ v ≤ X * b ^ 2) :
    log v / v ≤ b ^ 3 / X := by
  have hv : 0 < v := (show 0 < X / b ^ 2 by positivity).trans_le h.1
  calc
    _ ≤ b / (X / b ^ 2) := div_le_div₀ hb.le ((log_le_log hv h.2).trans hlog)
      (by positivity) h.1
    _ = _ := by field_simp

private theorem roundScale {b m q N : ℕ} {δ : ℝ} (hq : 1 < (q : ℝ))
    (hf : Fits (log q) b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ)
    (H : Band) (d : ℕ) (w : Nat.Primes → ℝ)
    (hH : H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b)
    (hw : ∀ p, 0 ≤ w p)
    (hw' : ∀ p, w p ≤ log p.val / p.val)
    (h : Smoothed b m q H d w) :
    ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w := by
  obtain ⟨W, hW, hlip, hprob, hsmooth⟩ := h
  let X := Xval b m
  let U := X * (b : ℝ) ^ 2
  let M := (b : ℝ) ^ 3 / X
  let x (p : Nat.Primes) := log p.val - log X
  have hb : 0 < (b : ℝ) := zero_lt_one.trans hf.one_lt
  have hX : 0 < X := mul_pos (pow_pos hf.m_pos _) (pow_pos hb _)
  have hU : 0 < U := by unfold U; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hN : 0 < N := by exact_mod_cast hf.n_pos
  have hB : 0 < log q := log_pos hq
  have hδ := hf.trim_pos
  -- Relevant sample: size, spacing, weights.
  obtain ⟨P, hcard, hP⟩ := primeWindow hb hX
  have hspace : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → 1 / U ≤ |x p - x p'| := by
    intro p hp p' hp' hne
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact log_separation p.property.pos p'.property.pos ((hP _).mp hp).2 ((hP _).mp hp').2
      (fun he ↦ hne (Nat.Primes.coe_nat_injective he))
  have hbound : ∀ p ∈ P, w p ∈ Set.Icc 0 M := fun p hp ↦ ⟨hw p,
    (hw' p).trans (weight_bound hb hX hf.log_bound ((hP _).mp hp))⟩
  -- Sample and exponentiate.
  have hmcard : N ≤ m ^ 100 := by exact_mod_cast hf.count
  have room : ((N : ℝ) * (P.card * P.card)) * (18 * δ) ≤ (log q / N / 2) / N := by
    refine le_trans ?_ hf.room
    gcongr
  obtain ⟨g, hdisp⟩ := exists_dispersing_mesh hB hN P x hδ
    (fun p hp p' hp' hne ↦ hf.spaced.trans_le (hspace p hp p' hp' hne)) room
  obtain ⟨a, ha, hsample⟩ := g.sample hdisp hW hlip hprob hf.window hδ
    (fun p hp p' hp' hne ↦ hf.width.trans_le (hspace p hp p' hp' hne))
    hM hbound hf.m_pos hf.tilt hf.union_bd
  obtain ⟨L, core, hreg, hscore⟩ := g.realize hb (zero_lt_one.trans hq) ha hmcard hδ
    hf.small hf.buffer hf.loss
  -- Transfer the excess throughout H.
  refine ⟨L, core, hreg, ?_⟩
  intro s hs
  have hs0 := H.pos_of_mem hs
  have ht : |log s| ≤ log b := by
    obtain ⟨hs₀, hs₁⟩ := hH hs
    refine abs_le.mpr ⟨?_, log_le_log hs0 hs₁⟩
    simpa using log_le_log (by positivity) hs₀
  have hsm := hsmooth s hs
  rw [tsum_eq_sum (s := P)] at hsm
  swap
  · intro p hp
    rw [ite_eq_right, mul_zero]
    intro hv
    exact hp ((hP p).mpr (smooth_support hf.one_lt hX ht (by exact_mod_cast p.property.pos) hv))
  have herr : 2 * log b / log q * M + P.card * (M * (2 * (log q / N))) ≤
      (b : ℝ) / m / 2 := by
    refine le_trans ?_ hf.errors
    gcongr
  have Hfin := hsm.trans ((hsample _ ht).trans
    (add_le_add (add_le_add_left (hscore P hw hs0 hX) _) herr))
  change _ ≤ core.weight (s / X) w
  linarith only [Hfin]

end Round

/-- Uniform prime rounding; see the logical statement in `Round.Statement`. -/
public theorem round_statement : RoundStatement := by
  intro q J hq hJ
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  filter_upwards [Round.eventually_fits (log_pos hq') hJ] with b h
  obtain ⟨_, _, hf⟩ := h
  exact Round.roundScale hq' hf

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
