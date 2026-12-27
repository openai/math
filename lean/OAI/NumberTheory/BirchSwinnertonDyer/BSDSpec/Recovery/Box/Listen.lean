module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Panel.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Flux

/-!
# The matrix explicit formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set BSD.Sonar Kernel
open Complex (I)

abbrev Air (T : Target) :=
  Radio (Subtype.val : Nat.Primes → ℕ) (fun p j => T.t p j) T.m

namespace Panel

variable {ι : Type}

def arithmetic (p : Panel ι) (T : Target) (N : ℕ) : Mat ι :=
  Matrix.of fun i j => p.gain i j *
    ∑ n ∈ Finset.Icc 1 N, (T.flux n : ℂ) * wave p.b p.h p.J (p.t i j) p.Y (log n)

variable {p : Panel ι}

theorem Form.wave_stop (e : p.Form) (i j : ι) {s : ℝ} (hs : p.w < s) :
    wave p.b p.h p.J (p.t i j) p.Y s = 0 := by
  have h : p.h < |s - p.t i j| :=
    lt_of_lt_of_le (by linarith [(e.clock i j).2]) (le_abs_self _)
  rw [wave, pulse_zero e.hp h, mul_zero]

namespace Span

variable {M : ℕ} {L : ℝ} {T U : Target} (e : p.Span M L)
include e

theorem play (air : Air T) {N : ℕ} (hN : ⌊exp p.w⌋₊ ≤ N) (i j : ι) :
    HasSum (fun z => T.m z * p.raw (p.offset z) i j) (p.arithmetic T N i j) := by
  have h := (e.click.play e.toForm.bpos e.toForm.hp e.bh (p.t i j) p.Y
    (by linarith [(e.clock i j).1,e.low]) air).mul_left (p.gain i j)
  rw [arithmetic, Matrix.of_apply]
  have supp : (Function.support fun n : ℕ =>
      (T.flux n : ℂ) * wave p.b p.h p.J (p.t i j) p.Y (log n)) ⊆ ↑(Finset.Icc 1 N) := by
    intro n hn
    have np : n ≠ 0 := by
      rintro rfl
      exact hn (by simp [T.flux_zero (n := 0) (by decide)])
    have nx : log n ≤ p.w := le_of_not_gt fun g => hn (by simp only [e.toForm.wave_stop i j g, mul_zero])
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero np,
      (Nat.le_floor ((log_le_iff_le_exp (by positivity : (0:ℝ) < n)).mp nx)).trans hN⟩
  rw [← finsum_eq_sum_of_support_subset _ supp,
    T.finsum_flux (fun n => wave p.b p.h p.J (p.t i j) p.Y (log n))]
  refine h.congr_fun fun z => ?_
  rw [raw, Matrix.of_apply, offset, mul_left_comm]

/-- Turning a lower bound on arithmetic energy into a bounded-Lipschitz
test killing the chosen columns (any columns killed by the witnessing mask). -/
theorem contrast [Fintype ι] [DecidableEq ι]
    (air : Air T) (air' : Air U) (left : ∀ z, T.m z ≠ U.m z → z.re ≤ p.a)
    {r : ℂ → ℝ} (hr : p.Weight M L r)
    (mass : ∃ s ≤ p.b * exp L, HasSum (fun z => |T.m z - U.m z| / r z) s)
    {N : ℕ} (hN : ⌊exp p.w⌋₊ ≤ N)
    (P : Mask ι) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ∃ φ : ℂ → ℝ, Test p.region (Fintype.card ι * p.cost) φ ∧
      (∀ z, P.kills (p.column z) → φ z = 0) ∧
      (P.peek (ζ • (p.arithmetic T N - p.arithmetic U N))).re ≤
        (∑' z, (T.m z - U.m z)*φ z) + Fintype.card ι * exp (-5*L) := by
  let A := p.arithmetic T N - p.arithmetic U N
  let m (z : ℂ) := T.m z - U.m z
  have h := e.sense P m A (fun z hz => left z (sub_ne_zero.mp hz)) hr mass
    (fun i j => by
      simpa only [A,Matrix.sub_apply,m,Complex.ofReal_sub,sub_mul]
        using (e.play air hN i j).sub (e.play air' hN i j))
  refine ⟨_, e.test P hζ, fun z hz => ?_, ?_⟩
  · rw [p.sample_kill _ _ hz, mul_zero, Complex.zero_re]
  have eq := Complex.re_tsum (h.1.mul_left ζ)
  rw [tsum_mul_left] at eq
  conv_rhs at eq =>
    arg 1; ext z; rw [mul_left_comm, Complex.re_ofReal_mul]
  change (P.peek (ζ • A)).re ≤ (∑' z, m z * (ζ * P.peek (p.sample z)).re) + _
  rw [← eq, map_smul, smul_eq_mul, ← sub_le_iff_le_add', ← Complex.sub_re, ← mul_sub]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) hζ).trans h.2

end Span
end Panel

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
