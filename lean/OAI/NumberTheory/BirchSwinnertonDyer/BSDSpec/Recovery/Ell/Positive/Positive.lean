module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Sweep

/-!
Discrepancy bridge (elliptic).
Here the sweep through the grid is unshifted (`t=0`), and sinc^24
keeps transform positive. The conductor packet is the integral of a
pointwise positive spectral matrix and is also to be controlled through
each mask. This same calculation bounds the arch contribution below.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Complex
open scoped Real Topology

namespace BSDSpec.Recovery.Ell
open Kernel

open Contour MeasureTheory Filter
open scoped ComplexConjugate Matrix

namespace Positive

private def j (B x : ℝ) := (Real.sinc (B/1000*x) : ℂ)^20

private def pulse (B : ℝ) := wave B (j B)

private theorem pulse_eq (B x : ℝ) :
    pulse B x = f x * (Real.sinc (B*x/1000) : ℂ)^24 := by
  unfold pulse wave j
  rw [div_mul_eq_mul_div]
  ring

private theorem pulse_zero (B) : pulse B 0 = 1 := by simp [pulse_eq, maps.f_zero]

private theorem pulse_flip (B x) : conj (pulse B x) = pulse B (-x) := by
  rw [pulse_eq, pulse_eq, maps.f_neg, mul_neg, neg_div, Real.sinc_neg]
  simp

private theorem pulse_norm (B x) : ‖pulse B x‖ = |f x| * Real.sinc (B*x/1000)^24 := by
  rw [pulse_eq, norm_mul, norm_pow]
  simp [Real.norm_eq_abs, (by decide : Even 24).pow_abs]

private theorem pulse_le (B x) : ‖pulse B x‖ ≤ Real.sinc (B*x/1000)^24 := by
  rw [pulse_norm]
  exact mul_le_of_le_one_left (by positivity) (maps.f_abs x)

private theorem pulse_ge :
    ∀ᶠ B in atTop, ∀ x, |x| ≤ 1 / √B → Real.sinc (B*x/1000)^24 / 2 ≤ ‖pulse B x‖ := by
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp
    (maps.f_cont.continuousAt (x := 0)) (1/2) (by norm_num)
  filter_upwards [(tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).eventually
    (gt_mem_nhds hδ)] with B hb x hx
  have near := he (x := x) (by simpa [Real.dist_eq] using hx.trans_lt hb)
  rw [maps.f_zero, Real.dist_eq, abs_lt] at near
  rw [pulse_norm, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (f x)]) (by positivity)

section
variable {ι : Type}

private def scan (B Y : ℝ) (u : ι → ℝ) : Sweep ι :=
  ⟨B,Y,j B,beams B 20,0,u⟩

variable {B : ℝ} (hb : 100 ≤ B) (Y : ℝ) (u : ι → ℝ)

local notation "s" => scan B Y u
local notation "d₀" => (Fintype.card ι : ℝ)

include hb in
private theorem good : (s).Good := by
  refine ⟨hb,(enhance_beams B 20).mono ?_ (by norm_num)⟩
  change _ ≤ B/8
  rw [abs_of_nonneg (by linarith)]
  push_cast; linarith

private theorem gain : (s).gain = 1 := by simp [scan, Sweep.gain]

private theorem time (i j) : (s).d i j = u i - u j := by simp [scan, Sweep.d]

local notation "R" => row B (beams B 20)

private theorem entry (i j v) :
    (s).raw v i j = R ((s).d i j) v := by rw [Sweep.raw_apply, gain, one_mul]; rfl

private theorem pos (v : ℝ) : 0 ≤ (R 0 v).re := by
  simpa [row] using (maps.beams_pos B 20 v).1

private def cash (B : ℝ) (u : ι → ℝ) : Mat ι :=
  Matrix.of fun i j => pulse B (-(u i-u j))

private def book (B Y : ℝ) (u : ι → ℝ) (a : ℕ → ℝ) (W : ℕ) : Mat ι :=
  Matrix.of fun i j => ∑ n ∈ Finset.Icc 1 W,
    a n * exp (-I*Y*Real.log n) * pulse B (Real.log n - (u i - u j))

variable [Fintype ι] [DecidableEq ι] (P : Mask ι)

private theorem raw_re (v) :
    (P.peek ((s).raw v)).re = (R 0 v).re * P.weight u v := by
  rw [Sweep.raw, P.peek_atom, gain, one_mul, re_mul_ofReal]
  rfl

private theorem nonneg (τ : ℝ) : 0 ≤ (P.peek ((s).sample τ)).re := by
  rw [Sweep.sample, map_smul, smul_eq_mul, re_ofReal_mul, raw_re]
  exact mul_nonneg (Sweep.edge_nonneg ..) (mul_nonneg (pos _) (P.weight_nonneg ..))

include hb

/-- Lower bound on an integrated matrix. -/
private theorem pay (A : Mat ι) (G : ℝ → ℝ)
    (hi : ∀ x, Integrable (fun v => G v * R x v))
    (ha : ∀ i j, A i j = (∫ v, G v * R ((s).d i j) v) / (2*π))
    (a c : ℝ) (hc : c ≤ 0) (h : ∀ v, c ≤ a * G v) :
    c * d₀ ≤ a * (P.peek A).re := by
  let k := 2*π
  have hk : 0 < k := by unfold k; positivity
  have hk' : (2:ℂ)*π = k := by simp [k]
  have hk'' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have z := (good hb Y u).facts
  have i₀ : Integrable (R 0) := z.integrable 0
  have r₀ : (∫ v, R 0 v) = k := by
    have hz : (∫ v, R 0 v) / (2*π) = pulse B (-0) := z.mass 0
    rwa [neg_zero, pulse_zero, hk', div_eq_one_iff_eq hk''] at hz
  let F v := (G v : ℂ) • (s).raw v
  have fi (i j) : Integrable fun v => F v i j := by
    simp only [F, Matrix.smul_apply, smul_eq_mul, entry]
    exact hi _
  have fe (i j) : (∫ v, F v i j) = ((k : ℂ) • A) i j := by
    simp only [F, Matrix.smul_apply, smul_eq_mul, entry]
    rw [ha, hk', mul_div_cancel₀ _ hk'']
  have fp := P.peek_integrable fi
  have cmp (v : ℝ) : (c*d₀) * (R 0 v).re ≤ a * (P.peek (F v)).re := by
    dsimp only [F]
    rw [map_smul, smul_eq_mul, re_ofReal_mul, raw_re, mul_comm _ (P.weight u v)]
    rw [← mul_assoc (G v), ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pos _)
    exact (mul_le_mul_of_nonpos_left (P.weight_le u v) hc).trans
      (mul_le_mul_of_nonneg_right (h v) (P.weight_nonneg ..))
  have lt := integral_mono (i₀.re.const_mul _) (fp.re.const_mul _) cmp
  rw [integral_const_mul, integral_const_mul, integral_re i₀, integral_re fp,
    r₀, P.peek_integral fi fe, map_smul, smul_eq_mul] at lt
  change _ * k ≤ a * ((k : ℂ) * _).re at lt
  rw [re_ofReal_mul, mul_comm k, ← mul_assoc a] at lt
  exact le_of_mul_le_mul_right lt hk

private theorem arch :
    -100*d₀ ≤ (P.peek (s).arch).re := by
  rw [← one_mul (P.peek _).re]
  refine pay hb Y u P _ (fun v => gamma (Y+v))
    (fun x => (good hb Y u).facts.integrable_gamma x Y) ?_ 1 _ (by norm_num) ?_
  · intro i j
    rw [Sweep.arch, Matrix.of_apply, gain, one_mul]
    rfl
  · intro v
    rw [one_mul]
    exact maps.gamma_lower _

private theorem cash_size : |(P.peek (cash B u)).re| ≤ d₀ := by
  have h := good hb 0 u
  have pay' := pay hb 0 u P (cash B u) (fun _ => 1)
    (fun x => by
      simp only [ofReal_one, one_mul]
      exact h.facts.integrable x)
    (fun i j => by
      simp only [ofReal_one, one_mul, cash, Matrix.of_apply, time]
      exact (h.facts.mass _).symm)
  rw [abs_le]
  constructor
  · simpa using pay' 1 (-1) (by norm_num) (by intro; norm_num)
  · simpa using pay' (-1) (-1) (by norm_num) (by intro; norm_num)

omit hb [Fintype ι] [DecidableEq ι] in
private theorem book_pair (a : ℕ → ℝ) (W : ℕ) (i j) :
    book B Y u a W i j + (book B Y u a W)ᴴ i j =
      ∑ n ∈ Finset.Icc 1 W, tone a (pulse B) (u i - u j) Y n := by
  rw [Matrix.conjTranspose_apply, ← starRingEnd_apply]
  simp only [book, Matrix.of_apply, map_sum, map_mul, pulse_flip, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← exp_conj]
  simp only [map_mul, conj_ofReal, map_neg, conj_I, neg_neg, tone]
  rw [show -(Real.log n - (u j - u i)) = -Real.log n - (u i - u j) by ring]
  ring

variable {L : ℝ} {W : ℕ}
  (hu : ∀ i, u i ∈ Set.Icc 0 L) (he : Real.exp L ≤ B)
  (hd : (Fintype.card ι : ℝ) ≤ 2 * B * L) (hw : Real.exp (L+1) ≤ W)

include hu he hd hw in
omit [DecidableEq ι] in
private theorem predicts (a : ℕ → ℝ) (N : ℕ) :
    (s).Predicts N a (Finset.Icc 1 W)
      ((Real.log N : ℂ) • cash B u + (book B Y u a W + (book B Y u a W)ᴴ)) := by
  have ht (i j) : |(s).d i j| ≤ L := by
    rw [time, abs_le]
    constructor
    · exact neg_le_sub_iff_le_add.mpr <| (hu j).2.trans (le_add_of_nonneg_left (hu i).1)
    · exact (sub_le_self _ (hu j).1).trans (hu i).2
  constructor
  · change d₀ ≤ 2 * B ^ 2
    rw [sq, ← mul_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp L]) (by linarith))
  · exact fun i j => (Real.exp_le_exp.mpr (ht i j)).trans he
  · intro i j n hn h
    have gt : W < n := lt_of_not_ge (fun le => h (Finset.mem_Icc.mpr ⟨by omega,le⟩))
    have np : 0 < n := by omega
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    exact (Real.exp_le_exp.mpr (add_le_add (ht i j) (by norm_num))).trans
      (hw.trans (by exact_mod_cast gt.le))
  · intro i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, gain, one_mul, time, book_pair]
    rfl

private theorem small (N : ℕ) :
    Sweep.loss B N ≤ 10^41 + Real.log N := by
  rw [Sweep.loss]
  have h : 40 * Real.exp (-B) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp B]
  have := Sweep.logNat_nonneg N
  exact (add_le_add (mul_le_of_le_one_left (by positivity) h)
    (div_le_self (by norm_num) (by linarith))).trans (by linarith)

include hu he hd hw in
private theorem glow {m N a} (r : Report N m a) :
    Summable (fun τ => m τ * (P.peek ((s).sample τ)).re) ∧
      |(∑' τ, m τ * (P.peek ((s).sample τ)).re) -
        ((P.peek (s).arch).re + 2 * (P.peek (book B Y u a W)).re)| ≤
        d₀ * (10^41 + 2 * Real.log N) := by
  obtain ⟨hs,hr⟩ := (good hb Y u).read r (predicts hb Y u hu he hd hw a N) P
  have re := (abs_re_le_norm _).trans (hr.trans
    (mul_le_mul_of_nonneg_left (small hb N) (by positivity)))
  rw [sub_re, re_tsum hs] at re
  simp only [map_add, map_smul, add_re, smul_eq_mul, re_ofReal_mul,
    P.peek_conjTranspose, conj_re] at re
  constructor
  · simpa only [re_ofReal_mul] using (hasSum_re hs.hasSum).summable
  · have cash' : |Real.log N * (P.peek (cash B u)).re| ≤ Real.log N * d₀ := by
      rw [abs_mul, abs_of_nonneg (Sweep.logNat_nonneg N)]
      exact mul_le_mul_of_nonneg_left (cash_size hb u P) (Sweep.logNat_nonneg N)
    rw [abs_le] at cash' re ⊢
    constructor <;> linarith only [cash', re]

end

theorem test [Reporter] :
    ∀ᶠ (B : ℝ) in atTop, ∃ Φ : ℝ → ℂ,
      (∀ s, ‖Φ s‖ ≤ Real.sinc (B*s/1000) ^ 24) ∧
      (∀ s, |s| ≤ 1 / √B → Real.sinc (B*s/1000)^24 / 2 ≤ ‖Φ s‖) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Y L : ℝ) (u : ι → ℝ),
        (∀ i, u i ∈ Set.Icc 0 L) → 1 ≤ L → Real.exp L ≤ B →
        (Fintype.card ι : ℝ) ≤ 2*B*L → ∀ W : ℕ, Real.exp (L+1) ≤ W →
        let d : ℝ := Fintype.card ι
        ∃ col : ℝ → ι → ℂ, ∀ P : Mask ι, ∃ base : ℝ, ∃ φ : ℝ → ℝ,
          -100*d ≤ base ∧ (∀ τ, 0 ≤ φ τ) ∧
          Test (window Y (radius Y B)) (d*(10^11*L/B)) φ ∧
          (∀ τ, P.kills (col τ) → φ τ = 0) ∧
          ∀ (T : Target) (N : ℕ), Curve T N →
            let A : Mat ι := Matrix.of fun i j => ∑ n ∈ Finset.Icc 1 W,
              T.flux n * exp (-I*Y*Real.log n) * Φ (Real.log n - (u i - u j))
            Summable (fun τ : ℝ => T.m (I*τ) * φ τ) ∧
              |(∑' τ : ℝ, T.m (I*τ) * φ τ) - (base + 2 * (P.peek A).re)| ≤
                d * (10^41 + 2*Real.log N) := by
  filter_upwards [pulse_ge, eventually_ge_atTop (100:ℝ)] with B hlo hb
  refine ⟨pulse B, pulse_le B, hlo, ?_⟩
  intro ι _ _ Y L u hu hl he hd W hw
  let s := scan B Y u
  have h := good hb Y u
  have ht : |s.t| ≤ L := by change |(0:ℝ)| ≤ L; rw [abs_zero]; linarith
  have hu' (i) : |s.u i| ≤ L := by
    rw [abs_of_nonneg (show 0 ≤ s.u i from (hu i).1)]
    exact (hu i).2
  refine ⟨fun τ => column u (I * ↑(τ-Y)), fun P =>
    ⟨(P.peek s.arch).re, fun τ => (P.peek (s.sample τ)).re,
      arch hb Y u P, nonneg Y u P, h.test ht hu' hl P, ?_, ?_⟩⟩
  · intro τ hτ
    exact congrArg Complex.re (s.kill P τ hτ)
  · intro T N hc
    exact glow hb Y u P hu he hd hw (Reporter.report hc.1 hc.2)

end Positive
end BSDSpec.Recovery.Ell

end OAI.NumberTheory.BirchSwinnertonDyer
