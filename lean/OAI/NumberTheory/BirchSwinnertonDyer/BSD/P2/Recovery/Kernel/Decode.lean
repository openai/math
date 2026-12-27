module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Schedule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Demod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mult
import Mathlib.Analysis.Normed.Group.Tannery


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel

open P1 Common Filter Finset
open scoped BigOperators Topology

variable (k : Kernel) {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  (jF : F →ₐ[ℚ] Qbar) (H : Subgroup Gal(F/ℚ))
  (e : Cycle Gal(F/ℚ))

def ap (d r : ℕ) (v : ℝ) (f : ℝ → ℝ) (N : ℕ) : ℂ :=
  𝔼 n ∈ range N, Complex.exp (-Complex.I*v*schedule (d*n+r)) * f (schedule (d*n+r))

theorem ap_limit {d : ℕ} (hd : 0 < d) (r : ℕ) (g : Gal(F/ℚ)) (v : ℝ) :
    Tendsto (ap d r v (fun t => k.echo jF H t g - k.twice jF H)) atTop
      (𝓝 (k.coeff H g v)) := by
  let p n := schedule (d*n+r)
  let mode (n : ℕ) (y : ℝ) := Complex.exp (Complex.I*(↑(y-v))*p n) * k.coeff H g y
  let blk (N : ℕ) (y : ℝ) := 𝔼 n ∈ range N, mode n y
  have hs (n : ℕ) : HasSum (mode n) (Complex.exp (-Complex.I*v*p n) *
      ↑(k.echo jF H (p n) g - k.twice jF H)) := by
    convert (k.echo_sum jF H (p n) g).mul_left (Complex.exp (-Complex.I*v*p n)) using 1
    funext y
    rw [← mul_assoc, ← Complex.exp_add]
    unfold mode
    push_cast
    ring_nf
  have ht : Tendsto (fun N => ∑' y, blk N y) atTop
      (𝓝 (∑' y, if y = v then k.coeff H g y else 0)) := by
    apply tendsto_tsum_of_dominated_convergence (k.sum_mass jF H).summable
    · intro y
      simpa only [blk,mode,p,← expect_mul,sub_eq_zero,ite_mul,one_mul,zero_mul]
        using (cesaro_schedule hd r (y-v)).mul_const (k.coeff H g y)
    · filter_upwards [eventually_gt_atTop 0] with N hN y
      refine (RCLike.norm_expect_le (K := ℝ)).trans ?_
      simpa [mode,Complex.norm_exp,expect_const (nonempty_range_iff.mpr hN.ne')] using k.coeff_le H g y
  simp only [tsum_ite_eq] at ht
  refine ht.congr (fun N => ?_)
  simp only [blk,ap,expect_eq_sum_div_card]
  exact ((hasSum_sum (fun n _ => hs n)).div_const _).tsum_eq

def test (n : ℕ) : Seam := k.pair jF ⊥ (schedule n) (e.atN n)

/-- Demodulation average, expects centered data as input. -/
def read (L : ℕ → ℝ) (r : Irr Gal(F/ℚ)) (y : ℝ) (N : ℕ) : ℂ :=
  𝔼 n ∈ range N, demod r y (schedule n) (e.atN n) * L n

def centered (n : ℕ) : ℝ := (k.test jF e n).energy - k.twice jF ⊥

lemma read_centered (r : Irr Gal(F/ℚ)) (y : ℝ) :
    Tendsto (read e (k.centered jF e) r y) atTop (𝓝 (mult r y * (k.theta y : ℂ)^2)) := by
  have he : (𝔼 g, r.char g * k.coeff ⊥ g y) = mult r y * (k.theta y : ℂ)^2 := by
    classical
    simp_rw [coeff, color_bot, mul_sum]
    rw [expect_sum_comm]
    simp_rw [mul_left_comm (r.char _) (_ * _), ← mul_expect, expect_eq_sum_div_card,
      div_eq_inv_mul, card_univ, ← Nat.card_eq_fintype_card, r.orthogonality]
    simp
  rw [← he]
  apply e.cesaro
  intro i
  simp_rw [centered, test, e.at_AP]
  refine ((k.ap_limit jF ⊥ (Nat.card_pos (α := Gal(F/ℚ))) i (e i) y).const_mul _).congr fun N => ?_
  rw [ap, mul_expect]
  exact expect_congr rfl (fun n _ => by rw [demod, ← mul_assoc, mul_comm (r.char _)]; rfl)

def Noise (L M : ℕ → ℝ) : Prop :=
  Tendsto (fun N ↦ 𝔼 n ∈ range N, |L n - M n|) atTop (𝓝 0)

lemma Noise.eventually {L M : ℕ → ℝ} (h : ∀ᶠ n in atTop, L n = M n) : Noise L M := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  let f := fun j ↦ |L j - M j|
  have ht : Tendsto (fun N : ℕ ↦ (∑ j ∈ range n, f j) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  rw [expect_eq_sum_div_card, card_range]
  congr 1
  refine sum_subset (range_mono hN) fun j _ hj ↦ ?_
  have : n ≤ j := by simpa using hj
  simp [f, hn j this]

omit [IsGalois ℚ F] in
lemma read_dist (L M : ℕ → ℝ) (r : Irr Gal(F/ℚ)) (y : ℝ) (N : ℕ) :
    dist (read e M r y N) (read e L r y N) ≤ r.d * 𝔼 n ∈ range N, |L n - M n| := by
  rw [read, read, dist_comm, dist_eq_norm, ← expect_sub_distrib, expect_eq_sum_div_card,
    expect_eq_sum_div_card, norm_div, Complex.norm_natCast, ← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (norm_sum_le_of_le _ (fun n _ ↦ ?_)) (by positivity)
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_demod ..) (abs_nonneg _)

theorem read_limit {L : ℕ → ℝ} (h : Noise L (k.centered jF e)) (r : Irr Gal(F/ℚ)) (y : ℝ) :
    Tendsto (read e L r y) atTop (𝓝 (mult r y * (k.theta y : ℂ)^2)) := by
  have hu := Tendsto.const_mul (r.d : ℝ) h
  rw [mul_zero] at hu
  exact (k.read_centered jF e r y).congr_dist
    (squeeze_zero (fun _ ↦ dist_nonneg) (read_dist e _ _ r y) hu)

/-- The measurements have vanishing average absolute error. -/
def Observes (L : ℕ → ℝ) : Prop :=
  Noise L (fun n => (k.test jF e n).energy)

def baseline (L : ℕ → ℝ) : ℝ :=
  limUnder atTop fun N ↦ 𝔼 n ∈ Finset.range N, L n

/-- Demodulation rule for Artin multiplicity. -/
def decode (L : ℕ → ℝ) (r : Irr Gal(F/ℚ)) (y : ℝ) : ℂ :=
  (limUnder atTop (read e (fun n => L n - baseline L) r y)) / (k.theta y : ℂ)^2

variable {k jF e} {L : ℕ → ℝ}

lemma Observes.read_limit (hL : k.Observes jF e L) (r : Irr Gal(F/ℚ)) (y : ℝ) :
    Tendsto (read e (fun n => L n - k.twice jF ⊥) r y) atTop
      (𝓝 (mult r y * (k.theta y : ℂ)^2)) := by
  apply k.read_limit jF
  simpa only [Observes, Noise, centered, sub_sub_sub_cancel_right] using hL

lemma Observes.mean_limit (hL : k.Observes jF e L) :
    Tendsto (fun N ↦ 𝔼 n ∈ range N, L n) atTop
      (𝓝 (k.twice jF ⊥)) := by
  have h := hL.read_limit 1 0
  rw [mult_one_zero, Nat.cast_zero, zero_mul] at h
  unfold read at h
  simp only [demod_one, one_mul, ← Complex.ofReal_expect] at h
  have hr := (Complex.continuous_re.tendsto 0).comp h
  simp only [Complex.zero_re, Function.comp_def, Complex.ofReal_re, expect_sub_distrib] at hr
  have hh := hr.add_const (k.twice jF ⊥)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [expect_const (nonempty_range_iff.mpr hN.ne'), sub_add_cancel]

lemma Observes.decode_eq (hL : k.Observes jF e L) (r : Irr Gal(F/ℚ)) (y : ℝ) :
    k.decode e L r y = mult r y := by
  have hn : (k.theta y : ℂ) ≠ 0 := by exact_mod_cast (k.theta_pos y).ne'
  rw [decode, baseline, hL.mean_limit.limUnder_eq, (hL.read_limit r y).limUnder_eq,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

lemma observes_of_eventually (h : ∀ᶠ n in atTop, L n = (k.test jF e n).energy) :
    k.Observes jF e L := Noise.eventually h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel
