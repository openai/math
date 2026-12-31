module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Wave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Lid
import OAI.NumberTheory.Langlands.FundamentalCurve.WaveSeed
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.TimeMode.SmallProjection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Leakage of interval waves

Each resonant frequency has an explicit inverse-distance error bound,
square summable on the spectrum.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ

open Analysis.Langlands
open _root_.MeasureTheory TimeGroup ArithmeticIntersections Filter Topology
open scoped Frobenius ENNReal
variable {G : Type} [Group G] [TopologicalSpace G]
open Set TimeMode
open scoped ComplexConjugate

variable {M : UDual G → Measure ℝ}

open scoped Classical in
@[expose] public def leak (p q : TimeMode G) : ℝ :=
  if q.1 = p.1 then 2 / |q.2 - p.2| else 0

public lemma leak_nn (p q : TimeMode G) : 0 ≤ leak p q := by unfold leak; split <;> positivity

public lemma lid_leak (hs : WaveSpectrum M) (p : TimeMode G) : Lid M (leak p) := by
  let c := ∑' t : (M p.1).support, ((t.val - p.2)⁻¹) ^ 2
  have c0 : 0 ≤ c := tsum_nonneg fun _ => sq_nonneg _
  let d := 2 * (1 + (1 + |p.2|) * √c)
  have hd : 0 ≤ d := by unfold d; positivity
  apply ((lid_rad hs p.1).mul hd).smaller (leak_nn _)
  intro q hq
  rw [leak, rad]
  split
  · rename_i he
    let t : (M p.1).support := ⟨q.2, he ▸ (hs.costly _).mpr hq⟩
    have hb : 1 / |q.2 - p.2| ≤ √c := by
      apply Real.le_sqrt_of_sq_le
      rw [one_div, ← abs_inv, sq_abs]
      exact (hs.summable ..).le_tsum t (fun _ _ => sq_nonneg _)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rcases eq_or_ne (q.2 - p.2) 0 with hz | hz
    · simpa [hz]
    unfold d
    have g : 0 < |q.2 - p.2| := abs_pos.mpr hz
    rw [div_le_iff₀ g] at hb
    rw [div_mul_eq_mul_div, div_le_iff₀ g]
    linarith [abs_sub_abs_le_abs_sub q.2 p.2,
      mul_le_mul_of_nonneg_left hb (abs_nonneg p.2)]
  · rw [mul_zero]

@[expose] public def spill (p q : TimeMode G) : ℝ :=
  leak (triv G) q + leak p q + leak p q.dual

public lemma spill_nn (p q : TimeMode G) : 0 ≤ spill p q :=
  add_nonneg (add_nonneg (leak_nn ..) (leak_nn ..)) (leak_nn ..)

public lemma lid_spill (hs : WaveSpectrum M) (p : TimeMode G) : Lid M (spill p) :=
  ((lid_leak hs _).add (lid_leak hs p)).add ((lid_leak hs p).dual hs)

namespace Band
variable (I : Band)

def win : ℝ → ℝ := (Ioo I.l I.r).indicator (fun _ => I.len⁻¹)

lemma int : Integrable I.win :=
  (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by simp))

lemma ft_zero : angFT (fun x => (I.win x : ℂ)) 0 = 1 := by
  simp [angFT, laplace, integral_complex_ofReal, win, integral_indicator measurableSet_Ioo,
    Real.volume_real_Ioo, show I.r - I.l = I.len from rfl, I.pos.le, I.pos.ne']

lemma ft {t : ℝ} (ht : t ≠ 0) :
    ‖angFT (fun x => (I.win x : ℂ)) t‖ ≤ 2 / |t| * I.len⁻¹ := by
  unfold angFT laplace
  let c := Complex.I * t
  let e (x : ℝ) := Complex.exp (c * x)
  have h (x : ℝ) : e x • (I.win x : ℂ) =
      (Ioo I.l I.r).indicator (fun y => e y * I.len⁻¹) x := by
    simp only [win, indicator_apply]
    split <;> simp
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht)
  change ‖∫ x, e x • (I.win x : ℂ)‖ ≤ _
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioo, integral_mul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sub_nonneg.mp I.pos.le)]
  unfold e
  rw [integral_exp_mul_complex hc, norm_mul, Complex.norm_real, norm_inv,
    Real.norm_of_nonneg I.pos.le, norm_div,
    show ‖c‖ = |t| by simp [c]]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr I.pos.le)
  apply div_le_div_of_nonneg_right ((norm_sub_le ..).trans _) (abs_nonneg t)
  norm_num [Complex.norm_exp, c]

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (p : TimeMode G) (A : p.Mat)

lemma exact_seed : atMode (seed p A I.win) p = A := by
  rw [atMode, sample_seed _ _ I.int, sub_self, ft_zero, UDual.fourier_poly, one_smul]

lemma off_seed {b : ℝ} (hb : ‖A‖ ≤ b)
    {q : TimeMode G} (hq : q ≠ p) :
    ‖atMode (seed p A I.win) q‖ ≤ b / I.len * leak p q := by
  rcases p with ⟨ρ, t⟩
  rcases q with ⟨σ, u⟩
  simp only [atMode, leak]
  split
  · subst σ
    have ne : u - t ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
    erw [sample_seed _ _ I.int, UDual.fourier_poly, norm_smul]
    apply le_trans (mul_le_mul (I.ft ne) hb (norm_nonneg _) (by have := I.pos; positivity))
    exact le_of_eq (by ring)
  · erw [sample_seed_ne _ _ I.int (by assumption), norm_zero, mul_zero]

end Band

@[expose] public def gain (p : TimeMode G) : ℝ :=
  1 / (p.orbitCard * (p.dim : ℝ) ^ 2)

namespace Wave
variable {p : TimeMode G} (w : Wave p)

def A : p.Mat := (1 / (2 * (p.dim : ℝ) ^ 2)) • star w.c

def ac := seed p w.A w.I.win

def dc := seed (triv G) (w.b • 1) w.I.win

lemma norm_A : ‖w.A‖ ≤ w.b := by
  rw [A, norm_smul, Real.norm_of_nonneg (by positivity), norm_star,
    one_div, ← div_eq_inv_mul]
  have hd : (1 : ℝ) ≤ p.dim := by exact_mod_cast p.dim_pos
  have : √(p.dim : ℝ) ≤ 2 * (p.dim : ℝ) ^ 2 := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ (p.dim : ℝ)) |>.mpr (by nlinarith)).trans
    nlinarith
  apply le_trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) this)
  linarith [w.adj, w.b_nn]

lemma ac_trace (z : TimeGroup G) :
    w.ac z = w.I.win z.1.toAdd * (p.ρ z * star w.c).trace / (2 * p.dim) := by
  have hd : (p.dim : ℂ) ≠ 0 := by exact_mod_cast p.dim_pos.ne'
  rw [ac, seed, UDual.poly_apply, A, smul_mul_assoc, Matrix.trace_smul,
    Matrix.trace_mul_comm (p.ρ z), p.ρ_apply, mul_smul_comm _ (star w.c), Matrix.trace_smul,
    Complex.real_smul, smul_eq_mul]
  push_cast
  field_simp

lemma dc_const (z : TimeGroup G) :
    w.dc z = w.I.win z.1.toAdd * w.b := by
  rw [dc, seed, UDual.poly_apply, smul_mul_assoc, one_mul, Matrix.trace_smul, Complex.real_smul]
  change timeChar _ _ * _ * (_ * (_ * (1 : UDual G).char z.2)) = _
  simp

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma split_signal : w.val.csig = w.dc + w.ac + fun z => conj (w.ac z) := by
  funext z
  have he : w.val.csig z = ((w.I.win z.1.toAdd * (w.b + w.cross z) : ℝ) : ℂ) := by
    simp [LProfile.csig, signal, Band.win, indicator_apply, ite_mul]
  simp only [Pi.add_apply, he, cross, dc_const, ac_trace]
  push_cast
  rw [map_div₀, map_mul, map_mul, Complex.conj_ofReal, map_ofNat, map_natCast,
    Complex.re_eq_add_conj]
  ring

lemma int_ac : Integrable w.ac (kappa G) := integrable_seed _ _ w.I.int

lemma split_coord (q : TimeMode G) :
    star (w.val.coord q) = atMode w.dc q + atMode w.ac q +
      atMode (fun z => conj (w.ac z)) q := by
  have hd : Integrable w.dc (kappa G) := integrable_seed _ _ w.I.int
  rw [← atMode_csig, split_signal,
    atMode_add _ (hd.add w.int_ac) (integrable_conjugate w.int_ac),
    atMode_add _ hd w.int_ac]

lemma off_dc {q : TimeMode G} (hne : q ≠ triv G) :
    ‖atMode w.dc q‖ ≤ w.b / w.I.len * leak (triv G) q := by
  refine w.I.off_seed _ _ ?_ hne
  rw [norm_smul, Real.norm_of_nonneg w.b_nn, ← ρ_triv (z := 1), norm_ρ,
    dim_triv, Nat.cast_one, Real.sqrt_one, mul_one]

lemma off_conj {q : TimeMode G} (hne : q ≠ p.dual) :
    ‖atMode (fun z => conj (w.ac z)) q‖ ≤ w.b / w.I.len * leak p q.dual := by
  rw [norm_atMode_conj _ w.int_ac]
  exact w.I.off_seed _ _ w.norm_A (by rintro rfl; simp at hne)

lemma ac_selfDual (h : p.SelfDual) :
    atMode (fun z => conj (w.ac z)) p = w.A := by
  have hm : w.A ∈ p.alg := p.alg.smul_mem (star_mem w.mem) _
  have hc := conjPair_atMode p p w.int_ac
  unfold ac at hc
  rw [w.I.exact_seed] at hc
  have e := URep.ConjPair.right_unique h.conj_char hc (conjPair_self hm)
  exact e

public theorem off_coord {q : TimeMode G} (hq : q ≠ triv G) (hq' : q ≠ p)
    (hq'' : q ≠ p.dual) :
    ‖w.val.coord q‖ ≤ w.b / w.I.len * spill p q := by
  rw [← norm_star, split_coord, spill, mul_add, mul_add]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (w.off_dc hq)
      (w.I.off_seed _ _ w.norm_A hq'))) (w.off_conj hq''))

public theorem at_coord (hp : p ≠ triv G) :
    ‖w.val.coord p - gain p • w.c‖ ≤ w.b / w.I.len * spill p p := by
  have e : atMode w.ac p = w.A := w.I.exact_seed ..
  rw [← norm_star, star_sub, star_smul, star_trivial (gain p), split_coord, e, spill,
    show leak p p = 0 by simp [leak], add_zero, mul_add]
  unfold gain orbitCard
  split
  · rename_i h
    rw [w.ac_selfDual h, add_assoc, A, ← add_smul,
      show 1 / (2 * (p.dim : ℝ) ^ 2) + 1 / (2 * (p.dim : ℝ) ^ 2) =
        1 / (↑(1 : ℕ) * (p.dim : ℝ) ^ 2) by push_cast; ring,
      add_sub_cancel_right, p.selfDual_iff.mp h, show leak p p = 0 by simp [leak],
      mul_zero, add_zero]
    exact w.off_dc hp
  · rename_i h
    rw [A, Nat.cast_ofNat, add_right_comm, add_sub_cancel_right]
    exact (norm_add_le ..).trans (add_le_add (w.off_dc hp)
      (w.off_conj (Ne.symm (mt p.selfDual_iff.mpr h))))

end Wave

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
