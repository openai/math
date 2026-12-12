module

import all OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.JetLifting
public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.JetLifting

/-!
# Quantitative tinting

Normalized input with an imaginary part ≥ 1 and bounded real part.
Lift i through jets by iterating a cubic fixing ±i with derivative
zero there. Then round as in PeriodBounds.MapConcentration.JetLifting.

 Especially OpenAI release PeriodBounds.MapConcentration.JetLifting; here
modifications.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration OAI.RingTheory PolyAction
open Budget MvPolynomial
open scoped MvPolynomialNorm

variable {ι : Type}

local notation "k" => ℝ
local notation "E" => ℂ

private lemma factor (T : Type) [CommRing T] (σ : ℂ →+* T) (p : T) :
    (p - σ Complex.I)^2 ∣ σ (1/2) * (p^3 + σ 3 * p) - σ Complex.I := by
  let i := σ Complex.I
  have hi : i^2 = -1 := by simp [i, ← map_pow]
  have h : σ (1/2) * 2 = 1 := by
    rw [← map_ofNat σ 2]
    rw [← map_mul]
    norm_num
  refine ⟨σ (1/2) * (p + 2*i), ?_⟩
  rw [map_ofNat]
  change _ - i = (p-i)^2 * _
  linear_combination (σ (1/2) * (3*p - 2*i)) * hi + i * h

private lemma lift_i (a : ι → ℂ) (i : ι) (hi : 1 ≤ (a i).im) (ha : ‖a i‖ ≤ 3) (m : ℕ) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ 3^m ∧ ‖p‖ ≤ 4^(4^m : ℕ) ∧
      OAI.RingTheory.Jet.mk m (shift a 1 (map (algebraMap k E) p)) = algebraMap ℂ _ Complex.I := by
  let J := Jet ι m E
  let I : Ideal J := RingHom.ker OAI.RingTheory.Jet.constant
  let σ := algebraMap ℂ J
  let f := ((OAI.RingTheory.Jet.mk m).comp (shift a 1)).toRingHom.comp (MvPolynomial.map (algebraMap k E))
  have fc (x) : f (C x) = σ x := by simp [f,σ,J]
  suffices ∀ n : ℕ, ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ 3^n ∧ ‖p‖ ≤ 4^(4^n : ℕ) ∧
      f p - σ Complex.I ∈ I^(n+1) by
    obtain ⟨p,h,g,b⟩ := this m
    rw [show I ^ (m+1) = ⊥ from OAI.RingTheory.Jet.ker_constant_pow] at b
    exact ⟨p,h,g,sub_eq_zero.mp (Ideal.mem_bot.mp b)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨C ((a i).im⁻¹) * (X i - C (a i).re),
      (deg_C_mul ..).trans ((totalDegree_sub ..).trans (by simp)), ?_, ?_⟩

    · refine (norm_mul_le ..).trans ?_
      refine (mul_le_mul ?_ (norm_sub_le ..) (norm_nonneg _) (show 0 ≤ (1:ℝ) by norm_num)).trans ?_
      · simpa [abs_of_pos (show 0 < (a i).im by positivity)] using inv_le_one_of_one_le₀ hi
      · simp; linarith [Complex.abs_re_le_norm (a i)]
    · simp [I,RingHom.mem_ker,f,σ, shift_X,J]
      have : ((a i).im : ℂ) ≠ 0 := by exact_mod_cast (show (a i).im ≠ 0 by positivity)
      field_simp
      linear_combination - Complex.re_add_im (a i)
  | succ n ih =>
    obtain ⟨p,h,g,b⟩ := ih
    refine ⟨C (1/2) * (p^3 + C 3 * p), ?_, ?_, ?_⟩
    · rw [pow_succ' _ n]
      exact (deg_C_mul ..).trans ((totalDegree_add ..).trans (max_le
        ((totalDegree_pow ..).trans (by gcongr)) ((deg_C_mul ..).trans (by omega))))
    · let B := (4:ℝ)^(4^n : ℕ)
      have bp : 4 ≤ B := le_self_pow₀ (by norm_num) (by positivity)
      rw [pow_succ 4 n,pow_mul]
      refine (norm_mul_le ..).trans ?_
      rw [norm_C]
      suffices ‖p^3 + C 3 * p‖ ≤ B^3 + 3*B by
        refine (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans ?_
        have : 1 ≤ B := by linarith
        norm_num
        change _ ≤ B^4
        nlinarith [show B ≤ B^3 from le_self_pow₀ this (by decide), show 0 ≤ B^3 by positivity]
      refine (norm_add_le ..).trans (add_le_add
        ((norm_pow_le ..).trans (by gcongr)) ((norm_mul_le ..).trans ?_))
      rw [norm_C, Real.norm_of_nonneg (by norm_num)]
      gcongr
    · rw [map_mul,map_add,map_pow,map_mul,fc,fc,Complex.ofReal_div,Complex.ofReal_one,
        Complex.ofReal_ofNat,Complex.ofReal_ofNat]
      obtain ⟨t,e⟩ := factor J σ (f p)
      rw [e]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right
        (show n + 1 + 1 ≤ (n+1)*2 by omega) (by rw [pow_mul]; exact Ideal.pow_mem_pow b _))

private lemma lifted (a : ι → ℂ) (i : ι) (hi : 1 ≤ (a i).im) (ha : ‖a i‖ ≤ 3) (m : ℕ) :
    ∃ L : ℂ → MvPolynomial ι ℝ,
      (∀ c, OAI.RingTheory.Jet.mk m (shift a 1 (map (algebraMap k E) (L c)) - C c) = 0) ∧
      (∀ c, (L c).totalDegree ≤ 3^m) ∧
      (∀ c, ‖L c‖ ≤ (1+4^(4^m : ℕ))*‖c‖) := by
  obtain ⟨p,d,b,z⟩ := lift_i a i hi ha m
  refine ⟨fun c => C c.re + C c.im * p, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · rw [map_sub, map_add, map_add, map_add, map_mul, map_mul, map_mul, z]
    simp only [map_C,shift_C,OAI.RingTheory.Jet.mk_C,← map_mul,← map_add,Complex.coe_algebraMap,
      Complex.re_add_im,sub_self]
  · exact (totalDegree_add ..).trans (max_le (by simp) ((deg_C_mul ..).trans d))
  · rw [mul_comm,mul_add,mul_one]
    exact (norm_add_le ..).trans (add_le_add (by rw [norm_C]; exact Complex.abs_re_le_norm c)
      ((norm_mul_le ..).trans (mul_le_mul (by rw [norm_C]; exact Complex.abs_im_le_norm c)
        b (norm_nonneg _) (norm_nonneg _))))

@[expose] public def tintCost (m h : ℕ) : ℝ :=
  max (1+4^(4^m : ℕ)) (((3^m + 1)^h : ℕ) : ℝ)

public theorem paint [Fintype ι]
    (a : ι → ℂ) (i : ι) (hi : 1 ≤ (a i).im) (ha : ‖a i‖ ≤ 3) (m : ℕ) :
    let n := 3^m
    let cost := tintCost m (Fintype.card ι)
    ∀ {B : Budget} {r : E} {d : ℕ} {R : ℝ},
      n ≤ d → cost ≤ B 1 → ‖r‖ ≤ 1 → ‖r‖ ^ m ≤ B (-300) →
      1 ≤ R → (∀ i, ‖a i‖ + 1 ≤ R) → R ^ d ≤ B 1 →
      ScaledIntegerApprox B k → Tint B a r d := by
  obtain ⟨L,hL,hn,size⟩ := lifted a i hi ha m
  intro n _ B r d R nd cost hr tiny s ha' hR grid
  obtain ⟨lc, little⟩ := max_le_iff.mp cost
  have small := (Nat.cast_le.mpr (Mon.card_le ι n)).trans little
  obtain ⟨θ, round⟩ := grid
  refine ⟨algebraMap k E θ, fun c hc => ?_⟩
  have bound : B.OK 121 (L c) := (size c).trans
    ((mul_le_mul lc hc.le (norm_nonneg _) (B.pos _).le).trans_eq (B.add ..).symm)
  choose z cheap error using fun i : Mon ι n =>
    round ((L c).coeff i.val) (bound.of (norm_coeff_le ..))
  let f := fromCoeffs z
  have fd : f.totalDegree ≤ n := totalDegree_fromCoeffs _
  have fz (i : Mon ι n) : f.coeff i.val = z i := congrFun (coeffVec_fromCoeffs z) i
  refine ⟨f, fd.trans nd, (c_bound small fd 700 (fun i => (fz i) ▸ cheap i)).mono (by decide), ?_⟩
  let p := map (algebraMap k E) (L c)
  have pd : p.totalDegree ≤ n :=
    (OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly.totalDegree_map_le ..).trans (hn c)
  have pp : B.OK 121 p := bound.of (MvPolynomial.norm_map (norm_algebraMap' E) _).le
  let q := C (algebraMap k E θ) * map (algebraMap ℤ E) f - p
  have qd : q.totalDegree ≤ n :=
    (totalDegree_sub ..).trans (max_le ((deg_C_mul ..).trans
      ((OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly.totalDegree_map_le ..).trans fd)) pd)
  have qq : B.OK (1 + -200) q := c_bound small qd (-200) (fun i => by
    simpa [q, p, coeff_C_mul, coeff_map, fz] using
      (error i).of (norm_algebraMap' E (θ * z i - (L c).coeff i.val)).le)
  have inc {g : MvPolynomial ι E} {t : E} {j : ℤ} (gd : g.totalDegree ≤ n)
      (ht : ‖t‖ ≤ 1) (gg : B.OK j g) : B.OK (j + 1) (shift a t g) := by
    refine (norm_shift_pow s (fun i => (add_le_add le_rfl ht).trans (ha' i))
      (gd.trans nd)).trans ?_
    rw [B.add]
    exact mul_le_mul gg.le hR (by positivity) (B.pos _).le
  have e : B.OK (-140) (shift a r p - C c) := by
    have comp : shift a r = (shift (0 : ι → E) r).comp (shift a 1) := by
      ext; simp [shift_X]
    rw [comp, AlgHom.comp_apply, ← shift_C 0 r c, ← map_sub]
    exact (tail (hL c) hr).trans ((mul_le_mul
      ((inc pd norm_one.le pp).sub hc.C).le tiny (by positivity) (B.pos _).le).trans
        (by rw [← B.add]; exact B.mono (by decide)))
  have h := (inc qd hr qq).add e
  rw [show q = _ - p from rfl, map_sub, map_mul, shift_C, sub_add_sub_cancel] at h
  exact h.mono (by decide)

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
