module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin.Bands
import Mathlib.Analysis.PSeries

/-!
Bright-row primitive decomposition.
Strip integrability via coefficient bounds.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter UpperHalfPlane
open scoped Topology Real ComplexConjugate ModularForm MatrixGroups
attribute [local instance] seven_prime

section Bright

abbrev Spur := {j : ℕ+ // Odd j.val}

def bold (u : Bright) : RowZ := u.val.val

lemma bold_inj : Function.Injective bold := Subtype.val_injective.comp Subtype.val_injective

lemma bold_odd (u : Bright) : Odd (bold u 1) := Int.not_even_iff_odd.mp u.property

def gather (r : Row) (j : Spur) : Bright :=
  ⟨⟨fun i => j.val * r.val i, dvd_mul_of_dvd_right r.property.2 _⟩,
    Int.not_even_iff_odd.mpr ((show Odd (j.val:ℤ) by exact_mod_cast j.property).mul r.odd)⟩

lemma bold_gather (r : Row) (j : Spur) (i) : bold (gather r j) i = j.val * r.val i := rfl

private lemma gcd_gather (r : Row) (j : Spur) :
    Int.gcd (bold (gather r j) 0) (bold (gather r j) 1) = j.val := by
  rw [bold_gather,bold_gather,Int.gcd_mul_left,
    Int.isCoprime_iff_gcd_eq_one.mp r.property.1,mul_one,Int.natAbs_natCast]

private lemma uniq : Function.Injective (Function.uncurry gather) := by
  rintro ⟨r,j⟩ ⟨r',j'⟩ h
  change gather r j = gather r' j' at h
  have e : j.val.val = j'.val.val := by rw [← gcd_gather r j,h,gcd_gather]
  obtain rfl : j = j' := Subtype.ext (Subtype.ext e)
  congr 1
  refine Subtype.ext (funext fun i => ?_)
  apply mul_left_cancel₀ (show (j.val:ℤ) ≠ 0 by exact_mod_cast j.val.pos.ne')
  rw [← bold_gather,← bold_gather,h]

private lemma cover : Function.Surjective (Function.uncurry gather) := by
  intro u
  obtain ⟨g,c,d,hg,he,hc,hd⟩ := Int.exists_gcd_one'
    (Int.gcd_pos_of_ne_zero_right (bold u 0) (show bold u 1 ≠ 0 by obtain ⟨k,h⟩ := bold_odd u; omega))
  have ho := bold_odd u
  rw [hd,Int.odd_mul] at ho
  have cop : IsCoprime (2 : ℤ) g := Int.isCoprime_two_left.mpr ho.2
  have low : (2:ℤ)^5 ∣ bold u 0 := u.val.property
  rw [hc,mul_comm] at low
  let r : Row := ⟨![c,d],Int.isCoprime_iff_gcd_eq_one.mpr he,
    cop.pow_left.dvd_of_dvd_mul_left low⟩
  let j : Spur := ⟨⟨g,hg⟩,show Odd g by exact_mod_cast ho.2⟩
  exact ⟨(r,j),bold_inj (funext (Fin.forall_fin_two.mpr
    ⟨(mul_comm _ c).trans hc.symm,(mul_comm _ d).trans hd.symm⟩))⟩

private def scatter : Row × Spur ≃ Bright := Equiv.ofBijective _ ⟨uniq,cover⟩

lemma trail (r : Row) (j : Spur) :
    move (stair r) ![0,j.val] = bold (gather r j) := by
  funext i
  rw [move_eq,stair_bottom,bold_gather]
  simp

lemma p_sum {r : ℝ} (hr : 1 < r) : Summable (fun j : ℕ+ => 1 / (j:ℝ)^r) :=
  (Real.summable_one_div_nat_rpow.mpr hr).subtype _

def axle (s : ℂ) (j : ℕ+) : ℂ :=
  if Odd j.val then X j.val / (j:ℂ)^(1+2*s) else 0

def rollX (s : ℂ) := ∑' j, axle s j

variable {s : ℂ}

lemma rollX_sum (hs : s ∈ high) : HasSum (axle s) (rollX s) := by
  have ht : 1 < 1 + 2*s.re := by linarith [hs.1]
  refine ((p_sum ht).of_norm_bounded (fun j => ?_)).hasSum
  rw [axle]
  split
  · rw [norm_div,Complex.norm_natCast_cpow_of_pos j.pos]
    simp only [Complex.add_re,Complex.mul_re,Complex.one_re,Complex.re_ofNat,Complex.im_ofNat,
      zero_mul,sub_zero]
    gcongr
    exact X_bound _
  · rw [norm_zero]; positivity

lemma rollX_spur (hs : s ∈ high) : HasSum (fun j : Spur => axle s j.val) (rollX s) :=
  (hasSum_subtype_iff_of_support_subset (f := axle s) (s := {j : ℕ+ | Odd j.val})
    (fun _ h => by by_contra e; exact h (_root_.ite_eq_right e))).mpr (rollX_sum hs)

/-- Factor to pair with weight two. -/
def lace (f : ℍ → ℂ) (z : ℍ) : ℂ := (z.im:ℂ)^2 * conj (f z)

lemma lace_cont {f} (hf : Continuous f) : Continuous (lace f) :=
  ((Complex.continuous_ofReal.comp continuous_im).pow _).mul (Complex.continuous_conj.comp hf)

lemma lace_move {f f' : ℍ → ℂ} {g : GroupZ} (h : f ∣[(2:ℤ)] g = f') (z : ℍ) :
    lace f (g • z) * factor g z ^ 2 = lace f' z := by
  rw [lace,lace,im_smul_c,(slash_two_iff ..).mp h z,map_mul,map_pow]
  have ha := factor_ne g z
  have hb : conj (factor g z) ≠ 0 := by simpa using ha
  field_simp

def plume (f : ℍ → ℂ) (s : ℂ) (z : ℍ) : ℂ :=
  (z.im:ℂ)^s * thetaOdd z * lace f z

def chute (f : ℍ → ℂ) (s : ℂ) (z : ℍ) : ℂ :=
  rollX s * plume f s z

lemma chute_cont {f} (hf : Continuous f) : Continuous (chute f s) :=
  continuous_const.mul ((((Complex.continuous_ofReal.comp continuous_im).cpow continuous_const
    (fun z => Complex.ofReal_mem_slitPlane.mpr z.im_pos)).mul odd_control.holo.continuous).mul
    (lace_cont hf))

lemma chute_period {f} (hf : Period 1 f) : Period 1 (chute f s) := by
  intro z
  unfold chute plume lace
  rw [hf,odd_period]
  simp

private lemma axle_plume (f : ℍ → ℂ) (s : ℂ) (z : ℍ) (j : Spur) :
    axle s j.val * plume f s z =
      crest ![0,j.val] z * K ![0,j.val] s z * lace f z := by
  rw [axle,_root_.ite_eq_left j.property, plume,crest_axis,
    K_axis j.val _ (by rfl) (by rfl), Int.cast_natCast]
  ring

private lemma axle_move {f} (hf : Invariant grp 2 f)
    (s : ℂ) (z : ℍ) (r : Row) (j : Spur) :
    axle s j.val * plume f s (stair r • z) =
      crest (bold (gather r j)) z * K (bold (gather r j)) s z * lace f z := by
  rw [axle_plume,crest_move (mezzo (stair_mem r)),K_move,trail,
    ← lace_move (hf _ (stair_mem r)) z]
  ring

lemma chute_sum {f} (hf : Invariant grp 2 f) (hs : s ∈ high) (z : ℍ) :
    HasSum (fun r : Row => chute f s (stair r • z)) (2 * ((F s z - bleed s z) * lace f z)) := by
  rw [← mul_assoc]
  have h := scatter.hasSum_iff.mpr ((bright_sum hs z).mul_right (lace f z))
  exact h.prod_fiberwise fun r => ((rollX_spur hs).mul_right (plume f s (stair r • z))).congr_fun
    (fun j => (axle_move hf s z r j).symm)

lemma bleed_trunc {f} (hf : Invariant grp 2 f) (hc : Continuous f)
    (hd : f ∣[(2:ℤ)] deck = -f) (hs : s ∈ high) (T : ℝ) :
    trunc T (fun z => bleed s z * lace f z) = 0 := by
  refine trunc_anti (F := fun z => bleed s z * lace f z) ((bleed_cont hs).mul (lace_cont hc)) ?_ ?_ T
  · rw [invariant_zero_iff]
    intro g hg z
    rw [bleed_move hs (mezzo hg),mul_assoc,mul_comm _ (lace f (g • z)), lace_move (hf _ hg)]
  · intro z
    rw [bleed_move hs deck_mem,mul_assoc,mul_comm _ (lace f (deck • z)),lace_move hd]
    simp [lace]

open MeasureTheory Set

def zone (f : ℍ → ℂ) (s : ℂ) :=
  ∫ t : ℝ in Ioi 0, band t (chute f s) / (t:ℂ)^2

lemma roll_zone {f} (hf : Invariant grp 2 f) (hc : Continuous f)
    (hd : f ∣[(2:ℤ)] deck = -f) (hs : s ∈ high)
    (hi : IntegrableOn (chute f s) stripe) :
    Tendsto (fun T => trunc T (fun z => (z.im:ℂ)^2 * F s z * conj (f z))) atTop
      (𝓝 (zone f s)) := by
  let u z := (F s z - bleed s z) * lace f z
  let v z := bleed s z * lace f z
  have hu : Continuous u :=
    ((F_calm.soft.continuous ⟨s, lower hs⟩).sub (bleed_cont hs)).mul (lace_cont hc)
  have hv : Continuous v := (bleed_cont hs).mul (lace_cont hc)
  have eq : (fun z : ℍ => (z.im:ℂ)^2 * F s z * conj (f z)) = fun z => u z + v z := by
    funext z; unfold u v lace; ring
  have e T : trunc T v = 0 := bleed_trunc hf hc hd hs T
  rw [eq]
  simp_rw [trunc_add hu hv,e,add_zero]
  exact unfolding hu (chute_cont hc) (chute_period hf.period_one) hi (chute_sum hf hs)

end Bright

section Chute

open Function.Periodic

def LinearSize (a : ℕ → ℂ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖a n‖ ≤ C * n

lemma strobe_linear : LinearSize strobe := by
  refine ⟨2,by norm_num,fun n => ?_⟩
  rw [strobe]
  split
  · rw [norm_zero]; positivity
  rename_i ho
  rw [normCount,_root_.ite_eq_right (show n ≠ 0 by rintro rfl; simp at ho)]
  change ‖2 * sigma n‖ ≤ _
  rw [norm_mul,Complex.norm_ofNat,sigma]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ n.divisors, (1:ℝ) := Finset.sum_le_sum (fun _ _ => X_bound _)
    _ ≤ n := by simpa using Nat.card_divisors_le_self n

variable {f : ℍ → ℂ} {a : ℕ → ℂ}

lemma LinearSize.zero (h : LinearSize a) : a 0 = 0 := by
  obtain ⟨_,_,h⟩ := h
  simpa using h 0

lemma plus_series (hf : QSeries 1 f a) (ha : a 0 = 0) (z : ℍ) :
    HasSum (fun n : ℕ+ => a n * qParam 1 z ^ n.val) (f z) :=
  (hasSum_pnat_iff (f := fun n => a n * qParam 1 z ^ n)).mpr (by simpa [ha] using hf z)

open Real in
private lemma qtail (z : ℍ) (n : ℕ+) (k : ℕ) :
    ((n:ℝ) * z.im)^k * ‖qParam 1 z ^ n.val‖ ≤ k.factorial := by
  have hn : 0 < (n:ℝ) := by positivity
  have ht := z.im_pos
  rw [norm_pow,norm_qParam,coe_im,div_one,← exp_nat_mul]
  apply le_trans (b := ((n:ℝ)*z.im)^k * exp (-((n:ℝ)*z.im)))
  · gcongr
    linarith only [mul_nonneg (mul_nonneg hn.le ht.le)
      (show 0 ≤ 2*π-1 by linarith [two_le_pi])]
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity),mul_comm _ (exp _)]
  exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (by positivity) _)

lemma cuff (hf : QSeries 1 f a) (ha : LinearSize a) (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, z.im^(k+1) * ‖f z‖ ≤ C := by
  have hz := ha.zero
  obtain ⟨A,hA,ha⟩ := ha
  have hs : Summable (fun n : ℕ+ => 1 / (n:ℝ)^k) := by
    have : 1 < (k:ℝ) := by exact_mod_cast Nat.lt_of_succ_le hk
    simpa only [Real.rpow_natCast] using p_sum this
  let B := A * ↑(k+1).factorial
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B * ∑' n : ℕ+, 1 / (n:ℝ)^k, by positivity, fun z => ?_⟩
  have ht := z.im_pos
  rw [← Complex.norm_of_nonneg (show 0 ≤ z.im^(k+1) by positivity), ← norm_mul]
  refine ((plus_series hf hz z).mul_left _).norm_le_of_bounded (hs.hasSum.mul_left B) (fun n => ?_)
  rw [norm_mul,Complex.norm_of_nonneg (by positivity),norm_mul,← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ z.im^(k+1) * ((A*n) * ‖qParam 1 z ^ n.val‖) * n.val^k := by
      gcongr
      exact ha _
    _ = A * (((n:ℝ)*z.im)^(k+1) * ‖qParam 1 z ^ n.val‖) := by ring
    _ ≤ B := mul_le_mul_of_nonneg_left (qtail ..) hA

variable {s : ℂ}

lemma chute_integrable (hf : QSeries 1 f a) (ha : LinearSize a) (hs : s ∈ high) :
    MeasureTheory.IntegrableOn (chute f s) stripe := by
  refine integrableOn_stripe (chute_cont (hf.holo zero_lt_one).continuous) ?_
  obtain ⟨A,hA,a⟩ := cuff hf ha 2 le_rfl
  obtain ⟨B,hB,b⟩ := cuff odd_series strobe_linear 2 le_rfl
  obtain ⟨C,hC,c⟩ := cuff hf ha 5 (by decide)
  obtain ⟨D,hD,d⟩ := cuff odd_series strobe_linear 5 (by decide)
  refine ⟨‖rollX s‖ * max (B*A) (D*C), fun z => ?_⟩
  have ht := z.im_pos
  rw [chute,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [plume,lace,norm_mul,norm_mul,norm_mul,norm_pow, Complex.norm_conj,
    Complex.norm_of_nonneg ht.le,Complex.norm_cpow_eq_rpow_re_of_pos ht]
  rcases le_total z.im 1 with hz|hz
  · rw [min_eq_left (pow_le_one₀ ht.le hz)]
    have h : z.im ^ s.re ≤ z.im ^ 6 := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge ht hz
      norm_num; linarith [hs.1]
    calc
      _ ≤ z.im^6 * ‖thetaOdd z‖ * (z.im^2 * ‖f z‖) := by gcongr
      _ = (z.im^3 * ‖thetaOdd z‖) * (z.im^3 * ‖f z‖) * z.im^2 := by ring
      _ ≤ B*A*z.im^2 := by gcongr; exact b z; exact a z
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
  · rw [min_eq_right (one_le_pow₀ hz),mul_one]
    have h : z.im ^ s.re ≤ z.im ^ 10 := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hz
      norm_num
      linarith [(Complex.re_le_norm s).trans hs.2.le]
    calc
      _ ≤ z.im^10 * ‖thetaOdd z‖ * (z.im^2 * ‖f z‖) := by gcongr
      _ = (z.im^6 * ‖thetaOdd z‖) * (z.im^6 * ‖f z‖) := by ring
      _ ≤ D*C := by gcongr; exact d z; exact c z
      _ ≤ _ := le_max_right ..

end Chute

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
