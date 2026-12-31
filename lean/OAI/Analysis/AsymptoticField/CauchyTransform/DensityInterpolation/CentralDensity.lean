module

public import OAI.Analysis.AsymptoticField.CauchyTransform.BoundaryValue
public import OAI.Analysis.AsymptoticField.ElemJet
public import OAI.Analysis.AsymptoticField.Derivative
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
import OAI.Analysis.AsymptoticField.MVT
import Mathlib.Analysis.Calculus.Deriv.Pow


open OAI.Analysis.AsymptoticField.FourierTransform OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace CauchyTransform.DensityInterpolation

open Set Filter Topology
open scoped FastCol

variable [Scale]

section Units
variable {x y : 𝓡}

/-- Positive, valuation norm one. -/
structure PosU (x : 𝓡) : Prop where
  pos : 0 < x
  norm : ‖x‖ = 1

namespace PosU

theorem one : PosU 1 := ⟨one_pos, norm_one⟩

theorem ofNat (n : ℕ) [n.AtLeastTwo] : PosU (ofNat(n)) :=
  ⟨Nat.ofNat_pos, norm_ofNat_col n⟩

theorem min (hx : PosU x) (hy : PosU y) : PosU (min x y) := (min_choice x y).elim
  (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)

theorem max (hx : PosU x) (hy : PosU y) : PosU (max x y) := (max_choice x y).elim
  (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)

theorem mul (hx : PosU x) (hy : PosU y) : PosU (x * y) :=
  ⟨mul_pos hx.pos hy.pos, by rw [norm_mul, hx.norm, hy.norm, one_mul]⟩

theorem div (hx : PosU x) (hy : PosU y) : PosU (x / y) :=
  ⟨div_pos hx.pos hy.pos, by rw [norm_div, hx.norm, hy.norm, div_one]⟩

theorem half (hx : PosU x) : PosU (x / 2) := hx.div (.ofNat 2)

theorem lt (hx : PosU x) (hy : ‖y‖ < 1) : y < x := by
  simpa [abs_of_pos hx.pos] using abs_large (hy.trans_eq hx.norm.symm)

theorem of_le (hx : PosU x) (h : x ≤ y) (hy : ‖y‖ ≤ 1) : PosU y :=
  ⟨hx.pos.trans_le h, le_antisymm hy (hx.norm.ge.trans (norm_mono hx.pos.le h))⟩

theorem norm_le (hx : PosU x) (h : |y| ≤ x) : ‖y‖ ≤ 1 := by
  rw [← norm_abs_eq_norm, ← hx.norm]
  exact norm_mono (abs_nonneg _) h

theorem add_nonneg (hx : PosU x) (hy : 0 ≤ y) (hy' : ‖y‖ ≤ 1) : PosU (x + y) :=
  hx.of_le (le_add_of_nonneg_right hy) (by trop [hx.norm, hy'])

theorem add (hx : PosU x) (hy : PosU y) : PosU (x + y) :=
  hx.add_nonneg hy.pos.le hy.norm.le

end PosU

end Units

section Local
variable {q : 𝓡 → 𝓒} {x y δ : 𝓡}

theorem exists_bound (hq : NearlyInternal q) (δ : 𝓡) (h : ∀ x, ‖q x‖ ≤ 1) :
    ∃ C, PosU C ∧ ∀ x, |x| ≤ δ → cabs (q x) ≤ C := by
  by_cases hem : (Icc (-δ) δ).Nonempty
  · obtain ⟨x, _, hx⟩ := kSet_Icc.exists_isMaxOn hem
      ((ni_cabs.after hq).mono (subset_univ _))
    refine ⟨_, PosU.one.add_nonneg (cabs_nonneg (q x)) (by simpa using h x), fun y hy =>
      le_trans (hx (abs_le.mp hy)) (le_add_of_nonneg_left zero_le_one)⟩
  · exact ⟨_, .one, fun x hx => (hem ⟨x, abs_le.mp hx⟩).elim⟩

theorem exists_lip (hq : Regular q) (hj : ∀ x, JetBound (cap 1) q x 1) (δ : 𝓡) :
    ∃ C, PosU C ∧ ∀ x, |x| ≤ δ → ∀ y, |y| ≤ δ → cabs (q x - q y) ≤ C * |x - y| := by
  obtain ⟨C, hc, hb⟩ := exists_bound (hq.cd uniqueDiffOn_univ 1).ni δ
    (fun x => ((hj x).cd norm_one.le).norm)
  refine ⟨C, hc, fun y hy x hx => ?_⟩
  -- Project on the direction of displacement.
  let w := star (q y - q x)
  have hp := (hq.mul (.const w)).cre.ni.mono (subset_univ (uIcc x y))
  obtain ⟨t, ht, he⟩ := hp.mvt (f' := fun t => cre (D q t * w))
    (fun a _ => cre.hasFDerivAt.comp_hasDerivAt a ((derivD hq a).mul_const w))
  rw [← map_sub, ← sub_mul, mul_star_eq_cabs_sq, ← map_pow, cre_ofReal] at he
  rcases le_or_gt (cabs (q y - q x)) 0 with h | h
  · exact h.trans (mul_nonneg hc.pos.le (abs_nonneg _))
  apply le_of_mul_le_mul_right _ h
  rw [← sq, he, mul_right_comm C]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply le_trans (abs_cre_le_cabs _)
  rw [cabs_mul, cabs_star]
  exact mul_le_mul_of_nonneg_right
    (hb t (abs_le.mpr (uIcc_subset_Icc (abs_le.mp hx) (abs_le.mp hy) ht))) h.le

theorem norm_diff_zero (hq : Regular q) (hj : ∀ x, JetBound (cap 1) q x 1)
    (x : 𝓡) : ‖q x - q 0‖ ≤ ‖x‖ := by
  obtain ⟨C, hc, h⟩ := exists_lip hq hj |x|
  simpa [hc.norm, norm_abs_eq_norm] using norm_mono (cabs_nonneg _) (h x le_rfl 0 (by simp))

theorem small_diff_zero (hq : Regular q) (hj : ∀ x, JetBound (cap 1) q x 1)
    {ε : 𝓡} (he : PosU ε) :
    ∃ δ, PosU δ ∧ δ ≤ 1 ∧ ∀ x, |x| ≤ δ → cabs (q x - q 0) ≤ ε := by
  obtain ⟨C, hc, h⟩ := exists_lip hq hj 1
  refine ⟨_, PosU.one.min (he.div hc), min_le_left _ _, fun x hx => ?_⟩
  apply le_trans (h x (le_min_iff.mp hx).1 0 (by simp))
  rw [sub_zero, mul_comm, ← le_div_iff₀ hc.pos]
  exact (le_min_iff.mp hx).2

end Local

section Small
variable {f g : 𝓡 → 𝓡} {A B : ℝ}

theorem Small.mono (hf : Small f A) (h : A ≤ B) : Small f B :=
  ⟨hf.reg, hf.short, fun x => (hf.jetNorm x).mono h⟩

theorem Small.zero : Small 0 0 :=
  ⟨.const 0, by intro x; exact fun _ => rfl, fun _ => (JetBound.const 0).mono (by simp)⟩

theorem Small.add (hf : Small f A) (hg : Small g A) : Small (f + g) A :=
  ⟨hf.reg.add hg.reg, hf.short.add hg.short,
    fun x => ((hf.jetNorm x).add (hg.jetNorm x)).mono (max_le le_rfl le_rfl)⟩

theorem Small.sub (hf : Small f A) (hg : Small g A) : Small (f - g) A :=
  ⟨hf.reg.sub hg.reg, hf.short.sub hg.short,
    fun x => ((hf.jetNorm x).sub (hg.jetNorm x)).mono (max_le le_rfl le_rfl)⟩

theorem Small.smul (hf : Small f A) (c : 𝓡) : Small (c • f) (‖c‖ * A) :=
  ⟨(RegularOn.const c).mul hf.reg, hf.short.smul c, fun x => (JetBound.const c).mul (hf.jetNorm x)⟩

theorem cjet_dilate {a : 𝓡} (ha : ‖a‖ = 1) {x : 𝓡} (h : JetBound (cap 1) f (a * x) A) :
    JetBound (cap 1) (fun y => f (a * y)) x A := by
  have hm : MapsTo (a * ·) (cap 1) (cap 1) := fun v (hv : ‖v‖ ≤ 1) =>
    show ‖a * v‖ ≤ 1 by simpa [ha]
  have h' := (zero_add (a * x)).symm ▸ h
  simpa only [zero_add] using h'.comp_affine_one 0 a hm

theorem Small.dilate (hf : Small f A) {a : 𝓡} (ha : ‖a‖ = 1) : Small (fun y => f (a * y)) A := by
  refine ⟨hf.reg.after ((RegularOn.const _).mul .id), fun y hy => ?_, fun x =>
    cjet_dilate ha (hf.jetNorm _)⟩
  exact hf.short (by simpa [ha])

abbrev dn (n : ℕ) (q : 𝓡 → 𝓒) : 𝓡 → 𝓒 :=
  cds univ (List.replicate n 1) q

/-- Response jet. -/
abbrev J (n : ℕ) (f : 𝓡 → 𝓡) : 𝓒 := dn n (densityResponse f) 0

theorem Small.norm_J (hf : Small f A) (n : ℕ) : ‖J n f‖ ≤ A :=
  ((hf.jetNorm_densityResponse 0).cds _
    (fun _ hv => (List.eq_of_mem_replicate hv).symm ▸ norm_one.le)).norm

theorem Small.J_add (hf : Small f A) (hg : Small g B) (n : ℕ) :
    J n (f + g) = J n f + J n g := by
  unfold J
  rw [densityResponse_add hf.rtest hg.rtest]
  exact ((regular_densityResponse hf.rtest).regAt univ_mem).cdr.cds_add
    ((regular_densityResponse hg.rtest).regAt univ_mem).cdr _

theorem Small.J_sub (hf : Small f A) (hg : Small g B) (n : ℕ) :
    J n (f - g) = J n f - J n g := by
  unfold J
  rw [densityResponse_sub hf.rtest hg.rtest]
  exact ((regular_densityResponse hf.rtest).regAt univ_mem).cdr.cds_sub
    ((regular_densityResponse hg.rtest).regAt univ_mem).cdr _

theorem J_zero (n : ℕ) : J n 0 = 0 :=
  norm_le_zero_iff.mp (Small.zero.norm_J n)

/-- Positive change of scale preserving response values. -/
def shrink (a : 𝓡) (f : 𝓡 → 𝓡) : 𝓡 → 𝓡 :=
  a • (fun x => f (a⁻¹ * x))

theorem Small.shrink (hf : Small f A) {a : 𝓡} (ha : PosU a) : Small (shrink a f) A :=
  ((hf.dilate (by rw [norm_inv, ha.norm, inv_one])).smul a).mono (by rw [ha.norm, one_mul])

theorem Small.densityResponse_shrink (hf : Small f A) {a : 𝓡} (ha : PosU a) (x : 𝓡) :
    densityResponse (DensityInterpolation.shrink a f) x = densityResponse f (a⁻¹ * x) := by
  have h : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha.norm, inv_one]
  rw [DensityInterpolation.shrink, densityResponse_smul (hf.dilate h).rtest,
    Pi.smul_apply, densityResponse_dilate hf.rtest (inv_pos.mpr ha.pos),
    smul_inv_smul₀ ha.pos.ne']

theorem Small.J_shrink (hf : Small f A) {a : 𝓡} (ha : PosU a) (n : ℕ) :
    J n (DensityInterpolation.shrink a f) = a⁻¹ ^ n • J n f := by
  let v := List.replicate n (1 : 𝓡)
  have hr (x : 𝓡) : RegularAt (densityResponse f) x :=
    (regular_densityResponse hf.rtest).regAt univ_mem
  unfold J dn
  rw [funext (hf.densityResponse_shrink ha)]
  refine Eq.trans ?_ (Eq.trans ((hr 0).cdr.cds_smul_dirs v a⁻¹) (by simp [v]))
  let T := a⁻¹ • ContinuousLinearMap.id 𝓡 𝓡
  simpa only [map_zero] using! CDR.cds_comp_clm T (hr (T 0)).cdr v

end Small

open GaussianCFT

local notation "L" => clogN
local notation "tau" => (2 * cpi : 𝓡)

theorem tau_unit : PosU tau := ⟨two_mul_cpi_pos, norm_two_mul_cpi⟩

def jump : 𝓒 := -cI * tau

theorem norm_jump : ‖jump‖ = 1 := by
  rw [jump, norm_mul, norm_neg, norm_cI, norm_coe_two_mul_cpi, one_mul]

section
variable {f : 𝓡 → 𝓡} {q : 𝓡 → 𝓒}

private theorem full_kernel (hq : Test q) (c : 𝓒) {m : 𝓡 → 𝓒}
    (hm : ∀ s, m s = c * (-s : 𝓡) * cft q (-s)) (x : 𝓡) :
    cft m x = c * jump * D q x := by
  obtain ⟨_, hs⟩ := hq.exists_short
  have he : m = (c * -cI) • fun s => cft (D q) (-s) := by
    funext s
    rw [hm, Pi.smul_apply, smul_eq_mul, D, cft_dirDerivWithin hq.reg hs]
    push_cast
    linear_combination - c * (s : 𝓒) * cft q (-s) * cI_sq
  have hd : Test (D q) := hq.cd 1
  rw [he, cft_smul hd.cft.whole.reflect, Pi.smul_apply, smul_eq_mul, cft_reflect hd.cft.whole]
  have h := congrFun hd.icft_cft x
  have hne : (tau : 𝓒) ≠ 0 := by simp
  rw [(div_eq_iff hne).mp h, jump]
  ring

/-- Sokhotski–Plemelj jump formula. -/
theorem densityResponse_jump (hf : RTest f) (x : 𝓡) :
    densityResponse f x - star (densityResponse f x) = jump * D (cx f) x := by
  let m (s : 𝓡) := star (kern f) (-s)
  have h := whole_kern hf
  have hm : cft m x = star (densityResponse f x) := by
    rw [cft_reflect h.star, cft_star h, neg_neg, densityResponse_eq]
  rw [← hm, densityResponse_eq, ← Pi.sub_apply, ← cft_sub h h.star.reflect, ← one_mul jump]
  apply full_kernel (test hf)
  intro s
  rw [Pi.sub_apply, kern_eq, Pi.star_apply, kern_eq, neg_neg, star_mul, star_ofReal, cft_conj hf]
  rw [one_mul, mul_comm (cft _ _), ← sub_mul, ← map_sub]
  congr 2
  rcases le_total s 0 with hs | hs
  · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs)]
    ring
  · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs)]
    ring

/-- Pure negative spectrum: synthesizing complex responses from real densities. -/
theorem densityResponse_pure (hq : Test q) (hp : ∀ s : 𝓡, 0 < s → cft q s = 0)
    (x : 𝓡) :
    densityResponse (fun y => cre (q y)) x = (jump / 2) * D q x := by
  let f y := cre (q y)
  have he : cx f + cx f = q + star q := funext fun _ => (two_mul _).symm.trans (two_cre _)
  have hf := (test (rtest_cre hq)).whole
  rw [densityResponse_eq, show jump / 2 = 2⁻¹ * jump by ring]
  apply full_kernel hq
  intro s
  rw [kern_eq]
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [max_eq_right h.le, hp _ (neg_pos.mpr h)]
    simp
  · simp
  rw [max_eq_left h.le]
  have ht := congrArg (fun g => cft g (-s)) he
  rw [cft_add hf hf, cft_add hq.whole hq.whole.star, Pi.add_apply, Pi.add_apply,
    cft_star hq.whole, neg_neg, hp s h, star_zero, add_zero] at ht
  rw [← ht]
  ring

end

/-! Basic Gaussian. In Col, the support ends at order less than
`clog (cpowN 1)`, still a valuation unit. -/

theorem regular_G : Regular G :=
  ((RegularOn.const _).mul (RegularOn.id.pow _)).cexp (fun x _ => arg_ok x)

theorem G_nonneg (x : 𝓡) : 0 ≤ G x := cexp_nonneg _

theorem norm_G (x : 𝓡) : ‖G x‖ ≤ 1 := norm_cexp_le (arg_le x)

theorem L_unit : PosU L := ⟨clogN_pos, norm_clogN⟩

theorem G_neg (x : 𝓡) : G (-x) = G x := by simp [G]

theorem relative_G (x : 𝓡) : JetBound (cap 1) G x ‖G x‖ := by
  have hi : JetBound (cap 1) (fun y => y) x (max 1 ‖x‖) :=
    .id (le_max_right _ _) (fun _ h => le_max_of_le_left h)
  refine ((JetBound.const _).mul (hi.pow 2)).cexp' (arg_ok x) ?_
  rw [norm_mul, norm_neg, norm_cpi, norm_pow]
  trop

theorem small_G : Small G 1 :=
  ⟨regular_G, short_G, fun x => (relative_G x).mono (norm_G x)⟩

theorem cft_G (s : 𝓡) : cft (cx G) s = G (s / tau) := by
  calc cft (cx G) s = cft (cx G) (tau * (s / tau)) := by rw [mul_div_cancel₀ _ tau_unit.pos.ne']
       _ = _ := cft_Gaussian _



/-!
## A Gaussian starting density

For this density, the real negative central response also controls the whole
response by Fourier positivity. At harmonic target values we rule out
near-collisions taking the imaginary part (in the bulk) and using positivity
(in the tails).
-/

def cost : 𝓡 := -cre (densityResponse G 0)

private theorem wave_abs (x : 𝓡) : cabs (wave x) = 1 := by
  have h : cabs (wave x) ^ 2 = 1 ^ 2 := by
    rw [pow_two, ← cabs_star (wave x)]
    conv_lhs => lhs; rw [cabs_star]
    rw [← cabs_mul, star_wave, ← wave_add, add_neg_cancel, wave_zero, cabs_one, one_pow]
  exact le_antisymm (le_of_sq_le_sq h.le zero_le_one) (le_of_sq_le_sq h.ge (cabs_nonneg _))

private theorem cre_whole {f : 𝓡 → 𝓒} (hf : Whole f) : Whole (fun x => cre (f x)) := by
  obtain ⟨hn, _, hs⟩ := hf
  exact ⟨hn.cre, _, hs.map _ (map_zero _)⟩

private theorem proj (x : 𝓡) (z : 𝓒) :
    cre (z * densityResponse G x) ≤ cabs z * cost := by
  have h := whole_kern small_G.rtest
  rw [cost, densityResponse_eq, cft_apply_zero,
    cft, ← whole_const_mul (h.modulate _), mul_neg, ← neg_mul,
    ← whole_cre ((h.modulate _).const_mul _), ← whole_cre h]
  conv_rhs => rw [← smul_eq_mul, ← whole_smul (cre_whole h)]
  apply whole_mono (cre_whole ((h.modulate _).const_mul _)) ((cre_whole h).smul _)
  intro s
  apply le_trans ((le_abs_self _).trans (abs_cre_le_cabs _))
  rw [cabs_mul, cabs_mul, wave_abs, one_mul, Pi.smul_apply, kern_eq, cft_G, ← map_mul, cabs_ofReal,
    cre_ofReal,
    abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (G_nonneg _)),
    mul_neg, smul_eq_mul]
  rw [neg_mul (cabs z)]

theorem cabs_densityResponse_G (x : 𝓡) : cabs (densityResponse G x) ≤ cost := by
  by_cases hz : densityResponse G x = 0
  · simpa [hz] using proj x 1
  have h := proj x (star (densityResponse G x))
  rw [cabs_star, mul_comm, mul_star_eq_cabs_sq, ← map_pow, cre_ofReal, sq] at h
  exact le_of_mul_le_mul_left h (cabs_pos.mpr hz)

theorem densityResponse_G_zero : densityResponse G 0 = -cost := by
  have h := densityResponse_reflect small_G.rtest 0
  rw [funext G_neg, neg_zero] at h
  rw [cost, map_neg, neg_neg, ofReal_cre h.symm]

theorem D_G (x : 𝓡) : D (cx G) x = ((G x * (-cpi * (2 * x)) : 𝓡) : 𝓒) := by
  have h : HasDerivAt G (G x * (-cpi * (2 * x))) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
      (hasDerivAt_cexp (arg_ok x)).comp x ((hasDerivAt_pow 2 x).const_mul (-cpi))
  unfold D cx
  rw [((regular_G.regAt (x := x) univ_mem).cdr.dirDerivWithin_ofReal 1)]
  rw [dirDerivWithin_of_hasDerivAt h]

theorem norm_densityResponse_G_lower (x r : 𝓡) :
    ‖G x‖ * ‖x‖ ≤ ‖(r : 𝓒) + densityResponse G x‖ := by
  let z := (r : 𝓒) + densityResponse G x
  have h : ‖z - star z‖ ≤ ‖z‖ := by trop [norm_star z]
  unfold z at h
  rw [star_add, star_ofReal, add_sub_add_left_eq_sub, densityResponse_jump small_G.rtest, D_G] at h
  rw [norm_mul, norm_jump, one_mul, norm_algebraMap', norm_mul, norm_mul, norm_neg, norm_cpi,
    one_mul, norm_mul, norm_ofNat_col, one_mul] at h
  exact h

theorem norm_G_fixed (x : ℝ) : ‖G (fixed x)‖ = 1 := by
  rw [G, cpi, sq, ← fixed_mul, ← fixed_neg, ← fixed_mul, cexp_fixed,
    norm_fixed (Real.exp_ne_zero _)]

theorem cost_unit : PosU cost := by
  have hG : ‖G 1‖ = 1 := by simpa using norm_G_fixed 1
  have hl : 1 ≤ ‖densityResponse G 1‖ := by simpa [hG] using norm_densityResponse_G_lower 1 0
  have hx := norm_mono (cabs_nonneg _) (cabs_densityResponse_G 1)
  rw [norm_cabs] at hx
  constructor
  · exact (cabs_pos.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hl))).trans_le
      (cabs_densityResponse_G 1)
  · apply le_antisymm _ (hl.trans hx)
    rw [cost]
    trop [(small_G.jetNorm_densityResponse 0).norm]

/-! Negative-real target values in Gaussian tails. Localize in a unit
neighborhood and its exterior. -/

private theorem G_anti {x y : 𝓡} (h : |x| ≤ |y|) : ‖G y‖ ≤ ‖G x‖ :=
  norm_cexp_mono (arg_ok x) (mul_le_mul_of_nonpos_left (sq_le_sq.mpr h)
    (neg_nonpos.mpr cpi_pos.le))

private theorem half_tiny {x : 𝓡} (hx : ‖G x‖ < 1) : ‖G (x / 2)‖ < 1 := by
  have h : G x = (G (x / 2) * G (x / 2)) * (G (x / 2) * G (x / 2)) := by
    have h₁ := arg_ok (x / 2)
    simp only [G, ← cexp_add h₁ h₁, ← cexp_add (h₁.add h₁) (h₁.add h₁)]
    ring_nf
  rw [h] at hx
  trop [hx]

private theorem densityResponse_nonneg {f : 𝓡 → 𝓡} (hf : RTest f) (hp : ∀ y, 0 ≤ f y)
    {x : 𝓡} (h : ∀ y, f y ≠ 0 → 1 ≤ |x - y|) : 0 ≤ cre (densityResponse f x) := by
  rw [densityResponse_away hf h, cre_ofReal]
  obtain ⟨_, hs⟩ := hf.exists_short
  have hw : Whole (fun y => cinv 1 (x - y) ^ 2 * f y) :=
    ⟨(((regular_cinv one_pos).ni.after ((NearlyInternalOn.const _).sub .id)).pow _).mul hf.reg.ni,
      _, hs.mul_left _⟩
  exact le_trans whole_zero.symm.le (whole_mono .zero hw (fun y => mul_nonneg (sq_nonneg _) (hp y)))

private theorem densityResponse_tail {x : 𝓡} (hx : ‖G x‖ < 1) :
    ∃ a : 𝓡, ‖a‖ < 1 ∧ a ≤ cre (densityResponse G x) := by
  have h4 : 4 < |x| := by
    by_contra! he
    have hh : fixed (4 : ℝ) = 4 := by simpa using fixed_natCast (𝕜 := ℝ) 4
    apply hx.not_ge
    rw [← norm_G_fixed 4, hh]
    exact G_anti (he.trans (le_abs_self _))
  -- Local part has small response by symbol bounds.
  let g y := ccut 2 (y - x) * G y
  have hs : Small g ‖G (x / 2)‖ := by
    refine ⟨((regular_ccut _).after (RegularOn.id.sub (.const _))).mul regular_G,
      short_G.mul_left _, fun y => ?_⟩
    rcases le_or_gt |y - x| 2 with h | h
    · have hj : JetBound (cap 1) (ccut 2) (y - x) 1 :=
        (cjet_ccut zero_lt_two _).mono_set (fun v (hv : ‖v‖ ≤ 1) =>
          le_max_of_le_right (show ‖v‖ ≤ ‖(2 : 𝓡)‖ by simpa))
      refine ((cjet_trans hj).mul (relative_G y)).mono ?_
      rw [one_mul]
      apply G_anti
      rw [abs_div, abs_of_pos (show 0 < (2 : 𝓡) by norm_num)]
      have : |x| - |y| ≤ 2 := (abs_sub_abs_le_abs_sub x y).trans ((abs_sub_comm x y).le.trans h)
      linear_combination this + h4.le / 2
    · refine ((JetBound.const 0).mono (by simp)).congr ?_
      have hc : ContinuousAt (fun z => |z - x|) y :=
        (continuous_id.sub continuous_const).abs.continuousAt
      filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
      change ccut 2 (z - x) * G z = 0
      rw [ccut_eq_zero zero_lt_two hz.le, zero_mul]
  -- The rest contributes positively by the exterior kernel.
  have hn (y) : 0 ≤ (G - g) y :=
    sub_nonneg.mpr (mul_le_of_le_one_left (G_nonneg y) (cstep_le_one _))
  have ht (y) (hy : (G - g) y ≠ 0) : 1 ≤ |x - y| := by
    by_contra! hd
    apply hy
    rw [abs_sub_comm] at hd
    change G y - ccut 2 (y - x) * G y = 0
    rw [ccut_eq_one zero_lt_two (by rw [div_self two_ne_zero]; exact hd.le), one_mul, sub_self]
  have he := densityResponse_nonneg (rtest_sub small_G.rtest hs.rtest) hn ht
  rw [densityResponse_sub small_G.rtest hs.rtest, Pi.sub_apply, map_sub] at he
  exact ⟨_, (norm_cre_le _).trans_lt
    ((hs.jetNorm_densityResponse x).norm.trans_lt (half_tiny hx)), sub_nonneg.mp he⟩

theorem densityResponse_G_avoid {r x : 𝓡} (hr : PosU r) (hx : 1 ≤ ‖x‖) :
    1 ≤ ‖(r : 𝓒) + densityResponse G x‖ := by
  rcases lt_or_ge ‖G x‖ 1 with h | h
  · obtain ⟨a, ha, ha'⟩ := densityResponse_tail h
    apply le_trans _ (norm_cre_le _)
    rw [map_add, cre_ofReal]
    rw [← hr.half.norm]
    apply norm_mono hr.half.pos.le
    linear_combination ha' + (hr.half.lt (y := -a) (by simpa)).le
  · exact (one_le_mul_of_one_le_of_one_le h hx).trans (norm_densityResponse_G_lower x r)

/-! ## Eligibility under changes -/

section Changes

/-- A valid density. -/
structure Valid (f : 𝓡 → 𝓡) : Prop extends Small f 1 where
  support : Function.support f ⊆ Icc (-1) 1
  nonneg (x) : 0 ≤ f x
  center : ‖f 0‖ = 1
  relative (x) : JetBound (cap 1) f x ‖f x‖

/-- A small change confined to the center, including in response. -/
structure Change (f : 𝓡 → 𝓡) (ε : 𝓡) : Prop extends Small f 1 where
  outside {x} (h : ε < |x|) : f x = 0
  densityResponse_outside {x} (h : ε < |x|) : densityResponse f x = 0
  size (x) : |f x| ≤ ε

/-- Additionally, the change has a small response. -/
structure Quiet (f : 𝓡 → 𝓡) (ε : 𝓡) : Prop extends Change f ε where
  low (x) : cabs (densityResponse f x) ≤ ε

variable {f g : 𝓡 → 𝓡} {ε δ : 𝓡}

theorem Quiet.zero (he : 0 ≤ ε) : Quiet 0 ε where
  toSmall := Small.zero.mono zero_le_one
  outside _ := rfl
  densityResponse_outside _ := by rw [densityResponse_zero]; rfl
  size x := by simpa
  low x := by simpa [densityResponse_zero]

theorem Change.add (hf : Change f (ε / 2)) (hg : Change g (ε / 2)) :
    Change (f + g) ε := by
  have h : ε / 2 ≤ ε := by
    simpa only [add_halves] using le_add_of_nonneg_right (a := ε / 2)
      ((abs_nonneg _).trans (hf.size 0))
  refine ⟨hf.toSmall.add hg.toSmall, fun hx => ?_, fun hx => ?_, fun x => ?_⟩
  · rw [Pi.add_apply, hf.outside (h.trans_lt hx), hg.outside (h.trans_lt hx), add_zero]
  · rw [densityResponse_add hf.toSmall.rtest hg.toSmall.rtest,
      Pi.add_apply, hf.densityResponse_outside (h.trans_lt hx),
      hg.densityResponse_outside (h.trans_lt hx), add_zero]
  · exact (abs_add_le _ _).trans ((add_le_add (hf.size x) (hg.size x)).trans (add_halves _).le)

theorem Quiet.add (hf : Quiet f (ε / 2)) (hg : Quiet g (ε / 2)) :
    Quiet (f + g) ε := by
  refine ⟨hf.toChange.add hg.toChange, fun x => ?_⟩
  rw [densityResponse_add hf.toSmall.rtest hg.toSmall.rtest]
  exact (cabs_add_le _ _).trans ((add_le_add (hf.low x) (hg.low x)).trans (add_halves _).le)

theorem Change.mono (hf : Change f ε) (h : ε ≤ δ) : Change f δ :=
  ⟨hf.toSmall, fun hx => hf.outside (h.trans_lt hx),
    fun hx => hf.densityResponse_outside (h.trans_lt hx),
    fun x => (hf.size x).trans h⟩

theorem Quiet.mono (hf : Quiet f ε) (h : ε ≤ δ) : Quiet f δ :=
  ⟨hf.toChange.mono h, fun x => (hf.low x).trans h⟩

/-- Central changes sufficiently small preserve validity. -/
theorem Valid.stable (hf : Valid f) :
    ∃ ε, PosU ε ∧ ε ≤ 1 ∧ ∀ g, Change g ε → Valid (f + g) := by
  have hp : PosU (f 0) :=
    ⟨(hf.nonneg 0).lt_of_ne (norm_ne_zero_iff.mp (by rw [hf.center]; exact one_ne_zero)).symm,
      hf.center⟩
  obtain ⟨δ, hδ, hd, h⟩ := small_diff_zero hf.reg.ofReal (fun x => (hf.jetNorm x).ofReal) hp.half
  let ε := min δ (f 0 / 2 / 2)
  have he : PosU ε := hδ.min hp.half.half
  have he' : ε ≤ 1 := (min_le_left _ _).trans hd
  refine ⟨ε, he, he', fun g hg => ?_⟩
  have hs := hf.toSmall.add hg.toSmall
  have hi (x) (hx : |x| ≤ ε) : PosU ((f + g) x) := by
    apply hp.half.half.of_le _ (hs.jetNorm x).norm
    have h' := h x ((le_min_iff.mp hx).1)
    rw [← map_sub, cabs_ofReal] at h'
    have h'' := le_trans (hg.size x) (min_le_right _ _)
    rw [Pi.add_apply]
    linear_combination (abs_le.mp h').1 + (abs_le.mp h'').1
  have ho (x) (hx : ε < |x|) : (f + g) x = f x := by rw [Pi.add_apply, hg.outside hx, add_zero]
  refine ⟨hs, ?_, fun x => ?_, (hi 0 (by rw [abs_zero]; exact he.pos.le)).norm, fun x => ?_⟩
  · intro x hx
    rcases le_or_gt |x| ε with h' | h'
    · exact abs_le.mp (h'.trans he')
    exact hf.support (show f x ≠ 0 by rw [← ho x h']; exact hx)
  · rcases le_or_gt |x| ε with h' | h'
    · exact (hi x h').pos.le
    rw [ho x h']
    exact hf.nonneg x
  · rcases le_or_gt |x| ε with h' | h'
    · rw [(hi x h').norm]
      exact hs.jetNorm x
    rw [ho x h']
    refine (hf.relative x).congr ?_
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h')] with y hy
    exact ho y hy

end Changes

/-- A starting density, normalized and fit into the speed interval. -/
structure Start (f : 𝓡 → 𝓡) : Prop extends Valid f where
  zero : densityResponse f 0 = -1
  bound (x) : cabs (densityResponse f x) ≤ 1
  avoid {x r : 𝓡} (hx : 1 ≤ ‖x‖) (hr : PosU r) : 1 ≤ ‖(r : 𝓒) + densityResponse f x‖

theorem PosU.inv {a : 𝓡} (ha : PosU a) : PosU a⁻¹ := by
  simpa only [one_div] using one.div ha

theorem start : ∃ f, Start f := by
  let f := cost⁻¹ • shrink L⁻¹ G
  have hc := cost_unit
  have hL := L_unit
  have hs := small_G.shrink hL.inv
  have hA : PosU (cost⁻¹ * L⁻¹) := hc.inv.mul hL.inv
  have he : f = fun x => (cost⁻¹ * L⁻¹) * G (L * x) := by
    funext; simp [f, shrink, mul_assoc]
  have hv : Valid f := by
    refine ⟨((hs.smul _).mono (by rw [hc.inv.norm, one_mul])), ?_, ?_, ?_, ?_⟩
    · rw [he]
      intro x hx
      change _ * G (L * x) ≠ 0 at hx
      have h := support_G (right_ne_zero_of_mul hx)
      rw [abs_mul, abs_of_pos hL.pos] at h
      exact abs_le.mp (le_of_mul_le_mul_left (by simpa using h) hL.pos)
    · intro x
      rw [he]
      exact mul_nonneg hA.pos.le (G_nonneg _)
    · simp only [he, mul_zero, G_zero, mul_one, hA.norm]
    · intro x
      rw [he, norm_mul]
      exact (JetBound.const _).mul (cjet_dilate hL.norm (relative_G _))
  have h (x : 𝓡) : densityResponse f x = cost⁻¹ • densityResponse G (L * x) := by
    rw [densityResponse_smul hs.rtest, Pi.smul_apply, small_G.densityResponse_shrink hL.inv, inv_inv]
  refine ⟨f, hv, ?_, fun x => ?_, ?_⟩
  · rw [h, mul_zero, densityResponse_G_zero, smul_neg,
      Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc.pos.ne',
      map_one]
  · rw [h, cabs_smul, abs_of_pos hc.inv.pos]
    exact (inv_mul_le_iff₀ hc.pos).mpr (by simpa using cabs_densityResponse_G (L * x))
  · intro x r hx hr
    have h' := densityResponse_G_avoid (hc.mul hr) (x := L * x) (by simpa [hL.norm])
    suffices 1 ≤ ‖cost •
      ((r : 𝓒) + densityResponse f x)‖ by simpa only [norm_smul, hc.norm, one_mul] using this
    rw [h, smul_add, smul_inv_smul₀ hc.pos.ne', Algebra.smul_def, ← map_mul]
    exact h'

theorem Start.off {f} (hf : Start f) {x : 𝓡} (hx : 1 ≤ ‖x‖) : 1 ≤ ‖1 + densityResponse f x‖ := by
  simpa using hf.avoid hx .one

private theorem high_near {z : 𝓒} (hz : cabs (z - -1) ≤ 1 / 4)
    {r : 𝓡} (hr : r ≤ 1 / 2) : 1 ≤ ‖(r : 𝓒) + z‖ := by
  have h := (abs_le.mp ((abs_cre_le_cabs _).trans hz)).2
  rw [map_sub, map_neg] at h
  rw [show cre 1 = 1 by simp] at h
  apply le_trans _ (norm_cre_le _)
  rw [map_add, cre_ofReal]
  have h4 := PosU.one.div (.ofNat 4)
  rw [← norm_neg, ← h4.norm]
  exact norm_mono h4.pos.le (by linear_combination h + hr)

/-- Robustness. A quiet central change is allowed; it remains only
to control off-center collisions in the bounded central interval. -/
theorem Start.stable {f} (hf : Start f) :
    ∃ ε, PosU ε ∧ ε ≤ 1 ∧ ∀ g, Quiet g ε →
      (∀ x, |x| ≤ 1 → ‖x‖ = 1 → 1 ≤ ‖1 + densityResponse (f + g) x‖) →
      Valid (f + g) ∧ ResponseBounds (f + g) := by
  obtain ⟨δ, hδ, h1, hv⟩ := hf.toValid.stable
  obtain ⟨r, hr, _, h⟩ := small_diff_zero
    (regular_densityResponse hf.toSmall.rtest) hf.toSmall.jetNorm_densityResponse
    (PosU.one.div (.ofNat 8))
  rw [hf.zero] at h
  let ε := min δ (min r (1 / 1000))
  have he : PosU ε := hδ.min (hr.min (PosU.one.div (.ofNat 1000)))
  obtain ⟨hd, hr', hb⟩ := show ε ≤ δ ∧ ε ≤ r ∧ ε ≤ 1 / 1000 by rw [← le_min_iff, ← le_min_iff]
  have he1 := hd.trans h1
  refine ⟨ε, he, he1, fun g hg hlocal => ?_⟩
  have hs := hv g (hg.toChange.mono hd)
  have hn (x) : ‖densityResponse (f + g) x‖ ≤ 1 := (hs.toSmall.jetNorm_densityResponse x).norm
  have ht (x) : cabs (densityResponse (f + g) x) ≤ 1.001 := by
    rw [densityResponse_add hf.toSmall.rtest hg.toSmall.rtest]
    exact (cabs_add_le _ _).trans
      ((add_le_add (hf.bound x) ((hg.low x).trans hb)).trans (by norm_num))
  have ho {x} (hx : ε < |x|) : densityResponse (f + g) x = densityResponse f x := by
    rw [densityResponse_add hf.toSmall.rtest hg.toSmall.rtest,
      Pi.add_apply, hg.densityResponse_outside hx, add_zero]
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro x
    exact (abs_le.mp ((abs_cre_le_cabs _).trans (ht x))).1
  · intro x hx
    refine le_antisymm (by trop [hn x]) ?_
    rcases le_or_gt |x| 1 with h' | h'
    · exact hlocal x h' hx
    rw [ho (he1.trans_lt h')]
    exact hf.off hx.ge
  · intro l hl x
    have h2 : (2 : 𝓡) ≤ l := by exact_mod_cast hl
    have hp : PosU (l : 𝓡) := ⟨zero_lt_two.trans_le h2, norm_natCast_col (by omega)⟩
    rw [← map_natCast (algebraMap 𝓡 𝓒), ← map_inv₀]
    have hh : ‖((l : 𝓡)⁻¹ : 𝓡)‖ = 1 := hp.inv.norm
    refine le_antisymm (by trop [hn x, hh]) ?_
    rcases le_or_gt |x| ε with h' | h'
    · apply high_near _ (by rw [← one_div]; exact one_div_le_one_div_of_le zero_lt_two h2)
      rw [densityResponse_add hf.toSmall.rtest hg.toSmall.rtest, Pi.add_apply, add_sub_right_comm]
      exact (cabs_add_le _ _).trans
        ((add_le_add (h x (h'.trans hr')) ((hg.low x).trans hb)).trans (by norm_num))
    rw [ho h']
    apply hf.avoid _ hp.inv
    exact he.norm.ge.trans (by simpa [norm_abs_eq_norm] using norm_mono he.pos.le h'.le)

end CauchyTransform.DensityInterpolation

end

end OAI.Analysis.AsymptoticField
