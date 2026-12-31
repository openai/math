module

public import OAI.Analysis.AsymptoticField.FourierTransform.Multiplier
import OAI.Algebra.BigOperators.SumPair
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Glue


open OAI.Algebra.BigOperators OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace CauchyTransform

open Set
open scoped FastCol

section
variable [Scale]

/-- Our analogue of the boundary value of the derivative of the Cauchy transform at
`x`, approached **from below**:
`∫ f(v) / (v - x + i0)^2 dv`.
We work directly with its Fourier representation. -/
def densityResponse (f : 𝓡 → 𝓡) : 𝓡 → 𝓒 :=
  cft (fun s => -(max s 0 : 𝓡) • cft (fun y => (f y : 𝓒)) (-s))

/-- Switching an actual speed density to the reciprocal speed variable,
also absorbing a factor `speed⁻²` in the response into the Jacobian. -/
def recipDensity (ω : 𝓡) (f : 𝓡 → 𝓡) (x : 𝓡) : 𝓡 :=
  f (ω / x) / |ω|

/-- Real version of `Test`. -/
structure RTest (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  exists_short : ∃ R, Short f R
  exists_band : ∃ d A : ℝ, ∀ x, JetBound {v | ‖v‖ * d ≤ 1} f x A

/-- Targeting an isolated zero of order `n > 0` in `1 + densityResponse` with leading coefficient `d`. -/
def TargetResponse (n : ℕ) (d : 𝓒) (k : Fin (n + 1)) : 𝓒 :=
  if k.val = 0 then -1 else if k.val = n then (n.factorial : 𝓒) * d else 0

structure ResponseBounds (f : 𝓡 → 𝓡) : Prop where
  lower (u) : -1.001 ≤ cre (densityResponse f u)
  off {u} (hu : ‖u‖ = 1) : ‖1 + densityResponse f u‖ = 1
  higher {l : ℕ} (hl : 2 ≤ l) (u) : ‖(l : 𝓒)⁻¹ + densityResponse f u‖ = 1

/-- Nonnegative densities parameterized by (derivative, not Taylor) jets,
with isolation estimates at one distinguished jet. -/
structure PrescribedResponse {n : ℕ} (F : (Fin (n + 1) → 𝓒) → 𝓡 → 𝓡) (d : 𝓒) : Prop where
  reg {P} (h : ‖P‖ ≤ 1) : Regular (F P)
  nonneg {P} (h : ‖P‖ ≤ 1) (x) : 0 ≤ F P x
  short {P} (h : ‖P‖ ≤ 1) : Short (F P) 1
  cjet {P} (h : ‖P‖ ≤ 1) (x) : JetBound {v | ‖v‖ ≤ 1} (F P) x 1
  relative {P} (h : ‖P‖ ≤ 1) (x) : JetBound {v | ‖v‖ ≤ 1} (F P) x ‖F P x‖
  norm_zero {P} (h : ‖P‖ ≤ 1) : ‖F P 0‖ = 1
  cjet_sub {P Q} (h : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) (x) :
    JetBound {v | ‖v‖ ≤ 1} (F P - F Q) x ‖P - Q‖
  response {P} (h : ‖P‖ ≤ 1) (k : Fin (n + 1)) :
    cds univ (List.replicate k 1) (densityResponse (F P)) 0 = P k
  support {P} (h : ‖P‖ ≤ 1) : Function.support (F P) ⊆ Icc (-1) 1
  bounds : ResponseBounds (F (TargetResponse n d))

end

/-! ## Covariance and linearity -/

namespace DensityInterpolation

open Filter Topology

variable [Scale] {f g : 𝓡 → 𝓡}

/-- Promote a real function. -/
abbrev cx (f : 𝓡 → 𝓡) (x : 𝓡) : 𝓒 := f x

theorem test (hf : RTest f) : Test (cx f) := by
  obtain ⟨hr, ⟨_, hs⟩, d, A, h⟩ := hf
  exact ⟨hr.ofReal, ⟨_, hs.map _ (map_zero _)⟩, d, A, fun x => (h x).ofReal⟩

theorem rtest_cre {h : 𝓡 → 𝓒} (hh : Test h) : RTest (fun x => cre (h x)) := by
  obtain ⟨hr, ⟨_, hs⟩, d, A, h⟩ := hh
  exact ⟨hr.cre, ⟨_, hs.map _ (map_zero _)⟩, d, A, fun x => (h x).cre⟩

theorem rtest (hf : Test (cx f)) : RTest f := by
  simpa only [cx, cre_ofReal] using rtest_cre hf

theorem wholeR (hf : RTest f) : Whole f := ⟨hf.reg.ni, hf.exists_short⟩

theorem cx_sub (f g : 𝓡 → 𝓡) : cx (f - g) = cx f - cx g :=
  funext fun _ => map_sub _ _ _

theorem rtest_sub (hf : RTest f) (hg : RTest g) : RTest (f - g) :=
  rtest (cx_sub f g ▸ (test hf).sub (test hg))

theorem rtest_zero : RTest 0 := by
  apply rtest
  rw [show cx 0 = 0 from funext fun _ => map_zero _]
  exact Test.zero

theorem rtest_add (hf : RTest f) (hg : RTest g) : RTest (f + g) := by
  simpa using rtest_sub hf (rtest_sub rtest_zero hg)

theorem cx_smul (f : 𝓡 → 𝓡) (c : 𝓡) : cx (c • f) = (c : 𝓒) • cx f :=
  funext fun _ => map_mul _ _ _

theorem rtest_smul (hf : RTest f) (c : 𝓡) : RTest (c • f) :=
  rtest (cx_smul f c ▸ (test hf).smul _)

theorem rtest_affine (hf : RTest f) {a : 𝓡} (ha : a ≠ 0) (b : 𝓡) :
    RTest fun x => f (a * x + b) :=
  rtest ((test hf).comp_affine ha b)

def kern (f : 𝓡 → 𝓡) (s : 𝓡) : 𝓒 :=
  -max s 0 • cft (cx f) (-s)

theorem kern_eq (f : 𝓡 → 𝓡) (s : 𝓡) :
    kern f s = (-max s 0 : 𝓡) * cft (cx f) (-s) :=
  Algebra.smul_def _ _

theorem densityResponse_eq (f : 𝓡 → 𝓡) : densityResponse f = cft (kern f) := rfl

theorem ni_pos : NearlyInternal (fun s : 𝓡 => max s 0) :=
  NearlyInternalOn.id.max (.const 0)

theorem whole_kern (hf : RTest f) : Whole (kern f) := by
  rw [funext (kern_eq f)]
  exact ((test hf).cft.reflect).whole.mul_left ni_pos.neg.ofReal

theorem short_kern (hf : RTest f) {d : ℝ} (h : Band (cx f) d) (hd : 0 ≤ d) :
    Short (kern f) d := by
  rw [funext (kern_eq f)]
  exact (h.short_cft (test hf) hd).reflect.mul_left _

theorem regular_densityResponse (hf : RTest f) :
    Regular (densityResponse f) := (whole_kern hf).regular_cft

theorem densityResponse_sub (hf : RTest f) (hg : RTest g) :
    densityResponse (f - g) = densityResponse f - densityResponse g := by
  have : kern (f - g) = kern f - kern g := by
    funext s
    rw [kern, cx_sub, cft_sub (test hf).whole (test hg).whole,
      Pi.sub_apply, smul_sub]
    rfl
  rw [densityResponse_eq, this]
  exact cft_sub (whole_kern hf) (whole_kern hg)

theorem densityResponse_zero : densityResponse 0 = 0 := by
  simpa using densityResponse_sub rtest_zero rtest_zero

theorem densityResponse_add (hf : RTest f) (hg : RTest g) :
    densityResponse (f + g) = densityResponse f + densityResponse g :=
  (sub_eq_iff_eq_add).mp <| by rw [← densityResponse_sub (rtest_add hf hg) hg, add_sub_cancel_right]

theorem densityResponse_sum {ι : Type*} {s : Finset ι} {f : ι → 𝓡 → 𝓡}
    (hf : ∀ i ∈ s, RTest (f i)) :
    densityResponse (∑ i ∈ s, f i) = ∑ i ∈ s, densityResponse (f i) :=
  (sum_induction₂ (fun f v => RTest f ∧ densityResponse f = v)
    ⟨rtest_zero, densityResponse_zero⟩ (fun h g =>
      ⟨rtest_add h.1 g.1, (densityResponse_add h.1 g.1).trans (congrArg₂ _ h.2 g.2)⟩)
    (fun i hi => ⟨hf i hi, rfl⟩)).2

theorem densityResponse_smul (hf : RTest f) (c : 𝓡) :
    densityResponse (c • f) = c • densityResponse f := by
  have : kern (c • f) = (c : 𝓒) • kern f := by
    funext s
    rw [kern, cx_smul, cft_smul (test hf).whole, Pi.smul_apply, smul_comm]
    rfl
  rw [densityResponse_eq, this, cft_smul (whole_kern hf)]
  exact funext fun x => (Algebra.smul_def c (densityResponse f x)).symm

theorem densityResponse_translate (hf : RTest f) (b x : 𝓡) :
    densityResponse (fun y => f (y + b)) x = densityResponse f (x + b) := by
  have : kern (fun y => f (y - -b)) = fun s => wave (-b * s) * kern f s := by
    funext s
    rw [kern, show cx (fun y => f (y - -b)) = (fun y => cx f (y - -b)) from rfl,
      cft_translate (test hf).whole, neg_neg, mul_comm s, ← mul_smul_comm]
    rfl
  rw [densityResponse_eq, show (fun y => f (y + b)) = fun y => f (y - -b) by simp,
    this, cft_modulate, sub_neg_eq_add, densityResponse_eq]

theorem cft_conj (hf : RTest f) (x : 𝓡) :
    star (cft (cx f) x) = cft (cx f) (-x) := by
  simpa only [neg_neg, show star (cx f) = cx f from funext fun _ => star_ofReal _]
    using (cft_star (test hf).whole (-x)).symm

theorem densityResponse_reflect (hf : RTest f) (x : 𝓡) :
    densityResponse (fun y => f (-y)) x = star (densityResponse f (-x)) := by
  have : kern (fun y => f (-y)) = star (kern f) := by
    funext s
    rw [kern_eq, show cx (fun y => f (-y)) = (fun y => cx f (-y)) from rfl,
      cft_reflect (test hf).whole, Pi.star_apply, kern_eq, star_mul',
      star_ofReal, cft_conj hf]
  rw [densityResponse_eq, this, cft_star (whole_kern hf), densityResponse_eq]

theorem densityResponse_dilate (hf : RTest f) {a : 𝓡} (ha : 0 < a) (x : 𝓡) :
    densityResponse (fun y => f (a * y)) x = a • densityResponse f (a * x) := by
  have : kern (fun y => f (a * y)) = fun s => kern f (a⁻¹ * s) := by
    funext s
    rw [kern, show cx (fun y => f (a * y)) = (fun y => cx f (a * y)) from rfl,
      cft_dilate (test hf).whole ha.ne', abs_of_pos ha, smul_smul, neg_mul, kern,
      neg_div, div_eq_mul_inv, mul_comm s, max_mul_of_nonneg _ _ (inv_nonneg.mpr ha.le),
      zero_mul, mul_comm s]
  rw [densityResponse_eq, this, cft_dilate (whole_kern hf)
    (inv_ne_zero ha.ne'), abs_inv, abs_of_pos ha,
    inv_inv, div_inv_eq_mul, mul_comm x, densityResponse_eq]

theorem rtest_translate (hf : RTest f) (b : 𝓡) : RTest (fun x => f (x + b)) := by
  simpa only [one_mul] using rtest_affine hf one_ne_zero b

theorem densityResponse_affine (hf : RTest f) {a : 𝓡} (ha : a ≠ 0) (b x : 𝓡) :
    densityResponse (fun y => f (a * y + b)) x =
      |a| • (if 0 < a then densityResponse f (a * x + b) else star
        (densityResponse f (a * x + b))) := by
  have h := rtest_translate hf b
  rcases ha.lt_or_gt with hneg | hpos
  · have hr : RTest (fun y => f (-y + b)) := rtest (test h).reflect
    rw [ite_eq_right hneg.not_gt, abs_of_neg hneg,
      show (fun y => f (a * y + b)) = fun y => f (-(-a * y) + b) by simp,
      densityResponse_dilate hr (neg_pos.mpr hneg), densityResponse_reflect h,
        densityResponse_translate hf, neg_mul, neg_neg]
  · rw [ite_eq_left hpos, abs_of_pos hpos,
      densityResponse_dilate h hpos, densityResponse_translate hf]

/-!
## Cancellation

We prove an identity corresponding to cancellation of the (distributional)
denominator at a second-order zero; this gives a classical representation
and full symbol bounds in the tails.
-/

abbrev D (h : 𝓡 → 𝓒) : 𝓡 → 𝓒 := dirDerivWithin univ 1 h

theorem derivD {h : 𝓡 → 𝓒} (hh : Regular h) (x : 𝓡) : HasDerivAt h (D h x) x := by
  exact hasDerivAt_dirDerivWithin (differentiableOn_univ.mp hh.diff x)

theorem whole_DD {h : 𝓡 → 𝓒} (hh : Test h) :
    whole (fun s => max s 0 • D (D h) s) = h 0 := by
  obtain ⟨R, hs⟩ := hh.exists_short
  obtain ⟨a, ha, ha'⟩ := exists_col_pos_gt R
  let F s := s • D h s - h s
  let p s := max s 0 • D (D h) s
  have hps : Short p R := fun s hx => by
    dsimp [p, D]
    rw [((hs.cd _).cd _ hx), smul_zero]
  have hp : Whole p := ⟨ni_pos.smul ((hh.cd _).cd _).whole.ni, R, hps⟩
  have hF : Regular F := (RegularOn.id.smul (hh.cd _).reg).sub hh.reg
  have lo : intervalIntegral (-a) 0 p = 0 := by
    have hz : EqOn p (fun _ => 0) (uIcc (-a) 0) := by
      rw [uIcc_of_le (neg_nonpos.mpr ha.le)]
      intro s hs
      dsimp [p]
      rw [max_eq_right hs.2, zero_smul]
    rw [intervalIntegral_congr hz, intervalIntegral_const, smul_zero]
  have hi : intervalIntegral 0 a p = F a - F 0 := by
    refine intervalIntegral_eq_sub (hF.ni.mono (subset_univ _)) fun s hs => ?_
    rw [uIcc_of_le ha.le] at hs
    have e : HasDerivAt F (s • D (D h) s + (1 : 𝓡) • D h s - D h s) s :=
      ((hasDerivAt_id' s).smul (derivD (hh.cd _).reg s)).sub (derivD hh.reg s)
    rw [one_smul, add_sub_cancel_right] at e
    dsimp [p]
    rw [max_eq_left hs.1]
    exact e.hasDerivWithinAt
  rw [hp.eq_intervalIntegral hps ha ha', ← intervalIntegral_add_adjacent
    (b := 0) hp.on hp.on, lo, zero_add, hi]
  simp [F, D, hs ha', hs.cd 1 ha']

def Ix (h : 𝓡 → 𝓒) (x : 𝓡) : 𝓒 := -cI * x * h x

theorem whole_Ix {h : 𝓡 → 𝓒} (hh : Whole h) : Whole (Ix h) :=
  hh.mul_left ((NearlyInternalOn.const _).mul NearlyInternalOn.id.ofReal)

theorem D_cft {h : 𝓡 → 𝓒} (hh : Whole h) : D (cft h) = cft (Ix h) := by
  rw [D, dirDerivWithin_cft hh]
  simp only [map_one, mul_one]
  rfl

theorem rtest_x (hf : RTest f) : RTest fun x => x * f x := by
  apply rtest
  unfold cx
  simpa only [cx, map_mul] using (test hf).x_mul

theorem densityResponse_square0 (hf : RTest f) :
    densityResponse (fun x => x ^ 2 * f x) 0 = whole f := by
  let h x := cx f (-x)
  let g (x : 𝓡) := x ^ 2 * f x
  have hg : RTest g := by
    simpa only [g, sq, mul_assoc] using rtest_x (rtest_x hf)
  have wh := (test hf).whole
  have wg := (test hg).whole
  have hh : Test h := (test hf).reflect
  have ix : Ix (Ix h) = -(fun x => cx g (-x)) := by
    funext x
    simp only [Ix, h, cx, Pi.neg_apply, g, neg_sq, map_mul, map_pow]
    rw [← mul_assoc, ← sq, mul_pow, neg_sq, cI_sq, neg_one_mul, neg_mul]
  have e : kern g = fun s => max s 0 • D (D (cft h)) s := by
    funext s
    rw [kern, D_cft hh.whole, D_cft (whole_Ix hh.whole), ix, cft_neg wg.reflect,
      Pi.neg_apply, cft_reflect wg, neg_smul, smul_neg]
  change densityResponse g 0 = _
  rw [densityResponse_eq, cft_apply_zero, e, whole_DD hh.cft, cft_apply_zero,
    show whole h = whole (cx f) from whole_reflect wh]
  exact whole_ofReal (wholeR hf)

/-- If the density has a second-order zero, the distributional transform reduces
to ordinary integration. -/
theorem densityResponse_square (hf : RTest f) (x : 𝓡) :
    densityResponse (fun y => (y - x) ^ 2 * f y) x = whole f := by
  let f' y := f (y + x)
  let g y := y ^ 2 * f' y
  have ht : RTest f' := rtest_translate hf x
  have hg : RTest g := by simpa only [g, sq, mul_assoc] using rtest_x (rtest_x ht)
  have e : (fun y => (y - x) ^ 2 * f y) = (fun y => g (y + -x)) := by
    simp only [g, f', sub_eq_add_neg, neg_add_cancel_right]
  have e' : whole f' = whole f := by
    simpa only [f', sub_neg_eq_add] using whole_translate (wholeR hf) (-x)
  rw [e, densityResponse_translate hg, add_neg_cancel, densityResponse_square0 ht, e']

/-! ## Symbol bounds -/

abbrev cap (r : ℝ) : Set 𝓡 := {v | ‖v‖ ≤ r}

theorem cjet_trans {x b : 𝓡} {P : Set 𝓡} {A : ℝ} (hf : JetBound P f (x - b) A) :
    JetBound P (fun y => f (y - b)) x A := by
  simp_rw [sub_eq_neg_add] at hf ⊢
  exact hf.comp_affine (-b) (.id _ _) (mapsTo_id _)

theorem band_one {h : 𝓡 → 𝓒} {A : ℝ} (hh : ∀ x, JetBound (cap 1) h x A) : Band h 1 := by
  exact ⟨A, by simpa only [cap, mul_one] using hh⟩

private theorem band_cinv : Band (cx (cinv 1)) 1 :=
  band_one (A := 1) fun x => by simpa using (cjet_cinv_uniform one_pos x).ofReal

theorem rtest_mul_left (hf : RTest f) (hg : Regular g) {d : ℝ} (hb : Band (cx g) d) :
    RTest (fun y => g y * f y) := by
  apply rtest
  rw [show cx _ = cx g * cx f from funext fun _ => map_mul _ _ _]
  exact (test hf).mul_of_band hg.ofReal hb

theorem densityResponse_away (hf : RTest f) {x : 𝓡} (h : ∀ y, f y ≠ 0 → 1 ≤ |x - y|) :
    densityResponse f x = whole (fun y => cinv 1 (x - y) ^ 2 * f y) := by
  have hr := (regular_cinv one_pos).after ((RegularOn.const x).sub RegularOn.id) (S := univ)
  have hb : Band (cx (fun y => cinv 1 (x - y))) 1 := by
    unfold cx
    simpa only [neg_mul, one_mul, neg_add_eq_sub, norm_neg, norm_one, cx] using
      (band_cinv.comp_affine (-1) x)
  have hg : RTest (fun y => cinv 1 (x - y) ^ 2 * f y) := by
    simp only [sq, mul_assoc]
    exact rtest_mul_left (rtest_mul_left hf hr hb) hr hb
  rw [← densityResponse_square hg x]
  congr 2
  funext y
  by_cases hy : f y = 0
  · simp [hy]
  have hy' : x - y ≠ 0 := abs_pos.mp (one_pos.trans_le (h y hy))
  rw [cinv_eq one_pos (h y hy), ← neg_sub x y, neg_sq, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hy', one_pow, one_mul]

/-- Unit-scale test. -/
structure Small (f : 𝓡 → 𝓡) (A : ℝ) : Prop where
  reg : Regular f
  short : Short f 1
  jetNorm (x) : JetBound (cap 1) f x A

variable {A : ℝ}

theorem Small.band (hf : Small f A) : Band (cx f) 1 :=
  band_one (fun x => (hf.jetNorm x).ofReal)

theorem Small.nonneg (hf : Small f A) : 0 ≤ A := (hf.jetNorm 0).nonneg

theorem Small.rtest (hf : Small f A) : RTest f :=
  DensityInterpolation.rtest ⟨hf.reg.ofReal, ⟨_, hf.short.map _ (map_zero _)⟩, _, hf.band⟩

theorem jetNorm_cft {h : 𝓡 → 𝓒} (hn : NearlyInternal h) (hs : Short h 1) (hh : ∀ x, ‖h x‖ ≤ A)
    (x : 𝓡) : JetBound (cap 1) (cft h) x A := by
  simpa [cap] using hs.jetBound_cft hn (hs.weighted_bound hh) x

theorem Small.jetNorm_densityResponse (hf : Small f A) (x : 𝓡) :
    JetBound (cap 1) (densityResponse f) x A := by
  have hs := short_kern hf.rtest hf.band zero_le_one
  refine jetNorm_cft (whole_kern hf.rtest).ni hs (fun s => ?_) x
  rcases lt_or_ge 1 ‖s‖ with h | h
  · rw [hs h, norm_zero]; exact hf.nonneg
  rw [kern, norm_smul, norm_neg]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (jetNorm_cft hf.reg.ofReal.ni (hf.short.map _ (map_zero _))
      (fun y => (hf.jetNorm y).ofReal.norm) _).norm
  rcases max_choice s 0 with e | e
  · rwa [e]
  · simp [e]

theorem abs_large {x y : 𝓡} (h : ‖y‖ < ‖x‖) : y < |x| :=
  col_lt (abs_nonneg _) (by rwa [norm_abs_eq_norm])

theorem Small.tail (hf : Small f A) {x : 𝓡} (hx : 1 < ‖x‖) :
    JetBound (cap ‖x‖) (densityResponse f) x (A / ‖x‖ ^ 2) := by
  let F x y := cinv 1 (x - y) ^ 2 * f y
  have e : densityResponse f =ᶠ[𝓝 x] fun z => (whole (F z) : 𝓡) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with z hz
    change 1 < ‖z‖ at hz
    refine densityResponse_away hf.rtest (fun y hy => (abs_large ?_).le)
    have hy' : ‖y‖ ≤ 1 := le_of_not_gt (fun h => hy (hf.short h))
    rwa [um_sub_eq_left (hy'.trans_lt hz), norm_one]
  have hr : RegularOn (Function.uncurry F) (univ ×ˢ univ) :=
    (((regular_cinv one_pos).after (RegularOn.id.fst.sub RegularOn.id.snd)).pow _).mul
      (hf.reg.after RegularOn.id.snd)
  have ha := div_nonneg hf.nonneg (sq_nonneg ‖x‖)
  refine (cjet_whole hr isOpen_univ (fun _ _ => hf.short.mul_left _) trivial ?_).ofReal.congr e
  intro y
  rcases lt_or_ge 1 ‖y‖ with hy | hy
  · simp only [F, hf.short hy, mul_zero]
    exact ⟨_, JetBound.const 0, by simpa⟩
  · have h := cjet_trans (cjet_cinv one_pos (x - y))
    rw [um_sub_eq_left (hy.trans_lt hx), norm_one, max_eq_left hx.le] at h
    refine ⟨_, (h.pow _).mul ((JetBound.const _).mono (hf.jetNorm y).norm), ?_⟩
    rw [inv_pow, inv_mul_eq_div]
    exact mul_le_of_le_one_left ha hy

theorem cjet_densityResponse (hf : Regular f) (hs : Short f 1)
    (h : ∀ x, JetBound (cap 1) f x A) (x : 𝓡) :
    JetBound (cap (max 1 ‖x‖)) (densityResponse f) x (A / (max 1 ‖x‖) ^ 2) := by
  have H : Small f A := ⟨hf, hs, h⟩
  rcases lt_or_ge 1 ‖x‖ with hx | hx
  · rw [max_eq_right hx.le]
    exact H.tail hx
  · rw [max_eq_left hx, one_pow, div_one]
    exact H.jetNorm_densityResponse x

/-! ## The target jet -/

lemma _root_.OAI.Analysis.AsymptoticField.CauchyTransform.PrescribedResponse.small
    {n : ℕ} {d : 𝓒} {F : (Fin (n + 1) → 𝓒) → _}
    (h : PrescribedResponse F d) {p} (hp : ‖p‖ ≤ 1) : Small (F p) 1 :=
  ⟨h.reg hp, h.short hp, h.cjet hp⟩

lemma TargetResponse_le (n : ℕ) {d : 𝓒} (hd : ‖d‖ = 1) : ‖TargetResponse n d‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  unfold TargetResponse
  split_ifs <;> simp [norm_mul, norm_natCast_col (Nat.factorial_ne_zero _), hd]

lemma target_jetNorm {n : ℕ} {d : 𝓒} (hf : Small f 1) (hn : 0 < n)
    (hj : ∀ i : Fin (n + 1), cds univ (List.replicate i 1)
      (densityResponse f) 0 = TargetResponse n d i)
    (k : ℕ) (hk : k ≤ n) :
    cds univ (List.replicate k 1) (fun x => 1 + densityResponse f x) 0 =
      if k = n then (n.factorial : 𝓒) * d else 0 := by
  rw [((RegularOn.const 1).regAt univ_mem).cdr.cds_add (hf.jetNorm_densityResponse 0).reg.cdr]
  erw [hj ⟨k, Nat.lt_succ_of_le hk⟩]
  cases k <;> simp [TargetResponse, cds_const, cds_nil, hn.ne]

/-!
## Retarded second primitives as convolution

Passing to reciprocal speed is useful here: it absorbs the factor of
inverse speed squared, and the phase is now linear in the speed variable.
The positive-half-line convolution kernel has bounded support, because Fourier
transforms of our smooth tests do, so we don't have to regulate the
half-line integral.
-/

/-- Inversion in the argument for functions supported on units. -/
theorem regular_recip (hf : Regular f) (hs : ∀ x, f x⁻¹ ≠ 0 → ‖x‖ = 1) :
    Regular (fun x => f x⁻¹) := by
  have ha : RegularOn (fun x => f x⁻¹) (Metric.ball 0 1) := (RegularOn.const 0).congr fun x hx =>
    by_contra fun hn => (mem_ball_zero_iff.mp hx).ne (hs x hn)
  have hb : RegularOn (fun x => f x⁻¹) {0}ᶜ := hf.after (RegularOn.id.inv fun _ h => h)
  refine (ha.union hb (.ball _ _) (.compl_singleton _)).mono fun x _ => ?_
  rcases eq_or_ne x 0 with rfl | h
  · exact .inl (Metric.mem_ball_self one_pos)
  · exact .inr h

theorem cjet_recip {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hs : ∀ x, f x⁻¹ ≠ 0 → ‖x‖ = 1)
    {x : 𝓡} (hj : JetBound {v | ‖v‖ ≤ r} f x⁻¹ A) :
    JetBound {v | ‖v‖ ≤ r} (fun y => f y⁻¹) x A := by
  by_cases hx : ‖x‖ = 1
  · have h : JetBound (cap 1) (fun y => y) x 1 := JetBound.id hx.le (fun _ hv => hv)
    have e := (h.inv_unit hx).map.shrink_ball hr hr'
    rw [mul_one] at e
    exact hj.comp e
  · refine ((JetBound.const 0).mono (norm_zero.trans_le hj.nonneg)).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually_ne hx] with y hy
    exact by_contra fun hn => hy (hs y hn)

/-- Density supported on an interval of positive unit speeds. -/
structure Density (f : 𝓡 → 𝓡) (a b : 𝓡) (d : ℝ) : Prop where
  ha : 0 < a
  hab : a ≤ b
  na : ‖a‖ = 1
  nb : ‖b‖ = 1
  reg : Regular f
  support : Function.support f ⊆ Icc a b
  band : ∃ A, ∀ x, JetBound (cap d⁻¹) f x A
  hd : 1 ≤ d

namespace Density

variable {a b : 𝓡} {d : ℝ}

theorem hb (hf : Density f a b d) : 0 < b := hf.ha.trans_le hf.hab

def recip (f : 𝓡 → 𝓡) (x : 𝓡) : 𝓡 := f x⁻¹

theorem unit (hf : Density f a b d) {x} (hx : f x ≠ 0) : ‖x‖ = 1 := by
  obtain ⟨hl, hr⟩ := hf.support hx
  exact le_antisymm ((norm_mono (hf.ha.le.trans hl) hr).trans hf.nb.le)
    (hf.na.ge.trans (norm_mono hf.ha.le hl))

theorem support_recip (hf : Density f a b d) :
    Function.support (recip f) ⊆ Icc b⁻¹ a⁻¹ := by
  intro x hx
  obtain ⟨hl, hr⟩ := hf.support (show f x⁻¹ ≠ 0 from hx)
  constructor
  · simpa using inv_anti₀ (hf.ha.trans_le hl) hr
  · simpa using inv_anti₀ hf.ha hl

theorem flip (hf : Density f a b d) :
    Density (recip f) b⁻¹ a⁻¹ d := by
  have hs x (hx : f x⁻¹ ≠ 0) : ‖x‖ = 1 := by simpa using hf.unit hx
  refine ⟨inv_pos.mpr hf.hb, inv_anti₀ hf.ha hf.hab, by simp [hf.nb], by simp [hf.na],
    regular_recip hf.reg hs, hf.support_recip, ?_, hf.hd⟩
  obtain ⟨A, hj⟩ := hf.band
  exact ⟨A, fun _ => cjet_recip (inv_pos.mpr (one_pos.trans_le hf.hd))
    (inv_le_one_of_one_le₀ hf.hd) hs (hj _)⟩

theorem set_cap {d : ℝ} (hd : 0 < d) :
    cap d⁻¹ = {v | ‖v‖ * d ≤ 1} := by
  ext v
  rw [← one_div]
  exact le_div_iff₀ hd

theorem small (hf : Density f a b d) : RTest f := by
  have h := hf.band
  rw [set_cap (one_pos.trans_le hf.hd)] at h
  exact ⟨hf.reg, ⟨1, fun _ hx => by_contra fun h => hx.ne' (hf.unit h)⟩, d, h⟩

theorem short (hf : Density f a b d) : Short (cft (cx f)) d := by
  obtain ⟨A, hj⟩ := hf.band
  have hd := one_pos.trans_le hf.hd
  rw [set_cap hd] at hj
  exact Band.short_cft ⟨A, fun x => (hj x).ofReal⟩ (test hf.small) hd.le

theorem recipDensity_eq (ω : 𝓡) (f : 𝓡 → 𝓡) :
    recipDensity ω f = |ω|⁻¹ • fun y => recip f (ω⁻¹ * y) := by
  funext y
  rw [recipDensity, Pi.smul_apply, recip, mul_inv, inv_inv, smul_eq_mul, inv_mul_eq_div]
  rw [div_eq_mul_inv ω]

theorem rtest_recipDensity (hf : Density f a b d) {ω : 𝓡} (hw : ω ≠ 0) :
    RTest (recipDensity ω f) := by
  rw [recipDensity_eq]
  apply rtest_smul
  simpa only [add_zero] using rtest_affine hf.flip.small (inv_ne_zero hw) 0

theorem recip_cft (hf : Density f a b d) {ω : 𝓡} (hw : ω ≠ 0) (s : 𝓡) :
    cft (cx (recipDensity ω f)) s = cft (cx (recip f)) (ω * s) := by
  have hg := (test hf.flip.small).whole
  have h : Whole (fun y => cx (recip f) (ω⁻¹ * y)) := by
    simpa only [add_zero] using hg.comp_affine (inv_ne_zero hw) 0
  rw [recipDensity_eq, cx_smul]
  change cft (_ • fun y => cx (recip f) (ω⁻¹ * y)) s = _
  rw [cft_smul h, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def,
    cft_dilate hg (inv_ne_zero hw), abs_inv, inv_inv, div_inv_eq_mul, mul_comm s,
    inv_smul_smul₀ (abs_ne_zero.mpr hw)]

theorem short_recip_kern {ω : 𝓡} {R : ℝ} (hf : Density f a b (‖ω‖ * R)) (hw : ω ≠ 0) :
    Short (kern (recipDensity ω f)) R := by
  intro s hs
  rw [kern, hf.recip_cft hw, hf.flip.short ?_, smul_zero]
  rw [norm_mul, norm_neg]
  exact mul_lt_mul_of_pos_left hs (norm_pos_iff.mpr hw)

end Density

variable {a b ω : 𝓡} {d : ℝ}

theorem intervalIntegral_inv {h : 𝓡 → 𝓒} (hn : NearlyInternal h) (ha : 0 < a) (hab : a ≤ b) :
    intervalIntegral b⁻¹ a⁻¹ h = intervalIntegral a b (fun x => (x ^ 2)⁻¹ • h x⁻¹) := by
  have nz : ∀ x ∈ uIcc a b, x ≠ 0 := by
    rw [uIcc_of_le hab]
    exact fun x hx => (ha.trans_le hx.1).ne'
  have inv := NearlyInternalOn.id.inv nz
  have e := intervalIntegral_substitution ordConnected_univ hn inv (mapsTo_univ _ _)
    (fun x hx => (hasDerivAt_inv (nz x hx)).hasDerivWithinAt)
  have ni : NearlyInternalOn (fun x => (x ^ 2)⁻¹ • h x⁻¹) (uIcc a b) :=
    ((NearlyInternalOn.id.pow 2).inv (fun x hx => pow_ne_zero _ (nz x hx))).smul (hn.after inv)
  simp only [neg_smul] at e
  rw [intervalIntegral_neg ni] at e
  rw [intervalIntegral_symm (hn.mono (subset_univ _)), ← e, neg_neg]

def phase (f : 𝓡 → 𝓡) (ω s p : 𝓡) : 𝓒 :=
  (f p / p ^ 2) • wave (ω / p * s)

theorem Density.nonzero (hf : Density f a b d) {p} (hp : p ∈ uIcc a b) : p ≠ 0 := by
  rw [uIcc_of_le hf.hab] at hp
  exact (hf.ha.trans_le hp.1).ne'

theorem Density.ni_phase {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    {p s : X → 𝓡} (hf : Density f a b d) (hp : NearlyInternalOn p S) (hs : NearlyInternalOn s S)
    (hm : MapsTo p S (uIcc a b)) :
    NearlyInternalOn (fun x => phase f ω (s x) (p x)) S :=
  ((hf.reg.ni.after hp).div (hp.pow 2) (fun _ hx => pow_ne_zero _ (hf.nonzero (hm hx)))).smul
    ((((NearlyInternalOn.const _).div hp (fun _ hx => hf.nonzero (hm hx))).mul hs).wave)

theorem Density.phase_eq (hf : Density f a b d) (hw : ω ≠ 0) (s : 𝓡) :
    cft (cx (recipDensity ω f)) (-s) = intervalIntegral a b (phase f ω s) := by
  rw [hf.recip_cft hw, cft, mul_neg, neg_neg]
  have wh := (test hf.flip.small).whole.modulate (ω * s)
  have hs : Function.support (fun x => wave (ω * s * x) * cx (recip f) x) ⊆ Icc b⁻¹ a⁻¹ := by
    intro x hx
    refine hf.support_recip (show recip f x ≠ 0 from fun hn => ?_)
    apply hx
    simp only [cx, hn, map_zero, mul_zero]
  rw [Whole.eq_intervalIntegral_of_support wh hs, intervalIntegral_inv wh.ni hf.ha hf.hab]
  refine congrArg (intervalIntegral a b) (funext fun p => ?_)
  rw [cx, recip, inv_inv, mul_comm (wave _), ← Algebra.smul_def, smul_smul,
    inv_mul_eq_div, phase, div_eq_mul_inv ω, mul_right_comm]

variable {P : 𝓡 → 𝓒}

theorem Density.convolution (hf : Density f a b d) (hw : ω ≠ 0)
    (hP : Whole P) {q z : 𝓡} (hs : ∀ x, x < q → P x = 0) (hq : q ≤ z) :
    cconv P (-kern (recipDensity ω f)) z =
      intervalIntegral a b (fun p => (f p / p ^ 2) •
        intervalIntegral q z (fun x => (z - x) • (wave (ω / p * (z - x)) * P x))) := by
  have wk := (whole_kern (hf.rtest_recipDensity hw)).neg
  have supp : Function.support (fun x => P x * (-kern (recipDensity ω f)) (z - x)) ⊆ Icc q z := by
    intro x hx
    constructor
    · by_contra! h
      exact hx (by simp [hs x h])
    · by_contra! h
      exact hx (by simp [kern, max_eq_right (sub_nonpos.mpr h.le)])
  let F x p := P x * ((z - x) • phase f ω (z - x) p)
  have hF : NearlyInternalOn (fun y => F y.1 y.2) (uIcc q z ×ˢ uIcc a b) := by
    have h : NearlyInternalOn (fun y => z - y.1) (uIcc q z ×ˢ uIcc a b) :=
      (NearlyInternalOn.const _).sub NearlyInternalOn.id.fst
    exact (hP.ni.after NearlyInternalOn.id.fst).mul
      (h.smul (hf.ni_phase NearlyInternalOn.id.snd h (fun _ hy => hy.2)))
  rw [cconv, Whole.eq_intervalIntegral_of_support (hP.conv_integrand wk.ni z) supp]
  refine Eq.trans ?_ ((intervalIntegral_swap (F := F) hF).trans ?_)
  · refine intervalIntegral_congr fun x hx => ?_
    rw [uIcc_of_le hq] at hx
    have hn : NearlyInternalOn (phase f ω (z - x)) (uIcc a b) :=
      hf.ni_phase NearlyInternalOn.id (NearlyInternalOn.const _) (mapsTo_id _)
    dsimp only [Pi.neg_apply]
    rw [kern, max_eq_left (sub_nonneg.mpr hx.2), neg_smul, neg_neg, hf.phase_eq hw,
      ← intervalIntegral_smul hn]
    exact (intervalIntegral_const_mul ((NearlyInternalOn.const _).smul hn) _).symm
  · refine intervalIntegral_congr fun p _ => ?_
    have h : NearlyInternalOn (fun x => z - x)
      (uIcc q z) := (NearlyInternalOn.const _).sub NearlyInternalOn.id
    rw [← intervalIntegral_smul (h.smul (((NearlyInternalOn.const _).mul h).wave.mul hP.on))]
    refine congrArg (intervalIntegral q z) (funext fun x => ?_)
    rw [show F x p = P x * ((z - x) • phase f ω (z - x) p) from rfl,
      phase, mul_comm (P x), smul_comm, smul_mul_assoc, smul_mul_assoc]

/-- Average of twice-retarded primitive, given locally; Fourier multiplier. -/
theorem cft_retarded {ω a b Z : 𝓡} {R A : ℝ} {P M : 𝓡 → 𝓒} {f : 𝓡 → 𝓡}
    (h : 1 ≤ ‖ω‖ * R) (ha : 0 < a) (hab : a ≤ b)
    (ha' : ‖a‖ = 1) (hb' : ‖b‖ = 1)
    (hZ : 0 < Z) (hZ' : R < ‖Z‖)
    (hf : Regular f) (hfs : Function.support f ⊆ Icc a b)
    (hfc : ∀ x, JetBound {v | ‖v‖ * (‖ω‖ * R) ≤ 1} f x A)
    (hP : NearlyInternal P) (hPs : Short P R) (hMs : Short M R)
    (hM : ∀ z, ‖z‖ ≤ R → M z =
      intervalIntegral a b (fun p => (f p / p ^ 2) •
        intervalIntegral (-Z) z (fun x => (z - x) • (wave (ω / p * (z - x)) * P x)))) (k : 𝓡) :
    cft M k = -(densityResponse (recipDensity ω f) k * cft P k) := by
  have hw : ω ≠ 0 := by
    rintro rfl
    simp at h
    exact one_pos.not_ge h
  have hd : Density f a b (‖ω‖ * R) :=
    ⟨ha, hab, ha', hb', hf, hfs, ⟨A, by rwa [Density.set_cap (one_pos.trans_le h)]⟩, h⟩
  have hp : Whole P := ⟨hP, _, hPs⟩
  have hz (x : 𝓡) (hx : x < -Z) : R < ‖x‖ :=
    hZ'.trans_le (by simpa using norm_mono hZ.le (le_neg.mpr hx.le))
  have e : M = cconv P (-kern (recipDensity ω f)) := by
    funext z
    rcases lt_or_ge R ‖z‖ with h | h
    · rw [hMs h, hPs.cconv (hd.short_recip_kern hw).neg h]
    · rw [hM z h, hd.convolution hw hp (fun x hx => hPs (hz x hx))
        (le_of_not_gt (fun h' => (hz z h').not_ge h))]
  have wk := whole_kern (hd.rtest_recipDensity hw)
  rw [e, cft_cconv hp wk.neg, cft_neg wk, Pi.mul_apply, Pi.neg_apply,
    mul_neg, densityResponse_eq, mul_comm]

end DensityInterpolation

export DensityInterpolation (regular_densityResponse densityResponse_sub
  densityResponse_smul densityResponse_sum rtest_smul rtest_affine densityResponse_affine
  cjet_densityResponse cft_retarded TargetResponse_le)

end CauchyTransform

end

end OAI.Analysis.AsymptoticField
