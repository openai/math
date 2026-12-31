module

public import OAI.MathematicalPhysics.NavierStokes.ClassicalBreakdown.Pressure
import OAI.Analysis.Calculus.JetBounds.Special
import Mathlib.MeasureTheory.Integral.Bochner.Set


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace ClassicalBreakdown.Local

open _root_.MeasureTheory Set Function Metric Energy
open scoped ContDiff FastVector

/-! ## The identity -/

def Y (χ : R3 → ℝ) (w : Field) := ∫ x, ‖χ x • w x‖ ^ 2 / 2

section
variable {χ : R3 → ℝ} (hc : HasCompactSupport χ) (hχ : ContDiff ℝ ∞ χ)

section

include hc hχ

variable {I : Set ℝ} {f : ℝ → Field}

lemma Y_cont (hf : ContinuousOn (uncurry f) (I ×ˢ univ)) :
    ContinuousOn (fun t => Y χ (f t)) I := by
  have eq t : Y χ (f t) = ∫ x in tsupport χ, ‖χ x • f t x‖ ^ 2 / 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hx => by simp [image_eq_zero_of_notMem_tsupport hx])).symm
  simp_rw [eq]
  refine compact_cont hc ?_
  have sc := (hχ.continuous.comp continuous_snd).continuousOn.smul hf
  exact (sc.norm.pow 2).div_const _

lemma Y_hasDeriv (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ (uncurry f) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) {f' : Field} (hd : ∀ x, HasDerivAt (fun t => f t x) (f' x) t) :
    HasDerivAt (fun t => Y χ (f t)) (pair (test χ (f t)) f') t := by
  refine compact_hasDeriv hI ht ?_ hc
    (fun _ x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) fun x => ?_
  · exact (((hχ.comp contDiff_snd).contDiffOn.smul hf).norm_sq ℝ).div_const _
  · convert! ((hd x).const_smul (χ x)).norm_sq.div_const 2 using 1
    rw [← dot_eq_inner, dot_smul_right, ← dot_smul_left, mul_div_cancel_left₀ _ (by norm_num)]
    rfl

end

variable {ν : ℝ} {a : Field} {I : Set ℝ}
  {u v : ℝ → Field} {p q : ℝ → R3 → ℝ} {E F : ℝ}
  (hu : SolvesClassically ν a I u p E) (hv : SolvesClassically ν a I v q F)
  {t : ℝ} (ht : t ∈ I)

include hu hv ht

lemma div_sub (x) : coordDivergence (u t - v t) x = 0 := by
  change coordDivergence (fun x => u t x - v t x) x = 0
  rw [coordDivergence_op.sub ((hu.slice ht).differentiable (by simp) x)
    ((hv.slice ht).differentiable (by simp) x),
    hu.solenoidal t ht, hv.solenoidal t ht, sub_zero]

lemma equation_sub (x) :
    let w := u t - v t
    HasDerivAt (fun t => (u t - v t) x)
      ((ν • coordLaplacian w - advect (u t) w - advect w (v t) - (grad (p t) - grad (q t))) x) t := by
  dsimp only
  convert! (hu.equation t ht x).sub (hv.equation t ht x) using 1
  change ν • coordLaplacian (fun x => u t x - v t x) x -
    advect _ (fun x => u t x - v t x) x -
    advect (fun x => u t x - v t x) _ x - (grad (p t) x - grad (q t) x) = _
  have su := hu.slice ht
  have sv := hv.slice ht
  rw [coordLaplacian_sub ((su.of_le (by decide)).contDiffAt)
    ((sv.of_le (by decide)).contDiffAt), smul_sub,
    advect_sub_right _ (su.differentiable (by simp) x) (sv.differentiable (by simp) x),
    advect_sub_left]
  abel

include hc hχ

/-- Localized energy identity for the difference. -/
theorem balance (hI : IsOpen I) :
    let w := u t - v t
    HasDerivAt (fun t => Y χ (u t - v t))
      (ν * (visc χ w - D χ w) + flux χ (u t) w -
        pair (test χ w) (advect w (v t)) +
          (press χ w (p t) - press χ w (q t))) t := by
  intro w
  have su := hu.slice ht
  have sv := hv.slice ht
  have sw : ContDiff ℝ ∞ w := su.sub sv
  have tc : HasCompactSupport (test χ w) := hc.smul_right
  have ts := test_smooth hχ sw
  have cl : Continuous (ν • coordLaplacian w) :=
    (contDiff_coordLaplacian sw (m := ∞) (by decide)).continuous.const_smul ν
  have cw := (contDiff_advect su sw (by simp)).continuous
  have cv := (contDiff_advect sw sv (by simp)).continuous
  have cp := (contDiff_grad (hu.slice_p ht) (k := ∞) (by simp)).continuous
  have cq := (contDiff_grad (hv.slice_p ht) (k := ∞) (by simp)).continuous
  have h := Y_hasDeriv hc hχ (f := fun t => u t - v t) hI (hu.smooth.sub hv.smooth)
    ht (equation_sub hu hv ht)
  rw [pair_sub tc ts.continuous ((cl.sub cw).sub cv) (cp.sub cq),
    pair_sub tc ts.continuous (cl.sub cw) cv, pair_sub tc ts.continuous cl cw,
    pair_sub tc ts.continuous cp cq,
    pair_grad tc ts ((hu.slice_p ht).of_le (by simp)),
    pair_grad tc ts ((hv.slice_p ht).of_le (by simp)),
    pair_smul, pair_test_coordLaplacian (Or.inl hc) hχ sw,
    pair_test_advect (Or.inl hc) hχ sw su (hu.solenoidal t ht),
    sub_neg_eq_add, ← neg_sub', sub_neg_eq_add] at h
  exact h

end

/-! ## Cutoffs at a family of radii -/

def radius (R d : ℝ) := R - 4 * d

/-- Cutoff at scale d ∈ (0,R/8]. Amplitude chosen to balance the powers
of d in the hole-filling argument. -/
structure Cut (K R d : ℝ) (χ : R3 → ℝ) : Prop where
  Kpos : 0 < K
  large : 1 ≤ R
  dpos : 0 < d
  small : d ≤ R / 8
  smooth : ContDiff ℝ ∞ χ
  bound (x) : |χ x| ≤ d ^ 2
  plateau : ∀ x ∈ B (radius R d), χ x = d ^ 2
  supp : tsupport χ ⊆ B (radius R d + d)
  bd (x) : ‖fderiv ℝ χ x‖ ≤ K * d

lemma cutoffs : ∃ K > (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R →
    ∀ {d : ℝ}, d ∈ Ioc 0 (R / 8) → ∃ χ, Cut K R d χ := by
  refine ⟨36 * 8192, by positivity, fun {R} hR {d} hd => ?_⟩
  obtain ⟨hd, hsmall⟩ := hd
  let r := radius R d
  have hr : 0 ≤ r := by unfold r radius; linarith
  have hl : r < r + d := by linarith
  refine ⟨(fun x => d ^ 2 • cutBall 0 r (r + d) x),
    by positivity, hR, hd, hsmall, contDiff_const.fun_smul contDiff_cutBall, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg cutBall_nonneg]
    exact mul_le_of_le_one_right (sq_nonneg _) cutBall_le_one
  · intro x hx
    rw [cutBall_one hl hx, smul_eq_mul, mul_one]
  · exact (tsupport_smul_subset_right (fun _ => d ^ 2) _).trans (tsupport_cutBall hr hl)
  · intro x
    have h := jetAt_cutBall (a := 0) (x := x) (k := 1) hr hl
    rw [add_sub_cancel_left] at h
    change ‖fderiv ℝ (d ^ 2 • cutBall 0 r (r + d)) x‖ ≤ _
    rw [fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (h.fderiv_le (by positivity) le_rfl)
      (sq_nonneg d)).trans (le_of_eq ?_)
    field_simp

/-! ## Estimates at one time -/

structure Sized (E : ℝ) (u : Field) : Prop where
  smooth : ContDiff ℝ ∞ u
  mem : MemLp u 2 volume
  bound : l2 u ≤ E

variable {E M K R d r : ℝ}

section
variable {u v w : Field}

lemma Sized.nonneg (h : Sized E u) : 0 ≤ E := l2_nonneg.trans h.bound

lemma Sized.fourth_le (hv : Sized E v) (hM : 0 ≤ M) (hb : ∀ x, ‖v x‖ ≤ M) :
    fourth r v ≤ M * E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((l2_restrict (S := B r) hv.mem).trans hv.bound) hM)
  refine l2_le hM (hv.mem.restrict (B r)) fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  gcongr
  exact hb _

lemma fourth_add (hu : Continuous u) (hv : Continuous v) :
    fourth r (u + v) ≤ 2 * (fourth r u + fourth r v) := by
  have hf := mem_compact (hu.norm.pow 2) (S := B r) (isCompact_closedBall ..)
  have hg := mem_compact (hv.norm.pow 2) (S := B r) (isCompact_closedBall ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (l2_add hf hg) (by norm_num))
  refine l2_le (by norm_num) (hf.add hg) fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, Pi.add_apply,
    Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans ?_
  simpa using add_pow_le (norm_nonneg (u x)) (norm_nonneg (v x)) 2

namespace Cut

variable {χ : R3 → ℝ} (c : Cut K R d χ)

include c

lemma compact : HasCompactSupport χ := Pressure.compact c.supp

lemma supp' : tsupport χ ⊆ B R :=
  c.supp.trans (closedBall_subset_closedBall (by unfold radius; linarith [c.dpos]))

lemma dR : d ≤ R := by linarith [c.large, c.small]

lemma visc_le (hw : Sized E w) :
    visc χ w ≤ (3 * K ^ 2 * E ^ 2) * R ^ 3 := by
  calc
    _ ≤ _ := Energy.visc_le (E := E ^ 2)
      (by rw [← l2_sq]; exact pow_le_pow_left₀ l2_nonneg hw.bound 2) (square_int hw.mem) c.bd
    _ = (3 * K ^ 2 * E ^ 2) * d ^ 2 := by simp; ring
    _ ≤ _ := by
      have hd := c.dpos
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hd.le c.dR 2).trans (pow_le_pow_right₀ c.large (by decide)))
        (by positivity)

lemma adv_le (hw : Sized E w) (hd : ∀ x, ‖fderiv ℝ v x‖ ≤ M) :
    -pair (test χ w) (advect w v) ≤ (2 * M) * Y χ w := by
  rw [Y, ← integral_const_mul]
  have hi := integrable_norm_sq (c.smooth.continuous.smul hw.smooth.continuous)
    c.compact.smul_right
  apply (neg_le_abs _).trans
  rw [← Real.norm_eq_abs, pair]
  refine (norm_integral_le_of_norm_le ((hi.div_const 2).const_mul (2 * M)) (.of_forall fun x => ?_))
  refine (norm_dot_le ..).trans ?_
  rw [advect_eq_fderiv]
  refine (mul_le_mul_of_nonneg_left
    ((fderiv ℝ v x).le_of_opNorm_le (hd x) _) (norm_nonneg _)).trans ?_
  apply le_of_eq
  change ‖χ x • χ x • w x‖ * _ = _ * (‖χ x • w x‖ ^ 2 / 2)
  simp only [norm_smul]
  ring

lemma grad_bd (w : Field) (x : R3) :
    |χ x * advect w χ x| ≤ K * d ^ 3 * ‖w x‖ := by
  rw [abs_mul, advect_eq_fderiv]
  calc
    _ ≤ d ^ 2 * (K * d * ‖w x‖) :=
      mul_le_mul (c.bound x) ((fderiv ℝ χ x).le_of_opNorm_le (c.bd x) _)
        (abs_nonneg _) (sq_nonneg _)
    _ = _ := by ring

lemma flux_le (hu : Sized E u) (hw : Sized E w) :
    flux χ u w ≤ (K * E) * d ^ 3 * fourth (radius R (d / 2)) w := by
  let r := radius R (d / 2)
  have hd := c.dpos
  have hK := c.Kpos
  have hs : tsupport χ ⊆ B r :=
    c.supp.trans (closedBall_subset_closedBall (by unfold r radius; linarith))
  rw [flux, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B r) (by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (mt (fun h => hs h) hx)])]

  have he := mem_compact
    (c.smooth.continuous.mul (contDiff_advect hu.smooth c.smooth (by simp)).continuous)
    (S := B r) (isCompact_closedBall ..)
  refine (le_abs_self _).trans ((cauchy he
    (mem_compact (hw.smooth.continuous.norm.pow 2) (isCompact_closedBall ..))
    (fun x => le_of_eq (norm_mul ..))).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ l2_nonneg
  rw [mul_right_comm K E]
  exact (l2_le (by positivity) (hu.mem.restrict _) (c.grad_bd u)).trans
    (mul_le_mul_of_nonneg_left ((l2_restrict hu.mem).trans hu.bound) (by positivity))

end Cut

/-! ### Pressure -/

/-- The deliberately crude volume cost. -/
lemma volume_cost {g : R3 → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ B R)
    (hR : 1 ≤ R) :
    ∫ x, |g x| ≤ l2 g * (R ^ 3 * Real.sqrt vol) := by
  have hp := le_trans zero_le_one hR
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B R)
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (mt (fun h => hs h) hx)])]
  have hm := hg.memLp_of_hasCompactSupport (μ := volume) (p := 2) (Pressure.compact hs)
  refine (le_abs_self _).trans ((cauchy (hm.restrict _)
    (mem_compact (f := fun _ => (1 : ℝ)) continuous_const (isCompact_closedBall ..))
    (fun _ => by simp)).trans ?_)
  refine mul_le_mul (l2_restrict hm) ?_ l2_nonneg l2_nonneg
  simp only [l2, norm_one, one_pow, setIntegral_const, smul_eq_mul, mul_one, vol_eq hp,
    Real.sqrt_mul (pow_nonneg hp _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_left (by positivity) |>.mpr
    (le_self_pow₀ (one_le_pow₀ hR) (by decide))) (Real.sqrt_nonneg _)

/-- Part of the pressure estimate that won't need the next-scale fourth norm. -/
def exterior (K E M : ℝ) :=
  4 * K * E * (M * E) + Pressure.farCost * (2 * K * E * Real.sqrt vol) * E ^ 2

namespace Cut

variable {χ : R3 → ℝ} (c : Cut K R d χ)

include c

lemma div_le (hw : Sized E w) (hs : ∀ x, coordDivergence w x = 0) :
    l2 (coordDivergence (test χ w)) ≤ 2 * K * d ^ 3 * E := by
  have hK := c.Kpos
  have hd := c.dpos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw.bound (by positivity))
  refine l2_le (by positivity) hw.mem fun x => ?_
  rw [coordDivergence_test (c.smooth.differentiable (by simp) x)
      (hw.smooth.differentiable (by simp) x) (hs x),
    mul_assoc, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    mul_assoc 2 K, mul_assoc]
  exact mul_le_mul_of_nonneg_left (c.grad_bd w x) (by norm_num)

/-- Pressure contribution to difference energy for either pressure.
The hypothesis hL connects the squared L⁴ norms to the one for the difference. -/
lemma press_le [KernelTheory] (hw : Sized E w) (hs : ∀ x, coordDivergence w x = 0)
    {ν a I U p e t} (hν : 0 < ν) (hM : 0 ≤ M)
    (hu : SolvesClassically ν a I U p e) (hI : IsOpen I) (ht : t ∈ I) (he : e ≤ E ^ 2)
    (hL : ∀ r, fourth r (U t) ≤ 2 * (fourth r w + M * E)) :
    |press χ w (p t)| ≤
      4 * K * E * d ^ 3 * fourth (radius R (d / 2)) w + exterior K E M * R ^ 3 := by
  let r := radius R (d / 2)
  have hK := c.Kpos
  have hd := c.dpos
  have hE := hw.nonneg
  have hR := c.large
  have hF := Pressure.farCost_pos
  have sm := test_smooth c.smooth hw.smooth
  have cp : tsupport (test χ w) ⊆ tsupport χ := tsupport_smul_subset_left χ (χ • w)
  have h := Pressure.bound hu ht hν hI hd sm (cp.trans c.supp)
  rw [show radius R d + d + d = r by unfold r radius; ring] at h
  have l1 : d⁻¹ ^ 3 * (∫ x, |coordDivergence (test χ w) x|) ≤
    2 * K * E * (R ^ 3 * Real.sqrt vol) := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos hd 3)]
    refine (volume_cost (contDiff_coordDivergence sm (k := ∞) (by simp)).continuous
      (coordDivergence_op.tsupport_subset.trans (cp.trans c.supp')) hR).trans ?_
    rw [← mul_assoc (d ^ 3), ← mul_assoc (d ^ 3), mul_comm (d ^ 3) (2 * K)]
    exact mul_le_mul_of_nonneg_right (c.div_le hw hs) (by positivity)
  refine h.trans ((add_le_add (mul_le_mul (hL r) (c.div_le hw hs) l2_nonneg
    (fourth_nonneg.trans (hL r))) (mul_le_mul_of_nonneg
      (mul_le_mul_of_nonneg_left l1 hF.le) he (by positivity) (sq_nonneg E))).trans ?_)
  unfold exterior r
  linear_combination (4 * K * E * (M * E)) * pow_le_pow_left₀ hd.le c.dR 3

/-! ### Dissipation -/

lemma loc_upper (hw : Sized E w) :
    ∫ x, ‖(χ • w) x‖ ^ 2 ≤ d ^ 4 * E ^ 2 := by
  rw [← l2_sq, show d ^ 4 = (d ^ 2) ^ 2 by ring, ← mul_pow]
  refine pow_le_pow_left₀ l2_nonneg (le_trans ?_
    (mul_le_mul_of_nonneg_left hw.bound (sq_nonneg d))) 2
  refine l2_le (sq_nonneg d) hw.mem fun x => ?_
  change ‖χ x • w x‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (c.bound x) (norm_nonneg _)

lemma loc_lower (hw : Continuous w) {p : ℕ} (hp : p ≠ 0)
    (hr : r ≤ radius R d) :
    (d ^ 2) ^ p * (∫ x in B r, ‖w x‖ ^ p) ≤ ∫ x, ‖(χ • w) x‖ ^ p := by
  have hi : Integrable (fun x => ‖(χ • w) x‖ ^ p) :=
    ((c.smooth.continuous.smul hw).norm.pow p).integrable_of_hasCompactSupport
      ((loc_compact (w := w) (Or.inl c.compact)).norm.comp_left (g := (· ^ p)) (zero_pow hp))
  rw [← integral_const_mul]
  apply le_trans _ (setIntegral_le_integral (s := B r) hi
    (.of_forall fun x => pow_nonneg (norm_nonneg _) _))
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  change _ = ‖χ x • w x‖ ^ p
  rw [c.plateau _ (closedBall_subset_closedBall hr hx), norm_smul,
    Real.norm_of_nonneg (sq_nonneg _), mul_pow]

end Cut

lemma D0 {χ : R3 → ℝ} : 0 ≤ D χ w := by unfold D; positivity

/-- Control fourth moment by dissipation via GN, using plateau. -/
lemma dissipation (E : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {K R d χ w}, Cut K R d χ → Sized E w →
      (d ^ 3 * fourth (radius R d) w) ^ 4 ≤ C * D χ w ^ 3 := by
  obtain ⟨C, hC, hG⟩ := Gagliardo.compact_GN
  refine ⟨C * E ^ 2, by positivity, ?_⟩
  intro K R d χ w c hw
  have hd := c.dpos
  apply le_of_mul_le_mul_left _ (pow_pos hd 4)
  calc
    _ = ((d ^ 2) ^ 4 * fourth (radius R d) w ^ 2) ^ 2 := by ring
    _ ≤ (∫ x, ‖(χ • w) x‖ ^ 4) ^ 2 := by
      gcongr
      rw [fourth_eq, Real.sq_sqrt (by positivity)]
      exact c.loc_lower hw.smooth.continuous (by decide) le_rfl
    _ ≤ C * _ * D χ w ^ 3 :=
      hG (c.smooth.smul hw.smooth) (loc_compact (Or.inl c.compact))
    _ ≤ C * (d ^ 4 * E ^ 2) * D χ w ^ 3 := by
      have : 0 ≤ D χ w := D0
      gcongr
      exact c.loc_upper hw
    _ = _ := by ring

lemma pay {ν A C X Z : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (hZ : 0 ≤ Z)
    (h : X ^ 4 ≤ C * Z ^ 3) :
    A * X ≤ ν * Z + (A ^ 4 * C / ν ^ 3) := by
  rcases le_or_gt (A * X) (ν * Z) with hl | hl
  · exact hl.trans (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  apply le_of_mul_le_mul_right _ (pow_pos ((mul_nonneg hν.le hZ).trans_lt hl) 3)
  calc
    _ = A ^ 4 * X ^ 4 := by ring
    _ ≤ A ^ 4 * (C * Z ^ 3) := by gcongr
    _ = (A ^ 4 * C / ν ^ 3) * (ν * Z) ^ 3 := by field_simp
    _ ≤ _ := by gcongr

end

/-! ## Differential inequality -/

def demand (A R d : ℝ) (w : Field) := A * (d ^ 3 * fourth (radius R d) w)

/-- For every scale, a cutoff for which the energy satisfies a differential
inequality with a gain at the current scale and a cost at the next. -/
structure Localized (T A C H : ℝ) (w : ℝ → Field) : Prop where
  cont : ContinuousOn (uncurry w) (insert 0 (Ioo 0 T) ×ˢ univ)
  init : w 0 = 0
  hA : 0 ≤ A
  hC : 0 ≤ C
  hH : 0 ≤ H
  inequality {R d : ℝ} (hR : 1 ≤ R) (hd : d ∈ Ioc 0 (R / 8)) :
    ∃ K χ, Cut K R d χ ∧
      ∀ t ∈ Ioo 0 T, ∃ y', HasDerivAt (fun t => Y χ (w t)) y' t ∧
        y' - H * Y χ (w t) + demand A R d (w t) ≤
          C * R ^ 3 + demand A R (d / 2) (w t) / 2

variable {T ν : ℝ}

section

variable {e f : ℝ} {a : Field} {u v : ℝ → Field} {p q : ℝ → R3 → ℝ}
  (hu : SolvesClassically ν a (Ioo 0 T) u p e)
  (hv : SolvesClassically ν a (Ioo 0 T) v q f)

include hu hv

lemma sized :
    ∃ E ≥ (0 : ℝ), e ≤ E ^ 2 ∧ f ≤ E ^ 2 ∧ ∀ t ∈ Ioo 0 T,
      Sized E (u t) ∧ Sized E (v t) ∧ Sized E (u t - v t) := by
  let E := Real.sqrt e + Real.sqrt f
  have he : Real.sqrt e ≤ E := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hf : Real.sqrt f ≤ E := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hE := (Real.sqrt_nonneg e).trans he
  refine ⟨E, hE, (Real.sqrt_le_left hE).mp he, (Real.sqrt_le_left hE).mp hf, fun t ht => ?_⟩
  exact ⟨⟨hu.slice ht, hu.mem ht, (hu.mass_le ht).trans he⟩,
    ⟨hv.slice ht, hv.mem ht, (hv.mass_le ht).trans hf⟩,
    (hu.slice ht).sub (hv.slice ht), (hu.mem ht).sub (hv.mem ht),
    (l2_sub (hu.mem ht) (hv.mem ht)).trans (add_le_add (hu.mass_le ht) (hv.mass_le ht))⟩

/-- The difference solves the desired differential inequalities. Constants are
independent of time and both radii. -/
lemma localized [KernelTheory]
    (hν : 0 < ν) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Ioo 0 T, ∀ x, ‖v t x‖ ≤ M)
    (hd : ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ M) :
    ∃ A C H, Localized T A C H (fun t => u t - v t) := by
  obtain ⟨K, hK, cut⟩ := cutoffs
  obtain ⟨E, hE, he, hf, sz⟩ := sized hu hv
  obtain ⟨G, hG, diss⟩ := dissipation E
  -- One flux (K E) and two pressure terms (4 K E each)
  let A := 16 * (9 * K * E)
  let F := A ^ 4 * G / ν ^ 3
  have hA : 0 ≤ A := by unfold A; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have : 0 ≤ exterior K E M := by
    have := Pressure.farCost_pos
    unfold exterior; positivity
  refine ⟨A, ν * (3 * K ^ 2 * E ^ 2) + 2 * exterior K E M + F, 2 * M,
    hu.cont.sub hv.cont, by rw [hu.init, hv.init, sub_self],
    hA, by positivity, by positivity, fun {R d} hR hd' => ?_⟩
  obtain ⟨χ, c⟩ := cut hR hd'
  refine ⟨K, χ, c, fun t ht => ⟨_, balance c.compact c.smooth hu hv ht isOpen_Ioo, ?_⟩⟩
  obtain ⟨su, sv, sw⟩ := sz t ht
  have hs := div_sub hu hv ht
  -- Pressure costs
  have lv r := sv.fourth_le (r := r) hM (hb t ht)
  have pu := (abs_le.mp (c.press_le sw hs hν hM hu isOpen_Ioo ht he (fun r => by
    have h := fourth_add (r := r) sw.smooth.continuous sv.smooth.continuous
    rw [sub_add_cancel] at h
    exact h.trans (by gcongr; exact lv r)))).2
  have pv := (abs_le.mp (c.press_le sw hs hν hM hv isOpen_Ioo ht hf (fun r => by
    linarith only [lv r, mul_nonneg hM hE, fourth_nonneg (r := r) (u := u t - v t)]))).1
  -- Pay the current demand
  have pd : demand A R d (u t - v t) ≤ ν * D χ (u t - v t) + F * R ^ 3 :=
    (pay hν hG D0 (diss c sw)).trans
      (add_le_add le_rfl (le_mul_of_one_le_right hF (one_le_pow₀ hR)))
  -- Collect
  conv_rhs => rw [demand]
  unfold A at pd ⊢
  linear_combination
    pu + pv + pd + ν * c.visc_le sw + c.flux_le su sw + c.adv_le sw (hd t ht)

end

end ClassicalBreakdown.Local

end

end OAI.MathematicalPhysics.NavierStokes
