module

public import OAI.Analysis.AsymptoticField.MovingDomain.HolomorphicCalculus
public import OAI.Analysis.AsymptoticField.Periodic
public import OAI.Analysis.AsymptoticField.ElemReg
public import OAI.Analysis.AsymptoticField.Scalar


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain.ArcProof

open AsymptoticField Set
open scoped FastCol

variable [Scale]

variable {D : Set 𝓒} {F : 𝓒 → 𝓒}

lemma _root_.OAI.Analysis.AsymptoticField.HasRegularDerivAlongAt.cexp {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {x v : X} {f : X → 𝓡} {u : 𝓡} (d : HasRegularDerivAlongAt x v f u) (h : ExpOK (f x)) :
    HasRegularDerivAlongAt x v (fun y => cexp (f y)) (u * cexp (f x)) := by
  have : HasRegularDerivAlongAt (f x) u AsymptoticField.cexp (u * AsymptoticField.cexp (f x)) :=
    ⟨regularAt_cexp h, by simpa [cds] using cds_cexp Filter.univ_mem h [u]⟩
  exact this.comp d

/-- Exponential $\exp(-iq(z-ib))$. -/
def mode (q b : 𝓡) (z : 𝓒) : 𝓒 :=
  cexp (q * (cim z - b)) * wave (-q * cre z)

lemma hol_mode (q b : 𝓡) (h : ∀ z ∈ D, ExpOK (q * (cim z - b))) :
    Hol (mode q b) D := by
  refine ⟨((RegularOn.const q).mul (RegularOn.id.cim.sub (.const b))).cexp h |>.ofReal
    |>.mul (by fun_prop), fun z hz => ?_⟩
  have e {v} : HasRegularDerivAlongAt z v (fun z => q * (cim z - b)) (q * cim v) :=
    ((HasRegularDerivAlongAt.const q).mul
      ((HasRegularDerivAlongAt.id.clm cim).sub (.const b))).of_eq (by simp)
  have d {v} : HasRegularDerivAlongAt z v (fun z => -q * cre z) (-q * cre v) :=
    ((HasRegularDerivAlongAt.const (-q)).mul (HasRegularDerivAlongAt.id.clm cre)).of_eq (by simp)
  have m (v : 𝓒) := ((e (v := v)).cexp (h z hz)).ofReal.mul d.wave
  unfold mode
  rw [(m _).eqn, (m _).eqn]
  simp
  rw [mul_left_comm cI, ← mul_assoc cI, ← mul_assoc cI, cI_mul_cI]
  ring

abbrev P : 𝓡 := 2 * cpi

lemma Ppos : 0 < P := mul_pos zero_lt_two cpi_pos

/-- Propagate a mode from one horizontal edge to the other, in its
damping direction. Multiply by the compensating holomorphic
exponential (normalized at the target height so as not to grow),
then apply rectangle contour shift. -/
lemma shift_mode (hf : Hol F D) (ho : IsOpen D)
    {l r a b q : 𝓡} (hd : q * a ≤ q * b)
    (hm : ∀ y ∈ uIcc a b, ∀ x ∈ uIcc l r, zz x y ∈ D)
    (he : ∀ y ∈ uIcc a b, wave (-q * l) * F (zz l y) = wave (-q * r) * F (zz r y)) :
    intervalIntegral l r (fun x => wave (-q * x) * F (zz x b)) =
      cexp (q * (a - b)) * intervalIntegral l r (fun x => wave (-q * x) * F (zz x a)) := by
  let D' := D ∩ {z | ExpOK (q * (cim z - b))}
  have o : IsOpen D' := ho.inter (isOpen_expOK.preimage (by fun_prop))
  have m : ∀ x ∈ uIcc l r, ∀ y ∈ uIcc a b, zz x y ∈ D' := by
    refine fun x hx y hy => ⟨hm y hy x hx, ExpOK.of_nonpos ?_⟩
    rw [cim_zz, mul_sub]
    have qy : q * y ∈ Icc (q * a) (q * b) := by
      rw [← uIcc_of_le hd, ← image_const_mul_uIcc]
      exact mem_image_of_mem _ hy
    exact sub_nonpos.mpr qy.2
  have g := (hol_mode q b (D := D') fun _ hz => hz.2).mul (hf.mono inter_subset_left) o
  have u := g.move o m (by
    intro y hy
    simp only [mode, cim_zz, cre_zz, mul_assoc, he y hy])
  have hn : NearlyInternalOn (fun x => wave (-q * x) * F (zz x a)) (uIcc l r) :=
    ((NearlyInternalOn.const _).mul NearlyInternalOn.id).wave.mul
      (hf.reg.ni.comp (by unfold zz; fun_prop) (hm a left_mem_uIcc))
  simpa only [mode, cim_zz, cre_zz, mul_assoc, sub_self, mul_zero, cexp_zero, map_one, one_mul,
    intervalIntegral_const_mul hn] using u

lemma shift (hf : Hol F D) (ho : IsOpen D)
    {a b k : 𝓡} (hk : k ∈ cInt)
    (hd : 0 ≤ k * (b - a))
    (hm : ∀ y ∈ uIcc a b, ∀ x ∈ uIcc 0 P, zz x y ∈ D)
    (he : ∀ y ∈ uIcc a b, F (zz P y) = F (zz 0 y)) :
    pcf P (fun x => F (zz x b)) k =
      cexp (-k * (b - a)) • pcf P (fun x => F (zz x a)) k := by
  rw [mul_sub, sub_nonneg] at hd
  have u := shift_mode hf ho hd hm (by
    intro y hy
    rw [← cchar_two_cpi, ← cchar_two_cpi, cchar_zero, cchar_period P (neg_mem hk), he y hy])
  simp only [← cchar_two_cpi] at u
  rw [pcf, u, pcf, neg_mul, ← mul_neg, neg_sub, smul_comm, Algebra.smul_def (cexp _)]

/-- Periodic regular levels and damping propagation. -/
structure Strip (F : 𝓒 → 𝓒) (h : 𝓡) : Prop where
  reg {y} : |y| ≤ h → Regular (fun x => F (zz x y))
  period (y) : Function.Periodic (fun x => F (zz x y)) P
  flow {y t k} : |y| ≤ h → |t| ≤ h → k ∈ cInt → 0 ≤ k * (t - y) →
    pcf P (fun x => F (zz x t)) k = cexp (-k * (t - y)) • pcf P (fun x => F (zz x y)) k

variable {h : 𝓡}

lemma strip_of (hf : Hol F D) (ho : IsOpen D)
    (hm : ∀ x y, |y| ≤ h → zz x y ∈ D)
    (hp : ∀ y, Function.Periodic (fun x => F (zz x y)) P) :
    Strip F h := by
  refine ⟨fun hy => hf.reg.comp (by unfold zz; fun_prop) (fun _ _ => hm _ _ hy), hp, ?_⟩
  intro y t k hy ht hk hd
  have em u (hu : u ∈ uIcc y t) : |u| ≤ h :=
    abs_le.mpr (uIcc_subset_Icc (abs_le.mp hy) (abs_le.mp ht) hu)
  exact shift hf ho hk hd (fun u hu _ _ => hm _ _ (em u hu)) (fun u _ => by simpa using hp u 0)

/-- If zero at level zero, still zero halfway up. In the delicate
downward direction both steps have exactly the same damping. -/
lemma Strip.vanish (hs : Strip F (h + h)) (hh : 0 ≤ h)
    (he : ∀ x, F (zz x 0) = 0) (x : 𝓡) :
    F (zz x h) = 0 := by
  have hz : |(0 : 𝓡)| ≤ h + h := (abs_zero ..).trans_le (add_nonneg hh hh)
  have hm : |h| ≤ h + h := (abs_of_nonneg hh).trans_le (le_add_of_nonneg_right hh)
  apply eq_zero_of_pcf (hs.reg hm).ni (hs.period h) Ppos _ x
  intro k hk
  have e0 : pcf P (fun x => F (zz x 0)) k = 0 := by simp [-zz_zero, he, pcf]
  rcases le_total 0 k with k0 | k0
  · rw [hs.flow hz hm hk (mul_nonneg k0 (by simpa)), e0, smul_zero]
  · have hi : |h + h| ≤ h + h := (abs_of_nonneg (add_nonneg hh hh)).le
    rw [hs.flow hm hz hk (mul_nonneg_of_nonpos_of_nonpos k0 (by simpa)), smul_eq_zero] at e0
    rcases e0 with e | e
    · rw [hs.flow hi hm hk (mul_nonneg_of_nonpos_of_nonpos k0 (by simpa)),
        show h - (h + h) = 0 - h by simp, e, zero_smul]
    · exact e

lemma Strip.decay (hs : Strip F h) (hh : 0 ≤ h) {A : ℝ}
    (hb : ∀ x y, |y| ≤ h → ‖F (zz x y)‖ ≤ A)
    {k : 𝓡} (hk : k ∈ cInt) :
    ‖pcf P (fun x => F (zz x 0)) k‖ ≤ A * ‖cexp (-h * |k|)‖ := by
  obtain ⟨y, hy, hy'⟩ : ∃ y : 𝓡, |y| ≤ h ∧ k * (0 - y) = h * |k| := by
    rcases le_total 0 k with hk' | hk'
    · exact ⟨-h, by simp [abs_of_nonneg hh], by rw [abs_of_nonneg hk']; ring⟩
    · exact ⟨h, by simp [abs_of_nonneg hh], by rw [abs_of_nonpos hk']; ring⟩
  rw [hs.flow hy (by simpa) hk (by rw [hy']; exact mul_nonneg hh (abs_nonneg _)),
    norm_smul, neg_mul, hy', ← neg_mul, mul_comm A]
  exact mul_le_mul_of_nonneg_left
    (norm_pcf_le Ppos.ne' ((hs.reg hy).ni.mono (subset_univ _))
      (fun x _ => hb x y hy) k) (norm_nonneg _)

/-! ## Ellipses -/

variable {r : ℝ}

lemma ccosh_bound {y : 𝓡} (hy : |y| ≤ fixed r) :
    (cexp y + cexp (-y)) / 2 ≤ fixed (Real.cosh r) := by
  have hp : ExpOK (fixed r) := .fixed _
  have hm : ExpOK (-fixed r) := by rw [← fixed_neg]; exact .fixed _
  have pos (u : 𝓡) (hu : |u| ≤ fixed r) (h : cexp (-u) ≤ cexp u) :
      cexp u + cexp (-u) ≤ cexp (fixed r) + cexp (-fixed r) := by
    have hu' := (abs_le.mp hu).2
    have un : -u ≤ fixed r := neg_le.mpr (abs_le.mp hu).1
    linarith only [cexp_tangent (hp.mono hu') hp, cexp_tangent (hp.mono un) hm,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu')]
  rw [Real.cosh_eq, fixed_div, fixed_add, ← cexp_fixed, ← cexp_fixed, fixed_neg,
    fixed_ofNat]
  apply div_le_div_of_nonneg_right _ zero_le_two
  rcases le_total (cexp (-y)) (cexp y) with h | h
  · exact pos y hy h
  · rw [add_comm]
    simpa only [neg_neg] using pos (-y) (by simpa) (by simpa)

/-- Ellipse, possibly degenerate at height zero. -/
def lens (a w : 𝓒) := (a * mode 1 0 w + star a * mode (-1) 0 w) / 2

lemma lens_val (a : 𝓒) (x y : 𝓡) : lens a (zz x y) =
    (a * (cexp y * wave (-x)) + star a * (cexp (-y) * wave x)) / 2 := by
  simp only [lens, mode, cim_zz, sub_zero, one_mul, cre_zz, neg_mul, neg_neg]

lemma lens_period (a : 𝓒) (x y : 𝓡) :
    lens a (zz (x + P) y) = lens a (zz x y) := by
  rw [lens_val, lens_val, ← star_wave, wave_periodic x, star_wave]

lemma lens_real (a : 𝓒) (x : 𝓡) : lens a (zz x 0) = cre (a * wave (-x)) := by
  rw [lens_val, neg_zero, cexp_zero, map_one, one_mul, one_mul, cre_eq_half, star_mul',
    star_wave, neg_neg]

lemma lens_cos (a x : 𝓡) : lens a (zz x 0) = (↑(a * ccos x) : 𝓒) := by
  rw [lens_real, ← star_wave, ← Algebra.smul_def, map_smul, cre_star]
  rfl

lemma lens_sin (a x : 𝓡) : lens (cI * a) (zz x 0) = (↑(a * csin x) : 𝓒) := by
  rw [lens_real, ← star_wave, mul_comm cI, mul_assoc, ← Algebra.smul_def, map_smul,
    cre_mul, cre_cI, cim_cI, cim_star, zero_mul, one_mul, zero_sub, neg_neg]
  rfl

lemma lens_size (a : 𝓒) (x : 𝓡) {y : 𝓡} (hy : |y| ≤ fixed r) :
    cabs (lens a (zz x y)) ≤ cabs a * fixed (Real.cosh r) := by
  rw [lens_val, cabs_div, cabs_ofNat]
  apply (div_le_div_of_nonneg_right (cabs_add_le ..) zero_le_two).trans
  simp only [cabs_mul, cabs_wave, cabs_of_nonneg (cexp_nonneg _), cabs_star, mul_one,
    ← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ccosh_bound hy) (cabs_nonneg _)

lemma lens_size_real (a : 𝓒) (x : 𝓡) :
    cabs (lens a (zz x 0)) ≤ cabs a := by
  simpa using lens_size a x (show |(0 : 𝓡)| ≤ fixed (0 : ℝ) by simp)

private lemma strip_comp (hf : Hol F D) (ho : IsOpen D) {U} (hU : IsOpen U) {G}
    (g : Hol G U)
    (hm : ∀ x y, |y| ≤ h → G (zz x y) ∈ D)
    (hs : ∀ x y, |y| ≤ h → zz x y ∈ U)
    (hp : ∀ x y, G (zz (x + P) y) = G (zz x y)) :
    Strip (fun w => F (G w)) h := by
  have o := g.reg.ni.continuousOn.isOpen_inter_preimage hU ho
  exact strip_of (hf.comp (g.mono inter_subset_left) ho o (fun _ t => t.2)) o
    (fun x y hy => ⟨hs x y hy, hm x y hy⟩) (fun y x => congrArg F (hp x y))

lemma lens_strip (hf : Hol F D) (ho : IsOpen D) {z a : 𝓒}
    (hm : ∀ x y, |y| ≤ fixed r → z + lens a (zz x y) ∈ D) :
    Strip (fun w => F (z + lens a w)) (fixed r) := by
  let U := {w | ExpOK |cim w|}
  have hU : IsOpen U := isOpen_expOK.preimage (cim.continuous.abs)
  have g : Hol (fun w => z + lens a w) U := by
    refine (Hol.const ..).add (Hol.divide (Hol.add
      ((Hol.const ..).mul (hol_mode 1 0 ?_) hU)
      ((Hol.const ..).mul (hol_mode (-1) 0 ?_) hU) hU) (.const ..) hU (by simp)) hU
    · intro w hw
      simpa using ExpOK.mono hw (le_abs_self _)
    · intro w hw
      simpa using ExpOK.mono hw (neg_le_abs _)
  exact strip_comp hf ho hU g hm
    (fun x y hy => (ExpOK.fixed _).mono (by simpa using hy))
    (fun x y => congrArg (z + ·) (lens_period a x y))

/-! ## Analytic continuation from a real segment -/

-- Given w small, choose a specific tilted ellipse based at the
-- center, passing through w halfway up a fixed-height strip
-- (twice the log here). Iterating this step of bounded geometry
-- lets us uniquely continue from a real segment along a tube.
private lemma reach {w : 𝓒} (hw : cabs w ≤ 2 * h) :
    ∃ a, cabs a ≤ h ∧ lens a (zz 0 (fixed (Real.log 5))) = w := by
  refine ⟨(125 * w - 5 * star w) / 312, ?_, ?_⟩
  · rw [cabs_div, cabs_ofNat, div_le_iff₀ (by norm_num : (0 : 𝓡) < 312)]
    apply (cabs_sub_le ..).trans
    simp only [cabs_mul, cabs_ofNat, cabs_star]
    linarith only [hw, cabs_nonneg w]
  · rw [lens_val, cexp_fixed, ← fixed_neg, cexp_fixed, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 5), fixed_inv, fixed_ofNat]
    simp only [map_ofNat, neg_zero, wave_zero, mul_one, star_div₀, star_sub, star_mul',
      star_ofNat, star_star, map_inv₀]
    ring

omit [Scale] in
private lemma cosh_num : Real.cosh (Real.log 5 + Real.log 5) ≤ 13 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
  norm_num

variable {z : 𝓒}

private lemma vanish_local (hf : Hol F D) (ho : IsOpen D)
    (he : ∀ x : 𝓡, |x| ≤ h → F (z + x) = 0)
    (hm : ∀ w, cabs w ≤ h * 13 → z + w ∈ D)
    (w : 𝓒) (hw : cabs w ≤ 2 * h) :
    F (z + w) = 0 := by
  obtain ⟨a, ha, rfl⟩ := reach hw
  have hs := lens_strip hf ho (z := z) (a := a) (r := Real.log 5 + Real.log 5) (by
    intro x y hy
    apply hm _ ((lens_size a x hy).trans _)
    exact mul_le_mul ha ((fixed_le.mpr cosh_num).trans_eq (fixed_ofNat 13))
      (fixed_nonneg_iff.mpr (Real.cosh_pos _).le) ((cabs_nonneg _).trans ha))
  rw [fixed_add] at hs
  apply hs.vanish (fixed_nonneg_iff.mpr (Real.log_pos (by norm_num)).le) _ 0
  intro x
  have hx := (lens_size_real a x).trans ha
  rw [lens_real, cabs_ofReal] at hx
  simp only [lens_real]
  exact he _ hx

omit [Scale] in
private lemma propagate (hr : 0 < r) (p : ℝ → Prop)
    (hp : ∀ t ∈ Icc 0 1, p t → ∀ s : ℝ, |s - t| ≤ r → p s) (h : p 0) :
    p 1 := by
  refine (isPreconnected_Icc.induction₂ (fun x y => p x ↔ p y) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)).mp h
  intro x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr),
    self_mem_nhdsWithin] with y hy hys
  have hxy := le_of_lt (show |y - x| < r from hy)
  exact ⟨fun a => hp x hx a y hxy, fun b => hp y hys b x (by rwa [abs_sub_comm])⟩

lemma radial_coeff {t : ℝ} (ht : t ∈ Icc 0 1) : |fixed t| ≤ 1 := by
  rw [abs_of_nonneg (fixed_nonneg_iff.mpr ht.1)]
  simpa using fixed_le.mpr ht.2

/-- Standard thickness around a radial segment. -/
def Tube (D : Set 𝓒) (z : 𝓒) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : 𝓒, cabs w ≤ fixed b → fixed t • z + w ∈ D

private lemma vanish_tube (hf : Hol F D) (ho : IsOpen D)
    {a : ℝ} (ha : 0 < a) (he : ∀ x : 𝓡, |x| ≤ fixed a → F x = 0)
    (hm : Tube D z) (hz : cabs z ≤ 1) :
    F z = 0 := by
  obtain ⟨b, hb, hm⟩ := hm
  let r := min a (b / 13)
  have hr : 0 < r := lt_min ha (by positivity)
  have hra : fixed r ≤ fixed a := fixed_le.mpr (min_le_left ..)
  have hrb : fixed r * 13 ≤ fixed b := by
    rw [← fixed_ofNat, ← fixed_mul]
    exact fixed_le.mpr ((le_div_iff₀ (by norm_num)).mp (min_le_right ..))
  let p (t : ℝ) := ∀ x : 𝓡, |x| ≤ fixed r → F (fixed t • z + x) = 0
  suffices h : p 1 by simpa using h 0 (by simpa using (fixed_pos_iff.mpr hr).le)
  refine propagate hr p ?_ (fun x hx => by simpa using he x (hx.trans hra))
  intro t ht ih s hs x hx
  rw [show fixed s • z = fixed t • z + fixed (s - t) • z by
    rw [fixed_sub, sub_smul, add_sub_cancel], add_assoc]
  apply vanish_local hf ho ih (fun w hw => hm t ht w (hw.trans hrb))
  apply (cabs_add_le ..).trans
  rw [cabs_smul, cabs_ofReal, two_mul]
  rw [← fixed_abs]
  exact add_le_add ((mul_le_of_le_one_right (fixed_nonneg_iff.mpr (abs_nonneg _)) hz).trans
    (fixed_le.mpr hs)) hx

variable {D' : Set 𝓒} {G : 𝓒 → 𝓒}

lemma Tube.inter (h : Tube D z) (h' : Tube D' z) : Tube (D ∩ D') z :=
  let ⟨a, ha, h⟩ := h
  let ⟨b, hb, h'⟩ := h'
  ⟨min a b, lt_min ha hb, fun t ht w hw =>
    ⟨h t ht w (hw.trans (fixed_le.mpr (min_le_left ..))),
     h' t ht w (hw.trans (fixed_le.mpr (min_le_right ..)))⟩⟩

lemma unique_tube (hf : Hol F D) (hg : Hol G D') (ho : IsOpen D) (ho' : IsOpen D')
    {a : ℝ} (ha : 0 < a) (he : ∀ x : 𝓡, |x| ≤ fixed a → F x = G x)
    (hm : Tube D z) (hm' : Tube D' z) (hz : cabs z ≤ 1) :
    F z = G z :=
  sub_eq_zero.mp (vanish_tube (F := fun z => F z - G z) ((hf.mono inter_subset_left).sub
    (hg.mono inter_subset_right) (ho.inter ho')) (ho.inter ho') ha
    (fun x hx => sub_eq_zero.mpr (he x hx)) (hm.inter hm') hz)

lemma tube_of_ball {a b : ℝ} (hz : cabs z ≤ fixed a) (hab : a < b)
    (h : ∀ w, cabs w ≤ fixed b → w ∈ D) : Tube D z := by
  refine ⟨b - a, sub_pos.mpr hab, fun t ht w hw => h _ ((cabs_add_le ..).trans ?_)⟩
  rw [cabs_smul, ← add_sub_cancel (fixed a) (fixed b), ← fixed_sub]
  exact add_le_add ((mul_le_of_le_one_left (cabs_nonneg _) (radial_coeff ht)).trans hz) hw

lemma disk_radius (hz : z ∈ disk) : ∃ a : ℝ, a < 1 ∧ cabs z ≤ fixed a := by
  simpa [slit, abs_of_nonneg (cabs_nonneg _)] using (show cabs z ∈ slit from hz)

lemma disk_point {a : ℝ} (ha : a < 1) (hz : cabs z ≤ fixed a) : z ∈ disk :=
  ⟨a, ha, (abs_of_nonneg (cabs_nonneg _)).trans_le hz⟩

lemma tube_disk (hz : z ∈ disk) : Tube disk z := by
  obtain ⟨a, ha, hz⟩ := disk_radius hz
  obtain ⟨b, hab, hb⟩ := exists_between ha
  exact tube_of_ball hz hab (fun _ => disk_point hb)

lemma unique_disk (hf : Hol F disk) (hg : Hol G disk)
    {a : ℝ} (ha : 0 < a)
    (he : ∀ x ∈ slit, |x| ≤ fixed a → F x = G x) :
    EqOn F G disk := by
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min ha zero_lt_one)
  intro z hz
  exact unique_tube hf hg isOpen_disk isOpen_disk hb
    (fun x hx => he x ⟨b, lt_of_lt_of_le hb' (min_le_right ..), hx⟩
      (hx.trans (fixed_le.mpr (hb'.le.trans (min_le_left ..)))))
    (tube_disk hz) (tube_disk hz) (cabs_lt_of_disk hz).le

end AsymptoticField.MovingDomain.ArcProof

end

end OAI.Analysis
