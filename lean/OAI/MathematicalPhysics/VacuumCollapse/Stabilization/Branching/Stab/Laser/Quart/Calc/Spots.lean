module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc

open scoped Names

open_stabilization_methods

/-!
# Two-spot pattern for quartic devices

We use two spots of width s^12 and separation 2s. First estimate the mass of
various patterns of resonance, then the quartic response symbol in what will
be the dominant region (one beating pair in each spot). There the frequency
difference must be nearly perpendicular to the separation axis. Thanks to lack
of longitudinal singularity after including the **two** phase differences,
ordinary estimates with smooth coefficients suffice for all the errors. See
[V, K6].
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped SmoothBranching.TensorRing.Gen
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Quart SmoothBranching.Stab.Laser.Quart.Calc

open Filter Set MeasureTheory Branching.EAlg SmoothBranching.EAlg SmoothBranching.EAlg.Palatini
open SmoothBranching.Stab.Laser.Quart.Calc.Channel hiding volume
open Branching.Stab.Laser.Quart.Calc.Channel hiding volume
open scoped Real ContDiff

/-! ## A unit-height spot -/

def blob {n : ℕ} (x : V n) := Real.smoothTransition (2 - 2 * rad x ^ 2)

def spot (r : ℝ) (d x : V 3) := blob (r⁻¹ • (x - d))

variable {r : ℝ} {d e x : V 3}

lemma blob_cd {n : ℕ} : ContDiff ℝ ∞ (blob (n := n)) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_sq_rad))

lemma spot_cd (r : ℝ) (d : V 3) : ContDiff ℝ ∞ (spot r d) :=
  blob_cd.comp ((contDiff_const (c := r⁻¹)).smul (contDiff_id.sub contDiff_const))

lemma blob_lt {n : ℕ} {x : V n} (h : blob x ≠ 0) : rad x < 1 := by
  by_contra! hz
  exact h (Real.smoothTransition.zero_of_nonpos (by nlinarith))

lemma blob_one {n : ℕ} {x : V n} (hx : rad x ≤ 1/2) : blob x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [rad_nonneg x])

lemma spot_lt (hr : 0 < r) (h : spot r d x ≠ 0) : rad (x-d) < r := by
  have := blob_lt h
  rwa [rad_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one] at this

lemma spot_one (hr : 0 < r) (hx : rad (x-d) ≤ r/2) : spot r d x = 1 := by
  apply blob_one
  rw [rad_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one_div]
  exact hx

lemma spot_nonneg : 0 ≤ spot r d x := Real.smoothTransition.nonneg _
lemma spot_le : spot r d x ≤ 1 := Real.smoothTransition.le_one _

lemma spot_bnd (r : ℝ) (d : V 3) : Bnd (roundArea 3) (spot r d) :=
  Bnd.round (spot_cd r d).continuous.continuousOn

def button (r : ℝ) (d : V 3) :=
  {x | rad (x-d) < r}.indicator (fun _ ↦ (1 : ℝ))

lemma button_integrable : Integrable (button r d) (roundArea 3) :=
  (integrable_const _).indicator (measurableSet_lt
    (continuous_rad.comp (continuous_id.sub continuous_const)).measurable measurable_const)

lemma chord_sq (hd : rad d = 1) (he : rad e = 1) :
    rad (e-d) ^ 2 = 2 * (1 - d ⬝ᵥ e) := by
  rw [rad_sq]
  simp only [sub_dotProduct, dotProduct_sub, rad_eq_one.mp hd, rad_eq_one.mp he,
    dotProduct_comm e d]
  ring

lemma button_mass (hd : rad d = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    ∫ x, button r d x ∂roundArea 3 = π * r ^ 2 := by
  set a := 1 - r ^ 2 / 2
  let f := (Ioi a).indicator (fun _ ↦ (1 : ℝ))
  have e : button r d =ᵐ[roundArea 3] (fun x ↦ f (d ⬝ᵥ x)) := by
    filter_upwards [Round.ae_unit] with x hx
    have h : rad (x-d) < r ↔ a < d ⬝ᵥ x := by
      rw [← sq_lt_sq₀ (rad_nonneg _) hr.le, chord_sq hd hx]
      dsimp [a]; constructor <;> intro <;> linarith
    simp only [button, f, indicator, mem_ofPred, mem_Ioi, h]
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  rw [integral_congr_ae e, Round.integral_height hd hf.aestronglyMeasurable]
  dsimp only [f]
  have hi : Ioo (-1) 1 ∩ Ioi a = Ioo a 1 :=
    Set.ext (fun x ↦ ⟨fun h ↦ ⟨h.2,h.1.2⟩,
      fun h ↦ ⟨⟨lt_trans (by dsimp [a]; nlinarith) h.1,h.2⟩,h.1⟩⟩)
  have he : a ≤ 1 := by dsimp [a]; nlinarith
  rw [setIntegral_indicator measurableSet_Ioi, hi, setIntegral_const,
    Real.volume_real_Ioo_of_le he]
  simp only [smul_eq_mul,a]; ring

lemma spot_lower (hd : rad d = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    π * (r/2)^2 ≤ ∫ x, spot r d x ∂roundArea 3 := by
  rw [← button_mass hd (by positivity) (by linarith)]
  apply integral_mono button_integrable (spot_bnd _ _).integrable
  intro x
  dsimp only [button,indicator]
  split
  · rename_i h; rw [spot_one hr (show rad (x-d) < r/2 from h).le]
  · exact spot_nonneg

lemma spot_upper (hd : rad d = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    ∫ x, spot r d x ∂roundArea 3 ≤ π * r^2 := by
  rw [← button_mass hd hr hr']
  apply integral_mono (spot_bnd _ _).integrable button_integrable
  intro x
  dsimp only [button,indicator]
  split
  · exact spot_le
  · rename_i h
    exact (by_contra fun he ↦ h (spot_lt hr he) : spot r d x = 0).le

/-! ## Physical-space expressions for quartet masses -/

def lamp (f : V 3 → ℝ) := synth (roundArea 3) id (fun d ↦ (f d : ℂ))
def twice (f : V 3 → ℝ) (a : Duo) := f a.1 * f a.2

variable {f g : V 3 → ℝ}

lemma twice_bnd (hf : Bnd (roundArea 3) f) : Bnd pairs (twice f) :=
  (hf.fst _).mul (hf.snd _)

lemma twice_quart (s : Channel) (hf : Bnd (roundArea 3) f) (hg : Bnd (roundArea 3) g) :
    Bnd s.quart (fun q ↦ twice f q.1 * twice g q.2) :=
  ((twice_bnd hf).comp s.quart_fst).mul ((twice_bnd hg).comp s.quart_snd)

def doubleLamp (s : Channel) (f : V 3 → ℝ) : V 3 → ℂ :=
  synth pairs s.freq (fun a ↦ (twice f a : ℂ))

lemma lamp_same (f : V 3 → ℝ) (x : V 3) :
    doubleLamp same f x = lamp f x * lamp f x := by
  rw [doubleLamp, lamp, synth_mul, show same.freq = _ from funext freq_same]
  simp only [twice, Complex.ofReal_mul, id_eq]

lemma lamp_mixed (f : V 3 → ℝ) (x : V 3) :
    doubleLamp mixed f x = ↑(‖lamp f x‖^2 : ℝ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', starRingEnd_apply, lamp, synth_star,
    synth_mul, doubleLamp, show mixed.freq = _ from funext freq_mixed]
  simp only [twice, Complex.ofReal_mul, id_eq, Complex.star_def,
    Complex.conj_ofReal, sub_eq_add_neg]

lemma lamp_planch (s : Channel) (hf : Bnd (roundArea 3) f) (hg : Bnd (roundArea 3) g) :
    ∫ x, doubleLamp s f x * star (doubleLamp s g x) =
      ↑(∫ q, twice f q.1 * twice g q.2 ∂s.quart) := by
  rw [← integral_complex_ofReal]
  simpa only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, doubleLamp] using
    s.plancherel ((twice_bnd hf).map Complex.continuous_ofReal)
      ((twice_bnd hg).map Complex.continuous_ofReal)

lemma mass_eq (hf : Bnd (roundArea 3) f) :
    ∫ q, quadProd f q ∂mixed.quart = ∫ q, quadProd f q ∂same.quart := by
  change ∫ q, twice f q.1 * twice f q.2 ∂mixed.quart =
    ∫ q, twice f q.1 * twice f q.2 ∂same.quart
  apply Complex.ofReal_injective
  rw [← lamp_planch _ hf hf, ← lamp_planch _ hf hf]
  simp only [Complex.star_def, Complex.mul_conj']
  simp [lamp_mixed, lamp_same, sq]

lemma mixed_mass (hf : Bnd (roundArea 3) f) (hg : Bnd (roundArea 3) g) :
    ∫ q, twice f q.1 * twice g q.2 ∂mixed.quart =
      ∫ x, ‖lamp f x‖^2 * ‖lamp g x‖^2 := by
  apply Complex.ofReal_injective
  rw [← lamp_planch _ hf hg, ← integral_complex_ofReal]
  simp [lamp_mixed]

lemma lamps_int (hf : Bnd (roundArea 3) f) (hg : Bnd (roundArea 3) g) :
    Integrable (fun x ↦ ‖lamp f x‖^2 * ‖lamp g x‖^2) := by
  have h {f : V 3 → ℝ} (hf : Bnd (roundArea 3) f) : MemLp (fun x ↦ ‖lamp f x‖^2) 2 := by
    have : MemLp (doubleLamp mixed f) 2 :=
      mixed.synth_l2 ((twice_bnd hf).map Complex.continuous_ofReal)
    simpa [lamp_mixed] using this.norm
  exact (h hf).integrable_mul (h hg)

lemma spot_cos (hr : 0 < r) (hx : ‖x‖ < (4*r)⁻¹) {p : V 3} (hp : rad p ≤ r) :
    1/2 ≤ (osc p x).re := by
  have hu : (4*r)*‖x‖ < 1 := by
    rw [mul_comm, ← lt_div_iff₀ (by positivity), one_div]
    exact hx
  have h : |p ⬝ᵥ x| ≤ 1/2 := calc
    _ ≤ _ := abs_dotProduct_le p x
    _ ≤ r * (2 * ‖x‖) := by
      refine mul_le_mul hp ((rad_le x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
        (rad_nonneg _) hr.le
      rw [Real.sqrt_le_iff]; norm_num
    _ ≤ _ := by linarith
  rw [osc, neg_mul, mul_comm, ← neg_mul, ← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, ← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    (h.trans (by linarith [Real.two_le_pi]))

lemma spot_lamp (hd : rad d = 1) (hr : 0 < r) (hr' : r ≤ 1) (hx : ‖x‖ < (4*r)⁻¹) :
    π/8 * r^2 ≤ ‖lamp (spot r d) x‖ := by
  have he : osc (-d) x * lamp (spot r d) x =
      ∫ p, osc (-d+p) x * ↑(spot r d p) ∂roundArea 3 := by
    simp only [osc_add, mul_assoc, integral_const_mul, lamp, synth, id_eq]
  have hi : Integrable (fun p ↦ osc (-d+p) x * ↑(spot r d p)) (roundArea 3) :=
    ((((Bnd.const _).add bnd_id_round).osc x).mul ((spot_bnd _ _).map
      Complex.continuous_ofReal)).integrable
  apply le_trans (b := (osc (-d) x * lamp (spot r d) x).re)
  · rw [he]; refine le_trans ?_ (integral_re hi).le
    have hlo := mul_le_mul_of_nonneg_left (spot_lower hd hr hr') (show 0 ≤ (1/2:ℝ) by norm_num)
    rw [← integral_const_mul] at hlo
    apply le_trans (le_trans (le_of_eq (by ring)) hlo)
    refine integral_mono ((spot_bnd _ _).integrable.const_mul _) hi.re (fun p ↦ ?_)
    change 1/2 * spot r d p ≤ (osc (-d+p) x * _).re
    by_cases hz : spot r d p = 0
    · simp [hz]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right
      (spot_cos hr hx (by rw [add_comm, ← sub_eq_add_neg]; exact (spot_lt hr hz).le)) spot_nonneg
  · exact (Complex.re_le_norm _).trans (by rw [norm_mul, norm_osc, one_mul])

def ballSize := volume.real (Metric.ball (0 : V 3) 1)

lemma ballSize_pos : 0 < ballSize :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨_,Metric.mem_ball_self one_pos⟩).ne'
    measure_ball_lt_top.ne

lemma ball_mass (hr : 0 < r) : volume.real (Metric.ball (0 : V 3) r) = r^3 * ballSize := by
  rw [Measure.real, Measure.addHaar_ball_of_pos _ _ hr]
  have e : Module.finrank ℝ (V 3) = 3 := by simp [V]
  rw [e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl

def massLow := (π/8)^4 / 4^3 * ballSize

lemma massLow_pos : 0 < massLow := by unfold massLow; have := ballSize_pos; positivity

lemma spot_cross (hd : rad d = 1) (he : rad e = 1) (hr : 0 < r) (hr' : r ≤ 1) :
    massLow * r^5 ≤ ∫ q, twice (spot r d) q.1 * twice (spot r e) q.2 ∂mixed.quart := by
  have hf := spot_bnd r d
  have hg := spot_bnd r e
  have hi := lamps_int hf hg
  rw [mixed_mass hf hg]
  set u := π/8 * r^2
  have hlo : massLow * r^5 = ∫ _x in Metric.ball (0 : V 3) (4*r)⁻¹, u^2 * u^2 := by
    rw [setIntegral_const, smul_eq_mul, ball_mass (by positivity)]
    dsimp [massLow,u]
    field_simp
  rw [hlo]
  refine le_trans ?_ (setIntegral_le_integral (s := Metric.ball 0 (4*r)⁻¹) hi
    (.of_forall (fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))))
  refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    hi.integrableOn measurableSet_ball (fun x hx ↦ ?_)
  rw [Metric.mem_ball, dist_zero_right] at hx
  gcongr
  · exact spot_lamp hd hr hr' hx
  · exact spot_lamp he hr hr' hx

/-! ## Pattern geometry -/

open SmoothBranching.Stab.Port.Control hiding mixed

namespace Pattern

def axis : V 2 := Pi.single 0 1
def side : Bool → ℝ
  | true => 1
  | false => -1

def center (s : ℝ) (i : Bool) : V 3 := skyDir ((side i * s) • axis)
def width (s : ℝ) := s^12
def point (s : ℝ) (i : Bool) := spot (width s) (center s i)
def two (s : ℝ) (d : V 3) := point s false d + point s true d

structure Small (s : ℝ) : Prop where
  pos : 0 < s
  le : s ≤ 1/100

variable {s : ℝ}

lemma rad_axis : rad axis = 1 := by simp [rad_eq_one, axis]

lemma Small.wpos (h : Small s) : 0 < width s := pow_pos h.pos _

lemma Small.wle (h : Small s) : width s ≤ s/100 :=
  (pow_le_pow_of_le_one h.pos.le (show s ≤ 1 by linarith [h.le]) (by decide : 2 ≤ 12)).trans
    (by nlinarith [h.pos,h.le])

lemma Small.wle_one (h : Small s) : width s ≤ 1 := by linarith [h.wle,h.le]

lemma rad_side (s : ℝ) (i : Bool) : rad ((side i * s) • axis) = |s| := by
  rw [rad_smul, rad_axis]; cases i <;> simp [side]

lemma Small.center_unit (h : Small s) (i : Bool) : rad (center s i) = 1 :=
  rad_skyDir (by rw [rad_side, abs_of_pos h.pos]; linarith [h.le])

lemma center_x (s : ℝ) (i : Bool) : center s i 0 = side i * s := by
  simp [center,skyDir,axis]

lemma center_y (s : ℝ) (i : Bool) : center s i 1 = 0 := by simp [center,skyDir,axis]

lemma center_z (s : ℝ) (i : Bool) : center s i 2 = Real.sqrt (1-s^2) := by
  simp [center,skyDir,rad_side]

lemma drop_center (s : ℝ) (i : Bool) : skyDrop (center s i) = (side i * s) • axis :=
  skyDrop_skyDir _

lemma center_sub (s : ℝ) (i : Bool) :
    center s i - center s (!i) = Pi.single 0 (2 * side i * s) := by
  funext j
  fin_cases j <;> simp [center_x,center_y,center_z]
  cases i <;> simp [side] <;> ring

lemma Small.distance (h : Small s) (i : Bool) :
    rad (center s i - center s (!i)) = 2*s := by
  rw [← sq_eq_sq₀ (rad_nonneg _) (by linarith [h.pos]),
    rad_sq, center_sub, dotProduct_single, Pi.single_eq_same]
  cases i <;> simp only [side] <;> ring

lemma rad_center (h : Small s) (i : Bool) : rad (center s i - pole) ≤ 2*s := by
  rw [← sq_le_sq₀ (rad_nonneg _) (by linarith [h.pos]),
    chord_sq pole_unit (h.center_unit i), pole, single_dotProduct, one_mul, center_z]
  have t : 0 ≤ 1 - s^2 := by nlinarith [h.pos,h.le]
  have u : 1-s^2 ≤ Real.sqrt (1-s^2) :=
    (Real.le_sqrt t t).mpr (pow_le_of_le_one t (by nlinarith) (by decide))
  nlinarith

lemma two_cd (s : ℝ) : ContDiff ℝ ∞ (two s) := (spot_cd ..).add (spot_cd ..)
lemma two_bnd (s : ℝ) : Bnd (roundArea 3) (two s) := (spot_bnd ..).add (spot_bnd ..)

lemma two_nonneg : 0 ≤ two s d := add_nonneg spot_nonneg spot_nonneg
lemma two_le : two s d ≤ 2 := (add_le_add spot_le spot_le).trans (by norm_num)

lemma branch_exists (hn : two s d ≠ 0) : ∃ i, point s i d ≠ 0 := by
  by_contra! hz
  exact hn (by rw [two, hz, hz, zero_add])

lemma triangle (d x e : V 3) : rad (d-e) ≤ rad (d-x) + rad (x-e) :=
  (show d-x+(x-e) = d-e by abel) ▸ rad_add_le _ _

lemma Small.close (h : Small s) {i : Bool} (hp : point s i d ≠ 0) :
    rad (d-center s i) ≤ width s := (spot_lt h.wpos hp).le

lemma Small.near (h : Small s) (hp : two s d ≠ 0) :
    rad (d-pole) ≤ 3*s := by
  obtain ⟨i,hi⟩ := branch_exists hp
  exact (triangle d (center s i) pole).trans (by
    linarith [h.close hi,h.wle,h.pos,rad_center h i])

lemma Small.cap (h : Small s) (hp : two s d ≠ 0) : 9/10 ≤ d 2 := by
  have t := (norm_le_pi_norm (d-pole) 2).trans ((norm_le_rad _).trans (h.near hp))
  rw [Real.norm_eq_abs, Pi.sub_apply,pole,Pi.single_eq_same] at t
  linarith [(abs_le.mp t).1,h.le]

lemma Small.drop (h : Small s) (hp : two s d ≠ 0) : ‖skyDrop d‖ ≤ 3*s := by
  apply (pi_norm_le_iff_of_nonneg (by linarith [h.pos])).mpr
  intro i
  have hz : pole i.castSucc = 0 := by fin_cases i <;> simp [pole]
  simpa only [skyDrop, Pi.sub_apply,hz,sub_zero] using
    (norm_le_pi_norm (d-pole) i.castSucc).trans ((norm_le_rad _).trans (h.near hp))

lemma Small.separate (h : Small s) {i : Bool} (hd : point s i d ≠ 0)
    (he : point s (!i) e ≠ 0) : s ≤ rad (d-e) := by
  have h₁ := triangle (center s i) d (center s (!i))
  have h₂ := triangle d e (center s (!i))
  rw [h.distance, rad_sub_comm (center s i)] at h₁
  linarith [h.close hd,h.close he,h.wle,h.pos]

lemma Small.other (h : Small s) {i : Bool} (hd : point s i d ≠ 0) :
    point s (!i) d = 0 := by
  by_contra he
  exact h.pos.not_ge (by simpa using h.separate hd he)

lemma Small.local_eq (h : Small s) {i : Bool} (hd : point s i d ≠ 0) :
    two s d = point s i d := by
  have := h.other hd
  cases i <;> simp_all [two]

lemma point_two {i : Bool} (hd : point s i d ≠ 0) : two s d ≠ 0 := by
  intro h
  have := (add_eq_zero_iff_of_nonneg
    (show 0 ≤ point s false d from spot_nonneg)
    (show 0 ≤ point s true d from spot_nonneg)).mp h
  obtain ⟨_,_⟩ := this
  cases i <;> contradiction

/-! ## Mass estimates -/

def paint (s : ℝ) (q : Quartet) := quadProd (two s) q
def mass (c : Channel) (s : ℝ) := ∫ q, paint s q ∂c.quart

lemma paint_bnd (c : Channel) (s : ℝ) : Bnd c.quart (paint s) :=
  twice_quart c (two_bnd s) (two_bnd s)

lemma paint_nonneg (s : ℝ) (q : Quartet) : 0 ≤ paint s q :=
  mul_nonneg (mul_nonneg two_nonneg two_nonneg) (mul_nonneg two_nonneg two_nonneg)

def Lit (s : ℝ) (d : V 3) : Prop := two s d ≠ 0

lemma paint_slots {q : Quartet} (h : paint s q ≠ 0) : Slots q (Lit s) := by
  rw [paint,quadProd,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

lemma mass_nonneg (c : Channel) (s : ℝ) : 0 ≤ mass c s := integral_nonneg (paint_nonneg s)

lemma two_upper (h : Small s) :
    ∫ d, two s d ∂roundArea 3 ≤ 2 * π * width s ^ 2 := by
  unfold two point
  rw [integral_add (spot_bnd _ _).integrable (spot_bnd _ _).integrable]
  exact (add_le_add (spot_upper (h.center_unit _) h.wpos h.wle_one)
    (spot_upper (h.center_unit _) h.wpos h.wle_one)).trans (le_of_eq (by ring))

lemma mass_bound : ∃ C : ℝ, ∀ c s, Small s → mass c s ≤ C * width s ^ 4 := by
  obtain ⟨K,hK,H⟩ := same.marginal
  refine ⟨4 * K * (2 * π)^2, fun c s h ↦ ?_⟩
  have he : mass c s = mass same s := by
    cases c
    · rfl
    · exact mass_eq (two_bnd s)
  have ht (a : Duo) : 0 ≤ twice (two s) a := mul_nonneg two_nonneg two_nonneg
  have hb := twice_bnd (two_bnd s)
  have e₁ : mass same s ≤ 4 * ∫ q, twice (two s) q.1 ∂same.quart := by
    rw [← integral_const_mul]
    refine integral_mono (paint_bnd same s).integrable
      ((hb.comp same.quart_fst).integrable.const_mul _) (fun q ↦ ?_)
    have e : twice (two s) q.2 ≤ 4 := (mul_le_mul two_le two_le two_nonneg (by norm_num)).trans
      (by norm_num)
    change twice (two s) q.1 * twice (two s) q.2 ≤ 4 * _
    rw [mul_comm 4]; exact mul_le_mul_of_nonneg_left e (ht _)
  have e₂ := H _ hb (ae_of_all _ (fun a ↦ ⟨ht a, by
    intro hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    rw [freq_same]
    exact (le_trans (by rw [Pi.add_apply]; linarith [h.cap ha,h.cap hb])
      (((le_abs_self ((a.1+a.2) 2)).trans (norm_le_pi_norm (a.1+a.2) 2)).trans (norm_le_rad _)))⟩))
  have e₃ : ∫ a, twice (two s) a ∂pairs ≤ (2 * π * width s ^ 2)^2 := by
    unfold twice pairs
    rw [integral_prod_mul, ← sq]
    exact pow_le_pow_left₀ (integral_nonneg (fun _ ↦ two_nonneg)) (two_upper h) 2
  rw [he]
  exact (e₁.trans (mul_le_mul_of_nonneg_left
    (e₂.trans (mul_le_mul_of_nonneg_left e₃ hK.le)) (by norm_num))).trans (le_of_eq (by ring))

/-- A leading placement: one pair in one spot, the other in the other. -/
def At (s : ℝ) (i : Bool) (d : V 3) : Prop := point s i d ≠ 0
def At2 (s : ℝ) (i : Bool) (a : Duo) := At s i a.1 ∧ At s i a.2
def Lead (s : ℝ) (q : Quartet) := ∃ i, At2 s i q.1 ∧ At2 s (!i) q.2

def focus (s : ℝ) := {q | Lead s q}.indicator (paint s)
def glow (s : ℝ) := ∫ q, focus s q ∂Channel.mixed.quart

lemma focus_nonneg (s : ℝ) (q : Quartet) : 0 ≤ focus s q :=
  indicator_nonneg (fun q _ ↦ paint_nonneg s q) _

lemma focus_integrable (s : ℝ) : Integrable (focus s) Channel.mixed.quart := by
  refine (paint_bnd Channel.mixed s).integrable.indicator ?_
  have h (i : Bool) : MeasurableSet {d | At s i d} :=
    (isOpen_ne_fun (spot_cd ..).continuous continuous_const).measurableSet
  have h₂ (i : Bool) : MeasurableSet {a | At2 s i a} := (h i).prod (h i)
  simp only [Lead, ofPred_exists]
  exact MeasurableSet.iUnion (fun i ↦ (h₂ i).prod (h₂ _))

lemma glow_bound (h : Small s) : massLow * width s ^ 5 ≤ glow s := by
  apply le_trans (spot_cross (h.center_unit false) (h.center_unit true) h.wpos h.wle_one)
  refine integral_mono ((twice_quart Channel.mixed (spot_bnd ..) (spot_bnd ..)).integrable)
    (focus_integrable s) (fun q ↦ ?_)
  change twice (point s false) q.1 * twice (point s true) q.2 ≤ focus s q
  refine (eq_or_ne _ (0 : ℝ)).elim (fun hz ↦ hz.le.trans (focus_nonneg s q)) (fun hn ↦ ?_)
  simp only [twice, mul_ne_zero_iff] at hn
  rw [focus, indicator_of_mem (show q ∈ {q | Lead s q} from ⟨false,hn⟩), paint, quadProd,
    h.local_eq hn.1.1,h.local_eq hn.1.2,h.local_eq hn.2.1,h.local_eq hn.2.2]
  exact le_rfl

lemma glow_pos (h : Small s) : 0 < glow s :=
  lt_of_lt_of_le (mul_pos massLow_pos (pow_pos h.wpos _)) (glow_bound h)

end Pattern

/-! ## The mixed diagonal coefficient -/

def UnitLit (b : ProfileFn) (d : V 3) : Prop :=
  pair (b d) (flipTen (star (b d))) = 1

lemma mixed_diag {b : ProfileFn} (hb : Helical b) (hd : rad d = 1)
    (hu : UnitLit b d) (i j : Ix) :
    Channel.mixed.qhat b (d,d) (ix i j) = (1/4 : ℝ) • (qvec 1 d i * qvec 1 d j) := by
  unfold UnitLit at hu
  simp only [qhat,datum,qs_diag Channel.mixed hd (hb.transverse d hd),mate,sign_mixed,hu]
  simp

lemma qdot (d e : V 3) :
    (∑ i, ∑ j, η i j * qvec 1 d i * qvec 1 e j) = ↑(d ⬝ᵥ e - 1 : ℝ) := by
  simp only [η, mink, apply_ite (algebraMap ℝ ℂ), map_neg, map_one, map_zero,
    ite_mul, zero_mul, neg_one_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [Fin.sum_univ_succ]
  simp [qvec_zero,qvec_sp,dotProduct]
  ring

lemma diag_pair {b : ProfileFn} (hb : Helical b)
    (hd : rad d = 1) (he : rad e = 1) (hu : UnitLit b d) (hv : UnitLit b e) :
    pair (flipTen (Channel.mixed.qhat b (d,d))) (star (Channel.mixed.qhat b (e,e))) =
      (1/16 : ℝ) • ((d ⬝ᵥ e - 1 : ℝ) : ℂ)^2 := by
  have hq (i) : star (qvec 1 e i) = qvec 1 e i := by simp [qvec]
  have hz := qvec_null hd
  unfold Null at hz
  rw [← qdot]
  simp only [pair, flipTen_ix, mixed_diag hb hd hu, Pi.star_apply, mixed_diag hb he hv,
    star_smul, star_trivial, star_mul', hq]
  tensor_ring! over ℝ [η_symm (R := ℂ), hz]

def lowCore (b : Beam) (p : ℝ × Quartet × ℝ) :=
  Channel.mixed.coreLift b (p.1,(p.2.1.1,p.2.2,0),(p.2.1.2,0,0))

lemma lowCore_cd {b : Beam} (hb : Spin b) : ContDiff ℝ ∞ (lowCore b) :=
  (Channel.mixed.coreLift_cd hb.cd).comp (contDiff_fst.prodMk
    ((contDiff_snd.fst.fst.prodMk (contDiff_snd.snd.prodMk contDiff_const)).prodMk
      (contDiff_snd.fst.snd.prodMk contDiff_const)))

lemma lowCore_eq (b : Beam) (t : ℝ) (q : Quartet) :
    Channel.mixed.core (beamAt b t) q = lowCore b (t,q,sep q.1) := rfl

lemma core_diag {b : ProfileFn} (hb : Helical b)
    (hd : rad d = 1) (he : rad e = 1) (hu : UnitLit b d) (hv : UnitLit b e) :
    Channel.mixed.core b ((d,d),(e,e)) = -(1/8) * (d ⬝ᵥ e - 1)^2 := by
  have e := diag_pair hb hd he hu hv
  rw [← Complex.ofReal_pow] at e
  simp only [core, coreFn, block, rho, sep, sub_self, rad_zero, e, Complex.smul_re,
    smul_eq_mul, Complex.ofReal_re, Channel.weight]
  ring

namespace Pattern

variable {s : ℝ}

def centers (s : ℝ) (i : Bool) : Quartet :=
  ((center s i, center s i), (center s (!i), center s (!i)))

lemma core_centers {b : Beam} {t : ℝ} (hb : Spin b)
    (hu : ∀ j, UnitLit (beamAt b t) (center s j)) (h : Small s) (i : Bool) :
    lowCore b (t, centers s i, 0) = -(1/2) * s^4 := by
  have h₁ := h.center_unit i
  have h₂ := h.center_unit (!i)
  have e := chord_sq h₁ h₂
  rw [rad_sub_comm, h.distance] at e
  have e' : center s i ⬝ᵥ center s (!i) - 1 = -2 * s^2 := by linarith
  have hz : sep (centers s i).1 = 0 := by simp [centers, sep]
  rw [← hz, ← lowCore_eq, centers, core_diag (hb.hel _) h₁ h₂ (hu _) (hu _), e']
  ring

/-! ## Close-pair geometry and leading normal -/

variable {a : Duo} {q : Quartet}

def normal (a : Duo) := (sep a)⁻¹ • (a.1 - a.2)

lemma normal_unit (ha : Good a) : rad (normal a) = 1 := rad_dir (sub_ne_zero.mpr ha.ne)

lemma normal_orth (ha : Good a) : a.1 ⬝ᵥ normal a + a.2 ⬝ᵥ normal a = 0 := by
  rw [normal, dotProduct_smul, dotProduct_smul, ← smul_add, dotProduct_sub, dotProduct_sub,
    rad_eq_one.mp ha.one, rad_eq_one.mp ha.two, dotProduct_comm a.2 a.1,
    sub_add_sub_cancel, sub_self, smul_zero]

lemma normal_eq (hq : Channel.mixed.Resonant q) : normal q.1 = normal q.2 := by
  have e := hq.freq
  rw [freq_mixed, freq_mixed] at e
  simp only [normal, sep, e]

lemma Small.tag (h : Small s) (hd : Lit s a.1) (he : Lit s a.2) (hs : sep a < s) :
    ∃ i, At2 s i a := by
  obtain ⟨i,hi⟩ := branch_exists hd
  obtain ⟨j,hj⟩ := branch_exists he
  refine ⟨i,hi,?_⟩
  by_cases hne : j = i
  · exact hne ▸ hj
  have e : j = (!i) := by cases i <;> cases j <;> simp_all
  exact (hs.not_ge (h.separate hi (e ▸ hj))).elim

def Placed (s : ℝ) (q : Quartet) (i j : Bool) :=
  At2 s i q.1 ∧ At2 s j q.2

lemma Small.one_spot (h : Small s) (hq : Channel.mixed.Resonant q) (hp : paint s q ≠ 0)
    (hs : sep q.1 < s) (hn : ¬ Lead s q) : ∃ i, Placed s q i i := by
  obtain ⟨a,b,c,d⟩ := paint_slots hp
  obtain ⟨i,hi⟩ := h.tag a b hs
  obtain ⟨j,hj⟩ := h.tag c d ((show sep q.1 = sep q.2 from hq.rho) ▸ hs)
  have e : j = i := by
    by_contra hne
    have e : j = (!i) := by cases i <;> cases j <;> first | rfl | contradiction
    exact hn ⟨i,hi,e ▸ hj⟩
  exact ⟨i,hi,e ▸ hj⟩

lemma Small.normal_near (h : Small s) (ha : Good a) {i} (hi : At2 s i a) :
    |center s i ⬝ᵥ normal a| ≤ width s := by
  have h₁ := abs_dotProduct_le (a.1 - center s i) (normal a)
  have h₂ := abs_dotProduct_le (a.2 - center s i) (normal a)
  rw [sub_dotProduct, normal_unit ha, mul_one, abs_le] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [h.close hi.1, h.close hi.2,normal_orth ha]

lemma Small.normal_x (h : Small s) (hq : Channel.mixed.Resonant q) (hl : Lead s q) :
    |s * normal q.1 0| ≤ width s := by
  obtain ⟨i,h₁,h₂⟩ := hl
  have a := abs_le.mp (h.normal_near hq.fst h₁)
  have b := abs_le.mp (h.normal_near hq.snd h₂)
  rw [← normal_eq hq] at b
  have e : center s i ⬝ᵥ normal q.1 - center s (!i) ⬝ᵥ normal q.1 =
      2 * side i * s * normal q.1 0 := by
    rw [← sub_dotProduct, center_sub, single_dotProduct]
  rw [abs_le]
  cases i <;> simp only [side] at e <;> constructor <;> linarith

lemma Small.normal_z (h : Small s) (ha : Good a) {i} (hi : At2 s i a) :
    |normal a 2| ≤ 3*s := by
  have h₁ := abs_dotProduct_le (center s i - pole) (normal a)
  rw [sub_dotProduct, normal_unit ha, mul_one] at h₁
  replace h₁ := h₁.trans (rad_center h i)
  rw [pole,single_dotProduct,one_mul,abs_le] at h₁
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h.normal_near ha hi),h.wle,h.pos]

/-! ## Phase bounds on arbitrary placements

Two centers allow simultaneous affine subtraction there. -/

variable {y : V 3 → ℝ}

def Lip (y : V 3 → ℝ) : Prop := ∀ d e, |y d - y e| ≤ rad (d-e)

def slope (s : ℝ) (y : V 3 → ℝ) := (y (center s true) - y (center s false)) / (2 * s)

def offset (s : ℝ) (y : V 3 → ℝ) := (y (center s true) + y (center s false)) / 2

def subtracted (s : ℝ) (y : V 3 → ℝ) (d : V 3) := y d - (slope s y * d 0 + offset s y)

lemma slope_le (h : Small s) (hy : Lip y) : |slope s y| ≤ 1 := by
  have hp : 0 < 2*s := by linarith [h.pos]
  rw [slope, abs_div, abs_of_pos hp, div_le_one hp]
  exact (hy _ _).trans (h.distance true).le

lemma subtracted_le (h : Small s) (hy : Lip y) (hd : Lit s d) :
    |subtracted s y d| ≤ 2 * width s := by
  obtain ⟨i,hi⟩ := branch_exists hd
  have he : subtracted s y (center s i) = 0 := by
    have := h.pos
    cases i <;> simp only [subtracted,slope,offset,center_x,side] <;> field_simp <;> ring
  have h₁ := abs_le.mp ((hy _ _).trans (h.close hi))
  have h₂ : |slope s y * (d 0 - center s i 0)| ≤ width s := by
    rw [abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (slope_le h hy)).trans
      ((norm_le_pi_norm (d-center s i) 0).trans (norm_le_rad _))).trans (h.close hi)
  unfold subtracted at he ⊢
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₂]

lemma diff_subtracted (s : ℝ) (y : V 3 → ℝ) {c : Channel} (hq : c.Resonant q) :
    c.diffBeat (subtracted s y) q = c.diffBeat y q := by
  have h := congrFun hq.freq 0
  simp only [freq,Pi.add_apply,Pi.smul_apply] at h
  simp only [diffBeat,beat,rightY,subtracted]
  linear_combination -slope s y * h

lemma Small.weighted_step (h : Small s) {c : Channel} (hq : c.Resonant q)
    (hp : paint s q ≠ 0) (hy : Lip y) :
    |c.rho q.1 * c.step y q| ≤ 8 * width s := by
  obtain ⟨a,b,d,e⟩ := paint_slots hp
  rw [← Channel.diff_eq y hq, ← diff_subtracted s y hq]
  have he (a : Duo) (ha : Lit s a.1) (hb : Lit s a.2) :
      |c.beat (subtracted s y) a| ≤ 2 * width s + 2 * width s := by
    refine (abs_add_le ..).trans (add_le_add (subtracted_le h hy ha) ?_)
    cases c <;> simpa [rightY, Channel.sign] using subtracted_le h hy hb
  exact ((abs_sub ..).trans (add_le_add (he _ a b) (he _ d e))).trans (le_of_eq (by ring))

/-! ## Weak-phase estimates -/

open scoped SmoothBranching.FastInstances

local notation "Dxy" => Port.Control.mixed

structure Test (f : V 2 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  bound (x : V 2) : jnorm 3 f x ≤ 1

variable {F G : V 2 → ℝ}

lemma Test.jet (hf : Test F) (x : V 2) : jnorm 2 (fderiv ℝ F) x ≤ 1 :=
  jnorm_fderiv_le.trans (hf.bound x)

lemma Test.jet2 (hf : Test F) (x : V 2) : jnorm 1 (fderiv ℝ (fderiv ℝ F)) x ≤ 1 :=
  jnorm_fderiv_le.trans (hf.jet x)

private lemma test_mvt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 2 → E} (hc : ContDiff ℝ ∞ f) {k : ℕ} (hb : ∀ x, jnorm (k+1) f x ≤ 1)
    (x y : V 2) : ‖f x - f y‖ ≤ ‖x-y‖ := by
  nth_rw 1 [← one_mul ‖x-y‖]
  exact convex_univ (𝕜 := ℝ) |>.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ ↦ hc.differentiable (by simp) _)
    (fun x _ ↦ (norm_le_jnorm k _ x).trans (jnorm_fderiv_le.trans (hb x)))
    trivial trivial

private lemma test_quad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 2 → E} (hc : ContDiff ℝ ∞ f) {k : ℕ} (hb : ∀ x, jnorm (k+2) f x ≤ 1)
    {x y z : V 2} (hx : ‖x-z‖ ≤ r) (hy : ‖y-z‖ ≤ r) :
    ‖f x - f y - fderiv ℝ f z (x-y)‖ ≤ r * ‖x-y‖ :=
  have ball {x} : x ∈ Metric.closedBall z r ↔ ‖x-z‖ ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm_sub]
  (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ _ ↦ hc.differentiable (by simp) _)
    (fun x hx ↦ (test_mvt (hc.fderiv_right (by simp))
      (fun u ↦ jnorm_fderiv_le.trans (hb u)) x z).trans (ball.mp hx))
    (ball.mpr hy) (ball.mpr hx)

lemma norm_drop (x : V 3) : ‖skyDrop x‖ ≤ rad x :=
  (pi_norm_le_iff_of_nonneg (rad_nonneg _)).mpr (fun _ ↦
    (norm_le_pi_norm x _).trans (norm_le_rad _))

lemma Test.lip (hf : Test F) : Lip (F ∘ skyDrop) :=
  fun d e ↦ (test_mvt hf.cd hf.bound _ _).trans (norm_drop (d-e))

variable {i j : Bool}

lemma Small.tap (h : Small s) (hf : Test F) (ha : Good a) (hi : At2 s i a) :
    |Channel.mixed.tap (F ∘ skyDrop) a -
      fderiv ℝ F (skyDrop (center s i)) (skyDrop (normal a))| ≤ width s := by
  have hnear {d : V 3} (hd : At s i d) :
      ‖skyDrop d - skyDrop (center s i)‖ ≤ width s :=
    (norm_drop _).trans (h.close hd)
  have e := (test_quad hf.cd hf.bound (hnear hi.1) (hnear hi.2)).trans
    (mul_le_mul_of_nonneg_left (norm_drop (a.1-a.2)) h.wpos.le)
  have hn : skyDrop (normal a) = (sep a)⁻¹ • (skyDrop a.1 - skyDrop a.2) := rfl
  have hp : 0 < sep a := ha.pos
  rw [hn,map_smul,smul_eq_mul,Channel.tap,rho,← mul_sub,abs_mul,
    abs_of_pos (inv_pos_of_pos hp),inv_mul_le_iff₀ hp, mul_comm (sep a)]
  simpa only [beat, rightY, sign_mixed,Int.cast_neg,Int.cast_one, neg_mul, one_mul,
    Function.comp_apply, ← sub_eq_add_neg,sep,Real.norm_eq_abs] using e

lemma Small.step (h : Small s) (hf : Test F) (hq : Channel.mixed.Resonant q) (hi : Placed s q i j) :
    |Channel.mixed.step (F ∘ skyDrop) q -
      (fderiv ℝ F (skyDrop (center s i)) -
        fderiv ℝ F (skyDrop (center s j))) (skyDrop (normal q.1))| ≤ 2 * width s := by
  have h₁ := h.tap hf hq.fst hi.1
  have h₂ := h.tap hf hq.snd hi.2
  rw [← normal_eq hq] at h₂
  rw [Channel.step,sub_apply, sub_sub_sub_comm,two_mul]
  exact (abs_sub ..).trans (add_le_add h₁ h₂)

variable {c : Channel}

def Hot (c : Channel) (s : ℝ) (q : Quartet) := c = Channel.mixed ∧ Lead s q

lemma Small.cold (h : Small s) (hf : Test F) (hq : c.Resonant q)
    (hp : paint s q ≠ 0) (hn : ¬ Hot c s q) :
    |c.step (F ∘ skyDrop) q| ≤ 8 * s ^ 11 := by
  have hw : 8 * width s = s * (8 * s^11) := by unfold width; ring
  rcases le_or_gt s (c.rho q.1) with he | he
  · have t := h.weighted_step hq hp hf.lip
    rw [abs_mul, abs_of_pos (c.rho_pos hq.fst),hw] at t
    exact (mul_le_mul_iff_right₀ h.pos).mp
      ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans t)
  cases c with
  | same => change 1 < s at he; linarith [h.le]
  | mixed =>
    obtain ⟨i,hi⟩ := h.one_spot hq hp he (fun hz ↦ hn ⟨rfl,hz⟩)
    have t := h.step hf hq hi
    rw [sub_self,zero_apply,sub_zero] at t
    have : 0 ≤ s ^ 11 := pow_nonneg h.pos.le _
    nlinarith [h.le]

lemma side_sq (i : Bool) : side i ^ 2 = 1 := by cases i <;> norm_num [side]
lemma abs_side (i : Bool) : |side i| = 1 := by cases i <;> simp [side]
lemma norm_axis : ‖axis‖ = 1 := by simp [axis,Pi.norm_single]

def xrow (F : V 2 → ℝ) : V 2 →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ F) 0 axis

lemma Test.xrow_le (hf : Test F) : ‖xrow F‖ ≤ 1 := by
  have t := (norm_le_jnorm ..).trans (hf.jet2 0)
  apply le_trans ((fderiv ℝ (fderiv ℝ F) 0).le_opNorm axis)
  rwa [norm_axis,mul_one]

lemma mixed_row (F : V 2 → ℝ) : Dxy F = xrow F (Pi.single 1 1) :=
  iteratedFDeriv_two_apply F _ _

lemma Test.mix (hf : Test F) : |Dxy F| ≤ 1 := by
  rw [mixed_row]
  exact ((xrow F).le_opNorm _).trans (by simpa [Pi.norm_single] using hf.xrow_le)

lemma Test.xrow_drop (hf : Test F) (x : V 3) :
    |xrow F (skyDrop x) - x 1 * Dxy F| ≤ |x 0| := by
  have e : skyDrop x = x 0 • axis + x 1 • Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp [skyDrop,axis]
  rw [e,map_add,map_smul,mixed_row,map_smul,smul_eq_mul,smul_eq_mul,add_sub_cancel_right,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (((xrow F).le_of_opNorm_le hf.xrow_le axis).trans
    (by rw [norm_axis,one_mul]))

lemma Test.span (hf : Test F) (hp : 0 < s) (i : Bool) :
    ‖fderiv ℝ F (skyDrop (center s i)) - fderiv ℝ F (skyDrop (center s (!i)))
      - (2 * side i * s) • xrow F‖ ≤ 2 * s^2 := by
  rw [drop_center,drop_center]
  have e (j : Bool) : ‖(side j*s) • axis - 0‖ ≤ s := by
    rw [sub_zero,norm_smul,norm_axis,mul_one,Real.norm_eq_abs,abs_mul,abs_side,
      one_mul,abs_of_pos hp]
  have h := test_quad (hf.cd.fderiv_right (by simp)) hf.jet (e i) (e (!i))
  rw [← sub_smul,show side i*s - side (!i)*s = 2 * side i * s by
    cases i <;> simp only [Bool.not_false,Bool.not_true,side] <;> ring] at h
  rw [map_smul,norm_smul, norm_axis, mul_one,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_side,abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact h.trans (le_of_eq (by ring))

lemma Small.wpow (h : Small s) {k : ℕ} (hk : k ≤ 12) : width s ≤ s^k :=
  pow_le_pow_of_le_one h.pos.le (by linarith [h.le]) hk

lemma Small.step_lead (h : Small s) (hf : Test F) (hq : Channel.mixed.Resonant q)
    (hi : Placed s q i (!i)) :
    |Channel.mixed.step (F ∘ skyDrop) q - 2 * side i * s * (normal q.1 1 * Dxy F)| ≤ 6 * s^2 := by
  let z := normal q.1
  let d := fderiv ℝ F (skyDrop (center s i)) - fderiv ℝ F (skyDrop (center s (!i)))
  have h₁ := h.step hf hq hi
  have h₂ : |d (skyDrop z) - 2 * side i * s * xrow F (skyDrop z)| ≤ 2 * s^2 :=
    ((d - _).le_of_opNorm_le (hf.span h.pos i) (skyDrop z)).trans
      (mul_le_of_le_one_right (by positivity) ((norm_drop z).trans (normal_unit hq.fst).le))
  have h₃ : |2 * side i * s * xrow F (skyDrop z) - 2 * side i * s * (z 1 * Dxy F)| ≤
      2 * width s := by
    rw [← mul_sub,abs_mul,abs_mul,abs_mul,abs_side,mul_one,abs_of_pos (by norm_num : (0:ℝ)<2),
      mul_assoc]
    gcongr
    apply le_trans (mul_le_mul_of_nonneg_left (hf.xrow_drop z) (abs_nonneg _))
    rw [← abs_mul]; exact h.normal_x hq ⟨i,hi⟩
  exact ((abs_sub_le ..).trans (add_le_add ((abs_sub_le ..).trans (add_le_add h₁ h₂)) h₃)).trans
    (by linarith [h.wpow (by decide : 2 ≤ 12)])

lemma Small.normal_y (h : Small s) (hq : Channel.mixed.Resonant q) (hl : Lead s q) :
    |normal q.1 1 ^ 2 - 1| ≤ 10 * s^2 := by
  have hx := h.normal_x hq hl
  rw [abs_mul,abs_of_pos h.pos] at hx
  have hx' : |normal q.1 0| ≤ s :=
    (mul_le_mul_iff_right₀ h.pos).mp (hx.trans (h.wpow (k := 2) (by decide) |>.trans (sq s).le))
  obtain ⟨_,hi,_⟩ := hl
  have hz := h.normal_z hq.fst hi
  have hu := rad_eq_one.mp (normal_unit hq.fst)
  simp only [dotProduct, Fin.sum_univ_three, ← sq] at hu
  rw [abs_le]
  have hx'' := pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have hz' := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hx'' hz'
  constructor <;> linarith only [hu,hx'',hz',sq_nonneg (normal q.1 0),sq_nonneg (normal q.1 2)]

private lemma prod_dist {a b A B ε δ X Y : ℝ}
    (ha : |a-A| ≤ ε) (hb : |b-B| ≤ δ) (hx : |A| ≤ X) (hy : |B| ≤ Y) :
    |a*b-A*B| ≤ ε * (δ + Y) + X * δ := by
  rw [show a*b-A*B = (a-A)*b+A*(b-B) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add
    (mul_le_mul ha (by simpa using (abs_add_le ..).trans (add_le_add hb hy))
      (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx))

lemma Small.steps (h : Small s) (hf : Test F) (hg : Test G) (hq : Channel.mixed.Resonant q)
    (hl : Lead s q) :
    |Channel.mixed.step (F ∘ skyDrop) q * Channel.mixed.step (G ∘ skyDrop) q -
      4 * s^2 * Dxy F * Dxy G| ≤ 30 * s^3 := by
  have hy := h.normal_y hq hl
  set y := normal q.1 1
  obtain ⟨i,hi⟩ := hl
  have yn : |y| ≤ 1 :=
    (norm_le_pi_norm _ _).trans ((norm_le_rad _).trans (normal_unit hq.fst).le)
  have ht {F} (hf : Test F) : |2 * side i * s * (y * Dxy F)| ≤ 2*s := by
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_side,abs_of_pos h.pos,abs_of_pos
      (by norm_num : (0:ℝ)<2),mul_one]
    exact mul_le_of_le_one_right (by linarith [h.pos])
      ((mul_le_of_le_one_right (abs_nonneg _) hf.mix).trans yn)
  have h₁ := prod_dist (h.step_lead hf hq hi) (h.step_lead hg hq hi) (ht hf) (ht hg)
  have h₂ : |2*side i*s*(y*Dxy F)*(2*side i*s*(y*Dxy G)) - 4*s^2*Dxy F*Dxy G| ≤
      4*s^2*(10*s^2) := by
    rw [show 2*side i*s*(y*Dxy F)*(2*side i*s*(y*Dxy G)) - 4*s^2*Dxy F*Dxy G =
      Dxy F * (Dxy G * (4*s^2 * (y^2-1))) by
        linear_combination 4*s^2*y^2*Dxy F*Dxy G * side_sq i,
      abs_mul, abs_mul, abs_mul (4*s^2), abs_of_nonneg (by positivity : 0 ≤ 4*s^2)]
    refine (mul_le_of_le_one_left (by positivity) hf.mix).trans ?_
    refine (mul_le_of_le_one_left (by positivity) hg.mix).trans ?_
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  exact ((abs_sub_le ..).trans (add_le_add h₁ h₂)).trans (by
    nlinarith only [h.le, pow_pos h.pos 3])

/-! ## Integrating the approximation -/

lemma duo_norm (ha : Good a) : ‖a‖ ≤ 1 :=
  max_le ((norm_le_rad _).trans ha.one.le) ((norm_le_rad _).trans ha.two.le)

lemma sep_le (ha : Good a) : sep a ≤ 2 :=
  (triangle a.1 0 a.2).trans (by simp [ha.one,ha.two]; norm_num)

lemma raised_norm (ha : Good a) : ‖raised a‖ ≤ 2 :=
  max_le ((duo_norm ha).trans (by norm_num)) (max_le
    ((abs_of_pos ha.pos).le.trans (sep_le ha))
    ((norm_le_rad (normal a)).trans ((normal_unit ha).le.trans (by norm_num))))

variable {b : Beam} {t : ℝ}

lemma existsCoreBound (hb : Spin b) (c : Channel) :
    ∃ C, 1 ≤ C ∧ ∀ t q, |t| ≤ 1 → c.Resonant q → |c.core (beamAt b t) q| ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall 0 2).exists_bound_of_continuousOn
    (c.coreLift_cd hb.cd).continuous.continuousOn
  refine ⟨max B 1, le_max_right .., fun t q ht hq ↦ ?_⟩
  rw [← c.core_lift hb _ _ hq.fst]
  apply le_max_of_le_left
  exact hB _ (mem_closedBall_zero_iff.mpr
    (max_le (ht.trans (by norm_num)) (max_le (raised_norm hq.fst) (raised_norm hq.snd))))

def Bright (b : Beam) (t s : ℝ) :=
  ∀ i, UnitLit (beamAt b t) (center s i)

private lemma placed_bound (h : Small s) (hi : At2 s i a) :
    ‖a - (center s i,center s i)‖ ≤ 2 * width s ∧ sep a ≤ 2 * width s := by
  have h₁ := h.close hi.1
  have h₂ := h.close hi.2
  constructor
  · exact (max_le ((norm_le_rad _).trans h₁) ((norm_le_rad _).trans h₂)).trans
      (by linarith [h.wpos])
  · exact (triangle a.1 (center s i) a.2).trans (by
      rw [rad_sub_comm (center s i),two_mul]; exact add_le_add h₁ h₂)

lemma existsCoreError (hb : Spin b) :
    ∃ C, 1 ≤ C ∧ ∀ t s q, |t| ≤ 1 → Small s → Bright b t s → Channel.mixed.Resonant q → Lead s q →
      |Channel.mixed.core (beamAt b t) q - (-(1/2) * s^4)| ≤ C * s^5 := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall 0 2).exists_bound_of_continuousOn
    ((lowCore_cd hb).continuous_fderiv (by simp)).continuousOn
  have hp : 0 ≤ max B 1 := zero_le_one.trans (le_max_right ..)
  refine ⟨max B 1 * 2, by linarith [le_max_right B 1], fun t s q ht h hu hq hl ↦ ?_⟩
  obtain ⟨i,h₁,h₂⟩ := hl
  have ht' : ‖t‖ ≤ 2 := ht.trans (by norm_num)
  have hc (i) : ‖center s i‖ ≤ 2 :=
    (norm_le_rad _).trans ((h.center_unit i).le.trans (by norm_num))
  have hs : ‖sep q.1‖ = sep q.1 := abs_of_pos hq.fst.pos
  have hdist : ‖(t,q,sep q.1) - (t,centers s i,(0 : ℝ))‖ ≤ 2 * width s :=
    max_le (show ‖t-t‖ ≤ _ by rw [sub_self,norm_zero]; linarith [h.wpos])
      (max_le (max_le (placed_bound h h₁).1 (placed_bound h h₂).1)
      (show ‖sep q.1-0‖ ≤ _ by rw [sub_zero,hs]; exact (placed_bound h h₁).2))
  rw [lowCore_eq,← core_centers hb hu h i]
  refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (x := (t,centers s i,0)) (y := (t,q,sep q.1))
    (fun _ _ ↦ (lowCore_cd hb).differentiable (by simp) _) hB
    (mem_closedBall_zero_iff.mpr
      (max_le ht' (max_le (max_le (max_le (hc i) (hc i)) (max_le (hc (!i)) (hc (!i))))
        (show ‖(0 : ℝ)‖ ≤ 2 by norm_num))))
    (mem_closedBall_zero_iff.mpr
      (max_le ht' (max_le ((max_le (duo_norm hq.fst) (duo_norm hq.snd)).trans (by norm_num))
        (hs.le.trans (sep_le hq.fst)))))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_max_left ..) (hdist.trans (mul_le_mul_of_nonneg_left
    (h.wpow (by decide)) (by norm_num))) (norm_nonneg _) hp

def shot (b : Beam) (t s : ℝ) : ProfileFn :=
  fun d ↦ two s d • beamAt b t d

def both (c : Channel) (F G : V 2 → ℝ) (b : Beam) (t : ℝ) (q : Quartet) :=
  c.step (F ∘ skyDrop) q * c.step (G ∘ skyDrop) q * c.core (beamAt b t) q

def wanted (F G : V 2 → ℝ) (s : ℝ) := -2 * s^6 * Dxy F * Dxy G

def stripe (c : Channel) (s : ℝ) : Quartet → ℝ :=
  match c with
  | .same => 0
  | .mixed => focus s

lemma stripe_int : Integrable (stripe c s) c.quart := by
  cases c
  · exact integrable_zero _ _ _
  · exact focus_integrable _

lemma stripe_hot (he : Hot c s q) : stripe c s q = paint s q := by
  obtain ⟨rfl,he⟩ := he
  exact indicator_of_mem (show q ∈ {q | Lead s q} from he) _

lemma stripe_cold (he : ¬ Hot c s q) : stripe c s q = 0 := by
  cases c
  · rfl
  · exact indicator_of_notMem (show q ∉ {q | Lead s q} from fun h ↦ he ⟨rfl,h⟩) _

variable {C : ℝ}

lemma both_hot (h : Small s) (hf : Test F) (hg : Test G) (hq : Channel.mixed.Resonant q)
    (hl : Lead s q) (hp : 1 ≤ C)
    (hb : |Channel.mixed.core (beamAt b t) q - (-(1/2) * s^4)| ≤ C * s^5) :
    |both Channel.mixed F G b t q - wanted F G s| ≤ 64 * C * s^7 := by
  have hx : |4*s^2*Dxy F*Dxy G| ≤ 4*s^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*s^2)]
    exact (mul_le_of_le_one_right (by positivity) hg.mix).trans
      (mul_le_of_le_one_right (by positivity) hf.mix)
  have hy : |-(1/2) * s^4| ≤ s^4 := by
    rw [neg_mul,abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  rw [show wanted F G s = 4*s^2*Dxy F*Dxy G * (-(1/2) * s^4) by unfold wanted; ring]
  refine (prod_dist (h.steps hf hg hq hl) hb hx hy).trans ?_
  nlinarith only [pow_pos h.pos 7, hp,
    mul_le_mul_of_nonneg_left (show s ≤ 1 by linarith [h.le])
      (mul_nonneg (le_trans zero_le_one hp) (pow_pos h.pos 7).le)]

lemma both_cold (h : Small s) (hf : Test F) (hg : Test G) (hq : c.Resonant q)
    (hp : paint s q ≠ 0) (he : ¬ Hot c s q) (hb : |c.core (beamAt b t) q| ≤ C) :
    |both c F G b t q| ≤ 64 * C * s^7 * width s := by
  have := h.pos
  rw [both, abs_mul,abs_mul]
  refine (mul_le_mul
    (mul_le_mul (h.cold hf hq hp he) (h.cold hg hq hp he) (abs_nonneg _) (by positivity))
    hb (abs_nonneg _) (by positivity)).trans ?_
  have hC := (abs_nonneg _).trans hb
  calc
    _ = 64 * C * s ^ 22 := by ring
    _ ≤ 64 * C * s ^ 19 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one this.le (by linarith [h.le]) (by decide)) (by positivity)
    _ = _ := by unfold width; ring

def stripes (c : Channel) (s : ℝ) := ∫ q, stripe c s q ∂c.quart

lemma stripes_le (h : Small s) : stripes c s ≤ glow s := by
  cases c
  · simpa [stripes,stripe] using (glow_pos h).le
  · exact le_rfl

lemma relative_mass :
    ∃ K, 0 ≤ K ∧ ∀ c s, Small s → width s * mass c s ≤ K * glow s := by
  obtain ⟨C,hC⟩ := mass_bound
  have hp : 0 ≤ max 0 C / massLow := div_nonneg (le_max_left ..) massLow_pos.le
  refine ⟨_,hp,fun c s h ↦ ?_⟩
  calc
    _ ≤ width s * (C * width s ^ 4) :=
        mul_le_mul_of_nonneg_left (hC _ _ h) h.wpos.le
    _ = C * width s ^ 5 := by ring
    _ ≤ max 0 C * width s ^ 5 :=
        mul_le_mul_of_nonneg_right (le_max_right ..) (pow_pos h.wpos _).le
    _ = (max 0 C / massLow * massLow) * width s ^ 5 := by
        rw [div_mul_cancel₀ _ massLow_pos.ne']
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (glow_bound h) hp

lemma gain_est (hb : Spin b) (c : Channel) :
    ∃ K, 0 ≤ K ∧ ∀ t s F G, |t| ≤ 1 → Small s → Bright b t s → Test F → Test G →
      |c.gain (shot b t s) (F ∘ skyDrop) (G ∘ skyDrop) - wanted F G s * stripes c s| ≤
        K * s^7 * glow s := by
  obtain ⟨C,hC,bc⟩ := existsCoreBound hb c
  obtain ⟨D,hD,bd⟩ := existsCoreError hb
  obtain ⟨M,hM,bm⟩ := relative_mass
  have cp := zero_le_one.trans hC
  have dp := zero_le_one.trans hD
  refine ⟨64 * (D + C*M), by positivity, fun t s F G ht h hu hf hg ↦ ?_⟩
  have := h.pos
  let A := 64 * D * s^7
  let B := 64 * C * s^7 * width s
  have hi := (paint_bnd c s).integrable
  let raw := c.kernel (beamAt b t) (F ∘ skyDrop) (G ∘ skyDrop)
  have hr : Bnd c.quart raw := c.bnd_kernel (hb.hel t)
    (fun _ _ ↦ (hf.cd.comp cd_skyDrop).contDiffAt)
    (fun _ _ ↦ (hg.cd.comp cd_skyDrop).contDiffAt)
  have eq : c.gain (shot b t s) (F ∘ skyDrop) (G ∘ skyDrop) =
      ∫ q, paint s q * raw q ∂c.quart :=
    integral_congr_ae (c.ae_resonant.mono fun _ hq ↦ c.kernel_scale (two s) (fun _ _ ↦ rfl) hq)
  have hi' : Integrable (stripe c s) c.quart := stripe_int
  rw [eq,stripes,← integral_const_mul,← integral_sub (((paint_bnd c s).mul hr).integrable)
    (hi'.const_mul _)]
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le
    (g := fun q ↦ A * stripe c s q + B * paint s q)
    ((hi'.const_mul A).add (hi.const_mul B)) ?_) ?_
  · filter_upwards [c.ae_resonant] with q hq
    have hraw : raw q = both c F G b t q := kernel_eq _ _ _ hq
    have hp := paint_nonneg s q
    rw [hraw,Real.norm_eq_abs]
    by_cases he : Hot c s q
    · rw [stripe_hot he,mul_comm,← sub_mul,abs_mul, abs_of_nonneg hp]
      obtain ⟨rfl,hl⟩ := he
      have hw := h.wpos
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (both_hot h hf hg hq hl hD (bd _ _ _ ht h hu hq hl)) hp)
        (by unfold B; positivity)
    · rw [stripe_cold he,mul_zero,mul_zero,zero_add,sub_zero,mul_comm,abs_mul,abs_of_nonneg hp]
      by_cases hz : paint s q = 0
      · rw [hz,mul_zero,mul_zero]
      exact mul_le_mul_of_nonneg_right (both_cold h hf hg hq hz he (bc _ _ ht hq)) hp
  · rw [integral_add (hi'.const_mul A) (hi.const_mul B),integral_const_mul,integral_const_mul]
    change _ * stripes c s + (_ * width s) * mass c s ≤ _
    rw [mul_assoc _ (width s)]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (stripes_le h) (by unfold A; positivity))
      (mul_le_mul_of_nonneg_left (bm _ _ h) (by positivity))).trans
      (le_of_eq (by unfold A; ring))

/-- The two-spot weak coefficient. The dominant term comes from a tight
mixed-channel pair in each spot. -/
lemma two_gain (hb : Spin b) :
    ∃ K, 0 ≤ K ∧ ∀ t s F G, |t| ≤ 1 → Small s → Bright b t s → Test F → Test G →
      |form4 (shot b t s) (F ∘ skyDrop) (G ∘ skyDrop) - wanted F G s * glow s| ≤
        K * s^7 * glow s := by
  obtain ⟨C,hC,bc⟩ := gain_est hb Channel.mixed
  obtain ⟨D,hD,bd⟩ := gain_est hb same
  refine ⟨C + D, add_nonneg hC hD, fun t s F G ht h hu hf hg ↦ ?_⟩
  have h₁ := bc _ _ _ _ ht h hu hf hg
  have h₂ := bd _ _ _ _ ht h hu hf hg
  rw [show stripes same s = 0 by simp [stripes,stripe], mul_zero, sub_zero] at h₂
  rw [form4, add_sub_right_comm, add_mul,add_mul]
  exact (abs_add_le ..).trans (add_le_add h₁ h₂)

end Pattern

end

/-!
# Design: the two spots with budgets

Last step of [V, K6] and quartic provider.
-/

section
namespace Pattern
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Quart SmoothBranching.Stab.Laser.Quart.Calc

open Filter MeasureTheory Branching.EAlg SmoothBranching.EAlg SmoothBranching.EAlg.Palatini
open SmoothBranching.Stab.Port.Control SmoothBranching.Ultra Window
open scoped Real Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

local notation "Z" => Ten ℂ
local notation "P" => ℝ × V 3

section

/-! ## Extending the seed to an amplitude for all times -/

def box (x : P) := x.1 ^ 2 + rad (x.2-pole)^2

lemma box_cd : ContDiff ℝ ∞ box :=
  (contDiff_fst.pow 2).add (contDiff_sq_rad.comp (contDiff_snd.sub contDiff_const))

lemma dist_pole {x : P} : dist x (0,pole) = max |x.1| ‖x.2-pole‖ := by
  rw [Prod.dist_eq]; simp [dist_eq_norm_sub]

lemma cutoff {R : (P) → Prop} (h : ∀ᶠ x in 𝓝 (0,pole), R x) :
    ∃ c : (P) → ℝ, ContDiff ℝ ∞ c ∧ (∀ᶠ x in 𝓝 (0,pole), c x = 1) ∧
      ∀ x, ¬ R x → c =ᶠ[𝓝 x] 0 := by
  obtain ⟨r, hr, m⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨fun x ↦ Real.smoothTransition (2 - 4 * box x / r^2),
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul box_cd).div_const _)), ?_,fun x hx ↦ ?_⟩
  · have : box (0,pole) < r^2 / 4 := by simp [box]; positivity
    filter_upwards [box_cd.continuous.continuousAt.eventually (gt_mem_nhds this)] with x hx
    change box x < _ at hx
    apply Real.smoothTransition.one_of_one_le
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  · have : r^2 / 2 < box x := by
      by_contra! hh
      unfold box at hh
      apply hx
      apply m
      rw [dist_pole,max_lt_iff]
      constructor
      · rw [← sq_lt_sq₀ (abs_nonneg _) hr.le,sq_abs]
        nlinarith
      · exact (norm_le_rad _).trans_lt (by nlinarith)
    filter_upwards [box_cd.continuous.continuousAt.eventually (lt_mem_nhds this)] with y hy
    change _ < box y at hy
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    linarith

structure Color (d : V 3) (z : Z) : Prop where
  transverse : Transverse (qvec 1 d) z
  null : pair z (flipTen z) = 0

lemma Color.zero (d) : Color d 0 where
  transverse j := by simp
  null := by simp [pair]

variable {F : ℝ → Frame} {B : Desk → Z} {d : V 3} {z : Z}

lemma Color.smul (h : Color d z) (c : ℂ) : Color d (c • z) where
  transverse j := by
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, h.transverse j, smul_zero]
  null := by
    rw [flipTen,lin_smul,pair_cleft,pair_cright,← flipTen,h.null,mul_zero,mul_zero]

def chart (x : P) : Desk := (x.1, skyDrop x.2)

lemma chart_cd : ContDiff ℝ ∞ chart :=
  contDiff_fst.prodMk (cd_skyDrop.comp contDiff_snd)

def shaped (F : ℝ → Frame) (B : Desk → Z) : Beam :=
  fun x ↦ Complex.I • send (F x.1) (B (chart x))

structure Hue (F : ℝ → Frame) (B : Desk → Z) (b : Beam) (x : P) : Prop where
  eqn : b x = shaped F B x
  circ : circular (F x.1).1 (cov (F x.1) x.2) (B (chart x))
  bright : UnitLit (beamAt b x.1) x.2

def Quality (F : ℝ → Frame) (B : Desk → Z) (x : P) : Prop :=
  ContDiffAt ℝ ∞ (shaped F B) x ∧
  (rad x.2 = 1 → Color x.2 (shaped F B x) ∧ Hue F B (shaped F B) x)

open scoped Matrix.Norms.Elementwise in
lemma quality (h : Seed F B) : ∀ᶠ x in 𝓝 (0,pole), Quality F B x := by
  have ct : Tendsto chart (𝓝 (0,pole)) (𝓝 0) := by
    have he : chart (0,pole) = 0 := by
      refine Prod.ext rfl ?_
      ext i; fin_cases i <;> simp [chart,skyDrop,pole]
    rw [← he]; exact chart_cd.continuous.continuousAt
  have cp : Continuous (fun x : (P) ↦ x.2 2) :=
    (continuous_apply 2).comp continuous_snd
  have hp : 0 < pole 2 := by simp [pole]
  filter_upwards [ct.eventually h.beam,
      (continuous_fst.continuousAt (x := ((0,pole) : P))).eventually h.frame,
      cp.continuousAt.eventually (lt_mem_nhds hp)]
    with x hx hf hp'
  refine ⟨(contDiffAt_const (c := Complex.I)).smul
    (send_cd (hf.1.comp x contDiffAt_fst) (hx.1.comp x chart_cd.contDiffAt) hf.2),
    fun hd ↦ ?_⟩
  have hc : circular (F x.1).1 (cov (F x.1) x.2) (B (chart x)) := by
    have hc := hx.2.1
    have hp'' : 0 < x.2 2 := hp'
    rw [show skyDir (chart x).2 = x.2 from skyDir_skyDrop hd hp''.le] at hc
    exact hc
  refine ⟨Color.smul ⟨(lor_iff hf.2 _ _).mp hc.1, (send_pair hf.2 _ _).trans hc.2⟩ _, rfl,hc,?_⟩
  unfold UnitLit beamAt shaped
  rw [star_smul,flipTen,lin_smul,pair_cleft,pair_cright,← flipTen,← send_star,
    send_pair hf.2,pairTT_star_self hf.2.good]
  change _ * (_ * (intensity (F (chart x).1).1 (B (chart x)) _ : ℂ)) = 1
  rw [hx.2.2]
  simp

lemma Hue.congr {b b' : Beam} {x : P} (h : Hue F B b x) (he : b' x = b x) :
    Hue F B b' x :=
  ⟨he.trans h.eqn,h.circ, by
    unfold UnitLit beamAt
    rw [show (x.1,x.2) = x from rfl,he]
    exact h.bright⟩

lemma season (h : Seed F B) :
    ∃ b, Spin b ∧ ∀ᶠ x in 𝓝 (0,pole), rad x.2 = 1 → Hue F B b x := by
  obtain ⟨c,cc,hc,cz⟩ := cutoff (quality h)
  let b : Beam := fun x ↦ (c x : ℂ) • shaped F B x
  have bz (x) (he : ¬Quality F B x) : b =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [cz x he] with y hy
    simp [b,hy]
  have cd : ContDiff ℝ ∞ b := contDiff_iff_contDiffAt.mpr (fun x ↦ by
    by_cases he : Quality F B x
    · exact (Complex.ofRealCLM.contDiff.comp cc).contDiffAt.smul he.1
    · exact contDiffAt_const.congr_of_eventuallyEq (bz x he))
  have col (t d) (hd : rad d = 1) : Color d (beamAt b t d) := by
    by_cases he : Quality F B (t,d)
    · exact (he.2 hd).1.smul _
    · rw [beamAt,(bz (t,d) he).eq_of_nhds]
      exact Color.zero _
  refine ⟨b, ⟨cd,fun t ↦ ⟨fun _ _ ↦
      (cd.comp (contDiff_const.prodMk contDiff_id)).contDiffAt,
      fun d hd ↦ (col t d hd).transverse, fun d hd ↦ (col t d hd).null⟩⟩,?_⟩
  filter_upwards [quality h,hc] with x hx he hd
  exact (hx.2 hd).2.congr (by simp [b,he])

/-! ## Passing back to station amplitudes -/

def motor (δ : ℝ) (a : P → ℝ) (p : Desk) :=
  2 * π * stop p.2 * a (δ⁻¹ * p.1, view p.2)

variable {δ r t : ℝ} {a : P → ℝ} {b : Beam}

lemma stop_cd : ContDiff ℝ ∞ stop :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_sq_rad))

lemma motor_support (hδ : 0 < δ) (ha : Window r a)
    (p : Desk) (hn : motor δ a p ≠ 0) : |p.1| ≤ δ ∧ ‖p.2‖ ≤ r := by
  obtain ⟨hs,h⟩ := mul_ne_zero_iff.mp hn
  have hm := ha.patch _ _ (view_ok p.2) h
  rw [(view_eq (mul_ne_zero_iff.mp hs).2).1,skyDrop_skyDir] at hm
  have hp : |δ⁻¹ * p.1| ≤ 1 := hm.1
  rw [abs_mul,abs_of_pos (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ,mul_one] at hp
  exact ⟨hp,hm.2⟩

lemma motor_eq (ha : Window r a) (hd : rad d = 1) (hp : 0 < d 2) :
    motor δ a (t,skyDrop d) = 2 * π * slice a (t/δ) d := by
  dsimp only [motor]
  by_cases he : stop (skyDrop d) = 0
  · have h : slice a (t/δ) d = 0 := by_contra fun hn ↦
      ne_zero_of_eq_one (stop_sky hd (ha.cap _ _ hd hn)) he
    simp [he,h]
  rw [(view_eq he).1, skyDir_skyDrop hd hp.le, ← div_eq_inv_mul]
  change _ * slice a (t/δ) d = _
  by_cases hn : slice a (t/δ) d = 0
  · simp [hn]
  · rw [stop_sky hd (ha.cap _ _ hd hn),mul_one]

lemma driver [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI] [Polar.Radiation]
    (hb : Spin b) (hδ : 0 < δ) (ha : Window r a)
    (h : ∀ t d, rad d = 1 → slice a (t/δ) d ≠ 0 → Hue F B b (t,d)) :
    Driver δ r F B (machine δ b a) (motor δ a) where
  cd := (contDiff_const.mul (stop_cd.comp contDiff_snd)).mul
    (ha.cd.comp ((contDiff_const.mul contDiff_fst).prodMk (view_cd.comp contDiff_snd)))
  support := motor_support hδ ha
  links t A hA he := by
    have eq (d) (hd : rad d = 1) :
        A d = (2 * π * slice a (t/δ) d) • B (t, skyDrop d) := by
      rw [he d hd]
      split
      · rename_i hp; rw [motor_eq ha hd hp]
      · rename_i hp
        have hz : slice a (t/δ) d = 0 :=
          by_contra fun hn ↦ hp (lt_of_lt_of_le (by norm_num) (ha.cap _ _ hd hn))
        simp [hz]
    refine machine_links δ hb ha _ ⟨hA, fun d hd hc ↦ ?_, fun d hd ↦ ?_⟩ (fun d hd ↦ ?_)
    · have hz : slice a (t/δ) d = 0 := by_contra fun hn ↦ hc.not_ge (ha.cap _ _ hd hn)
      rw [eq d hd,hz,mul_zero,zero_smul]
    · rw [eq d hd]
      by_cases hz : slice a (t/δ) d = 0
      · rw [hz,mul_zero,zero_smul]; exact .zero
      · exact (h t d hd hz).circ.real_smul _
    · rw [mul_div_cancel₀ _ hδ.ne']
      dsimp only [adjust,carrierAt,beamAt]
      rw [eq d hd]
      by_cases hz : slice a (t/δ) d = 0
      · simp [hz]
      rw [(h t d hd hz).eqn]
      dsimp only [shaped,chart]
      rw [← Complex.coe_smul, map_smul, ← Complex.coe_smul (slice _ _ _),
          smul_smul, smul_smul]
      congr 1
      unfold coeff
      push_cast
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp

/-! ## Fixing duty and normalizing -/

def flash (s : ℝ) := Real.smoothTransition (1-s^2)
def total : ℝ := ∫ s, flash s ^ 4
def duty (s : ℝ) := flash s ^ 4 / total

lemma flash_cd : ContDiff ℝ ∞ flash :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma flash_le (s : ℝ) : flash s ^ 4 ≤ 1 :=
  pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

lemma flash_support {s : ℝ} (h : flash s ≠ 0) : |s| ≤ 1 := by
  by_contra! he
  exact h (Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs s]))

lemma total_pos : 0 < total := by
  have hc := flash_cd.continuous.pow 4
  refine integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (K := Set.Icc (-1) 1) isCompact_Icc ?_))
    (fun s ↦ show 0 ≤ flash s ^ 4 by positivity) (x := 0) (by norm_num [flash])
  intro s hs
  exact abs_le.mp (flash_support (fun he ↦ hs (by change flash s ^ 4 = 0; rw [he]; norm_num)))

lemma duty_ok : Device.Duty duty where
  cd := (flash_cd.pow _).div_const _
  support _ h := abs_le.mp (flash_support (fun he ↦ h (by simp [duty,he])))
  nonneg s := div_nonneg (by positivity) total_pos.le
  integral := by
    unfold duty
    rw [integral_div,← total,div_self total_pos.ne']

def factor (g : ℝ) := -g / (2 * total)

def level (g δ s : ℝ) :=
  Real.sqrt (Real.sqrt (factor g * δ⁻¹ * s⁻¹^6 * (glow s)⁻¹))

variable {g s p : ℝ}

lemma factor_nonneg (hg : g ≤ 0) : 0 ≤ factor g :=
  div_nonneg (neg_nonneg.mpr hg) (mul_nonneg (by norm_num) total_pos.le)

lemma level_scale (hg : g ≤ 0) (hδ : 0 < δ) (h : Small s) :
    δ * level g δ s ^ 4 * s^6 * glow s = factor g := by
  have := h.pos
  have := glow_pos h
  have := factor_nonneg hg
  rw [level,show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  field_simp

def flashes (g δ s : ℝ) (x : P) := level g δ s * flash x.1 * two s x.2

lemma flashes_range (h : slice (flashes g δ s) p d ≠ 0) : |p| ≤ 1 ∧ two s d ≠ 0 := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  exact ⟨flash_support (mul_ne_zero_iff.mp ha).2,hb⟩

lemma flashes_window (g δ : ℝ) (h : Small s) (hr : 3*s ≤ r) :
    Window r (flashes g δ s) where
  cd := (contDiff_const.mul (flash_cd.comp contDiff_fst)).mul ((two_cd s).comp contDiff_snd)
  cap _ _ _ hn := h.cap (flashes_range hn).2
  patch _ _ _ hn :=
    ⟨(flashes_range hn).1, (h.drop (flashes_range hn).2).trans hr⟩

structure Ready (F : ℝ → Frame) (B : Desk → Z) (b : Beam) (δ s : ℝ) : Prop where
  pos : 0 < δ
  bound : δ ≤ 1
  small : Small s
  near (t : ℝ) (d : V 3) : rad d = 1 → |t| ≤ δ → rad (d-pole) ≤ 3*s → Hue F B b (t,d)

lemma Ready.driver [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI] [Polar.Radiation]
    (hb : Spin b) (h : Ready F B b δ s) (g) (hr : 3*s ≤ r) :
    Driver δ r F B (machine δ b (flashes g δ s)) (motor δ (flashes g δ s)) := by
  refine Pattern.driver hb h.pos (flashes_window _ _ h.small hr)
    (fun t d hd hn ↦ h.near _ _ hd ?_ (h.small.near (flashes_range hn).2))
  have := (flashes_range hn).1
  rwa [abs_div, abs_of_pos h.pos,div_le_one h.pos] at this

lemma Ready.action (h : Ready F B b δ s) (hp : flash p ≠ 0) :
    |δ * p| ≤ 1 ∧ Bright b (δ * p) s := by
  have ht : |δ * p| ≤ δ := by
    rw [abs_mul,abs_of_pos h.pos]
    exact mul_le_of_le_one_right h.pos.le (flash_support hp)
  exact ⟨ht.trans h.bound, fun i ↦ (h.near _ _ (h.small.center_unit i) ht
    ((rad_center h.small i).trans (by linarith [h.small.pos]))).bright⟩

def rowFn (y : Desk → ℝ) (p : ℝ) (w : V 2) := y (p,w)

lemma integral_flash (hb : Spin b) (hs : Small s) (g δ p : ℝ)
    {y : Desk → ℝ} (hy : ContDiff ℝ ∞ y)
    {f : V 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ w, machine δ b (flashes g δ s) y (p,w) * f w) =
      δ * (level g δ s * flash p)^4 *
        form4 (shot b (δ*p) s) (rowFn y p ∘ skyDrop) (f ∘ skyDrop) := by
  rw [machine_gain δ hb (flashes_window _ _ hs le_rfl) hy p hf, mul_assoc]
  exact congrArg (δ * ·) (form4_scale _ (fun d _ ↦ by
    dsimp [carrierAt,slice,flashes,shot]; rw [smul_smul]))

lemma desired (hg : g ≤ 0) (hδ : 0 < δ) (h : Small s) (p) (u f : V 2 → ℝ) :
    g * duty p * mixed u * mixed f =
      δ * (level g δ s * flash p)^4 * (wanted u f s * glow s) := by
  calc
    _ = factor g * (-2 * flash p^4 * mixed u * mixed f) := by
      unfold duty factor
      ring
    _ = _ := by rw [← level_scale hg hδ h]; unfold wanted; ring

lemma effect (F : ℝ → Frame) (B : Desk → Z) (hb : Spin b) (hg : g ≤ 0) :
    ∃ K : ℝ, ∀ δ s, Ready F B b δ s → ∀ p y f,
      ContDiff ℝ ∞ y → Test (rowFn y p) → Test f →
      |(∫ w, machine δ b (flashes g δ s) y (p,w) * f w) -
        g * duty p * mixed (rowFn y p) * mixed f| ≤ K * s := by
  obtain ⟨K,hK,est⟩ := two_gain hb
  refine ⟨factor g * K, fun δ s h p y f hy ht hf ↦ ?_⟩
  have := factor_nonneg hg
  have := h.pos
  have := h.small.pos
  rw [integral_flash hb h.small _ _ _ hy hf.cd,desired hg h.pos h.small,← mul_sub,
    abs_mul,abs_of_nonneg (show 0 ≤ δ * (level g δ s * flash p)^4 by positivity)]
  by_cases hp : flash p = 0
  · rw [hp,mul_zero,zero_pow (by decide),mul_zero,zero_mul]
    positivity
  obtain ⟨hd,hu⟩ := h.action hp
  refine (mul_le_mul_of_nonneg_left (est _ _ _ _ hd h.small hu ht hf) (by positivity)).trans ?_
  calc
    _ = factor g * K * s * flash p ^ 4 := by rw [← level_scale hg h.pos h.small]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (flash_le p)

end

/-! ## Nonstandard costs -/

variable {u : Budget} {δ r s : Hy ℝ}

lemma sqrt_cost (h : s ≲[u] 1) : Real.sqrt s ≲[u] 1 :=
  .trans (.of_le (.of_forall (Real.sqrt_nonneg s)) (.of_forall (by
    intro i
    calc Real.sqrt s ≤ Real.sqrt |s| := Real.sqrt_le_sqrt (le_abs_self s)
      _ ≤ |s| + 1 := by nlinarith [Real.sq_sqrt (abs_nonneg s)]
  ))) (h.abs.add .rfl)

lemma width_cost (cs : s⁻¹ ≲[u] 1) : (width s)⁻¹ ≲[u] 1 := by
  simpa only [width, inv_pow, one_pow] using cs.pow 12

lemma glow_cost (hs : Ev (Small s)) (cs : s⁻¹ ≲[u] 1) : (glow s)⁻¹ ≲[u] 1 := by
  have h : (massLow * width s ^ 5)⁻¹ ≲[u] 1 := by
    simpa only [mul_inv, inv_pow, one_pow] using
      (Budget.Bound.const massLow⁻¹).mul_left ((width_cost cs).pow 5)
  exact .trans (.of_le (hs.mono fun g ↦ (inv_pos.mpr (glow_pos g)).le)
    (hs.mono fun g ↦ inv_anti₀ (mul_pos massLow_pos (pow_pos g.wpos _)) (glow_bound g))) h

lemma level_cost (g : ℝ) (hs : Ev (Small s)) (cs : s⁻¹ ≲[u] 1) (cδ : δ⁻¹ ≲[u] 1) :
    level g δ s ≲[u] 1 :=
  sqrt_cost (sqrt_cost ((((Budget.Bound.const _).mul_left cδ).mul_left
    (by simpa only [one_pow] using cs.pow 6)).mul_left (glow_cost hs cs)))

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma modest_comp {f : Hy (G → ℝ)} {p : Hy (E → G)}
    (hf : Tame u f) (hp : Modest u p) : Modest u (fun x ↦ f (p x)) where
  cd := (hf.cd.and hp.cd).mono (fun h ↦ h.1.comp h.2)
  jet x hx := (hp.jet x hx).comp_left (hf.jets _)

lemma modest_smul {f : Hy (E → ℝ)} {p : Hy (E → G)}
    (hf : Modest u f) (hp : Modest u p) : Modest u (fun x ↦ f x • p x) where
  cd := (hf.cd.and hp.cd).mono (fun h ↦ h.1.smul h.2)
  jet x hx := by simpa only [one_mul] using (hf.jet x hx).smul (hp.jet x hx)

end

lemma tame_blob {n : ℕ} : Tame u (blob (n := n)) :=
  (Modest.std blob_cd).tame (R := 1)
    (ev_const.mpr (fun x h ↦ (norm_le_rad x).trans (blob_lt h).le))

lemma modest_point (hs : Ev (Small s)) (cs : s⁻¹ ≲[u] 1) (i : Bool) :
    Modest u (point s i) := by
  have hc : ‖center s i‖ ≲[u] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (hs.mono fun h ↦
      (norm_le_rad _).trans (h.center_unit i).le)
  unfold point spot
  exact modest_comp tame_blob (modest_smul (.const (width_cost cs).abs)
    ((Modest.std contDiff_id).sub (.const hc)))

lemma modest_two (hs : Ev (Small s)) (cs : s⁻¹ ≲[u] 1) : Modest u (two s) :=
  (modest_point hs cs false).add (modest_point hs cs true)

lemma tame_flashes (g : ℝ) (hs : Ev (Small s)) (cs : s⁻¹ ≲[u] 1) (cδ : δ⁻¹ ≲[u] 1) :
    Tame u (flashes g δ s) := by
  have h : Modest u (flashes g δ s) :=
    ((Modest.const (level_cost g hs cs cδ).abs).mul
      (.std (flash_cd.comp contDiff_fst))).mul
      ((modest_two hs cs).comp (.std contDiff_snd))
  refine h.tame (R := 2) ?_
  filter_upwards [hs] with i hs x hx
  obtain ⟨ht,hp⟩ := flashes_range hx
  refine max_le (ht.trans (by norm_num)) ((norm_le_rad x.2).trans ?_)
  have he := triangle x.2 pole 0
  rw [sub_zero, sub_zero, pole_unit] at he
  linarith [hs.near hp,hs.le]

lemma strict_tiny (hr : r ≺ 1) {c : ℝ} (hc : 0 < c) : Ev (r < c) := by
  filter_upwards [hr.lt_mul hc] with i h
  rw [abs_one,mul_one] at h
  exact (le_abs_self _).trans_lt h

lemma tame_motor {a : Hy (P → ℝ)} (ha : Tame u a) (hw : Ev (Window r a))
    (pδ : Ev (0 < δ)) (tδ : δ ≺ 1) (cδ : δ⁻¹ ≲[u] 1) (tr : r ≺ 1) :
    Tame u (motor δ a) := by
  have h : Modest u (motor δ a) :=
    (Modest.std (contDiff_const.mul (stop_cd.comp contDiff_snd))).mul
      (modest_comp ha
        (((Modest.const cδ.abs).mul (.std contDiff_fst)).prod
          (.std (view_cd.comp contDiff_snd))))
  refine h.tame (R := 1) ?_
  filter_upwards [hw,pδ,strict_tiny tδ zero_lt_one, strict_tiny tr zero_lt_one]
    with i hw pδ bδ br p hp
  obtain ⟨ht,hp⟩ := motor_support pδ hw p hp
  exact max_le (ht.trans bδ.le) (hp.trans br.le)

/-! ## Design -/

variable {F : ℝ → Frame} {B : Desk → Z} {b : Beam}

lemma collapse (hb : Spin b) (h : Ev (Ready F B b δ s)) (ts : s ≺ 1)
    {g : ℝ} (hg : g ≤ 0) :
    Device.Collapses (machine δ b (flashes g δ s)) g duty := by
  obtain ⟨K,hK⟩ := effect F B hb hg
  intro p y f cy cf jy jf
  refine Bound.trans_strict (.of_at K ?_) ts
  filter_upwards [h,cy,cf,jy,jf] with i hi cy cf jy jf
  rw [abs_of_pos hi.small.pos]
  exact hK δ s hi p y f cy
    ⟨cy.comp (contDiff_const.prodMk contDiff_id),jy⟩ ⟨cf,jf⟩

lemma select (h : Seed F B) (pδ : Ev (0 < δ)) (tδ : δ ≺ 1)
    (ps : Ev (0 < s)) (ts : s ≺ 1) : ∃ b, Spin b ∧ Ev (Ready F B b δ s) := by
  obtain ⟨b,hb,hue⟩ := season h
  obtain ⟨R,hR,hue⟩ := Metric.eventually_nhds_iff.mp hue
  refine ⟨b,hb,?_⟩
  filter_upwards [pδ,ps,strict_tiny tδ zero_lt_one,strict_tiny tδ hR,
    strict_tiny ts (show 0 < 1/100 by norm_num),strict_tiny ts (show 0 < R/3 by positivity)]
    with i pd ps hd hd' hs hs'
  refine ⟨pd,hd.le,⟨ps,hs.le⟩, fun t d hu ht hm ↦ hue ?_ hu⟩
  rw [dist_pole]
  exact max_lt (ht.trans_lt hd') ((norm_le_rad _).trans_lt (hm.trans_lt (by linarith)))

theorem design [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI] [Polar.Radiation]
    (seed : Seed F B) (u : Budget)
    (pδ : Ev (0 < δ)) (tδ : δ ≺ 1) (cδ : δ⁻¹ ≲[u] 1)
    (pr : Ev (0 < r)) (tr : r ≺ 1) (cr : r⁻¹ ≲[u] 1)
    {g : ℝ} (hg : g ≤ 0) :
    ∃ (D : Hy Device) (a : Hy (Desk → ℝ)),
      Device.Design u D g r ∧ Tame u a ∧ Ev (Driver δ r F B D a) := by
  let s : Hy ℝ := r / 3
  have ps : Ev (0 < s) := pr.mono fun hr ↦ div_pos hr (by norm_num)
  have hs : Ev (3*s ≤ r) := .of_forall (by intro i; dsimp [s]; linarith)
  have ts : s ≺ 1 := Bound.trans_strict (.of_le (ps.mono fun ht ↦ ht.le) (by
    filter_upwards [pr] with i h
    dsimp [s]
    linarith)) tr
  have cs : s⁻¹ ≲[u] 1 := by
    simp only [s, inv_div]
    simpa only [div_eq_mul_inv] using (Budget.Bound.const 3).mul_left cr
  obtain ⟨b,hb,h⟩ := select seed pδ tδ ps ts
  have sm : Ev (Small s) := h.mono fun ht ↦ ht.small
  have tame := tame_flashes g sm cs cδ
  have hw : Ev (Window r (flashes g δ s)) :=
    (sm.and hs).mono (fun ht ↦ flashes_window _ _ ht.1 ht.2)
  refine ⟨machine δ b (flashes g δ s),_,
    ⟨?_,tr, tame_machine hb tδ.bound hw (modest_of_tame tame),
    duty,duty_ok,collapse hb h ts hg⟩, tame_motor tame hw pδ tδ cδ tr,
    (h.and hs).mono (fun ht ↦ ht.1.driver hb g ht.2)⟩
  exact (pr.and hw).mono (fun ht ↦ nice_machine _ hb ht.1 ht.2)

/-- Quartic device theory. -/
theorem provide [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI] [Polar.Radiation] :
    Theory where
  vanish hm j _ hk := vanish hm j hk
  lorenz hf := lorenz hf
  design seed u _ _ hd := design seed u hd

end Pattern
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Quart.Calc.Pattern.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc
