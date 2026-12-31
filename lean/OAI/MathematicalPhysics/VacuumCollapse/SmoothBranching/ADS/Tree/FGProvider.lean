module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.API

/-!
# Through the horizon

This file finishes `Tree.FGAPI` by proving regularity of metric perturbations
built as momentum integrals. We already know conformal regularity of scalar
waves (`Diamond.scalar_disk`); for metric perturbations, the extra radial
factor poses no problem as the scalar waves come with a compactification
factor. More subtle is the rotation into disk frames of the tensor
polarizations. Each frame change may cost one singular power, but the cost
can be absorbed by differentiating the test amplitude (integration by
parts with λ·∂/∂λ̅, using the particular spinor polarizations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Function Filter Set MeasureTheory Matrix
open Plane Ward RSec
open scoped Matrix.Norms.Elementwise ContDiff Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastComplex CartVolume

sb_fix_matrix

namespace Lens

namespace Chiral
open SmoothBranching.Extensions

open _root_.Complex (I)

/-! ## Formal transposition -/

theorem test_mul {a g : GravOsc} (ha : Test univ a) (hg : ContDiff ℝ ∞ g) :
    Test univ (fun z => a z * g z) :=
  ha.mul_right (fun _ _ => hg.contDiffAt)

structure Transposes (D : GravOsc → GravOsc) : Prop where
  smooth {g} : ContDiff ℝ ∞ g → ContDiff ℝ ∞ (D g)
  move {a : GravOsc} : Test univ a → ∃ b : GravOsc, Test univ b ∧ ∀ ⦃g⦄, ContDiff ℝ ∞ g →
    ∫ z, a z * D g z = ∫ z, b z * g z

namespace Transposes

theorem zero : Transposes (fun _ _ => 0) :=
  ⟨fun _ => contDiff_const, fun _ => ⟨_, Test.zero, fun _ _ => by simp⟩⟩

theorem add {D E} (hd : Transposes D) (he : Transposes E) :
    Transposes (fun g z => D g z + E g z) := by
  refine ⟨fun hg => (hd.smooth hg).add (he.smooth hg), fun ha => ?_⟩
  obtain ⟨b, hb, h⟩ := hd.move ha
  obtain ⟨c, hc, j⟩ := he.move ha
  refine ⟨_, hb.add hc, fun g hg => ?_⟩
  simp only [Pi.add_apply, add_mul, mul_add]
  rw [integral_add (test_mul ha (hd.smooth hg)).integrable
       (test_mul ha (he.smooth hg)).integrable,
      integral_add (test_mul hb hg).integrable (test_mul hc hg).integrable, h hg, j hg]

theorem scale {D} (hd : Transposes D) {c : GravOsc} (hc : ContDiff ℝ ∞ c) :
    Transposes (fun g z => c z * D g z) := by
  refine ⟨fun hg => hc.mul (hd.smooth hg), fun ha => ?_⟩
  simpa only [mul_assoc] using hd.move (test_mul ha hc)

variable [SchAPI]

theorem direction (v : V 4) : Transposes (fun g z => fderiv ℝ g z v) := by
  refine ⟨fun hg => (hg.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  intro a ha
  refine ⟨_, (ha.fderiv_apply v).neg, fun g hg => sub_eq_zero.mp ?_⟩
  let h := test_mul ha hg
  rw [← h.rapid.integral_fderiv v]
  rw [sub_eq_iff_eq_add,
      ← integral_add (h.fderiv_apply v).integrable
        (test_mul (ha.fderiv_apply v).neg hg).integrable]
  congr 1
  funext z
  rw [fderiv_fun_mul (ha.smooth.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp [mul_comm (g z)]

theorem field {v : V 4 → V 4} (hv : ContDiff ℝ ∞ v) :
    Transposes (fun g z => fderiv ℝ g z (v z)) := by
  have aux (s : Finset (Fin 4)) :
      Transposes (fun g z => fderiv ℝ g z (∑ i ∈ s, Pi.single i (v z i))) := by
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert i s hi ih =>
      have e (g : GravOsc) z : fderiv ℝ g z (Pi.single i (v z i)) =
          v z i * fderiv ℝ g z (Pi.single i 1) := by
        rw [← Complex.real_smul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      simp only [Finset.sum_insert hi, map_add, e]
      exact add ((direction _).scale (lin_cast.contDiff.comp (contDiff_pi.mp hv i))) ih
  have e (z) : ∑ i, Pi.single i (v z i) = v z := by
    funext j; simp [Finset.sum_pi_single]
  simpa only [e] using aux Finset.univ

end Transposes

/-! ## Momentum differentiation -/

def horizontal (z : V 4) := ofCols (reCol z) (-imCol z)
def vertical (z : V 4) := ofCols (imCol z) (reCol z)

def raise (g : GravOsc) (z : V 4) :=
  fderiv ℝ g z (horizontal z) + I * fderiv ℝ g z (vertical z)

theorem raise_transposes [SchAPI] : Transposes raise :=
  have hh : ContDiff ℝ ∞ horizontal := lin_ofCols.contDiff.comp
    (lin_reCol.contDiff.prodMk lin_imCol.contDiff.neg)
  have hv : ContDiff ℝ ∞ vertical := lin_ofCols.contDiff.comp
    (lin_imCol.contDiff.prodMk lin_reCol.contDiff)
  (Transposes.field hh).add ((Transposes.field hv).scale contDiff_const)

theorem raise_mul {f g : GravOsc} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z) :
    raise (fun z => f z * g z) z = raise f z * g z + f z * raise g z := by
  rw [raise, fderiv_fun_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, raise]
  ring

theorem raise_rad (z) :
    fderiv ℝ rad z (horizontal z) = 0 ∧ fderiv ℝ rad z (vertical z) = 0 := by
  simp [horizontal, vertical, d_rad, wedge]
  ring

theorem horiz_spin (z) :
    Spin.asSpin (horizontal z) = star (Spin.asSpin z) :=
  Spin.asSpin_flip z

theorem vertical_spin (z) :
    Spin.asSpin (vertical z) = I • star (Spin.asSpin z) := by
  funext i; apply Complex.ext <;> simp [asSpin_re, asSpin_im, vertical]

lemma cross (a b x y : CV 2) :
    polar (a + x) (b + y) - (polar a b + polar x y) =
    polar x b + polar a y := by rw [add_polar, polar_add, polar_add]; abel

theorem raise_tang (z) :
    complexify (fderiv ℝ tang z (horizontal z)) +
    I • complexify (fderiv ℝ tang z (vertical z)) = (2 : ℂ) • zz z := by
  simp only [qua_tang.d, lin_complexify.map_sub, complexify_add, complexify_tang,
    Spin.asSpin_add, star_add, cross]
  simp [-neg_smul, horiz_spin, vertical_spin, smul_polar, polar_smul, zz, smul_add, smul_smul]
  rw [two_smul, neg_one_smul]; abel

theorem raise_zz (z) :
    fderiv ℝ zz z (horizontal z) + I • fderiv ℝ zz z (vertical z) = 0 := by
  rw [qua_zz.d, qua_zz.d]
  simp only [zz, Spin.asSpin_add, cross]
  rw [vertical_spin, horiz_spin, polar_smul, smul_polar, ← smul_add, smul_smul]
  rw [Complex.I_mul_I, neg_one_smul, add_neg_cancel]

def pin (x z : V 4) := zz z ⬝ᵥ (Complex.ofReal ∘ Diamond.y x)

theorem smooth_pin (x) : ContDiff ℝ ∞ (pin x) :=
  (qua_zz.post (bil_dot.left _)).contDiff

theorem raise_pin (x z) : raise (pin x) z = 0 := by
  have h := qua_zz.through (bil_dot.left _) (pin x) (fun _ => rfl) z
  rw [raise, ← h, ← h, ← smul_eq_mul, ← smul_dotProduct, ← add_dotProduct,
      raise_zz, zero_dotProduct]

def testAt (o r : Bool) (x : V 4) (w : V 3 × ℝ) :=
  negate o w.1 ⬝ᵥ Diamond.y x + negate r w.2 * Dia.dcoord x 3

theorem lin_testAt (o r x) : Lin (testAt o r x) :=
  have h : Lin (fun u : ℝ => u * Dia.dcoord x 3) :=
    ⟨fun _ _ => add_mul .., fun _ _ => mul_assoc ..⟩
  ((bil_dot.left _).comp ((lin_negate _).comp Lin.fst)).add
    (h.comp ((lin_negate _).comp Lin.snd))

def tone (o r : Bool) (x z : V 4) := testAt o r x (tang z, rad z)

theorem smooth_tone (o r x) : ContDiff ℝ ∞ (tone o r x) :=
  ((qua_tang.prod qua_rad).post (lin_testAt ..)).contDiff

theorem d_tone (o r x z v) : fderiv ℝ (tone o r x) z v =
    testAt o r x (fderiv ℝ tang z v, fderiv ℝ rad z v) := by
  rw [← (qua_tang.prod qua_rad).through (lin_testAt ..) (tone o r x) (fun _ => rfl),
      (qua_tang.prod qua_rad).d, qua_tang.d, qua_rad.d]
  rfl

theorem raise_tone (o r x z) :
    fderiv ℝ (tone o r x) z (horizontal z) + I * fderiv ℝ (tone o r x) z (vertical z) =
      (2 * pm o) * pin x z := by
  rw [d_tone, d_tone, (raise_rad z).1, (raise_rad z).2]
  simp only [testAt, (lin_negate _).map_zero, zero_mul, add_zero, pin, dotProduct,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (raise_tang z) i
  simp only [Pi.add_apply, Pi.smul_apply, complexify_apply, smul_eq_mul] at h
  rw [mul_assoc (2 : ℂ), mul_left_comm (2 : ℂ), ← mul_assoc (2 : ℂ), ← h]
  cases o <;> simp [pm] <;> ring

def pitch (o r : Bool) (x z : V 4) := cis (tone o r x z)

theorem smooth_pitch (o r x) : ContDiff ℝ ∞ (pitch o r x) :=
  contDiff_cis.comp (smooth_tone ..)

theorem d_pitch (o r x z v) :
    fderiv ℝ (pitch o r x) z v = fderiv ℝ (tone o r x) z v * (pitch o r x z * I) := by
  rw [show pitch o r x = cis ∘ tone o r x from rfl,
      ((hasDerivAt_cis _).hasFDerivAt.comp z
        ((smooth_tone o r x).differentiable (by simp) z).hasFDerivAt).fderiv]
  simp [Algebra.smul_def]

theorem raise_pitch (o r x z) :
    raise (pitch o r x) z = (2 * pm o * I) * (pin x z * pitch o r x z) := by
  rw [raise, d_pitch, d_pitch, ← mul_assoc I, ← add_mul, raise_tone]
  ring

def bars (o r : Bool) (x : V 4) (n : ℕ) (z : V 4) :=
  pin x z ^ n * pitch o r x z

theorem smooth_bars (o r x n) : ContDiff ℝ ∞ (bars o r x n) :=
  ((smooth_pin x).pow n).mul (smooth_pitch ..)

theorem raise_bars (o r x z n) :
    raise (bars o r x n) z = (2 * pm o * I) * bars o r x (n + 1) z := by
  induction n with
  | zero =>
    unfold bars
    simp only [pow_zero, one_mul, zero_add, pow_one]
    exact raise_pitch ..
  | succ n ih =>
    have h (m) : bars o r x (m + 1) = fun z => pin x z * bars o r x m z :=
      funext fun z => by rw [bars, pow_succ', mul_assoc, bars]
    rw [h, raise_mul (smooth_pin _) (smooth_bars ..), raise_pin, ih, h (n + 1)]
    ring

/-! ## Extending kernels -/

def weight (x : V 4) : ℂ := Dia.dscale x

def Extends (g : V 4 → ℂ) :=
  ∃ f, ContDiff ℝ ∞ f ∧ ∀ x, Dia.dscale x ≠ 0 → g x = weight x * f x

variable {a : GravOsc}

theorem pitch_false [Diamond.API] (ha : Test univ a) (r) :
    Extends (fun x => ∫ z, a z * pitch false r x z) := by
  have hb : Test univ (a ∘ mirror r) := ha.pre (ortho_mirror r).equiv
  obtain ⟨f, hf, -, h⟩ := Diamond.scalar_disk hb.rapid
  refine ⟨f, hf, fun x hx => ?_⟩
  rw [weight, ← h x hx, ← (ortho_mirror r).integral]
  cases r <;> simp [pitch, tone, testAt, Diamond.arg, Diamond.y]

theorem pitch_extends [Diamond.API] (ha : Test univ a) (o r) :
    Extends (fun x => ∫ z, a z * pitch o r x z) := by
  cases o
  · exact pitch_false ha r
  obtain ⟨f, hf, h⟩ := pitch_false ha.conj (!r)
  refine ⟨_, Complex.conjCLE.contDiff.comp hf, fun x hx => ?_⟩
  have e (z) : tone false (!r) x z = -tone true r x z := by
    cases r <;> simp [tone, testAt, add_comm]
  have u := congrArg (starRingEnd ℂ) (h x hx)
  change _ = weight x * conj (f x)
  simpa [← integral_conj, weight, pitch, e, cis, ← Complex.exp_conj] using u

def listen (k : V 4 → GravOsc) (a : GravOsc) (n : ℕ) (x : V 4) :=
  ∫ z, a z * (pin x z ^ n * k x z)

structure Family (k : V 4 → GravOsc) : Prop where
  smooth (x) : Dia.dscale x ≠ 0 → ContDiff ℝ ∞ (k x)
  fill {b} : Test univ b → ∀ n, Extends (listen k b n)

theorem family_pitch [Diamond.API] [SchAPI] (o r) : Family (pitch o r) := by
  refine ⟨fun x _ => smooth_pitch .., fun {b} hb n => ?_⟩
  induction n generalizing b with
  | zero =>
    unfold listen
    simpa only [pow_zero, one_mul] using pitch_extends hb o r
  | succ n ih =>
    let c := 2 * pm o * I
    have hc : c ≠ 0 := by cases o <;> simp [c, pm]
    obtain ⟨d, hd, h⟩ := raise_transposes.move (hb.smul c⁻¹)
    have e (x z) :
        (c⁻¹ • b) z * raise (bars o r x n) z = b z * bars o r x (n + 1) z := by
      rw [raise_bars, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm,
        inv_mul_cancel₀ hc, one_mul]
    have u : listen (pitch o r) b (n + 1) = listen (pitch o r) d n :=
      funext fun x => by simpa only [e] using! h (smooth_bars o r x n)
    exact u.symm ▸ ih hd

namespace Family

variable {k j : V 4 → GravOsc}

theorem congr (hk : Family k) (h : ∀ x, Dia.dscale x ≠ 0 → ∀ z, j x z = k x z) :
    Family j := by
  refine ⟨fun x hx => ?_, fun hb n => ?_⟩
  · rw [funext (h x hx)]
    exact hk.smooth x hx
  · obtain ⟨f, hf, e⟩ := hk.fill hb n
    exact ⟨f, hf, fun x hx => by simpa only [listen, h x hx] using e x hx⟩

theorem add (hk : Family k) (hj : Family j) : Family (fun x z => k x z + j x z) := by
  refine ⟨fun x hx => (hk.smooth x hx).add (hj.smooth x hx), fun hb n => ?_⟩
  obtain ⟨f, hf, e⟩ := hk.fill hb n
  obtain ⟨g, hg, h⟩ := hj.fill hb n
  refine ⟨_, hf.add hg, fun x hx => ?_⟩
  -- sum of extensions
  change _ = weight x * (f x + g x)
  rw [mul_add, ← e x hx, ← h x hx]
  simp only [listen, mul_add]
  exact integral_add (test_mul hb (((smooth_pin x).pow n).mul (hk.smooth x hx))).integrable
    (test_mul hb (((smooth_pin x).pow n).mul (hj.smooth x hx))).integrable

theorem zero : Family (fun _ _ => 0) :=
  ⟨fun _ _ => contDiff_const,
    fun _ _ => ⟨fun _ => 0, contDiff_const, fun _ _ => by simp [listen]⟩⟩

theorem sum {ι : Type} (s : Finset ι) {p : ι → V 4 → GravOsc} (hp : ∀ i, Family (p i)) :
    Family (fun x z => ∑ i ∈ s, p i x z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i).add ih

theorem disk (hk : Family k) {c : V 4 → ℂ} (hc : ContDiff ℝ ∞ c) :
    Family (fun x z => k x z * c x) := by
  refine ⟨fun x hx => (hk.smooth x hx).mul contDiff_const, fun hb n => ?_⟩
  obtain ⟨f, hf, e⟩ := hk.fill hb n
  refine ⟨_, hf.mul hc, fun x hx => ?_⟩
  change _ = weight x * (f x * c x)
  rw [← mul_assoc, ← e x hx, listen, listen, ← integral_mul_const]
  simp only [mul_assoc]

theorem leg (hk : Family k) {c : GravOsc} (hc : ContDiff ℝ ∞ c) :
    Family (fun x z => k x z * c z) := by
  refine ⟨fun x hx => (hk.smooth x hx).mul hc, fun hb n => ?_⟩
  convert hk.fill (test_mul hb hc) n using 1
  funext x; unfold listen; congr 1; funext z; ring

theorem pinned (hk : Family k) : Family (fun x z => k x z * pin x z) := by
  refine ⟨fun x hx => (hk.smooth x hx).mul (smooth_pin _), fun hb n => ?_⟩
  convert hk.fill hb (n + 1) using 1
  funext x; unfold listen; congr 1; funext z; ring

end Family

/-! ## Disk frame -/

def wheels (x : V 4) := rotor * Dia.dlor x

def spoke (j : Fin 4) (x z : V 4) : ℂ :=
  ∑ i : Fin 3, zz z i * wheels x i.succ j

theorem scale_times {x} (hx : Dia.dscale x ≠ 0) :
    Dia.dnumer x = Dia.dscale x • Dia.dcoord x := by rw [Dia.dcoord, smul_inv_smul₀ hx]

theorem wheels_apply [Dia.API] {x} (hx : Dia.dscale x ≠ 0) (i : Fin 3) (j) :
    wheels x i.succ j =
      pd j Dia.dnumer x i.castSucc + Diamond.y x i * -pd j Dia.dscale x := by
  change (rotor *ᵥ (Dia.dlor x).col j) i.succ = _
  rw [rotor_mul, pt, Fin.cons_succ]
  have h : Dia.dnumer =ᶠ[𝓝 x] Dia.dscale • Dia.dcoord :=
    (Dia.contDiff_dscale.continuous.continuousAt.eventually_ne hx).mono fun _ => scale_times
  rw [h.pd_eq, pd_smul (Dia.contDiff_dscale.differentiable (by simp) x)
      ((Dia.contDiffAt_dcoord hx).differentiableAt (by simp)),
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ← jacmat_apply, Dia.jac_dcoord hx,
      Matrix.smul_apply, smul_inv_smul₀ hx]
  simp [Diamond.y, imQ]
  ring

theorem Family.spokes [Dia.API] {k} (hk : Family k) (j) :
    Family (fun x z => k x z * spoke j x z) := by
  have h (i : Fin 3) : Family (fun x z => k x z * zz z i * pd j Dia.dnumer x i.castSucc) :=
    (hk.leg (contDiff_pi.mp qua_zz.contDiff i)).disk (lin_cast.contDiff.comp
      (contDiff_pi.mp (Dia.contDiff_dnumer.pd j (by simp)) i.castSucc))
  have g : Family (fun x z => k x z * pin x z * (-pd j Dia.dscale x : ℝ)) :=
    hk.pinned.disk (lin_cast.contDiff.comp (Dia.contDiff_dscale.pd j (by simp)).neg)
  refine ((Family.sum Finset.univ h).add g).congr fun x hx z => ?_
  simp only [spoke, wheels_apply hx, pin, dotProduct,
    Complex.ofReal_add, Complex.ofReal_mul, Function.comp_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem tilt_embed (x z j k) :
    tilt (wheels x) (embed (zsq z)) j k = spoke j x z * spoke k x z := by
  simp [tilt, Matrix.mul_apply, cm, zsq, Fin.sum_univ_succ (n := 3), embed]
  simp only [spoke, Finset.mul_sum, Finset.sum_mul, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def melody (o r : Bool) (x z : V 4) :=
  pitch o r x z * (1 - I * high r z * Dia.dcoord x 3)

theorem family_melody [Diamond.API] [SchAPI] [Dia.API] (o r) :
    Family (fun x z => weight x * melody o r x z) := by
  have h := family_pitch o r
  refine ((h.disk (lin_cast.contDiff.comp Dia.contDiff_dscale)).add
    ((h.leg (smooth_high r)).disk (c := fun x => -I * Dia.dnumer x 3) ?_)).congr ?_
  · exact (contDiff_const (c := -I)).mul
      (lin_cast.contDiff.comp (contDiff_pi.mp Dia.contDiff_dnumer 3))
  · intro x hx z
    simp only [Function.comp_apply, scale_times hx, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, weight, melody]
    ring

theorem leave (ha : Test univ a) (o r x j k) :
    tilt (wheels x) (solo o r a (rotor *ᵥ Dia.dcoord x)) j k =
      ∫ z, a z * melody o r x z * (spoke j x z * spoke k x z) := by
  have L : Lin (fun A : CM 4 => A j k) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ((((score ha o r).waves.mixed volume _).lin (lin_tilt _)).lin L).eq.trans ?_
  congr 1
  funext z
  rw [rotor_mul, wave_pt, polarize, embed_smul, smul_smul, tilt_smul, Matrix.smul_apply,
    tilt_embed, smul_eq_mul, melody, pitch, tone, testAt, cis_add, shape, head]
  simp only [cis, note, high, bass, Diamond.y, Complex.ofReal_mul, ← mul_assoc I]
  ring

theorem polishing [Diamond.API] [SchAPI] [Dia.API] : Polishing := by
  intro b hb o r
  have h (j k) : Extends (fun x =>
      weight x * tilt (wheels x) (solo o r b (rotor *ᵥ Dia.dcoord x)) j k) := by
    convert (((family_melody o r).spokes j).spokes k).fill hb 0 using 1
    funext x
    rw [leave hb, ← integral_const_mul, listen]
    congr 1; funext z; ring
  choose f hf e using h
  refine ⟨fun x => of fun j k => f j k x, ?_, fun x hx => ?_⟩
  · exact contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => hf j k
  · ext j k : 2
    exact (mul_left_cancel₀ (show weight x ≠ 0 from Complex.ofReal_ne_zero.mpr hx)
      (e j k x hx)).symm

end Chiral

end Lens

open Lens

theorem mkFGAPI [Dia.API] [Collar.Theory] [SchAPI] [WAction.Theory] [GreenTheory]
    [AlgAPI] [Diamond.API] : FGAPI where
  incoming := Chiral.polishing.incoming
  outgoing := Chiral.polishing.outgoing
  fast := fast
  solve := Linked.solve
  volume := Linked.bulk
  wallOf_gap := wallOf_gap
  integrable_response := integrable_response
  exchange ha hb hs h e f w ht :=
    (readsOn_punct Chiral.polishing.clear ha hs).exchange hb.rapid h e f w ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tree.mkFGAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
