module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.LiftPole.AlgebraRotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIDispBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Temporal primitive lift and its flux

See ADS `xlocal` §6; here we work with raw phase variables, before the
gauge penalty or order normalization. This lets us keep a temporal
gauge in the primitive (explicit inversion on the pole). We use the
signed waves and structure equations obtained in Rotor and Chassis.

* `rate` signed spherical frequency. `slip` is τ minus rate. On TT
  it agrees with `detuning`, and in the cone `opD` is sign times slip.
* `clutch` the small denominator multiplier 1/(rate²−1), on TT.
  This enters `shaft` through inversion of the temporal action.
* `body` lift of signed waves; `body_high` relates it to the Maxwell
  column and `body_K` is the reduction identity. `beacon` after
  `gain`: our actual column, including cutoff and normalization.
* `ker` kernel description at the raw level; gauge contributions are
  the free-potential column and pure closed connections.
* Flux. To compute its pullback along `body`, exploit narrow bandwidth.
  In fact it preserves signed frequency and helicity, so it's enough
  to compute the average with a spin conjugate. The average reduces to
  a pointwise calculation with the duality (`primary_avg`,
  `auxiliary_avg`, `stream_avg`). This gives the exact normalization,
  without needing an irreducibility theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.LiftPole

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RM.Charge RM.Matcalc VRing
open CEFE Matrix Reflection RM Micro
open scoped ContDiff Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-!
## Bandwidth and rates for temporal lift
-/

section

open Pack Internal

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

open LiftPole.Spin Tone

/-! ### Shift of cylinder blocks -/

def Band {I J : Type} (T : COp I J) (n : ℕ) : Prop :=
  ∀ ⦃q p⦄, T.get q p ≠ 0 → q.1.1 = p.1.1 ∧
    S3.deg q.1.2 ≤ S3.deg p.1.2 + n ∧ S3.deg p.1.2 ≤ S3.deg q.1.2 + n

lemma get_mul_ne {I J K : Type} {A : MatOp J K} {B : MatOp I J} {i k}
    (h : (A ⊚ B).get k i ≠ 0) :
    ∃ j, A.get k j ≠ 0 ∧ B.get j i ≠ 0 := by
  contrapose! h
  rw [MatOp.mul_get]
  refine A.produces _ _ _ ((hasSum_zero (α := ℂ) (β := J)).congr_fun (fun j => ?_))
  rw [MatOp.col_apply]
  by_cases e : A.get k j = 0
  · rw [e, zero_mul]
  · rw [h j e, mul_zero]

namespace Band
variable {I J K : Type} {A B : COp I J} {n m : ℕ}

lemma up (h : Band A n) (hle : n ≤ m) : Band A m := by
  intro q p hn
  have := h hn
  omega

lemma mmul (M : CIdx → Matrix J I ℂ) : Band (MatOp.mmul M) 0 := by
  rintro ⟨k, j⟩ ⟨l, i⟩ h
  by_cases e : k = l
  · subst k; simp
  exact (h (by rw [MatOp.mmul_get, unit_of_ne e, mul_zero])).elim

lemma add (h : Band A n) (k : Band B n) : Band (A + B) n := by
  intro q p hn
  by_cases e : A.get q p = 0
  · rw [MatOp.add_get, e, zero_add] at hn
    exact k hn
  exact h e

lemma smul (h : Band A n) (c : ℂ) : Band (c • A) n :=
  fun _ _ hn => h (fun e => hn (by rw [MatOp.smul_get, e, smul_zero]))

lemma neg (h : Band A n) : Band (-A) n :=
  neg_one_smul ℂ A ▸ h.smul _

lemma sub (h : Band A n) (k : Band B n) : Band (A - B) n := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma mul {C : COp J K} (h : Band C m) (k : Band A n) :
    Band (C ⊚ A) (m + n) := by
  intro q p hn
  obtain ⟨_, hc, ha⟩ := get_mul_ne hn
  have := h hc
  have := k ha
  omega

lemma dag (h : Band A n) : Band A† n := by
  intro q p hn
  have := h (q := p) (p := q) (fun e => hn (by rw [MatOp.dag_get, e, map_zero]))
  omega

lemma time [Period] (h : Band A n) :
    frameOp 0 ⊚ A = A ⊚ frameOp 0 := by
  rw [frameOp_zero, frameOp_zero]
  refine MatOp.ext fun q p => ?_
  rw [MatOp.diag_mul_get, MatOp.mul_diag_get, mul_comm]
  by_cases e : A.get q p = 0
  · rw [e, zero_mul, zero_mul]
  · rw [(h e).1]

lemma pace [Period] {T : COp WaveIx J} (h : Band T n) :
    frameOp 0 ⊚ T = (-Complex.I) • (T ⊚ tempo) := by rw [tempo, h.time]; matcalc
end Band

lemma poly_sphere (f : (Fin 4 → ℝ) → ℝ) (h : IsLinearMap ℝ f) :
    SPoly 1 (fun q => (f q : ℂ)) := by
  have e (x : Fin 4 → ℝ) :
      (f x : ℂ) = ∑ i, (x i : ℂ) * f (Pi.single i 1) := by
    have d : x = ∑ i, x i • (Pi.single i 1 : Fin 4 → ℝ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    change ((h.mk' f) x : ℂ) = _
    nth_rw 1 [d]
    rw [map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, Complex.ofReal_mul]; rfl
  rw [funext (fun q : S3 => e q)]
  exact .sum _ (fun i _ => (SPoly.coord i).mul_const _)

def extendI (x : Fin 4 → ℝ) : Tcr :=
  (reQ x, vecT 0 (-imQ x), reQ x / 2)

lemma extendI_lin : IsLinearMap ℝ extendI := by
  constructor <;> intro x y <;> vring

lemma band_link [Period] [BaseAPI] (t) : Band (link t) 1 := by
  have h (j i) := poly_sphere (fun x =>
      packB (spring t (extendI x) (vector Pencil.packC i)) j)
    (show IsLinearMap ℝ _ from
      ((LinearMap.proj j).comp (packB.toLinearMap.comp
       (((FormCalc.lft (spring_bil t) (vector Pencil.packC i)).mk' _).comp
        (extendI_lin.mk' _)))).isLinear)
  exact fun _ _ => matrixOp_band (F := fun q => matrix Pencil.packC packB
    (spring t (extendI q))) h

lemma band_flux [IconAPI] : Band phaseFluxCell 0 := by
  rw [flux_eq]
  exact (Band.mmul _).dag.mul ((Band.mmul _).mul ((Band.mmul _).mul (Band.mmul _)))

lemma band_Y [IconAPI] : Band phaseY 0 := by
  rw [phaseY]
  exact (band_flux.sub band_flux.dag).smul _

lemma Weighting.band [JointAPI] {T f} (a : Weighting T f) : Band T 0 := by
  obtain ⟨F, rfl, -⟩ := a
  intro q p h
  obtain ⟨ht, -, hd, -⟩ := cjoint_support _ h
  omega

lemma band_rotor [JointAPI] : Band rotor 0 := by
  have x : Band exchange 0 := Band.mmul _
  have s := weight_sign.band
  have u : Band (1 : WOp) 0 := Weighting.one.band
  have f : Band feed 0 := by
    rw [feed, ← Complex.coe_smul]
    exact ((u.add s).mul (u.add x)).smul _
  exact f.add (((x.mul s).mul (f.mul weight_spin.band)).smul _)

lemma band_lamp [JointAPI] : Band lamp 0 :=
  (Band.mmul _).mul (band_rotor.mul weight_TT.band)

/-! ### Rates -/

open scoped Classical in
def dial (f : Sector → ℝ) : WOp :=
  cjoint fun s l m k => if h : degreeOK m k then f ⟨s, l, m, k, h⟩ else (0 : ℂ)

lemma weight_dial (f) : Weighting (dial f) f :=
  ⟨_, rfl, fun b => by rw [dite_eq_left b.ok]⟩

lemma Weighting.control [Period] [JointAPI] {A B f g}
    (a : Weighting A f) (c : Weighting B g) (hc : Rigid B)
    (h : ∀ b, |f b| ≤ |g b|) : Rigid A := by
  let d := weight_dial (fun b => f b / g b)
  have e := a.eq (d.mul c) fun b => by
    by_cases hg : g b = 0
    · rw [hg, mul_zero]
      simpa [hg] using h b
    · rw [div_mul_cancel₀ _ hg]
  rw [e]
  exact (d.rigid_one (fun b => by
    rw [abs_div]; exact div_le_one_of_le₀ (h b) (abs_nonneg _))).mul hc

namespace Sector
variable (b : Sector)

lemma n_one : 1 ≤ (b.n : ℝ) := by exact_mod_cast one_le_waveFreq ..

lemma n_pos : 0 < (b.n : ℝ) := zero_lt_one.trans_le b.n_one

lemma freq_abs : |b.freq| = b.n := by
  rw [freq, signum, abs_mul, Sense.abs_val, one_mul, abs_of_pos b.n_pos]

lemma n_ceiling : (b.n : ℝ) ≤ b.shell + 3 := by
  have h : (b.n : ℝ) ≤ b.m + 3 := by exact_mod_cast (degreeOK_waveFreq b.ok).2.1
  rw [shell]
  linarith only [h, Nat.cast_nonneg (α := ℝ) b.m, sq_nonneg (b.m : ℝ)]

def factor := electricFactor b.n

lemma radicand_nn : 0 ≤ (b.n : ℝ) ^ 3 - b.n :=
  sub_nonneg.mpr (by simpa using pow_le_pow_right₀ b.n_one (show 1 ≤ 3 by decide))

lemma factor_nn : 0 ≤ b.factor :=
  mul_nonneg electricScale_pos.le (Real.sqrt_nonneg _)

lemma factor_sq : b.factor ^ 2 = electricScale ^ 2 * ((b.n : ℝ) ^ 3 - b.n) := by
  rw [factor, electricFactor, mul_pow, Real.sq_sqrt b.radicand_nn]

lemma factor_le : b.factor ≤ electricScale * b.freq ^ 2 := by
  rw [factor, electricFactor, b.freq_sq]
  apply mul_le_mul_of_nonneg_left _ electricScale_pos.le
  refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _, ?_⟩
  rw [← pow_mul]
  exact (sub_le_self _ b.n_pos.le).trans (pow_le_pow_right₀ b.n_one (by decide))

lemma factor_floor (h : b.gap) : electricScale ≤ b.factor := by
  have hl := b.n_big h
  apply le_mul_of_one_le_right electricScale_pos.le
  apply Real.one_le_sqrt.mpr
  have : (b.n : ℝ) ^ 2 ≤ (b.n : ℝ) ^ 3 := pow_le_pow_right₀ b.n_one (by decide)
  linarith only [hl, this, sq_nonneg ((b.n : ℝ) - 1)]

lemma rate_gap (h : b.gap) : 2 ≤ b.freq ^ 2 := by
  rw [freq_sq]
  linarith only [b.n_big h, sq_nonneg ((b.n : ℝ) - 1)]

lemma other_n : b.other.n = b.n := waveFreq_comm ..

lemma other_freq : b.other.freq = b.freq := by rw [freq, freq, other_n]; rfl

lemma antipodal : b.back.rev.freq = -b.freq := by
  simp [freq, signum, back, rev, Sense.val_neg, n]

variable [Period]

def cap := coneSwitch 0.0005 0.001 b.s (tau b.l) b.n
def delta := tau b.l - b.freq

def dispersion := freeDisp b.s (tau b.l) b.n

lemma cone (h : b.cap ≠ 0) : coneOK 0.001 b.s b.l b.n :=
  coneSwitch_cone (a := 0.0005) (by norm_num) (Complex.ofReal_ne_zero.mpr h)

lemma dispersion_on (h : b.cap ≠ 0) :
    b.delta = b.signum * b.dispersion := by
  rw [dispersion, freeDisp_cone ((b.cone h).mono (show (0.001 : ℝ) ≤ 2 by norm_num))]
  rw [delta, freq, mul_sub, ← mul_assoc]
  change _ = b.signum * b.signum * _ - _
  rw [← sq, b.sign_sq, one_mul]

lemma raw_on (h : b.delta = 0) : b.s.val * tau b.l = b.n := by
  change b.signum * _ = _
  rw [sub_eq_zero.mp h, freq, ← mul_assoc, ← sq, b.sign_sq, one_mul]

lemma delta_zero : b.delta = 0 ↔ b.dispersion = 0 := by
  rw [dispersion, freeDisp_zero_iff b.n_pos.le]
  refine ⟨b.raw_on, fun h => ?_⟩
  change b.signum * _ = _ at h
  rw [delta, freq, ← h, ← mul_assoc, ← sq, b.sign_sq, one_mul, sub_self]

lemma cap_one (h : b.delta = 0) : b.cap = 1 :=
  coneSwitch_one (by norm_num) b.n_pos (by rw [b.raw_on h, sub_self, abs_zero]; positivity)

end Sector

def rate := dial Sector.freq
def slowRate := dial fun b => b.freq⁻¹
def clutch := dial fun b => if b.gap then (b.freq ^ 2 - 1)⁻¹ else 0
def scalePole : WOp := csp fun _ _ n => electricFactor n
def unscale := dial fun b => if b.gap then b.factor⁻¹ else 0

@[scoped charge_rule]
lemma weight_rate : Weighting rate Sector.freq := weight_dial _

@[scoped charge_rule]
lemma weight_slow : Weighting slowRate (fun b => b.freq⁻¹) := weight_dial _

@[scoped charge_rule]
lemma weight_clutch :
    Weighting clutch (fun b => if b.gap then (b.freq ^ 2 - 1)⁻¹ else 0) := weight_dial _

@[scoped charge_rule]
lemma weight_scale : Weighting scalePole Sector.factor := ⟨_, csp_eq _, fun _ => rfl⟩

@[scoped charge_rule]
lemma weight_unscale :
    Weighting unscale (fun b => if b.gap then b.factor⁻¹ else 0) := weight_dial _

section
variable [Period]

def gain := -(scalePole ⊚ poleCut)
def slip := tempo - rate

@[scoped charge_rule]
lemma weight_cap : Weighting poleCut (fun b => b.cap) := ⟨_, csp_eq _, fun _ => rfl⟩

@[scoped charge_rule]
lemma weight_opD : Weighting opD (fun b => b.dispersion) := ⟨_, csp_eq _, fun _ => rfl⟩

variable [JointAPI]

@[scoped charge_rule]
lemma weight_slip : Weighting slip (fun b => b.delta) := weight_tempo.sub weight_rate

@[scoped charge_rule]
lemma weight_gain : Weighting gain (fun b => -(b.factor * b.cap)) :=
  (weight_scale.mul weight_cap).neg

@[scoped charge_rule]
lemma rigid_slow : Rigid slowRate := by
  refine weight_slow.rigid_one fun b => ?_
  rw [abs_inv, b.freq_abs]
  exact inv_le_one_of_one_le₀ b.n_one

@[scoped charge_rule]
lemma rigid_clutch : Rigid clutch := by
  refine weight_clutch.rigid_one fun b => ?_
  split
  · rename_i h
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ ((show 1 ≤ b.freq ^ 2 - 1 by linarith only [b.rate_gap h]).trans
      (le_abs_self _))
  · rw [abs_zero]; exact zero_le_one

@[scoped charge_rule]
lemma rigid_cap : Rigid poleCut := by
  refine weight_cap.rigid_one fun b => ?_
  rw [Sector.cap, abs_of_nonneg (coneSwitch_nonneg ..)]
  exact coneSwitch_le_one ..

@[scoped charge_rule]
lemma rigid_cone (x) : Rigid (coneCut x) :=
  .of_maps_zero fun _ => (mbd_coneCut_full ..).maps

@[scoped charge_rule]
lemma rigid_unscale : Rigid unscale := by
  refine weight_unscale.control (Weighting.one.smul electricScale⁻¹) (by charge) fun b => ?_
  rw [mul_one]
  split
  · rename_i h
    rw [abs_inv, abs_of_nonneg b.factor_nn]
    exact (inv_anti₀ electricScale_pos (b.factor_floor h)).trans (le_abs_self _)
  · rw [abs_zero]
    exact abs_nonneg _

variable [BaseAPI]

@[scoped charge_rule]
lemma rigid_rate : Rigid rate := by
  refine weight_rate.control (weight_lap.add (Weighting.one.smul 3)) (by charge) fun b => ?_
  rw [b.freq_abs, mul_one]
  exact b.n_ceiling.trans (le_abs_self _)

@[scoped charge_rule]
lemma rigid_slip : Rigid slip := by unfold slip; charge

@[scoped charge_rule]
lemma rigid_scale : Rigid scalePole := by
  refine weight_scale.control ((weight_rate.mul weight_rate).smul electricScale)
    (by charge) fun b => ?_
  rw [abs_of_nonneg b.factor_nn, ← sq]
  exact b.factor_le.trans (le_abs_self _)

@[scoped charge_rule]
lemma rigid_gain : Rigid gain := by unfold gain; charge

@[scoped charge_rule]
lemma rigid_opD : Rigid opD := by
  rw [← sub_add_cancel opD (senseOp ⊚ tempo)]
  refine .add ((weight_opD.sub (weight_sign.mul weight_tempo)).control weight_rate rigid_rate
    (fun b => ?_)) (by charge)
  rw [b.freq_abs]
  exact freeDisp_bound b.n_pos.le

end

section
variable [JointAPI]

lemma rate_slow : rate ⊚ slowRate = 1 := by
  weights
  exact fun b => mul_inv_cancel₀ b.freq_ne

lemma rate_clutch :
    rate ⊚ rate ⊚ clutch = projectTT + clutch := by
  weights
  intro b
  split
  · rename_i h
    have : b.freq ^ 2 - 1 ≠ 0 := by linarith only [b.rate_gap h]
    linear_combination mul_inv_cancel₀ this
  · ring

lemma recover : scalePole ⊚ unscale = projectTT := by
  weights
  intro b
  split
  · rename_i h
    exact mul_inv_cancel₀ (electricScale_pos.trans_le (b.factor_floor h)).ne'
  · exact mul_zero _

variable [Period]

lemma slip_dispersion :
    gain ⊚ slip = gain ⊚ senseOp ⊚ opD := by
  weights
  intro b
  by_cases h : b.cap = 0
  · rw [h]; ring
  · rw [b.dispersion_on h]

lemma slip_detuning [CasimirAPI] :
    detuning ⊚ projectTT = slip ⊚ projectTT := by
  weights
  intro b
  split
  · rw [b.pitch_gap ‹_›]; rfl
  · rw [mul_zero, mul_zero]

omit [Period] in
lemma Weighting.ap {A f} (h : Weighting A f) (x : Wave) (b : Sector) :
    b.proj (A x) = f b • b.proj x := by
  rw [← (show b.proj.RowFin from rowFin_cjoint _).mul_ap, h.left, MatOp.smul_ap]

omit [Period] in
lemma Weighting.ap_zero {A f} (h : Weighting A f) (x : Wave) :
    A x = 0 ↔ ∀ b : Sector, f b = 0 ∨ b.proj x = 0 := by
  constructor
  · intro hx b
    rw [← smul_eq_zero, ← h.ap, hx, MatOp.ap_zero]
  · intro k
    refine vector_test fun b => ?_
    rw [h.ap, MatOp.ap_zero]
    exact smul_eq_zero.mpr (k b)

lemma slip_zero (x : Wave) :
    slip x = 0 ↔ opD x = 0 := by
  rw [weight_slip.ap_zero, weight_opD.ap_zero]
  simp only [Sector.delta_zero]

lemma cap_fixed {x : Wave} (h : slip x = 0) :
    poleCut x = x := by
  rw [weight_slip.ap_zero] at h
  refine vector_test fun b => ?_
  rw [weight_cap.ap]
  rcases h b with k | k
  · rw [b.cap_one k, one_smul]
  · rw [k, smul_zero]

lemma gain_cone [BaseAPI] :
    gain ⊚ coneCut 0.001 = gain := by
  have a := coneBump_outer (show (0.0005 : ℝ) < 0.001 by norm_num)
  have b : poleCut ⊚ coneCut 0.001 = poleCut := by
    rw [poleCut]
    simpa only [MatOp.dag_mul, dag_coneBump, dag_coneCut] using congrArg MatOp.dag a
  rw [gain]
  matrigid [b]

lemma gain_mirror (r) : reflectWave r ⊚ gain = gain ⊚ reflectWave r := by
  refine weight_gain.mirror weight_gain (fun b => ?_) r
  rw [Sector.factor, Sector.cap, b.other_n]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma gain_cbar : cbarMat gain = gain := by
  refine weight_gain.cbar.eq weight_gain fun b => ?_
  simp only [Sector.factor, Sector.cap, Sector.n, Sector.rev, Sector.back,
    coneSwitch, tau_neg, Sense.val_neg, neg_mul_neg]

end

section
variable [JointAPI]

lemma rate_mirror (r) : reflectWave r ⊚ rate = rate ⊚ reflectWave r :=
  weight_rate.mirror weight_rate
    (fun b => by simp only [Sector.other_freq]) r

lemma rate_cbar : cbarMat rate = -rate := by
  refine weight_rate.cbar.eq weight_rate.neg fun b => ?_
  rw [b.antipodal]

lemma slowRate_mirror (r) : reflectWave r ⊚ slowRate = slowRate ⊚ reflectWave r :=
  weight_slow.mirror weight_slow
    (fun b => by simp only [Sector.other_freq]) r

lemma slowRate_cbar : cbarMat slowRate = -slowRate := by
  refine weight_slow.cbar.eq weight_slow.neg fun b => ?_
  rw [b.antipodal, inv_neg]

lemma clutch_mirror (r) : reflectWave r ⊚ clutch = clutch ⊚ reflectWave r :=
  weight_clutch.mirror weight_clutch
    (fun b => by simp only [Sector.other_freq, Sector.gap_other]) r

lemma clutch_cbar : cbarMat clutch = clutch := by
  refine weight_clutch.cbar.eq weight_clutch fun b => ?_
  rw [b.antipodal, neg_sq]
  rfl

end

end

/-!
## Contractions for temporal lift
-/

section
open scoped PolyFamily
open Pack Internal

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

open LiftPole.Spin Tone RM.Icon Pencil

/-! ### Contractions -/

def pinch {E : Type} [Zero E] (x : Two E) : Frm E :=
  Fin.cases 0 x.1

def pinch3 {E : Type} [Zero E] [Neg E] (x : Tri E) : Two E :=
  (0, fun i => -x i.succ)

lemma pinch_lin {E : Type} [AddCommGroup E] [Module ℝ E] :
    IsLinearMap ℝ (pinch (E := E)) := by
  constructor
  · intro x y
    exact funext (Fin.cases (zero_add _).symm (fun _ => rfl))
  · intro x y
    exact funext (Fin.cases (smul_zero x).symm (fun _ => rfl))

lemma pinch3_lin {E : Type} [AddCommGroup E] [Module ℝ E] :
    IsLinearMap ℝ (pinch3 (E := E)) := by
  constructor
  · intro x y
    exact Prod.ext (zero_add _).symm (funext fun i => neg_add ..)
  · intro x y
    exact Prod.ext (smul_zero x).symm (funext fun i => (smul_neg x (y i.succ)).symm)

/-- The constant endomorphism ad(A₀ time). -/
def hub (x : TAlg) := (ESU.A₀ 0).br x
def hubOne (x : Frm TAlg) := hub ∘ x
def hubTwo (x : Two TAlg) := map₂ hub x

lemma hub_lin : IsLinearMap ℝ hub := by unfold hub; poly_fam

lemma hubOne_lin : IsLinearMap ℝ hubOne := by
  unfold hubOne hub Function.comp
  poly_fam

lemma hubTwo_lin : IsLinearMap ℝ hubTwo := by unfold hubTwo hub; poly_fam

lemma hub_cube (x) : hub (hub (hub x)) = -hub x := by vring

lemma hub_turn (q x) : hub (turnAlg q x) = turnAlg q (hub x) := by
  have d : turnAlg q (ESU.A₀ 0) = ESU.A₀ 0 := by vring
  rw [hub, hub, ←Sym.br_turn, d]

lemma hub_project (p x) :
    projectAlg p (hub x) = hub (projectAlg p x) := by vring

lemma pinch_turn (q x) :
    pinch (turnTwo turnAlg q x) = turnOne turnAlg q (pinch x) := by
  rw [Sym.turnOne_row, Sym.turnTwo_row]
  funext i
  unfold pinch Sym.row
  rw [Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    simp only [rot4, Fin.cases_zero, ESU.spatialBlock_succ_zero, zero_smul,
      Finset.sum_const_zero, add_zero, (Sym.turnAlg_unit.lin _).map_zero, smul_zero]
  | succ i =>
    simp only [rot4, ESU.spatialBlock_zero_succ, zero_smul, zero_add,
      ESU.spatialBlock_succ_succ, Fin.cases_succ]

def conn₁ (x : Jet (Frm TAlg)) := ej₁ x + w11 TAlg.br ESU.A₀ x.1
def conn₂ (x : Jet (Two TAlg)) := ej₂ x + w12 TAlg.br ESU.A₀ x.1
def high₁ (x : Jet (Frm LorAlg)) := ej₁ x + w11 TAlg.op ESU.A₀ x.1

lemma conn₁_eq (x p) : connDiff x p = conn₁ (jet x p) := by
  rw [connDiff, ej₁_eq, conn₁]; rfl

lemma conn₂_eq (x p) : connDiff₂ x p = conn₂ (jet x p) := by
  rw [connDiff₂, ej₂_eq, conn₂]; rfl

lemma high₁_eq (x p) : highDiff x p = high₁ (jet x p) := by
  rw [highDiff, ej₁_eq, high₁]; rfl

lemma cartan_conn (x : Jet (Two TAlg)) :
    conn₁ (onJet pinch x) + pinch3 (conn₂ x) = x.2 0 + hubTwo x.1 := by vring

lemma cartan_high (x : Jet (Two LorAlg)) :
    high₁ (onJet pinch x) + pinch3 (high₂ x) = x.2 0 := by vring

lemma hub_br (x i) : hub ((ESU.A₀ i).br x) = (ESU.A₀ i).br (hub x) := by
  fin_cases i <;> vring

lemma hub_wedge (x) :
    hubTwo (w11 TAlg.br ESU.A₀ x) = w11 TAlg.br ESU.A₀ (hubOne x) := by
  refine Two.ext fun i j => ?_
  rw [hubTwo, get_map₂ hub_lin, FormCalc.get_w11, FormCalc.get_w11, hub_lin.map_sub,
    hub_br, hub_br]
  rfl

lemma hub_cov [GeoExterior] {x} (h : Cm ESU ∞ x) (p) :
    connDiff (fun q => hubOne (x q)) p = hubTwo (connDiff x p) := by
  rw [connDiff, connDiff, hubTwo_lin.map_add, hub_wedge]
  unfold hubOne Function.comp
  rw [Ed₁_linear hub_lin (c1 h)]
  rfl

lemma hub_voltage (p x) :
    let v := pinch (spring principal (ESU.I₀ p) (emb x))
    hubOne (hubOne v) = -v := by dsimp only; vring

def pinchB := fixMat packB packA pinch
def pinchF := fixMat packF packC pinch
def pinchA := fixMat packA packB pinch3
def pinchC := fixMat packC packF pinch3
def hubA := fixMat packA packA hubOne
def hubB := fixMat packB packB hubTwo

section
variable [Period] [BaseAPI]

@[scoped charge_rule]
lemma en_pinchB : Enacts packB packA (fun x p => pinch (x p)) pinchB :=
  en_fix _ _ pinch_lin

@[scoped charge_rule]
lemma en_pinchF : Enacts packF packC (fun x p => pinch (x p)) pinchF :=
  en_fix _ _ pinch_lin

@[scoped charge_rule]
lemma en_pinchA : Enacts packA packB (fun x p => pinch3 (x p)) pinchA :=
  en_fix _ _ pinch3_lin

@[scoped charge_rule]
lemma en_pinchC : Enacts packC packF (fun x p => pinch3 (x p)) pinchC :=
  en_fix _ _ pinch3_lin

@[scoped charge_rule]
lemma en_hubA : Enacts packA packA (fun x p => hubOne (x p)) hubA :=
  en_fix _ _ hubOne_lin

@[scoped charge_rule]
lemma en_hubB : Enacts packB packB (fun x p => hubTwo (x p)) hubB :=
  en_fix _ _ hubTwo_lin

lemma pinch_shine : pinchF ⊚ shine = wire := by physical; intros; rfl

lemma pinch_mirror (r) :
    pinchB ⊚ flipB r = flipA r ⊚ pinchB := by
  physical_at x hp hx p
  exact pinch_turn _ _

lemma hub_mirror (r) :
    hubA ⊚ flipA r = flipA r ⊚ hubA := by
  physical_at x hp hx p
  exact Sym.map_turnOne hub_lin (hub_turn _) _

lemma proj_hub :
    project₁Op ⊚ hubA = hubA ⊚ project₁Op := by
  physical_at x hp hx p
  exact funext fun i => hub_project _ _

lemma proj_pinch :
    project₁Op ⊚ pinchB = pinchB ⊚ project₂Op := by
  physical_at x hp hx p
  exact funext (Fin.cases (projectAlg_lin p).map_zero fun _ => rfl)

lemma hub_cubeOp : hubB ⊚ hubB ⊚ hubB = -hubB := by
  physical_at x hp hx p
  exact Prod.ext (funext fun i => hub_cube _) (funext fun i => hub_cube _)

lemma hub_dt : hubB ⊚ dtA = dtA ⊚ hubA := by
  physical_at x hp hx p
  refine Two.ext fun i j => ?_
  rw [hubTwo, get_map₂ hub_lin]
  simp only [w₁, FormCalc.get_w11, hub_lin.map_sub, hub_lin.map_smul]
  rfl

lemma pinch_dtB :
    pinchA ⊚ dtB = 1 - dtA ⊚ pinchB := by
  physical_at x hp hx p
  vring

lemma pinch_dtF :
    pinchC ⊚ dtF = 1 - dtC ⊚ pinchF := by
  physical_at x hp hx p
  vring

/-- Time leg of the coupling, acting directly on the spatial pair. -/
def voltage := pinchB ⊚ link principal ⊚ wire

lemma voltage_hub : hubA ⊚ hubA ⊚ voltage = -voltage := by
  rw [voltage]
  physical_at x hp hx p
  exact hub_voltage ..

@[scoped charge_rule]
lemma rigid_voltage : Rigid voltage := by unfold voltage; charge

lemma voltage_bar : barMat voltage = voltage :=
  (en_pinchB.comp ((en_link principal).comp en_wire)).bar

variable [StationAPI] [ExtOpAPI]

lemma hub_D [GeoExterior] :
    hubB ⊚ connDiffOp = connDiffOp ⊚ hubA := by
  physical_at x hp hx p
  exact (hub_cov hx p).symm

lemma cartan_D :
    connDiffOp ⊚ pinchB = frameOp 0 + hubB - pinchA ⊚ connDiff₂Op := by
  rw [eq_sub_iff_add_eq]
  refine ((en_D.comp en_pinchB).add (en_pinchA.comp en_D₂)).transfer
    ((en_frame packB 0).add en_hubB) ?_
  intro x hp hx
  funext p
  simp only [Pi.add_apply, Function.comp_apply]
  rw [conn₁_eq, conn₂_eq, jet_post pinch_lin hx]
  exact cartan_conn _

lemma cartan_d :
    highDiffOp ⊚ pinchF = frameOp 0 - pinchC ⊚ highDiff₂Op := by
  rw [eq_sub_iff_add_eq]
  refine ((en_d₁.comp en_pinchF).add (en_pinchC.comp en_d₂)).transfer
    (en_frame packF 0) ?_
  intro x hp hx
  funext p
  simp only [Pi.add_apply, Function.comp_apply]
  rw [high₁_eq, high₂_eq, jet_post pinch_lin hx]
  exact cartan_high _
end

end

/-!
## The pole column
-/

section

open Pack Internal

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

open LiftPole.Spin Tone

/-! ### Recipe -/

/-- Temporal gauge potential before wiring and final gain. -/
def pilot :=
  Complex.I • (rotor ⊚ projectTT ⊚ slowRate)

def pot := wire ⊚ pilot

section
variable [Period]

def leg (t) := link t ⊚ pot
def tap := pinchB ⊚ leg principal

/-- Temporal primitive for the flat equation on the pole. -/
def shaft :=
  -(hubA ⊚ tap ⊚ clutch) - Complex.I • (tap ⊚ rate ⊚ clutch)

def body := phaseA† ⊚ shaft + wingC ⊚ pot

/-- The final column, including the cutoff and normalization. -/
def beacon := body ⊚ gain

variable [BaseAPI] [JointAPI]

@[scoped charge_rule]
lemma rigid_pilot : Rigid pilot := by unfold pilot; charge

@[scoped charge_rule]
lemma rigid_pot : Rigid pot := by unfold pot; charge

@[scoped charge_rule]
lemma rigid_leg (t) : Rigid (leg t) := by unfold leg; charge

@[scoped charge_rule]
lemma rigid_tap : Rigid tap := by unfold tap; charge

@[scoped charge_rule]
lemma rigid_shaft : Rigid shaft := by unfold shaft; charge

@[scoped charge_rule]
lemma rigid_body : Rigid body := by unfold body; charge

@[scoped charge_rule]
lemma rigid_beacon : Rigid beacon := by unfold beacon; charge

lemma tap_voltage : tap = voltage ⊚ pilot := by
  rw [tap, leg, pot, voltage]
  matrigid

lemma pilot_tt : pilot ⊚ projectTT = pilot := by
  rw [pilot]
  matrigid [weight_slow.comm weight_TT, projectTT_sq]

lemma pot_tt : pot ⊚ projectTT = pot := by rw [pot]; matrigid [pilot_tt]

lemma leg_tt (t) : leg t ⊚ projectTT = leg t := by rw [leg]; matrigid [pot_tt]

lemma tap_tt : tap ⊚ projectTT = tap := by rw [tap_voltage]; matrigid [pilot_tt]

lemma shaft_tt : shaft ⊚ projectTT = shaft := by
  rw [shaft]
  matrigid [weight_clutch.comm weight_TT, weight_rate.comm weight_TT, tap_tt]

lemma body_tt : body ⊚ projectTT = body := by rw [body]; matrigid [shaft_tt, pot_tt]

lemma beacon_tt : beacon ⊚ projectTT = beacon := by
  rw [beacon]
  matrigid [weight_gain.comm weight_TT, body_tt]

lemma beacon_cone : beacon ⊚ coneCut 0.001 = beacon := by rw [beacon]; matrigid [gain_cone]

lemma tap_proj : project₁Op ⊚ tap = tap := by
  rw [tap, leg]
  matrigid [proj_pinch, link_proj principal]

lemma shaft_proj : project₁Op ⊚ shaft = shaft := by rw [shaft]; matrigid [proj_hub, tap_proj]

lemma body_proj : phaseProj ⊚ body = body := by
  rw [body]; matrigid [proj_A, wingC_proj, shaft_proj]

lemma beacon_proj : phaseProj ⊚ beacon = beacon := by rw [beacon]; matrigid [body_proj]

omit [Period] [BaseAPI] in
lemma band_pot : Band pot 0 :=
  (Band.mmul _).mul ((band_rotor.mul (weight_TT.band.mul weight_slow.band)).smul _)

lemma band_leg (t) : Band (leg t) 1 := (band_link t).mul band_pot

lemma band_body : Band body 1 := by
  have t : Band tap 1 := (Band.mmul _).mul (band_leg principal)
  have s : Band shaft 1 :=
    ((Band.mmul _).mul (t.mul weight_clutch.band)).neg.sub
      ((t.mul (weight_rate.band.mul weight_clutch.band)).smul _)
  have w : Band wingC 1 := ((Band.mmul _).dag.up (by decide : 0 ≤ 1)).add
    ((Band.mmul _).dag.mul (band_link momentum))
  exact ((Band.mmul _).dag.mul s).add (w.mul band_pot)

lemma body_A : phaseA ⊚ body = shaft := by rw [body]; matrigid [AA, A_wingC]

lemma body_C : phaseC ⊚ body = pot := by rw [body]; matrigid [CA, C_wingC]

lemma body_F : phaseF ⊚ body = 0 := by rw [body]; matrigid [FA, F_wingC]

lemma body_B : phaseB ⊚ body = leg momentum := by rw [body, leg]; matrigid [BA, B_wingC]

lemma body_tone (t) : pullTone t ⊚ body = leg t := by rw [pullTone, leg]; matrigid [body_C, body_F]

/-! ### Symmetries -/

lemma pot_mirror (r) : flipC r ⊚ pot = pot ⊚ reflectWave r := by
  rw [pot, pilot]
  matrigid [wire_mirror r, rotor_mirror r, slowRate_mirror r]

lemma tap_mirror (r) : tap ⊚ reflectWave r = (connSign r • flipA r) ⊚ tap := by
  have l := link_reflect principal r
  rw [coSign] at l
  rw [tap, leg]
  matrigid [(pot_mirror r).symm, l, pinch_mirror r]

lemma shaft_mirror (r) : shaft ⊚ reflectWave r = (connSign r • flipA r) ⊚ shaft := by
  rw [shaft]
  matrigid [(clutch_mirror r).symm, (rate_mirror r).symm, tap_mirror r, hub_mirror r]

lemma body_mirror (r) : body ⊚ reflectWave r = reflectPhase r ⊚ body := by
  rw [body]
  matrigid [shaft_mirror r, (pot_mirror r).symm, reflectAd r, wingC_reflect r]

lemma beacon_mirror (r) : beacon ⊚ reflectWave r = reflectPhase r ⊚ beacon := by
  rw [beacon]
  matrigid [(gain_mirror r).symm, body_mirror r]

omit [Period] [BaseAPI] [JointAPI] in
lemma swap_bar (T : WOp) :
    barMat T = exchange ⊚ cbarMat T ⊚ exchange := by
  rw [← exchange_bar]
  exact MatOp.ext fun q p => by rw [exchange_left, exchange_left]; simp only [Swap.involutive]

lemma pot_bar : barMat pot = pot ⊚ exchange := by
  have r : barMat rotor = rotor ⊚ exchange := by
    nth_rw 2 [← rotor_bar]
    exact MatOp.ext fun q p => by rw [exchange_right, exchange_right]; simp only [Swap.involutive]
  rw [pot, pilot]
  bar_split
  rw [r, en_wire.bar, swap_bar projectTT, cbarMat_projectTT, swap_bar slowRate, slowRate_cbar]
  matrigid [exchange_sq]

lemma tap_bar : barMat tap = tap ⊚ exchange := by
  rw [tap, leg]
  bar_split
  rw [pot_bar, (en_link _).bar, en_pinchB.bar]
  matrigid

lemma shaft_bar : barMat shaft = shaft ⊚ exchange := by
  rw [shaft]
  bar_split
  rw [en_hubA.bar, tap_bar, swap_bar clutch, clutch_cbar, swap_bar rate, rate_cbar]
  matrigid [exchange_sq]

lemma body_bar : barMat body = body ⊚ exchange := by
  rw [body]
  bar_split
  rw [shaft_bar, pot_bar, en_Ad.bar, en_wingC.bar]
  matrigid

lemma beacon_bar : cbarMat beacon = beacon := by
  rw [cbar_phase, beacon]
  bar_split
  rw [body_bar, swap_bar gain, gain_cbar]
  matrigid [exchange_sq]

/-! ### Dynamics -/

lemma pot_pinch :
    pot = Complex.I • (pinchF ⊚ lamp ⊚ slowRate) := by
  rw [pot, pilot, lamp]
  matrigid [pinch_shine]

lemma lamp_tt : lamp ⊚ projectTT = lamp := by rw [lamp]; matrigid [projectTT_sq]

lemma tap_hub : hubA ⊚ hubA ⊚ tap = -tap := by rw [tap_voltage]; matrigid [voltage_hub]

lemma shaft_eqn :
    hubA ⊚ shaft = Complex.I • (shaft ⊚ rate) - tap := by
  rw [shaft]
  matrigid [tap_hub, weight_clutch.comm weight_rate, rate_clutch, tap_tt]

/-- Non-resonance of the constant internal action in temporal inversion. -/
lemma tight {X : COp WaveIx Ix.b} (h : Rigid X) (ht : X ⊚ projectTT = X)
    (hnull : hubB ⊚ X = Complex.I • (X ⊚ rate)) : X = 0 := by
  have r : X ⊚ rate ⊚ rate ⊚ rate = X ⊚ rate := by
    matrigid [hnull] subtracting [congrArg (fun T => Complex.I • (T ⊚ X)) hub_cubeOp] using [h]
  matrigid [rate_slow, rate_clutch, ht] subtracting
    [congrArg (· ⊚ slowRate ⊚ clutch) r] using [h]

variable [StationAPI] [ExtOpAPI] [CasimirAPI]

lemma closed_lamp :
    highDiff₂Op ⊚ lamp = (-Complex.I) • (dtF ⊚ lamp ⊚ slip) := by
  rw [lamp_closed]
  nth_rw 1 [← lamp_tt]
  matrigid [weight_TT.comm weight_detuning, slip_detuning, weight_slip.comm weight_TT, lamp_tt]

lemma pot_high :
    highDiffOp ⊚ pot = lamp - Complex.I • (dtC ⊚ pot ⊚ slip) := by
  have dt : frameOp 0 ⊚ lamp = (-Complex.I) • (lamp ⊚ (slip + rate)) := by
    rw [slip, sub_add_cancel]
    exact band_lamp.pace
  rw [pot_pinch]
  matrigid [cartan_d, dt, closed_lamp, pinch_dtF, weight_slip.comm weight_slow, rate_slow]

lemma body_high :
    phaseHigh ⊚ body = lamp - Complex.I • (dtC ⊚ pot ⊚ slip) := by
  rw [phaseHigh]
  matrigid [body_C, body_F, pot_high]

variable [GeoExterior]

lemma leg_flatten (t) :
    leg t = loop t ⊚ lamp -
      Complex.I • (dtA ⊚ hook t ⊚ pot ⊚ slip) - connDiffOp ⊚ hook t ⊚ pot := by
  rw [← body_tone, pull_high]
  matrigid [body_high, body_C, dt_hook t]

lemma leg_closed (t) :
    connDiff₂Op ⊚ leg t = (-Complex.I) • (dtB ⊚ leg t ⊚ slip) := by
  have z : dtB ⊚ dtA = 0 := by
    physical_at x hp hx p
    vring
  rw [leg_flatten t]
  matrigid [D_loop t, lamp_constraint, closed_lamp, D_dt,
    ExtOpAPI.connDiff_sq₁, z, dt_loop t]

lemma tap_D :
    connDiffOp ⊚ tap =
      (hubB ⊚ leg principal - Complex.I • (leg principal ⊚ rate)) -
        Complex.I • (dtA ⊚ tap ⊚ slip) := by
  have t : frameOp 0 ⊚ leg principal = (-Complex.I) • (leg principal ⊚ (slip + rate)) := by
    rw [slip, sub_add_cancel]
    exact (band_leg principal).pace
  rw [tap]
  matrigid [cartan_D, t, leg_closed principal, pinch_dtB]

lemma shaft_D :
    connDiffOp ⊚ shaft = -leg principal - Complex.I • (dtA ⊚ shaft ⊚ slip) := by
  apply sub_eq_zero.mp
  refine tight (by charge) ?_ ?_
  · matrigid [weight_slip.comm weight_TT, shaft_tt, leg_tt principal]
  · matrigid [hub_D, hub_dt, shaft_eqn, tap_D, weight_rate.comm weight_slip]

variable [DriveAdjointAPI] [IconAPI]

lemma body_K : phaseK ⊚ body = phaseY ⊚ body ⊚ slip := by
  have b := body_B.trans (body_tone momentum).symm
  rw [K_canon rigid_body b, Y_cell]
  matrigid [body_tone principal, body_tone momentum, body_A, body_B,
    shaft_D, leg_closed momentum]

lemma beacon_K :
    phaseK ⊚ beacon = (phaseY ⊚ beacon ⊚ senseOp) ⊚ opD := by
  rw [beacon]
  matrigid [body_K, weight_slip.comm weight_gain, slip_dispersion]

end

/-! ### On shell -/

section
variable [Period] [BaseAPI] [JointAPI] [StationAPI] [ExtOpAPI] [CasimirAPI]

lemma beacon_high {x : Wave} (hx : SwiftC x) (hd : opD x = 0) :
    phaseHigh (beacon x) = -lamp (scalePole x) := by
  rw [← slip_zero] at hd
  have g : gain x = -scalePole x := by rw [gain]; matrigid [cap_fixed hd] using [hx]
  rw [beacon]
  matrigid [body_high, weight_slip.comm weight_gain, hd, g] using [hx]

lemma electric {x : Wave} (hx : SwiftC x) (ht : projectTT x = x) (hd : opD x = 0) :
    electricRead (phaseHigh (beacon x)) = electricSum x := by
  rw [beacon_high hx hd]
  change _ = (sumSigns ⊚ scalePole) x
  matrigid [electric_lamp, weight_TT.comm weight_scale, ht] using [hx]

lemma beacon_maxwell {z : CField Ix.F} (hz : SwiftC z) (hd : highDiff₂Op z = 0)
    (hc : constrain z = 0) :
    ∃ x : Wave, SwiftC x ∧ phaseHigh (beacon x) = z ∧ projectTT x = x ∧ opD x = 0 := by
  obtain ⟨y, hy, hs, ht, ha⟩ := lamp_maxwell hz hc hd
  have h : slip y = 0 := by
    nth_rw 1 [← ht]
    matrigid [slip_detuning.symm, ht, ha] using [hy]
  let x := -unscale y
  have hx : SwiftC x := by unfold x; charge [hy]
  have d : opD x = 0 := by
    rw [← slip_zero]; unfold x
    matrigid [weight_slip.comm weight_unscale, h] using [hy]
  refine ⟨x, hx, ?_, ?_, d⟩
  · rw [beacon_high hx d]
    unfold x
    matrigid [recover, ht, hs] using [hy, hz]
  · unfold x
    matrigid [weight_TT.comm weight_unscale, ht] using [hy]

variable [DriveAdjointAPI] [IconAPI] [GeoExterior]

lemma ker {f : PhaseField} (hf : SwiftC f) (hp : phaseProj f = f) (hk : phaseK f = 0) :
    ∃ (x : Wave) (c : CField Ix.c) (a : CField Ix.a),
      SwiftC x ∧ SwiftC c ∧ SwiftC a ∧
      projectTT x = x ∧ opD x = 0 ∧ connDiffOp a = 0 ∧
      f = beacon x + columnC c + phaseA† a := by
  obtain ⟨hd, hc⟩ := kernel_maxwell hf hp hk
  obtain ⟨x, hx, hs, ht, ha⟩ := beacon_maxwell (rigid_high.ap hf) hd hc
  have hg : SwiftC (f - beacon x) := by charge [hf, hx]
  obtain ⟨c, a, hc, hd, he, h⟩ := kernel_high_zero hg
    (by matrigid [hp, beacon_proj] using [hf, hx])
    (by matrigid [hk, beacon_K, ha] using [hf, hx])
    (by rw [map_sub, hs, sub_self])
  refine ⟨x, c, a, hx, hc, hd, ht, ha, he, ?_⟩
  rw [add_assoc, ← h, add_sub_cancel]

end

end

/-!
## Flux normalization
-/

section

open Pack Internal

attribute [local instance] makePairingAPI makeStabilizerAPI makeTensorAPI

open LiftPole.Spin Tone Pencil

/-! ### Pointwise flux metric -/

def burst (p : ESU) (x : LorAlg) :=
  tailButton principal (ESU.I₀ p) (-packAct x (col 1 (0 : Fin 4)))

def element (p : ESU) (x : Duo) :=
  pinch (spring principal (ESU.I₀ p) (emb x))

lemma element_time (p x) : element p x 0 = 0 := rfl

lemma element_space (p x i) : element p x (Fin.succ i) = burst p (beams x i) := by
  change tailButton principal _ (packAct (emb x 0) (col 1 i.succ) - packAct (emb x i.succ) _) = _
  have z (y) : packAct 0 y = 0 := by vring
  rw [emb, Fin.cases_zero, emb, Fin.cases_succ, z, zero_sub]
  rfl

lemma stars (x i) : beams (starSlots x) i = (beams x i).dual := by vring

lemma overlay [GeoExterior] (p : ESU) (x y : LorAlg) :
    algPair (burst p y) (burst p x) +
      algPair (burst p y.dual) (burst p x.dual) = -(lor x ⬝ᵥ lor y) := by
  rw [dot_lor, dotProduct, dotProduct, ← sum3_eq, ← sum3_eq]
  vring_mod [dot_I₀ p]

lemma interference (p : ESU) (x y : LorAlg) :
    algPair (hub (burst p y)) (burst p x) +
      algPair (hub (burst p y.dual)) (burst p x.dual) = 0 := by vring

lemma down (I x) :
    let c := emb (part stf x)
    (spring momentum I c).2 = (spring principal I c).1 := by
  let k := kinetic (col 1) (emb (part stf x))
  have h : (fun i => starSlot (0, k.2 i)) = fun i => ((0, k.1 i) : Slot) := by
    vring
  exact funext fun i => congrArg (couple I) (congrFun h i)

lemma down_dt (b : Two TAlg) :
    Icon.w₂ (ESU.leg 0) b = -Fin.cases 0 b.2 := by vring

lemma beams_dot (x y : Duo) :
    duet x ⬝ᵥ duet y = ∑ i, lor (beams x i) ⬝ᵥ lor (beams y i) := by
  rw [dot_duet, sum_sides, sum3_eq, sum3_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_lor, sum3_eq, sum3_eq]
  rfl

lemma w13_element (p y x) :
    w13 algPair y (element p x) =
      ∑ i, algPair (y i.succ) (burst p (beams x i)) := by
  rw [w13, sum4_eq, Fin.sum_univ_succ, element_time, algPair_comm, algPair_zero_left, zero_add]
  simp only [element_space]

section
open MeasureTheory
variable [Period] [BaseAPI]

lemma dots_integrable {x y : ESU → Frm TAlg} (hx : Cm ESU ∞ x) (hy : Cm ESU ∞ y) :
    Integrable (fun p => packA (x p) ⬝ᵥ packA (y p)) cylVol :=
  (memLp_cylVol ((packA.continuous_of_finiteDimensional.comp hx.continuous).dotProduct
    (packA.continuous_of_finiteDimensional.comp hy.continuous))).integrable le_rfl

variable {A B A' B' : COp WaveIx Ix.a} {C : WOp}
  {a b a' b' : (ESU → Duo) → ESU → Frm TAlg} {c : (ESU → Duo) → ESU → Duo}

lemma two_dag (ha : Enacts duet packA a A) (hb : Enacts duet packA b B)
    (ha' : Enacts duet packA a' A') (hb' : Enacts duet packA b' B')
    (hc : Enacts duet duet c C)
    (h : ∀ f g p, packA (a f p) ⬝ᵥ packA (b g p) + packA (a' f p) ⬝ᵥ packA (b' g p)
      = duet (f p) ⬝ᵥ duet (c g p)) :
    A† ⊚ B + A'† ⊚ B' = C := by
  refine cop_ext_pair duet duet fun g gp hg f fp hf => ?_
  have e {A B a b} (ha : Enacts duet packA a A) (hb : Enacts duet packA b B) :
      pair (cf duet f) ((A† ⊚ B) (cf duet g)) =
        ((∫ p, packA (a f p) ⬝ᵥ packA (b g p) ∂cylVol : ℝ) : ℂ) := by
    rw [ha.rigid.dag.mul_ap hb.rigid (swift_cf _ gp hg),
      ← ha.rigid.law (swift_cf _ fp hf) (hb.rigid.ap (swift_cf _ gp hg)),
      ha.cf fp hf, hb.cf gp hg,
      pair_cf _ (memLp_cylVol (ha.smooth fp hf).continuous)
        (memLp_cylVol (hb.smooth gp hg).continuous)]
  rw [MatOp.add_ap, pair_add_right, e ha hb, e ha' hb', hc.cf gp hg,
    pair_cf _ (memLp_cylVol hf.continuous) (memLp_cylVol (hc.smooth gp hg).continuous),
    ← Complex.ofReal_add,
    ← integral_add (dots_integrable (ha.smooth fp hf) (hb.smooth gp hg))
      (dots_integrable (ha'.smooth fp hf) (hb'.smooth gp hg))]
  simp only [h]

@[scoped charge_rule]
lemma en_voltage : Enacts duet packA (fun x p => element p (x p)) voltage :=
  en_pinchB.comp ((en_link _).comp en_wire)

lemma down_leg :
    dtB ⊚ link momentum ⊚ wire ⊚ patch stf = -(voltage ⊚ patch stf) := by
  physical_at x hp hx p
  rw [down_dt, down]
  rfl

end

/-! ### Averaged flux -/

section
variable [Period]

def loadCell := driveA ⊚ voltage
def primary := loadCell† ⊚ voltage
def auxiliary := loadCell† ⊚ hubA ⊚ voltage

def stream := (-Complex.I) • (body† ⊚ phaseFluxCell ⊚ body)
def currentFlux := body† ⊚ phaseY ⊚ body

variable [BaseAPI] [DriveAdjointAPI]

@[scoped charge_rule]
lemma en_load : Enacts duet packA (fun x p => driveTri (element p (x p))) loadCell :=
  en_driveA.comp en_voltage

@[scoped charge_rule]
lemma rigid_primary : Rigid primary := by unfold primary; charge

@[scoped charge_rule]
lemma rigid_auxiliary : Rigid auxiliary := by unfold auxiliary; charge

omit [Period] [BaseAPI] in
lemma load_dot (p x y) :
    packA (driveTri (element p x)) ⬝ᵥ packA y =
      bias * ∑ i, algPair (y i.succ) (burst p (beams x i)) := by
  rw [dotProduct_comm, packA, DriveAdjointAPI.dot_driveTri, w13_element]

variable [JointAPI]

lemma primary_avg [GeoExterior] :
    primary + starPair† ⊚ primary ⊚ starPair = (-bias) • (1 : WOp) := by
  have e : starPair† ⊚ primary ⊚ starPair =
      (loadCell ⊚ starPair)† ⊚ (voltage ⊚ starPair) := by rw [primary]; matrigid
  rw [e]
  refine two_dag en_load en_voltage (en_load.comp en_star) (en_voltage.comp en_star)
    ((Enacts.one _).smul _) fun x y p => ?_
  rw [load_dot, Function.comp_apply, Function.comp_apply, load_dot, ← mul_add,
    ← Finset.sum_add_distrib]
  simp only [element_space, stars, overlay, Pi.smul_apply, id_eq, map_smul,
    dotProduct_smul, beams_dot, smul_eq_mul, Finset.sum_neg_distrib, mul_neg, neg_mul]

lemma auxiliary_avg :
    auxiliary + starPair† ⊚ auxiliary ⊚ starPair = 0 := by
  have e : starPair† ⊚ auxiliary ⊚ starPair =
      (loadCell ⊚ starPair)† ⊚ ((hubA ⊚ voltage) ⊚ starPair) := by
    rw [auxiliary]; matrigid
  rw [e]
  have r := en_hubA.comp en_voltage
  refine two_dag en_load r (en_load.comp en_star) (r.comp en_star)
    (.zero _ _) fun x y p => ?_
  simp only [Function.comp_apply, load_dot, ← mul_add,
    ← Finset.sum_add_distrib, hubOne, element_space, stars, interference,
    Finset.sum_const_zero, mul_zero, Pi.zero_apply, map_zero, dotProduct_zero]

end

section
variable [Period] [BaseAPI] [JointAPI]

lemma pilot_star : pilot ⊚ phaseSpin = Complex.I • (starPair ⊚ pilot) := by
  rw [pilot]
  matrigid [rotor_star, weight_spin.comm weight_TT, weight_spin.comm weight_slow]

lemma pilot_conj {T : WOp} (h : Rigid T) :
    phaseSpin ⊚ pilot† ⊚ T ⊚ pilot ⊚ phaseSpin =
      pilot† ⊚ starPair† ⊚ T ⊚ starPair ⊚ pilot := by
  have d : phaseSpin ⊚ pilot† = (-Complex.I) • (pilot† ⊚ starPair†) := by
    matcalc [weight_spin.dag] subtracting [congrArg MatOp.dag pilot_star]
  matrigid [d, pilot_star] using [h]

lemma pilot_square :
    pilot† ⊚ pilot = (2 : ℝ) • (slowRate ⊚ projectTT ⊚ slowRate) := by
  rw [pilot]
  matrigid [rotor_isometry, weight_slow.dag, dag_projectTT, projectTT_sq]

variable [IconAPI]

@[scoped charge_rule]
lemma rigid_stream : Rigid stream := by unfold stream; charge

@[scoped charge_rule]
lemma rigid_current : Rigid currentFlux := by unfold currentFlux; charge

lemma current_eq : currentFlux = stream + stream† := by
  rw [currentFlux, phaseY, stream]; matrigid

variable [DriveAdjointAPI] [CasimirAPI]

lemma stream_tap :
    stream = (-Complex.I) • ((loadCell ⊚ pilot)† ⊚ shaft) := by
  have p : patch stf ⊚ pilot = pilot := by rw [pilot]; matrigid [rotor_stf]
  have v : dtB ⊚ leg momentum = -(voltage ⊚ pilot) := by
    rw [leg, pot]; nth_rw 1 [← p]
    matrigid [down_leg, p]
  have d : dtA† ⊚ driveB† ⊚ phaseB ⊚ body = loadCell ⊚ pilot := by
    rw [loadCell]
    matrigid [drive_dag, dt_adj, body_B, v]
  rw [stream, flux_eq]
  matrigid [congrArg MatOp.dag d, body_A]

lemma stream_eq :
    stream =
      Complex.I • (pilot† ⊚ auxiliary ⊚ pilot ⊚ clutch) -
      (pilot† ⊚ primary ⊚ pilot ⊚ rate ⊚ clutch) := by
  rw [stream_tap, shaft, primary, auxiliary]
  matrigid [tap_voltage]

def streamTarget :=
  bias • (((2 : ℝ) • (slowRate ⊚ projectTT ⊚ slowRate)) ⊚ rate ⊚ clutch)

omit [IconAPI] [DriveAdjointAPI] [CasimirAPI] in
@[scoped charge_rule]
lemma rigid_target : Rigid streamTarget := by unfold streamTarget; charge

omit [Period] [BaseAPI] [IconAPI] [DriveAdjointAPI] [CasimirAPI] in
lemma target_dag : streamTarget† = streamTarget := by
  unfold streamTarget
  apply Weighting.dag
  charge

lemma stream_avg [GeoExterior] :
    stream + phaseSpin ⊚ stream ⊚ phaseSpin = streamTarget := by
  have m : starPair† ⊚ primary ⊚ starPair = (-bias) • (1 : WOp) - primary :=
    eq_sub_of_add_eq' primary_avg
  have n : starPair† ⊚ auxiliary ⊚ starPair = -auxiliary :=
    eq_neg_of_add_eq_zero_right auxiliary_avg
  rw [stream_eq, streamTarget, ← pilot_square]
  matrigid [weight_clutch.comm weight_spin, weight_rate.comm weight_spin,
    pilot_conj rigid_primary, pilot_conj rigid_auxiliary, m, n]
end

/-! ### Block preservation -/

lemma spin_in_band (a b : Sector) (ha : a.gap) (hb : b.gap) (e : a.freq = b.freq)
    (h : a.m ≤ b.m + 2) (k : b.m ≤ a.m + 2) :
    a.spin = b.spin := by
  have hn : (a.n : ℝ) = b.n := by rw [← a.freq_abs, e, b.freq_abs]
  have s : a.signum = b.signum :=
    mul_right_cancel₀ b.n_pos.ne' ((congrArg (a.signum * ·) hn.symm).trans e)
  norm_cast at hn
  rw [Sector.spin, Sector.spin, s]
  congr 1
  unfold Sector.hand
  have := a.n_doubled
  have := b.n_doubled
  unfold Sector.gap at ha hb
  split <;> split <;> first | rfl | omega

section
variable [JointAPI]

lemma proj_band (a : Sector) {q p} (h : a.proj.get q p ≠ 0) :
    S3.deg q.1.2 = a.m ∧ S3.deg p.1.2 = a.m := by
  obtain ⟨-, -, e, k, -, hk⟩ := cjoint_support _ h
  simp only [Prod.mk.injEq] at hk
  split at hk
  · rename_i h
    exact ⟨e.trans h.2.2.1, h.2.2.1⟩
  · exact (hk rfl).elim

lemma block_band {T : WOp} {n} (h : Band T n) {a b : Sector}
    (hne : a.proj ⊚ T ⊚ b.proj ≠ 0) :
    a.m ≤ b.m + n ∧ b.m ≤ a.m + n := by
  rw [Ne, MatOp.ext_iff] at hne
  push Not at hne
  obtain ⟨_, _, hne⟩ := hne
  rw [MatOp.zero_get] at hne
  obtain ⟨_, ha, h₁⟩ := get_mul_ne hne
  obtain ⟨_, ht, hb⟩ := get_mul_ne h₁
  rw [← (proj_band a ha).2, ← (proj_band b hb).1]
  exact (h ht).2

lemma commutes_spin [Period] [BaseAPI] {T : WOp}
    (h : Rigid T) (width : Band T 2)
    (lt : projectTT ⊚ T = T) (rt : T ⊚ projectTT = T)
    (r : rate ⊚ T = T ⊚ rate) :
    phaseSpin ⊚ T = T ⊚ phaseSpin := by
  refine left_test fun a => right_test fun b => ?_
  let X := a.proj ⊚ T ⊚ b.proj
  suffices s : a.spin • X = b.spin • X by
    unfold X at s
    matrigid [weight_spin.left a, weight_spin.right b] subtracting [s] using [h]
  by_cases z : X = 0
  · rw [z, smul_zero, smul_zero]
  have ha : a.gap := by
    by_contra ha
    apply z
    unfold X
    rw [← lt]
    have t := weight_TT.left a
    rw [ite_eq_right ha] at t
    matrigid [t] using [h]
  have hb : b.gap := by
    by_contra hb
    apply z
    unfold X
    rw [← rt]
    have t := weight_TT.right b
    rw [ite_eq_right hb] at t
    matrigid [t] using [h]
  have f : (a.freq - b.freq) • X = 0 := by
    unfold X
    matrigid [weight_rate.left a, weight_rate.right b] subtracting
      [congrArg (fun U => a.proj ⊚ U ⊚ b.proj) r] using [h]
  have e := sub_eq_zero.mp ((smul_eq_zero.mp f).resolve_right z)
  obtain ⟨u, v⟩ := block_band width z
  rw [spin_in_band a b ha hb e u v]

end

section
variable [Period] [JointAPI] [BaseAPI] [IconAPI]
variable [StationAPI] [ExtOpAPI] [DriveAdjointAPI] [CasimirAPI] [GeoExterior]

lemma current_spin : phaseSpin ⊚ currentFlux = currentFlux ⊚ phaseSpin := by
  have k : Band currentFlux 2 := band_body.dag.mul (band_Y.mul band_body)
  refine commutes_spin rigid_current k ?_ ?_ ?_
  · have t : projectTT ⊚ body† = body† := by
      simpa only [MatOp.dag_mul, dag_projectTT] using congrArg MatOp.dag body_tt
    rw [currentFlux]; matrigid [t]
  · rw [currentFlux]; matrigid [body_tt]
  · have s : slip ⊚ currentFlux = currentFlux ⊚ slip := by
      have d : body† ⊚ phaseK = (slip ⊚ body†) ⊚ phaseY := by
        simpa only [MatOp.dag_mul, K_dag, Y_dag, weight_slip.dag] using
          congrArg MatOp.dag body_K
      rw [currentFlux]
      matrigid [d.symm, body_K]
    have t : tempo ⊚ currentFlux = currentFlux ⊚ tempo := by rw [tempo]; matcalc [k.time]
    rw [slip] at s
    matcalc [t] subtracting [s.symm]

lemma current_formula : currentFlux = streamTarget := by
  have d : stream† + (phaseSpin ⊚ stream†) ⊚ phaseSpin = streamTarget := by
    simpa only [MatOp.dag_add, MatOp.dag_mul, weight_spin.dag, target_dag] using
      congrArg MatOp.dag stream_avg
  have e : currentFlux + phaseSpin ⊚ currentFlux ⊚ phaseSpin = streamTarget + streamTarget := by
    rw [current_eq]; matrigid subtracting [stream_avg, d]
  matrigid [current_spin, spin_sq] subtracting [congrArg ((1 / 2 : ℝ) • ·) e]
end

/-! ### Scaling -/

lemma sector_normalization (b : Sector) :
    2 * bias * b.factor ^ 2 = b.signum * b.freq * (b.freq ^ 2 - 1) := by
  have e : b.signum * b.freq = b.n := by
    rw [Sector.freq, ← mul_assoc, ← sq, b.sign_sq, one_mul]
  rw [e, b.freq_sq, b.factor_sq, bias]
  field_simp [electricScale_pos.ne']

section
variable [Period] [JointAPI]

lemma scaled :
    gain ⊚ streamTarget ⊚ gain =
      senseOp ⊚ poleCut ⊚ poleCut ⊚ projectTT := by
  rw [streamTarget]
  weights
  intro b
  split
  · rename_i h
    have d : b.freq ^ 2 - 1 ≠ 0 := by linarith only [b.rate_gap h]
    field_simp [b.freq_ne, d]
    linear_combination b.cap ^ 2 * sector_normalization b
  · ring

variable [BaseAPI] [IconAPI] [StationAPI] [ExtOpAPI] [DriveAdjointAPI] [CasimirAPI] [GeoExterior]

lemma flux :
    (phaseY ⊚ beacon ⊚ senseOp)† ⊚ beacon =
      poleCut ⊚ poleCut ⊚ projectTT := by
  have k := current_formula
  rw [currentFlux] at k
  rw [beacon]
  matrigid [weight_sign.dag, weight_gain.dag, Y_dag, k, scaled, sense_sq]
end

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.LiftPole
