module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.PoseKeel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.PoseRays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Image
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Loads on the pose

Reflecting proof (ADS hstable). Common parameters/poses, Ward reductions
and log-rank projection for the four pose sectors.

* Mass, shadow and drift rules. `tick` is square root of the large
  log. The majority weight has a positive limit, the minority weight
  has a positive limit after multiplying by tick squared.
* `berth`: ready primary for global Ward tests.
* `Deck`: tag one of the four sectors. Reading conventions (deck
  variations are pins):
  * `fore`: ket variation; `rear`: for the bra (antilinear);
  * `bell` pairing = signature;
  * `chord d` pairing = `H 0` coupling **divided by plank**;
  * `speak`: global-generator row of chord versus a variation
    is a derivative of the potential energy, on dyads.
    `Solo.speak`: single-ruling version for the variation;
  * `Solo.cross`: test one ruling against another, pure pair potential;
  * `Cue`: synchronized translation (one per deck except vertical
    tilts). `Cue.rank`: the log addition in the Hessian is the
    corresponding signed rank-one contribution. Proof by decomposing
    the three spatial terms in circular components (`Bolt`), hence
    projecting (`Bolt.inaudible`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

section
namespace ZoomCalc
open Ultra

variable [Zoom] {a : K} {z : KC} {r : ℝ} {b : Budget}

theorem Limited.keelBound (ha : Limited a) : a ≲ₖ 1 :=
  have ⟨_,h⟩ := ha.bound
  kbound_one_iff.mpr ⟨_, h.le⟩

theorem Shadows.keelBound (ha : Shadows a r) : a ≲ₖ 1 :=
  ha.limited.keelBound

theorem Shadows.keelUnit (ha : Shadows a r) (hr : r ≠ 0) : a ≐ₖ 1 := by
  have h := (ha.inv hr).keelBound
  exact ⟨ha.keelBound, by kgrow [h, ha.ne_zero hr]⟩

theorem Shadows.keelStable (ha : Shadows a r) (hr : r ≠ 0) : a ≐ₖ[b] 1 :=
  (ha.keelUnit hr).mono (Budget.base_le _)

theorem KStrict.keelVanish (h : a ≺ₖ[b] 1) : Shadows a 0 :=
  shadows_zero_iff.mpr (kstrict_one_iff.mp (h.mono (Budget.base_le _)))

theorem KStrict.keelVanishC (h : z.abs ≺ₖ[b] 1) : Shadows z 0 :=
  shadows_norm_zero_iff.mp h.keelVanish

variable {A R : Type} [AddCommGroup A] [AddCommGroup R] [TopologicalSpace R]
  [IsTopologicalAddGroup R] [Reps A R] [ShadowReps A R] [RepsGroup A R]
  {x y : A} {s : R}

omit [Zoom]

theorem Shadows.keelSub (hy : Shadows y s) (h : Shadows (x-y) 0) : Shadows x s := by
  simpa using h.add hy

theorem Shadows.keelPrice [Prices A] [ShadowPrice A R] (hy : Shadows y s)
    {p} (h : Price p (x-y)) (hp : 0 < p) : Shadows x s :=
  hy.keelSub (h.high hp).shadows

end ZoomCalc
end

namespace Wave.WStable
open ZoomCalc Pack Mem WGeo Fan Ward
open scoped ComplexConjugate
open WGeo.Pose (major minor)
open scoped Skiff.Gen

namespace Skiff
open scoped ZoomCalc.FPrice ZoomCalc.KRing

variable [Request] [Design] [Book] [Block] [Loom] [Through] [WGeo.Prime] [Rotor]
  [Preset] [UniformPair]

class MastKit : Prop where
  [toJetKit : JetKit]
  [toQuadTheory : QuadTheory]
  [toPoseTheory : PoseTheory]
  [toPrimeLaws : PrimeLaws]
  [toPrimeOK : PrimeOK]
  [toPresetOK : PresetOK]
  [toFanTheory : FanTheory]
  [toTheory : Pale.Theory]
  [toSpeed : Pale.Speed]
  [toImage : Pale.Image]
  [toSmallBook : SmallBook]

theorem MastKit.provider
    [JetKit] [QuadTheory] [PoseTheory] [PrimeLaws] [PrimeOK] [PresetOK]
    [FanTheory] [Pale.Theory] [Pale.Speed] [Pale.Image] [SmallBook] : MastKit := .mk
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Skiff.MastKit.provider

open MastKit in
attribute [scoped instance]
  toJetKit toQuadTheory toPoseTheory toPrimeLaws toPrimeOK toPresetOK
  toFanTheory toTheory toSpeed toImage toSmallBook

-- Most lemmas below work with the same ambient toolkit (internal).

set_option linter.unusedSectionVars false
variable [MastKit]

/-! ## Parameters, timings, log scales -/

open WGeo.Pose (logPlume)
open WGeo.Prime (pose stem)

def tick := K.sqrt logPlume

lemma range : 0.999 ≤ pitch ∧ pitch ≤ 1 := Dome.range
lemma slack : 0.9 < pitch := lt_of_lt_of_le (by norm_num) range.1

def load (i : Chamber) : K := K.real (book.m i)

@[scoped fprice] lemma load_cost (i) : ExactPrice 0 (load i) :=
  (Shadows.real _).exactPrice (book_good.m_pos i).ne'

lemma load_pos (i) : 0 < load i := (Shadows.real _).pos (book_good.m_pos i)

lemma log_pos : 0 < logPlume := by
  rw [PoseTheory.logPlume_eq]
  exact mul_pos ((Shadows.real _).pos pitch_pos) K.logSize_pos

@[scoped fprice] lemma log_cost : ExactPrice 0 logPlume := by
  rw [PoseTheory.logPlume_eq]
  simpa only [add_zero] using
    ((Shadows.real _).exactPrice pitch_pos.ne').mul ExactPrice.logSize

lemma log_large : 1 ≺ₖ[haze] logPlume := by
  rw [PoseTheory.logPlume_eq]
  change 1 ≺ₖ[haze] K.real pitch * K.logSize
  kgrow [pitch_pos, haze_logSize]

lemma tick_sq : tick ^ 2 = logPlume := K.sq_sqrt log_pos.le
lemma tick_pos : 0 < tick := K.sqrt_pos.mpr log_pos

@[scoped fprice] lemma tick_cost : ExactPrice 0 tick := by
  unfold tick
  zprice [log_cost, log_pos]

lemma tick_loud : 1 ≺ₖ[haze] tick := by kgrow [tick_sq, log_large]

lemma log_inverse : logPlume⁻¹ ≺ₖ[haze] 1 := by kgrow [log_large]
lemma tick_inverse : tick⁻¹ ≺ₖ[haze] 1 := by kgrow [tick_loud]

lemma time_shadow (i) : Shadows (pose.T i) (book.T i) := by
  have h : Shadows Pose.haze 0 := shadows_zero_iff.mpr (fun r hr => by
    rw [abs_of_pos PoseTheory.haze_pos]
    exact PoseTheory.haze_small r hr)
  exact (.keelSub (.real _) (h.of_abs_le (PrimeLaws.valid.time i)))

@[scoped fprice] lemma time_cost (i) : ExactPrice 0 (pose.T i) :=
  (time_shadow i).exactPrice (book_good.T_ne i)

lemma gap_cost {i j} (h : i ≠ j) : ExactPrice 0 (pose.T i - pose.T j) :=
  PoseTheory.T_apart PrimeLaws.valid h

lemma slip_shadow : Shadows Mem.slip 0 := by
  have h : 1 ≺ₖ Mem.slip⁻¹ := by kgrow [show KHuge _ from Mem.slip_large]
  exact (show Mem.slip ≺ₖ 1 by kgrow [h]).keelVanish

lemma slip_unit : Mem.slip ≐ₖ[haze] 1 := by
  kgrow [slip_shadow.keelBound, Mem.slip_pos, haze_slip_inv]

lemma factor_shadow : Shadows (K.real book.factor) book.factor := .real _

lemma R_shadow (i) : Shadows (Pose.R i) (book.R i) := .real _

lemma load_shadow (i) : Shadows (load i) (book.m i) := .real _

lemma fp_pos (i) : 0 < book.fp i :=
  div_pos (pow_pos (book_good.ip_pos i) _) (book_good.R_pos i)

/-! ## Mass and ruling shadows -/

def arm (i : Side) : ℝ := if i.2 then -book.R i.1 else book.R i.1
def rate (i : Side) : ℝ := if i.2 then 0 else book.fp i.1
def weight (i : Side) : ℝ := if i.2 then 0 else Dome.mass i.1

lemma arm_ne (i) : arm i ≠ 0 := by
  unfold arm
  split
  · exact neg_ne_zero.mpr (book_good.R_pos i.1).ne'
  · exact (book_good.R_pos i.1).ne'

lemma beta_shadow (i) : Shadows (Pose.beta i) (arm i) := by
  unfold Pose.beta arm
  split
  · exact (R_shadow _).neg
  · exact R_shadow _

lemma radius_eq (i) : radius i = Pose.R i.1 := by
  unfold radius Pose.beta
  split <;> simp only [abs_neg, abs_of_pos ((R_shadow _).pos (book_good.R_pos _))]

lemma radius_shadow (i) : Shadows (radius i) (book.R i.1) :=
  radius_eq i ▸ R_shadow _

lemma f0_zero (i) : f0 i 0 = Pose.f i := by
  rw [f0, Pose.f, g, plank, freq, add_zero]; ring

lemma g_zero (i) : g i 0 = Pose.beta i * Pose.f i := by
  rw [← f0_zero, f0, mul_inv_cancel_left₀ (beta_cost i).ne_zero]

lemma f_shadow (i) : Shadows (Pose.f i) (rate i) := by
  refine .keelPrice ?_ (PoseTheory.f_err i) (mul_pos (by norm_num) pitch_pos)
  unfold Pose.aim rate
  split
  · simpa using (slip_shadow.pow 2).mul (Shadows.real (book.fm i.1))
  · exact .real _

@[scoped fprice] lemma f_cost (i) : ExactPrice 0 (Pose.f i) := PoseTheory.f_price _

lemma faint {x : K} (h : High 0 x) : x ≺ₖ[haze] 1 := by
  rw [high_iff_kstrict, mon_zero] at h
  exact h.mono haze_le_thin

lemma f_unit (i) : Pose.f i ≐ₖ[haze] 1 := by
  have h : Pose.aim i ≐ₖ[haze] 1 := by
    unfold Pose.aim
    split
    · kgrow [book_good.fm_pos i.1, slip_unit]
    · kgrow [fp_pos i.1]
  have g := faint ((PoseTheory.f_err i).high (mul_pos (by norm_num) pitch_pos))
  kgrow [h,g]

lemma scale_major (i) : Shadows (scale (major i) 0) (book.ip i) := by
  rw [scale, f0_zero]
  have h := ((radius_shadow (major i)).mul (f_shadow (major i))).sqrt
  revert h
  change Shadows _ √(book.R i * book.fp i) → _
  rw [Plan.fp, mul_div_cancel₀ _ (book_good.R_pos i).ne', Real.sqrt_sq (book_good.ip_pos i).le]
  exact id

lemma scale_unit (i) : scale i 0 ≐ₖ[haze] 1 := by
  rw [scale, f0_zero]
  kgrow [(radius_shadow i).keelUnit (book_good.R_pos _).ne',
    f_unit i, radius_pos i, PoseTheory.f_pos i]

lemma g_shadow (i) : Shadows (g i 0) (arm i * rate i) := by
  rw [g_zero]; exact (beta_shadow i).mul (f_shadow i)

lemma mass_pos (i) : 0 < Pale.mass i := PoseTheory.energy_pos PrimeLaws.valid _

@[scoped fprice] lemma mass_cost (i) : ExactPrice 0 (Pale.mass i) :=
  PoseTheory.energy_price PrimeLaws.valid _

lemma total_mass (i) :
    Pale.mass (major i) + Pale.mass (minor i) = K.real (Dome.mass i) :=
  PoseTheory.energy_total _ _

def buoy (i) := Dome.mass i * (book.lock i / (2 * book.m i))

lemma buoy_pos (i) : 0 < buoy i :=
  mul_pos (Dome.mass_pos i)
    (div_pos (book_good.lock_pos _) (mul_pos (by norm_num) (book_good.m_pos i)))

lemma buoy_shadow (i) :
    Shadows (logPlume * Pale.mass (minor i)) (buoy i) := by
  have : Pale.mass (minor i) = K.real (Dome.mass i) * (pose.b i / logPlume) := rfl
  rw [this, mul_left_comm, mul_div_cancel₀ _ log_pos.ne']
  exact (.mul (.real _) (PrimeOK.b i))

lemma minor_unit (i) : Pale.mass (minor i) ≐ₖ logPlume⁻¹ := by
  kgrow [(buoy_shadow i).keelUnit (buoy_pos i).ne']

lemma minor_price (i) : Pale.mass (minor i) ≺ₖ[haze] 1 := by
  kgrow [minor_unit i, log_inverse]

lemma minor_shadow (i) : Shadows (Pale.mass (minor i)) 0 := (minor_price i).keelVanish

lemma buoy_root (i) :
    Shadows (tick * K.sqrt (Pale.mass (minor i))) √(buoy i) := by
  rw [tick, ← K.sqrt_mul log_pos.le]
  exact (buoy_shadow i).sqrt

lemma major_shadow (i) : Shadows (Pale.mass (major i)) (Dome.mass i) := by
  rw [eq_sub_of_add_eq (total_mass i)]
  simpa using (Shadows.real _).sub (minor_shadow i)

lemma major_unit (i) : Pale.mass (major i) ≐ₖ 1 :=
  (major_shadow i).keelUnit (Dome.mass_pos i).ne'

lemma mass_shadow (i) : Shadows (Pale.mass i) (weight i) := by
  rcases i with ⟨i,_|_⟩
  · exact major_shadow i
  · exact minor_shadow i

lemma weight_nonneg (i) : 0 ≤ weight i := by
  unfold weight
  split
  · exact le_rfl
  · exact (Dome.mass_pos _).le

/-- Profile-speed specification. -/
def Drifting (w : Side → K) : Prop :=
  ∀ i, w i - Pale.drift i / Pose.beta i ≲ₖ[haze] Pale.mass (Pale.other i)

namespace Drifting
variable {w : Side → K}

lemma major_step (h : Drifting w) (i) :
    Shadows (w (major i)) (book.factor * book.wind i) := by
  have e := (Pale.Speed.major i).div (beta_shadow (major i)) (arm_ne _)
  rw [show arm (major i) = book.R i from rfl, mul_right_comm,
    mul_div_cancel_right₀ _ (book_good.R_pos _).ne'] at e
  apply e.keelSub
  exact ((h (major i)).trans_strict (minor_price i)).keelVanish

lemma minor_step (h : Drifting w) (i) :
    Shadows (w (minor i) / logPlume) (-(Dome.mass i / book.R i)) := by
  have e := (Pale.Speed.minor i).div (beta_shadow (minor i)) (arm_ne _)
  rw [div_right_comm, show arm (minor i) = - book.R i from rfl, div_neg] at e
  apply e.keelSub
  rw [← sub_div]
  apply KStrict.keelVanish (b := haze)
  have q := h (minor i)
  rw [show Pale.other (minor i) = major i from rfl] at q
  kgrow [q, major_unit i, log_large]

lemma cost (h : Drifting w) (i) : Price 0 (w i) := by
  rcases i with ⟨i,_|_⟩
  · exact (h.major_step i).price
  · have hm := (h.minor_step i).price.mul log_cost.price
    rwa [div_mul_cancel₀ _ log_pos.ne', add_zero] at hm

end Drifting

/-! ## Norm and profile of the actual primary -/

/-- Actual packet gain has the nominal magnitude up to plume errors. -/
lemma gain_delta (i) : Price pitch (gain i - K.sqrt (Pale.mass i / Pose.f i)) := by
  rw [gain, div_eq_inv_mul]
  exact Pale.Image.length i

lemma root_f_cost (i) : ExactPrice 0 (K.sqrt (Pose.f i)) := by
  zprice [f_cost i, PoseTheory.f_pos i]
lemma root_mass_cost (i) : ExactPrice 0 (K.sqrt (Pale.mass i)) := by
  zprice [mass_cost i, mass_pos i]

attribute [scoped fprice] root_f_cost root_mass_cost

lemma gain_root (i) :
    Price pitch (gain i * K.sqrt (Pose.f i) - K.sqrt (Pale.mass i)) := by
  have h := (gain_delta i).mul (root_f_cost i).price
  rwa [sub_mul, ← K.sqrt_mul (div_pos (mass_pos i) (PoseTheory.f_pos i)).le,
    div_mul_cancel₀ _ (PoseTheory.f_pos i).ne',
    add_zero] at h

lemma gain_square (i) :
    Price pitch (gain i ^ 2 * Pose.f i - Pale.mass i) := by
  rw [← K.sq_sqrt (PoseTheory.f_pos i).le, ← mul_pow, ← K.sq_sqrt (mass_pos i).le]
  fprice +diff [gain_root i]

def strength (i : Side) := Real.sqrt (weight i / rate i)

lemma weak_gain (i) : gain (minor i) ≺ₖ[haze] 1 := by
  let j := minor i
  have h : K.sqrt (Pale.mass j / Pose.f j) ≺ₖ[haze] 1 := by
    unfold j
    kgrow [minor_price i, f_unit (minor i)]
  have g := faint ((gain_delta j).high pitch_pos)
  simpa only [sub_add_cancel] using g.add h

lemma gain_shadow (i) : Shadows (gain i) (strength i) := by
  rcases i with ⟨i,_|_⟩
  · exact ((major_shadow i).div (f_shadow (major i)) (fp_pos i).ne').sqrt.keelPrice
      (gain_delta (major i)) pitch_pos
  · simpa [strength, weight, minor] using (weak_gain i).keelVanish

lemma strength_ident (i) : strength i ^ 2 * rate i = weight i := by
  rcases i with ⟨i,_|_⟩
  · change Real.sqrt (Dome.mass i / book.fp i) ^ 2 * book.fp i = Dome.mass i
    rw [Real.sq_sqrt (div_pos (Dome.mass_pos i) (fp_pos i)).le, div_mul_cancel₀ _ (fp_pos i).ne']
  · exact mul_zero _

lemma seed_even (i) : Price pitch (Pale.seed i ∘ yflip - Pale.seed i) := by
  let x := Pale.seed i - UniformPair.u i
  have h : Price pitch x := Pale.Image.close i
  intro y
  have e : UniformPair.u i (yflip y) = UniformPair.u i y :=
    UniformPair.radial i (by rw [pairZ_y, pairZ_y, flip_0, flip_1, neg_mul_neg])
  refine paint _ ?_ ((h (yflip y)).sub (h y))
  unfold x
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Function.comp_apply, e]
  abel

lemma stock_even (i) : Price pitch (stock i ∘ yflip - stock i) := by
  change Price pitch (gain i • (Pale.seed i ∘ yflip) - gain i • Pale.seed i)
  rw [← smul_sub]
  fprice [seed_even i]

lemma canvas_parity (i) : Price pitch (canvas i ∘ yflip - canvas i) :=
  canvas_even i (stock_even i)

lemma spar_parity (i) {d : Gen} (hd : d.Vertical) :
    Price pitch (spar i d ∘ yflip + spar i d) :=
  spar_odd i hd (stock_even i)

/-! ## Total mass; potential -/

lemma posed : Posed pose (compensator stem.X) stem 0 := by
  have h := PresetOK.posed PrimeLaws.valid PrimeOK.raw
  rwa [PrimeOK.cell, PrimeOK.knobs] at h

lemma energy_exact (i) : waveMass (X i) = Pale.mass i := posed.energy i

lemma label_inj : Function.Injective poseLabel := by
  intro i j he
  apply PoseTheory.clr_injective
  by_contra hn
  have h := congrFun he (Pose.clr i)
  rw [poseLabel, poseLabel, Stem.car, Stem.car, Pi.single_eq_same,
    Pi.single_eq_of_ne hn] at h
  exact one_ne_zero h

lemma label_int (i) : CartInt (poseLabel i) := by
  rw [poseLabel, Stem.car, cartInt_pi]
  intro j
  by_cases h : j = Pose.clr i
  · rw [h, Pi.single_eq_same]; exact CartInt.one
  rw [Pi.single_eq_of_ne h]
  exact CartInt.zero

lemma sparse {f : Word → K} (h : ∀ w, stem.X w = 0 → f w = 0) :
    integralZ gridZ f = ∑ i, f (poseLabel i) := by
  classical
  have e : f = fun w => ∑ i, if w = poseLabel i then f w else 0 := by
    ext w
    by_cases hz : stem.X w = 0
    · simp [h w hz]
    obtain ⟨i,he⟩ := PrimeLaws.carrier w hz
    rw [show w = poseLabel i from he]
    simp [label_inj.eq_iff]
  nth_rw 1 [e]
  rw [integralZ_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [IntegrationTheory.gridZ_eq_single (label_int i), ite_eq_left rfl]
  intro y _ h
  exact ite_eq_right h

theorem field_energy (i) : field 1 (X i) (X i) = Pale.mass i := by
  apply KC.ext
  · rw [KC.ofK_re]; exact energy_exact i
  have h := congrArg KC.im (conj_field 1 (X i) (X i))
  rw [star_one, KC.conj_im] at h
  rw [KC.ofK_im]
  exact neg_eq_self.mp h

lemma ruling_sum {A : Type} [AddCommMonoid A] (f : Side → A) :
    ∑ i, f i = ∑ i, (f (major i) + f (minor i)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, major, minor]
  exact Finset.sum_congr rfl fun _ _ => add_comm ..

theorem total : stem.σ = K.real (book.factor * book.total) := by
  calc
    _ = ∑ i, Pale.mass i := by
      rw [Bud.σ, budMass, sparse]
      · apply Finset.sum_congr rfl
        intro i _
        have h : satDeg (poseLabel i) = 0 := satDeg_eq_zero.mpr
          (Pi.single_eq_of_ne (PoseTheory.clr_ne_zero i).symm _)
        rw [h, pow_zero, one_mul]; exact energy_exact i
      · intro w hw
        rw [hw, waveMass, kip2_zero_left, KC.zero_re, mul_zero]
    _ = _ := by
      rw [ruling_sum, Pattern.total, Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => total_mass i

def sill : K := pot 0 (KS2.longitude 0 0)

lemma base (n) : pot 0 n = stem.pot n := by simp [pot]

lemma sill_shadow :
    Shadows sill (-book.factor * (book.level + book.total * (Real.log 2 - 1))) := by
  rw [sill, base]; exact PrimeOK.pot

@[scoped fprice] lemma sill_cost : Price 0 sill := sill_shadow.price

@[scoped fprice] lemma total_cost : Price 0 stem.σ := by
  rw [total]; exact (Shadows.real _).price

lemma hullTube {i k b x} (hx : Fan.Fit 0 i k b x) :
    Tube pitch (row i k) x := by simpa only [add_zero] using hx.tube

lemma bandRow (i) {k} (hk : GoodK k) : RowGood pitch (row i k) :=
  (fan_tuned i hk).row

lemma nice {i k b x} (hk : GoodK k) (hx : Fan.Fit 0 i k b x) : RadNice x :=
  ⟨_, (hullTube hx).rad (bandRow i hk)⟩

lemma Xnice (i) : RadNice (X i) := nice .zero (FanTheory.fit_X i)
lemma Xsoft (i) : SoftZ (X i) := (FanTheory.fit_X i).ess.1
lemma motion_nice (i d) : RadNice (motion i d) :=
  nice (step_ok d) (motion_fit i d)

def berth : Harbor Side where
  X := X
  V L n := (pot L n : KC)
  σ := stem.σ
  s := speed
  nice := Xnice
  affine := by intros; simp [pot]
  real := by ext n <;> simp
  eqn := FanTheory.equilibrium

lemma smooth : RegularZ pitch (berth.V 0) Set.univ := by
  have h : berth.V 0 = fun n => (stem.pot n : KC) := by
    funext n; exact congrArg _ (base n)
  rw [h]
  exact PrimeLaws.pot.reg.ofK

lemma softField {f : KS2 → KC} (hf : RegularZ pitch f Set.univ)
    (i) : SoftZ (mADens f (X i)) :=
  (MomentTheory.dens_laws.act_tube (bandRow i .zero) hf (hullTube (FanTheory.fit_X i))).ess.1

/-! ## Row algebra -/

/-- Decks of the four poses; respectively horizontal fundamental,
horizontal first harmonic, vertical fundamental, vertical first harmonic. -/
inductive Deck where
  | still | reach | list | shear

namespace Deck

def k : Deck → K
  | still | list => 0
  | reach | shear => 1

def b : Deck → Bool
  | still | reach => true
  | list | shear => false

lemma ok (d : Deck) : GoodK d.k := by
  cases d <;> first | exact GoodK.zero | exact GoodK.one

def fore (d : Deck) : pins.V → Side → Rad := emit d.k d.b
def rear (d : Deck) : pins.V → Side → Rad := echo d.k d.b
def play (d : Deck) : pins.V → pins.V := H 0 d.k d.b

lemma good (d : Deck) {L} (h : Price 0 L) : (band L cursor d.k d.b).Good :=
  FanTheory.good h Dome.cursor_price' d.ok d.b

lemma herm (d : Deck) : Herm d.play := (d.good Price.zero).herm

end Deck

lemma bellHerm : Herm J := (Deck.still.good Price.zero).J

inductive Tap where
  | sig
  | strike (d : Deck)

namespace Tap

def op : Tap → (pins.V → pins.V)
  | sig => J
  | strike d => d.play

def tune : Tap → K
  | sig => 1
  | strike _ => plank⁻¹

lemma herm : ∀ t : Tap, Herm t.op
  | sig => bellHerm
  | strike d => d.herm

def tone (t : Tap) (v w : pins.V) : KC :=
  ↑t.tune * v.ip (t.op w)

end Tap

scoped notation "bell" => Tap.sig.tone
scoped notation:max "chord " d:arg => Tap.tone (Tap.strike d)

lemma bell_def (v w) : bell v w = v.ip (J w) := by
  simp [Tap.tone, Tap.op, Tap.tune]

lemma chord_def (d v w) : chord d v w = (plank:KC)⁻¹ * v.ip (d.play w) := by
  simp [Tap.tone, Tap.op, Tap.tune]

lemma chord_raw (d v w) : v.ip (d.play w) = ↑plank * chord d v w := by
  rw [chord_def, mul_inv_cancel_left₀ plank_cost.ofK.ne_zero]

namespace Tap

open Pins.V
variable (t : Tap) (x y z : pins.V)

theorem flip : conj (t.tone x y) = t.tone y x := by
  rw [tone, map_mul, KC.conj_ofK, t.herm.conj_ip]; rfl

theorem zeroL : t.tone 0 y = 0 := by rw [tone, zero_ip, mul_zero]

theorem zeroR : t.tone x 0 = 0 := by rw [← flip, zeroL, map_zero]

theorem addL : t.tone (x+y) z = t.tone x z + t.tone y z := by
  simp only [tone, add_ip, mul_add]
theorem addR : t.tone x (y+z) = t.tone x y + t.tone x z := by
  rw [← flip, addL, map_add, flip, flip]

theorem negL : t.tone (-x) y = -t.tone x y := by simp only [tone, neg_ip, mul_neg]
theorem negR : t.tone x (-y) = -t.tone x y := by rw [← flip, negL, map_neg, flip]
theorem subL : t.tone (x-y) z = t.tone x z - t.tone y z := by
  simp only [sub_eq_add_neg, addL, negL]
theorem subR : t.tone x (y-z) = t.tone x y - t.tone x z := by
  simp only [sub_eq_add_neg, addR, negR]

theorem sL (c : KC) : t.tone (c • x) y = conj c * t.tone x y := by
  rw [tone, smul_ip, mul_left_comm]; rfl
theorem sR (c : KC) : t.tone x (c • y) = c * t.tone x y := by
  rw [← flip, sL, map_mul, flip, starRingEnd_self_apply]
theorem kL (c : K) : t.tone (c • x) y = ↑c * t.tone x y := by
  rw [tone, ksmul_ip, mul_left_comm]; rfl
theorem kR (c : K) : t.tone x (c • y) = ↑c * t.tone x y := by
  rw [← flip, kL, map_mul, flip, KC.conj_ofK]

variable {ι : Type} (s : Finset ι) (v : ι → pins.V)

theorem sumL : t.tone (∑ i ∈ s, v i) x = ∑ i ∈ s, t.tone (v i) x := by
  simp only [tone, sum_ip, Finset.mul_sum]

theorem sumR : t.tone x (∑ i ∈ s, v i) = ∑ i ∈ s, t.tone x (v i) := by
  rw [← flip, sumL, map_sum]; simp only [flip]

end Tap

variable {p q : ℝ} {x y : pins.V}

attribute [scoped fprice] Price.ip

@[scoped fprice] lemma J_cost (hx : Price p x) : Price p (J x) :=
  (Deck.still.good Price.zero).J_price hx

@[scoped fprice] lemma play_cost (d : Deck) (hx : Price p x) : Price p (d.play x) :=
  zero_add p ▸ (d.good Price.zero).bound.price (d.good Price.zero).herm hx

@[scoped fprice] lemma bell_cost (hx : Price p x) (hy : Price q y) : Price (p+q) (bell x y) := by
  rw [bell_def]
  exact hx.ip (J_cost hy)

@[scoped fprice] lemma chord_cost (d : Deck) (hx : Price p x) (hy : Price q y) :
    Price (-(2*pitch)+(p+q)) (chord d x y) := by
  rw [chord_def]
  fprice [hx, hy]

namespace Deck
variable (d : Deck) (v w : pins.V) (z : KC) (c : K) (i : Side)

lemma fore_zero : d.fore 0 i = 0 :=
  congrFun (map_zero (emitLinear d.ok d.b)) i

lemma fore_add : d.fore (v+w) i = d.fore v i + d.fore w i :=
  congrFun (map_add (emitLinear d.ok d.b) v w) i

lemma fore_sub : d.fore (v-w) i = d.fore v i - d.fore w i :=
  congrFun (map_sub (emitLinear d.ok d.b) v w) i

lemma fore_neg : d.fore (-v) i = -d.fore v i :=
  congrFun (map_neg (emitLinear d.ok d.b) v) i

lemma fore_smul : d.fore (z • v) i = z • d.fore v i :=
  congrFun (FanTheory.emit_smul d.ok d.b z v) i

lemma fore_ksmul : d.fore (c • v) i = c • d.fore v i :=
  congrFun (emit_ksmul d.ok d.b c v) i

lemma fore_J : d.fore (J v) i = d.fore v i :=
  congrFun (FanTheory.emit_J d.ok d.b v) i

lemma fore_sum {ι : Type} (s : Finset ι) (r : ι → pins.V) :
    d.fore (∑ j ∈ s, r j) i = ∑ j ∈ s, d.fore (r j) i :=
  (congrFun (map_sum (emitLinear d.ok d.b) r s) i).trans (Finset.sum_apply ..)

lemma rear_zero : d.rear 0 i = 0 :=
  congrFun (map_zero (echoLinear d.ok d.b)) i

lemma rear_add : d.rear (v+w) i = d.rear v i + d.rear w i :=
  congrFun (map_add (echoLinear d.ok d.b) v w) i

lemma rear_sub : d.rear (v-w) i = d.rear v i - d.rear w i :=
  congrFun (map_sub (echoLinear d.ok d.b) v w) i

lemma rear_neg : d.rear (-v) i = -d.rear v i :=
  congrFun (map_neg (echoLinear d.ok d.b) v) i

lemma rear_smul : d.rear (z • v) i = conj z • d.rear v i :=
  congrFun (echo_smul d.ok d.b z v) i

lemma rear_ksmul : d.rear (c • v) i = c • d.rear v i :=
  congrFun (echo_ksmul d.ok d.b c v) i

lemma rear_J : d.rear (J v) i = -d.rear v i :=
  congrFun (echo_J d.ok d.b v) i

lemma rear_sum {ι : Type} (s : Finset ι) (r : ι → pins.V) :
    d.rear (∑ j ∈ s, r j) i = ∑ j ∈ s, d.rear (r j) i :=
  (congrFun (map_sum (echoLinear d.ok d.b) r s) i).trans (Finset.sum_apply ..)

lemma fore_fit (h : Thin x) : Fan.Fit 0 i d.k d.b (d.fore x i) :=
  ((thin_iff_fit d.ok d.b x).mp h).1 i
lemma rear_fit (h : Thin x) : Fan.Fit 0 i (-d.k) d.b (d.rear x i) :=
  ((thin_iff_fit d.ok d.b x).mp h).2 i

lemma fore_nice : RadNice (d.fore v i) := ⟨_, FanTheory.emit_band d.ok d.b v i⟩
lemma rear_nice : RadNice (d.rear v i) := ⟨_, echo_band d.ok d.b v i⟩

lemma ip : v.ip w = ∑ i, (kip2 (d.fore v i) (d.fore w i) + kip2 (d.rear w i) (d.rear v i)) := by
  simp only [ip_eq d.ok d.b v w, kip2_conj_symm, fore, rear]

lemma ring :
    bell v w = ∑ i, (kip2 (d.fore v i) (d.fore w i) - kip2 (d.rear w i) (d.rear v i)) := by
  simp only [bell_def, d.ip, fore_J, rear_J, kip2_neg_left, ← sub_eq_add_neg]

lemma pulse_send (k b) :
    send 0 k b v i = plank • berth.pulse (emit k b v) (echo k b v) i := by
  rw [send, Fan.act, anti, ← smul_add, Harbor.pulse, add_assoc, ← Finset.sum_add_distrib]
  rfl

lemma pulse :
    chord d v w = ∑ i,
      (conj (kip2 (d.fore w i) (berth.pulse (d.fore v) (d.rear v) i)) +
            (kip2 (d.rear w i) (berth.pulse (d.rear v) (d.fore v) i))) := by
  rw [← Tap.flip, chord_def, play, ip_H d.ok, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pulse_send, pulse_send, emit_sharp, echo_sharp, neg_neg, kipK_right, kipK_right,
    map_mul (starRingEnd KC) (↑plank), KC.conj_ofK, ← mul_add, inv_mul_cancel_left₀
      plank_cost.ofK.ne_zero, map_add, starRingEnd_self_apply]
  rfl

/-- Reading a probe on a deck variation, summed over rulings. -/
def chaff (v : pins.V) (F : Probe) :=
  ∑ i, vary F (X i) (d.fore v i) (d.rear v i)

theorem speak {g h} (hg : Law g h) (hh : Law h g)
    (hv : d.fore v = g ∘ X) (hv' : d.rear v = h ∘ X) :
    chord d v w = d.chaff w (push h g (field (berth.V 0))) := by
  rw [pulse, chaff, hv, hv', show X = berth.X from rfl]
  apply Finset.sum_congr rfl
  intro i _
  rw [berth.hear hg (d.fore_nice w i).ess.1, berth.hear hh (d.rear_nice w i).ess.1,
    berth.conj_push]; rfl

theorem hush (a : Side → KC)
    (hv : d.fore v = fun i => a i • X i) (hv' : d.rear v = fun i => -conj (a i) • X i) :
    chord d v w = 0 := by
  have e (i) : berth.pulse (d.rear v) (d.fore v) i = 0 := by
    rw [hv, hv', show X = berth.X from rfl]
    simpa only [map_neg, starRingEnd_self_apply, neg_neg] using
      berth.phase_pulse (fun i => -conj (a i)) i
  rw [pulse]
  apply Finset.sum_eq_zero
  intro i _
  rw [e, hv, hv', show X = berth.X from rfl, berth.phase_pulse, kip2_zero_right,
    kip2_zero_right, map_zero, add_zero]

/-- Variation of just one ruling. -/
def Solo (v : pins.V) (i : Side) : Prop :=
  ∀ j ≠ i, d.fore v j = 0 ∧ d.rear v j = 0

namespace Solo
variable {d} {i} {j : Side}

lemma ip (h : d.Solo x i) (w) :
    x.ip w = kip2 (d.fore x i) (d.fore w i) + kip2 (d.rear w i) (d.rear x i) := by
  rw [d.ip, Fintype.sum_eq_single i]
  intro j hj
  rw [(h j hj).1, (h j hj).2, kip2_zero_left, kip2_zero_right, add_zero]

lemma ring (h : d.Solo x i) (w) :
    bell x w = kip2 (d.fore x i) (d.fore w i) - kip2 (d.rear w i) (d.rear x i) := by
  rw [d.ring, Fintype.sum_eq_single i]
  intro j hj
  rw [(h j hj).1, (h j hj).2, kip2_zero_left, kip2_zero_right, sub_self]

lemma ring' (h : d.Solo x i) (w) :
    bell w x = kip2 (d.fore w i) (d.fore x i) - kip2 (d.rear x i) (d.rear w i) := by
  rw [← Tap.flip, h.ring, map_sub, kip2_conj_symm, kip2_conj_symm]

lemma bell_zero (h : d.Solo x i) (g : d.Solo y j) (hne : i ≠ j) : bell x y = 0 := by
  rw [h.ring, (g i hne).1, (g i hne).2, kip2_zero_right, kip2_zero_left, sub_self]

lemma pulse (h : d.Solo x i) (w) :
    chord d w x =
      conj (kip2 (d.fore x i) (berth.pulse (d.fore w) (d.rear w) i)) +
            kip2 (d.rear x i) (berth.pulse (d.rear w) (d.fore w) i) := by
  rw [d.pulse, Fintype.sum_eq_single i]
  intro j hj
  rw [(h j hj).1, (h j hj).2, kip2_zero_left, kip2_zero_left, map_zero, add_zero]

lemma speak (hx : d.Solo x i) {g h} (hg : Law g h) (hh : Law h g)
    (hv : d.fore v = g ∘ X) (hv' : d.rear v = h ∘ X) :
    chord d v x = vary (push h g (field (berth.V 0))) (X i) (d.fore x i) (d.rear x i) := by
  rw [hx.pulse, hv, hv', show X = berth.X from rfl, berth.hear hg (d.fore_nice x i).ess.1,
    berth.hear hh (d.rear_nice x i).ess.1, berth.conj_push]
  rfl

private lemma muted (u r : Rad) :
    afOrder 0 0 u r = 0 ∧ afOrder 0 u 0 r = 0 ∧ afOrder 0 u r 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using afOrder_smul_fst 0 0 0 u r
  · simpa using afOrder_smul_snd 0 0 u 0 r
  · simpa using afOrder_smul_thd 0 0 u r 0

private lemma apart {F R : Side → Rad} (h : ∀ k ≠ i, F k = 0 ∧ R k = 0) (hne : i ≠ j) :
    berth.pulse F R j =
      afOrder 0 (X j) (F i) (X i) + afOrder 0 (X j) (X i) (R i) := by
  have z : mADens (berth.V 0) 0 = 0 := by funext s; simp [mADens]
  rw [Harbor.pulse, (h _ hne.symm).1, z, smul_zero, sub_zero, zero_add, Fintype.sum_eq_single i]
  · rw [(muted _ _).1, zero_add]; rfl
  · intro k hk
    rw [(h k hk).1, (h k hk).2, (muted _ _).1, (muted _ _).2.1, (muted _ _).2.2, zero_add, zero_add]

lemma cross (h : d.Solo x i) (g : d.Solo y j) (hne : i ≠ j) :
    chord d x y = twine 0 (X j) (d.fore y j) (d.rear y j) (X i) (d.rear x i) (d.fore x i) := by
  rw [g.pulse, apart h hne, apart (fun k hk => (h k hk).symm) hne,
    kip2_add_right, kip2_add_right, map_add]
  have s := Xsoft j
  have t := Xsoft i
  have f := (d.fore_nice y j).ess.1
  have f' := (d.fore_nice x i).ess.1
  have r := (d.rear_nice x i).ess.1
  rw [← afO, ← afO, AFTheory.afO_conj s f' f t, AFTheory.afO_conj s t f r, add_comm (afO ..)]
  rfl

end Solo

/-! ## Detuning and translation -/

def scent (v : pins.V) (f : KS2 → KC) := d.chaff v (field f)

lemma scent_sum (f) :
    d.scent v f = ∑ i, (kip2 (mADens (star f) (X i)) (d.fore v i) +
                           kip2 (d.rear v i) (mADens f (X i))) := by
  unfold scent chaff vary
  exact Finset.sum_congr rfl fun i _ => by rw [field_adj]; rfl

private def flute (v w : pins.V) (f) := conj (d.scent v f) * d.scent w f

private def part (v w : pins.V) (f) (i) :=
  kip2 (d.fore v i) (rank d.k d.b w i f) +
  conj (kip2 (d.rear v i) (rank (-d.k) d.b (sharp w) i f))

private lemma part_sum {f} (h : star f = f) :
    ∑ i, d.part v w f i = d.flute v w f := by
  have fwd (i) : rank d.k d.b w i f = d.scent w f • mADens f (X i) := by
    rw [scent_sum, h]; rfl
  have aft (i) : rank (-d.k) d.b (sharp w) i f = conj (d.scent w f) • mADens f (X i) := by
    simp only [scent_sum, h, map_sum, map_add, kip2_conj_symm, rank, emit_sharp, echo_sharp, neg_neg,
      fore, rear]
    exact congrArg (· • _) (Finset.sum_congr rfl fun _ _ => add_comm ..)

  rw [flute, scent_sum, h, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [part, fwd, aft, kip2_smul_right, kip2_smul_right, map_add, kip2_conj_symm,
    map_mul, starRingEnd_self_apply, ← mul_add, mul_comm]

private def dir (j : Fin 3) : KS2 → KC := fun n => n.1 j
private lemma dir_real (j) : star (dir j) = dir j :=
  funext fun _ => KC.conj_ofK _

private lemma detune (L) :
    v.ip (H L d.k d.b w) = v.ip (d.play w) +
      (↑(L * plank)) * (d.flute v w 1 - ∑ j, d.flute v w (dir j)) := by
  simp only [← part_sum d v w (star_one _), ← part_sum d v w (dir_real _)]
  rw [play, ip_H d.ok, ip_H d.ok, Finset.sum_comm,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [FanTheory.send_detune L d.ok, FanTheory.send_detune L d.ok.neg]
  simp only [kip2_add_right, kipK_right, kip2_sub_right, kip2_sum_right, map_add, map_mul,
    KC.conj_ofK, map_sub, map_sum, part, fore, rear, Finset.sum_add_distrib]
  rw [add_add_add_comm, ← mul_add, sub_add_sub_comm]
  rfl

lemma scent_two (f g : KS2 → KC) (a b : KC) :
    d.scent v (a • f + b • g) = a * d.scent v f + b * d.scent v g := by
  unfold scent chaff vary
  have e : field (a • f + b • g) = a • field f + b • field g :=
    show fieldLinear _ = _ from by rw [map_add, map_smul, map_smul]; rfl
  simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  rw [mul_add, mul_add, add_add_add_comm]

private lemma scent_circ (s : Bool) :
    d.scent v (flag (circ s)) =
      ↑half * d.scent v (dir 0) + (KC.I * shade s * half) * d.scent v (dir 1) := by
  rw [← scent_two]
  congr 1
  funext n
  simp [circ, half, flag, Fin.sum_univ_succ, dir]

lemma half_sq : half ^ 2 = (2 : K)⁻¹ := by
  rw [half, inv_pow, K.sq_sqrt (by norm_num)]

private lemma polarize :
    ∑ j, d.flute v w (dir j) =
      d.flute v w (flag (circ true)) + d.flute v w (flag (circ false)) +
        d.flute v w (flag liftZ) := by
  have e : flag liftZ = dir 2 := by funext n; simp [flag, liftZ, Fin.sum_univ_succ, dir]
  rw [e, Fin.sum_univ_three]
  congr 1
  simp only [flute, scent_circ, shade, Bool.false_eq_true, ↓reduceIte, KC.ofK_one, KC.ofK_neg,
    mul_one, mul_neg, map_add, map_mul, map_neg, KC.conj_ofK, KC.conj_I]
  kring [half_sq]

end Deck

/-- Translation tags, including both circular directions. -/
inductive Bolt where
  | t | z | x (s : Bool)

namespace Bolt

def gen : Bolt → Gen
  | .t => .time
  | .z => .z
  | .x s => .x s

def hum : Bolt → KC
  | .t => KC.I
  | _ => -KC.I

def pitchfork : Bolt → (KS2 → KC)
  | .t => 1
  | .z => flag liftZ
  | .x s => flag (circ (!s))

def forward (u : Bolt) := u.gen.go 0
def back (u : Bolt) := u.gen.twin.go 0

variable (u : Bolt)

lemma hum_conj : conj u.hum = -u.hum := by cases u <;> simp [hum]
lemma hum_unit : conj u.hum * u.hum = 1 := by rw [hum_conj]; cases u <;> simp only [hum] <;> kring
lemma hum_ne : u.hum ≠ 0 :=
  right_ne_zero_of_mul (u.hum_unit ▸ one_ne_zero)

lemma forward_motion (i) : u.forward (X i) = motion i u.gen := by cases u <;> rfl
lemma back_motion (i) : u.back (X i) = motion i u.gen.twin := by cases u <;> rfl

lemma fore (x) :
    u.forward x = u.hum • mADens (star u.pitchfork) x := by
  cases u <;> unfold pitchfork
  · rw [star_one]; rfl
  · rw [← flag_star, star_liftZ]; rfl
  · rw [← flag_star, star_circ, Bool.not_not]; rfl

lemma rear (x) : u.back x = u.hum • mADens u.pitchfork x := by cases u <;> rfl

lemma measure (x y z : Rad) :
    kip2 (u.forward x) y - kip2 z (u.back x) =
    conj u.hum * vary (field u.pitchfork) x y z := by
  rw [fore, rear, kip2_smul_left, kip2_smul_right, vary, field_adj, hum_conj,
    mul_add, neg_mul, neg_mul, sub_eq_add_neg]
  rfl

lemma push (f g : Rad) (p) : Ward.push u.forward u.back (field p) f g = 0 := by
  cases u with
  | t => exact push_aft ..
  | z =>
    have h := push_zed p liftZ f g
    rw [star_liftZ] at h; exact h
  | x s =>
    have h := push_zed p (circ s) f g
    rw [star_circ] at h; exact h

lemma push' (f g : Rad) (p) : Ward.push u.back u.forward (field p) f g = 0 := by
  cases u with
  | t => exact t.push ..
  | z => exact z.push ..
  | x s =>
    have h := push_zed p (circ (!s)) f g
    rw [star_circ, Bool.not_not] at h; exact h

lemma empty (x) (p) : vary (field p) x (u.forward x) (u.back x) = 0 :=
  u.push x x p

def On (d : Deck) := u.gen.step = d.k ∧ u.gen.change true = d.b

theorem hears (d : Deck) (v) :
    ∑ i, (kip2 (u.forward (X i)) (d.fore v i) - kip2 (d.rear v i) (u.back (X i))) =
      conj u.hum * d.scent v u.pitchfork := by
  simp only [measure, ← Finset.mul_sum, Deck.scent, Deck.chaff]

lemma inaudible (d : Deck) (h : ¬ u.On d) (v) : d.scent v u.pitchfork = 0 := by
  have hg := step_ok u.gen
  let x := recv u.gen.step (u.gen.change true) (u.forward ∘ X) (u.back ∘ X)
  have hf : emit u.gen.step (u.gen.change true) x = u.forward ∘ X ∧ echo u.gen.step (u.gen.change true) x = u.back ∘ X := by
    refine (FanTheory.recv_fit hg ?_ ?_).2
    · intro i
      rw [Function.comp_apply, forward_motion]
      exact motion_fit ..
    · intro i
      rw [Function.comp_apply, back_motion]
      simpa only [Gen.twin_step, Gen.twin_change] using motion_fit i u.gen.twin
  apply (mul_eq_zero.mp (show conj u.hum * d.scent v u.pitchfork = 0 from ?_)).resolve_left
  · rw [hum_conj]; exact neg_ne_zero.mpr u.hum_ne
  rw [← hears]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Function.comp_apply (f := u.forward), ← hf.1, ← Function.comp_apply (f := u.back), ← hf.2,
    Deck.fore, Deck.rear, echo, echo, FanTheory.kip2_ortho hg d.ok,
    FanTheory.kip2_ortho d.ok.neg hg.neg, sub_self]
  · simp only [Ne, Prod.mk.injEq, neg_inj, and_true]
    rintro ⟨a,b⟩; exact h ⟨a.symm,b.symm⟩
  · simp only [Ne, Prod.mk.injEq, and_true]
    exact h

end Bolt

namespace Deck

def notch : Deck → Option Bolt
  | still => some .t
  | list => some .z
  | reach => some (.x true)
  | shear => none

def Cue (d : Deck) (p : pins.V) : Prop :=
  match d.notch with
  | some u => d.fore p = u.forward ∘ X ∧ d.rear p = u.back ∘ X
  | none => p = 0

variable (d : Deck)

lemma notch_eq {u : Bolt} (h : u.On d) : d.notch = some u := by
  have a : (-1 : K) ≠ 1 := by norm_num
  rcases u with _ | _ | (_|_) <;> cases d <;> try rfl
  all_goals simp [Bolt.On, Bolt.gen, Gen.step, Gen.change, shade, k, b, a] at h

namespace Cue
variable {d} {p : pins.V} (hp : d.Cue p)
include hp

lemma ring {u} (he : d.notch = some u) (v) :
    bell p v = conj u.hum * d.scent v u.pitchfork := by
  rw [Cue, he] at hp
  rw [d.ring, hp.1, hp.2, ← Bolt.hears]
  rfl

private lemma blow (v w) (u) [Decidable (d.notch = some u)] :
    d.flute v w u.pitchfork =
      if d.notch = some u then bell v p * bell p w else 0 := by
  split
  · rename_i h
    rw [← Tap.flip, hp.ring h, hp.ring h, map_mul, starRingEnd_self_apply,
      mul_mul_mul_comm, mul_comm u.hum, u.hum_unit, one_mul]; rfl
  · rename_i h
    rw [flute, u.inaudible d (mt (notch_eq d) h) w, mul_zero]

def ink : Deck → KC
  | still => 1
  | shear => 0
  | list | reach => -1

theorem rank (L v w) :
    v.ip (H L d.k d.b w) = v.ip (d.play w) +
      (↑(L * plank) * ink d) * bell v p * bell p w := by
  classical
  rw [d.detune, polarize, show (1 : KS2 → KC) = Bolt.t.pitchfork from rfl,
    show flag (circ true) = (Bolt.x false).pitchfork from rfl,
    show flag (circ false) = (Bolt.x true).pitchfork from rfl,
    show flag liftZ = Bolt.z.pitchfork from rfl]
  simp only [hp.blow]
  have e : Bolt.x true ≠ Bolt.x false := by rintro h; injection h; contradiction
  cases d <;> simp [notch, ink, mul_assoc, e]

lemma isotropic : bell p p = 0 := by
  cases h : d.notch with
  | none =>
    rw [Cue, h] at hp
    rw [show p = 0 from hp, Tap.zeroL]
  | some u =>
    rw [hp.ring h]
    rw [Cue, h] at hp
    simp only [scent, chaff, hp.1, hp.2, Function.comp_apply, Bolt.empty, Finset.sum_const_zero,
      mul_zero]

lemma silent (v) : chord d p v = 0 := by
  cases h : d.notch with
  | none =>
    rw [Cue, h] at hp
    rw [show p = 0 from hp, Tap.zeroL]
  | some u =>
    rw [Cue, h] at hp
    have l := u.gen.law (by cases u <;> nofun) 0
    have g := u.gen.twin.law (by cases u <;> nofun) 0
    rw [Gen.twin_twin] at g
    rw [d.speak _ _ (show Law u.forward u.back from l) g hp.1 hp.2]
    simp only [chaff, vary, Bolt.push', add_zero, Finset.sum_const_zero]

lemma cycle (L) : H L d.k d.b p = 0 := by
  apply Pins.V.ext_ip
  intro v
  rw [Pins.V.ip_zero, hp.rank, hp.isotropic, mul_zero, add_zero,
    chord_raw, ← Tap.flip, hp.silent, map_zero, mul_zero]

end Cue

theorem ballast {ι : Type} [Fintype ι] [DecidableEq ι] {L} (hL : Price 0 L)
    {C : ι → pins.V} {u} (pu : Price 0 u) (h : d.Cue (pins.frame C u)) :
    ∃ u c, Keel.Ballast (band L cursor d.k d.b) d.play C (2*pitch) u c := by
  refine ⟨u, (↑(L * plank) * Cue.ink d), ?_, pu, h.cycle L, ?_⟩
  · have g : Price 0 (Cue.ink d) := by cases d <;> simp only [Cue.ink] <;> fprice
    fprice [g, hL]
  · intro v w
    have a := h.rank L v w
    rw [bell_def, bell_def] at a
    exact a

end Deck
end Skiff
end Wave.WStable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
