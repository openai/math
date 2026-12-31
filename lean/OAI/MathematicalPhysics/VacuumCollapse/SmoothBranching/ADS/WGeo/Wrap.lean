module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Preset
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Wrapping primary packets

Reflecting proof; ADS §H. Carrier row and sharp size lemmas for primary
packets. Specialize the membrane kinematics to a ruling (`Wrap`: includes
the primary pose rulings and their chamber motions). At natural tier
and with axial symmetry, the unpacked envelope is independent of longitude,
and packet L² size corresponds exactly to envelope size times the length
scale. We then estimate moment operators at this resolution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Mem Pack

variable [Request] [Design] [Block]

/-- Parameters of a ruling. Frequency rescaled. -/
structure Wrap where
  τ : K
  β : K
  f : K

namespace Wrap

abbrev scale := 1 - a₀

variable (r : Wrap)

def row : RayRow := ⟨1, r.τ, fun _ => r.f / plume^2, fun _ => r.β * (r.f / plume^2)⟩
def line : Line := ⟨1, r.τ, r.β⟩
def bowl : Bowl := ⟨r.τ, r.β, fun _ => r.f⟩
def g : K → K := fun _ => r.β * r.f
def ω : K := r.β * (r.f / plume^2)

abbrev render : Sheets → Rad := r.line.render plume fun _ => r.g
abbrev unpack : Rad → Sheets := r.line.recover plume fun _ => r.g

/-- Axial symmetry with carrier frequency. -/
def Axial (a : Rad) : Prop :=
  ∀ t : K, KC.phase (t * r.ω) • rspin (KS3.az t) a = a

structure Valid : Prop where
  τ : Price 0 r.τ
  β : ExactPrice 0 r.β
  f : ExactPrice 0 r.f
  pos : 0 < r.f
  ω : IntK r.ω

lemma stamp (ψ : K) : r.g ψ / plume^2 = r.ω := mul_div_assoc ..

lemma g_mean [IntegrationTheory] : integralZ circleZ r.g / plume^2 = r.ω := by
  rw [← r.stamp 0]; unfold g; rw [ integralZ_const, circleZ_mass, one_smul]

namespace Valid

variable {r} (h : r.Valid)
include h

lemma line : r.line.Valid := ⟨h.τ, h.β⟩

lemma freq : ExactPrice (-2*scale) (r.f/plume^2) := by
  unfold scale; zprice [h.f, plume_price]

lemma row {w : ℝ} (hw : w ∈ Set.Icc scale 1.1) : RowGood w r.row where
  time := h.τ
  positive _ := div_pos h.pos (pow_pos plume_pos _)
  upper := h.freq.price.mono (by linarith only [hw.1])
  lower := h.freq.inv.price.high (hw.2.trans_lt (by unfold scale; price []))
  sizeF _ := by dsimp only [Wrap.row]; zprice [h.freq]
  sizeG _ := by dsimp only [Wrap.row]; zprice [h.freq, h.β]
  oscF _ := by dsimp only [Wrap.row]; rw [sub_self]; exact .zero
  oscG _ := by dsimp only [Wrap.row]; rw [sub_self]; exact .zero
  periodF _ _ _ := rfl
  periodG _ _ _ := rfl

variable [IntegrationTheory]

lemma tuned {w : ℝ} (hw : w ∈ Set.Icc scale 1.1) :
    Tuned r.row w scale scale plume r.line r.g where
  row := h.row hw
  valid := h.line
  frame := rfl
  time := rfl
  scale := plume_price
  freq := h.freq
  ribbon := .const _
  wind := by rw [Wind, r.g_mean]; exact h.ω
  lip _ := by unfold g; rw [difZ_const, zero_div]; exact .zero
  closeF _ := by rw [r.stamp]; change Price _ (r.ω - r.ω); rw [sub_self]; exact .zero
  closeG _ := by rw [r.stamp]; change Price _ (r.ω - r.ω); rw [sub_self]; exact .zero

lemma tunedPair {w : ℝ} (hw : w ∈ Set.Icc scale 1.1) :
    TunedPair r.row w scale scale plume r.line (fun _ => r.g) := fun _ => h.tuned hw

end Valid

/-! ## Primary ruling -/

section
open Pose

variable [Book]

def atPose (p : Pose) (e : Side) : Wrap :=
  ⟨p.T e.1, beta e, Pose.f e⟩

lemma pose_bowl (p : Pose) (e) : (atPose p e).bowl = poseBowl p e := rfl
lemma pose_line (p : Pose) (e) : (atPose p e).line = poseLine p e := rfl
lemma pose_g (p : Pose) (e) : (atPose p e).g = poseStamp e := rfl

variable [Loom]

lemma short (e : Side) : Short (poseLabel e) where
  int := by
    intro i
    simp only [poseLabel, Stem.car, Pi.single_apply]
    split
    · exact IntK.one
    · exact IntK.zero
  bound i n := by
    simp only [poseLabel, Stem.car, Pi.single_apply]
    split
    · simpa using Loom.L_large n
    · simpa using Loom.L_pos

lemma label_clr (e : Side) : poseLabel e (clr e) = 1 := Pi.single_eq_same ..

lemma label_off (e : Side) {i} (hi : i ≠ clr e) : poseLabel e i = 0 :=
  Pi.single_eq_of_ne hi 1

variable [PoseTheory]
open PoseTheory

lemma label_injective : Function.Injective poseLabel := by
  intro e e' h
  apply clr_injective
  by_contra hn
  have h' := label_clr e
  rw [h, label_off _ hn] at h'
  exact zero_ne_one h'

lemma label_zero (e : Side) : poseLabel e 0 = 0 := label_off e (clr_ne_zero e).symm

lemma flag (p : Pose) (e) : p.can.flag (clr e) ≠ 0 :=
  (active ..).mpr ⟨_, rfl⟩

lemma uses (p : Pose) (e) : p.can.Uses (poseLabel e) (clr e) :=
  ⟨by rw [label_clr]; exact one_ne_zero, flag p e, fun _ h => by rw [not_ne_iff.mp (mt (label_off e) h)]⟩

lemma shot (p : Pose) (e) : p.can.Shot (poseLabel e) := ⟨short _, _, uses p e⟩

lemma tau (p : Pose) (e) : p.can.τ (clr e) = p.T e.1 := color_clr ..

omit [PoseTheory] in
lemma label_eval (e : Side) (v : Word) :
    ∑ i, poseLabel e i * v i = v (clr e) := by
  rw [Finset.sum_eq_single (clr e), label_clr, one_mul]
  · intro i _ hi; rw [label_off _ hi, zero_mul]
  · simp

lemma label_F (p : Pose) (e) (ψ) : p.can.F (poseLabel e) ψ = Pose.f e / plume^2 :=
  (label_eval e (fun i => p.can.f i ψ)).trans (color_clr ..)

lemma positive (p : Pose) (e) : p.can.Positive (poseLabel e) := by
  refine ⟨shot p e, ?_⟩
  rw [label_F]
  exact div_pos (f_pos e) (pow_pos plume_pos _)

lemma pose_row (p : Pose) (e) : (atPose p e).row = p.can.row false (poseLabel e) := by
  have g (ψ) : p.can.G (poseLabel e) ψ = beta e * (Pose.f e / plume^2) := by
    simp only [Canopy.G, mul_assoc]
    refine (label_eval e (fun i => p.can.impact i * p.can.f i ψ)).trans ?_
    rw [impact, Pose.can]
    simp only [color_clr]
  have t : p.can.time (poseLabel e) = p.T e.1 := by
    refine Canopy.avg_eq _ _ (shot p e).ne_zero (fun _ hi => ?_)
    rw [not_ne_iff.mp (mt (label_off e) hi), tau]
  simp only [Canopy.row, t, funext (label_F p e), funext g]
  rfl

lemma pose_ω (p : Pose) (e) : (atPose p e).ω = omega e := f_eq _

lemma pose_valid {p : Pose} (hp : p.Valid) (e) : (atPose p e).Valid :=
  ⟨show Price 0 (p.T e.1) from tau p e ▸ (valid hp).basic.τ_price (flag p e),
    beta_price _, f_price _, f_pos _, pose_ω p e ▸ omega_int e⟩

lemma pose_axial {x : Sheaf} (hx : x.Axial wind) (p : Pose) (e) :
    (atPose p e).Axial (x (poseLabel e)) := by
  intro t
  have f := congrFun (hx t) (poseLabel e)
  simp only [Sheaf.turn, Sheaf.act] at f
  rw [dotProduct_comm, dotProduct, label_eval, Pi.smul_apply, smul_eq_mul,
    wind, color_clr, ← pose_ω p] at f
  exact f

end

/-! ## Unpacking -/

omit [Block] in
lemma width : scale ∈ Set.Icc scale 1.1 := ⟨le_rfl, by unfold scale; price []⟩

namespace Valid

variable [IntegrationTheory] [Kinematics] {r} (h : r.Valid)
include h

lemma longitude {w : ℝ} (hw : w ∈ Set.Icc scale 1.1) {a}
    (ha : Tube w r.row a) (hx : r.Axial a) (j : Fin 2) (t : K) :
    r.unpack a j t = r.unpack a j 0 := by
  have e := (h.tuned hw).spin j t ha
  rw [r.g_mean, show r.line.frm = 1 from rfl, one_mul, inv_one, mul_one] at e
  funext y
  calc
    _ = r.unpack (KC.phase (t*r.ω) • rspin (KS3.az t) a) j t y := by rw [hx]
    _ = _ := by
      unfold unpack Line.recover
      rw [show (fun ψ => r.g (ψ-t)) = r.g from rfl] at e
      rw [Line.unpackOne_smul, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [←mul_assoc, ←KC.phase_add, neg_mul, add_neg_cancel, KC.phase_zero, one_mul, sub_self]

variable {a b : Rad} {w : ℝ}

lemma cut (hw : w ∈ Set.Icc scale 1.1) (ha : Tube w r.row a) (j) :
    CutWeb w scale scale (r.unpack a j) :=
  (h.tuned hw).unpackOne_web j ha

lemma render_unpack (hw : w ∈ Set.Icc scale 1.1) (ha : Tube w r.row a) :
    r.render (r.unpack a) = a :=
  (h.tunedPair hw).render_recover ha

lemma web (ha : Tube scale r.row a) (j) :
    Web scale 0 0 (r.unpack a j) := by
  simpa only [CutWeb, sub_self, two_mul] using h.cut width ha j

lemma web_zero (ha : Tube scale r.row a) (hx : r.Axial a) (j) :
    Web 0 0 0 (r.unpack a j) := by
  rw [funext (h.longitude width ha hx j)]
  exact .const ((h.web ha j).band 0)

lemma kip (hw : w ∈ Set.Icc scale 1.1) (ha : Tube w r.row a) (hb : Tube w r.row b) :
    kip2 a b = plume^2 • ∑ j, ∫ᶻ ψ, kip2 (r.unpack a j ψ) (r.unpack b j ψ) ∂circleZ :=
  calc
    _ = kip2 (r.render (r.unpack a)) (r.render (r.unpack b)) := by
      rw [h.render_unpack hw ha, h.render_unpack hw hb]
    _ = _ := (h.tunedPair hw).render_kip2 (h.cut hw ha) (h.cut hw hb)

variable [KIPTheory]

lemma norm (hw : w ∈ Set.Icc scale 1.1) (ha : Tube w r.row a) :
    knorm2 a ^ 2 = plume ^ 2 * ∑ j, ∫ᶻ ψ, knorm2 (r.unpack a j ψ) ^ 2 ∂circleZ := by
  rw [ha.ess.1.integrableZ.knorm2_sq, ←kip2_re, h.kip hw ha ha, KC.smul_re, KC.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (map_integralZ _ _ KC.reₗ).trans ?_
  refine integralZ_congr fun ψ _ => ?_
  exact (kip2_re ..).trans ((h.cut hw ha j).band ψ).integrableZ.knorm2_sq.symm

variable {p : ℝ}

lemma price_unpack (ha : Tube scale r.row a) (hx : r.Axial a)
    (hp : Price (p+scale) (knorm2 a)) :
    Price p (r.unpack a) := by
  have e := h.norm width ha
  let n j := knorm2 (r.unpack a j 0)
  have k : knorm2 a ^ 2 = plume ^ 2 * ∑ j, n j ^ 2 := by
    rw [e]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [funext (h.longitude width ha hx j), integralZ_const, circleZ_mass, one_smul]
  have hp' : Price (2*p) (∑ j, n j ^ 2) := by
    zprice [hp, k, show ExactPrice scale plume from plume_price]
  intro j ψ
  rw [h.longitude width ha hx j]
  have hpj : Price (2*p) (n j ^ 2) :=
    hp'.of_abs_le (by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum (fun i _ => sq_nonneg (n i)) (Finset.mem_univ j)).trans (le_abs_self _))
  simpa using ((h.web ha j).band 0).price_of_price_knorm2 (show Price p (n j) by zprice [hpj])

lemma price_norm [GenericTheory] (ha : Tube scale r.row a) (hp : Price p (r.unpack a)) :
    Price (p+scale) (knorm2 a) := by
  have e := h.norm width ha
  have hs : Price (p+p) (∑ j, ∫ᶻ ψ, knorm2 (r.unpack a j ψ) ^ 2 ∂circleZ) := by
    refine Price.sum fun j _ => ?_
    have u := h.web ha j
    have l : Lifts (fun ψ => knorm2 (r.unpack a j ψ)) :=
      liftsOn_knorm2 (u.lifts.mono (Set.subset_univ _)) (fun ψ _ => u.support ψ)
    rw [←zero_add (p+p)]
    refine price_integralZ_finite (by rw [circleZ_mass]; exact .one)
      ((l.pow 2).mono (Set.subset_univ _)) (fun ψ _ => ?_)
    have v : Price p (knorm2 (r.unpack a j ψ)) := by
      simpa using (u.band ψ).price_knorm2 (hp j ψ)
    rw [sq]; exact v.mul v
  zprice [e, hs, show ExactPrice scale plume from plume_price]

end Valid

end Wrap
end

/-!
# Operators on a primary packet

Reflecting proof; ADS §H. For an axial carrier, L² size corresponds exactly
to envelope size. Working now with the latter (`Fine`), for **any** packet
in the ruling:

* energy and time moment cost twice the tier exponent, but
* angular momentum in a horizontal direction costs just the tier exponent.

Multiplication by an angular weight costs its size near the equator.
-/

namespace Wrap

open ZoomCalc Wave Wave.Mem Pack Matrix

variable [Request] [Design] [Block] {r : Wrap} {p q : ℝ} {a b : Rad}

/-- Size on one ruling. -/
structure Fine (r : Wrap) (q : ℝ) (a : Rad) : Prop where
  valid : r.Valid
  tube : Tube scale r.row a
  price : Price q (r.unpack a)

/-- Price on the equatorial band. -/
def OnBand (p : ℝ) (v : KS2 → KC) : Prop :=
  ∀ φ z : K, Price scale z → Price p (v (KS2.longitude φ z))

omit [Block] in
lemma scale_pos : 0 < scale := by unfold scale; price []

abbrev U (r : Wrap) : Rad →ₗ[K] Sheets := (r.line.recoverLinear plume fun _ => r.g).restrictScalars K

lemma Fine.zero (hr : r.Valid) : r.Fine q 0 :=
  ⟨hr, .zero, by change Price q (r.U 0); rw [map_zero]; exact .zero⟩

lemma Fine.add (ha : r.Fine q a) (hb : r.Fine q b) : r.Fine q (a+b) :=
  ⟨ha.valid, ha.tube.add hb.tube, by change Price q (r.U _); rw [map_add]; exact ha.price.add hb.price⟩

lemma Fine.scaleK (ha : r.Fine q a) {t : K} (ht : Price p t) : r.Fine (p+q) (t • a) :=
  ⟨ha.valid, ha.tube.smulK _, by change Price _ (r.U _); rw [map_smul]; exact ht.smul ha.price⟩

lemma Fine.mono (ha : r.Fine q a) (h : p ≤ q) : r.Fine p a :=
  ⟨ha.valid, ha.tube, ha.price.mono h⟩

lemma Fine.sum {ι : Type*} (hr : r.Valid) {s : Finset ι} {f : ι → Rad}
    (h : ∀ i ∈ s, r.Fine q (f i)) : r.Fine q (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Fine.add) (.zero hr) h

lemma rotate_one (v : Fin 3 → K) : KS3.rotate 1 *ᵥ v = v :=
  (Reads.one.rotate_mulVec (.rep v)).eq (.rep v) (.of_forall (by intro; rw [S3.rotate_one, one_mulVec]))

lemma ks2_rotate_one (n : KS2) : KS2.rotate 1 n = n := Subtype.ext (rotate_one _)

lemma sky_eq (ψ : K) (y : Y) :
    r.line.sky plume ψ y =
    KS2.longitude (ψ-r.line.σ*plume*y 0) (plume*y 1) :=
  ks2_rotate_one _

variable [IntegrationTheory] [Kinematics] [TubeTheory] [MomentTheory] [RibbonTheory]
  [GenericTheory] [KIPTheory]

-- Shared context throughout.

set_option linter.unusedSectionVars false

namespace Fine

lemma row (h : r.Fine p a) : RowGood scale r.row := h.valid.row width

lemma band (h : r.Fine p a) : RadBand scale a := h.tube.rad h.row

lemma norm (h : r.Fine p a) : Price (p+scale) (knorm2 a) :=
  h.valid.price_norm h.tube h.price

lemma of_norm (hr : r.Valid) (ha : Tube scale r.row a) (hx : r.Axial a)
    (hp : Price (p+scale) (knorm2 a)) : r.Fine p a :=
  ⟨hr, ha, hr.price_unpack ha hx hp⟩

lemma via (hr : r.Valid) (ha : Tube scale r.row a)
    (h : ∀ j ψ y, Price 0 y → Price p (r.unpack a j ψ y)) :
    r.Fine p a := by
  refine ⟨hr, ha, fun j ψ y => ?_⟩
  by_cases e : r.unpack a j ψ y = 0
  · rw [e]; exact .zero
  exact h _ _ _ (by simpa using (hr.web ha j).support ψ y e)

end Fine

/-! ## Angular weights -/

abbrev Reg (v : KS2 → KC) := RegularZ scale v Set.univ

private def divE (a : Rad) : Rad := fun z => (erg z)⁻¹ • a z

private lemma dens_div (hr : r.Valid) (ha : Tube scale r.row a) (v : KS2 → KC) :
    skyMul v a = mADens v (divE a) := by
  funext z
  unfold skyMul mADens divE
  by_cases hz : a z = 0
  · simp [hz]
  rw [smul_comm (erg z)]
  rw [smul_inv_smul₀ (erg_pos.mpr ((ha.rad (hr.row width)).annular z hz).ne_zero).ne']

lemma unpack_skyMul (hr : r.Valid) (ha : Tube scale r.row a) (v : KS2 → KC) (j) (ψ) (y) :
    r.unpack (skyMul v a) j ψ y = v (r.line.sky plume ψ y) * r.unpack a j ψ y := by
  have e (v) : r.unpack (skyMul v a) j ψ y =
      v (r.line.sky plume ψ y) * r.line.energy plume r.g (r.unpack (divE a) j) ψ y := by
    have h : Tube scale r.row (divE a) := (hr.row width).tubeRules.inv_energy ha
    rw [dens_div hr ha]
    exact congrFun (congrFun ((hr.tuned width).dens j v h) ψ) y
  have e1 := e 1
  rw [show skyMul 1 a = a from funext fun z => one_smul KC _, Pi.one_apply, one_mul] at e1
  rw [e, e1]

lemma Fine.sky (ha : r.Fine q a) {v} (hv : Reg v) (hp : OnBand p v) :
    r.Fine (p+q) (skyMul v a) := by
  refine .via ha.valid ?_ (fun j ψ y hy => ?_)
  · rw [dens_div ha.valid ha.tube]
    exact dens_laws.act_tube ha.row hv (ha.row.tubeRules.inv_energy ha.tube)
  rw [unpack_skyMul ha.valid ha.tube, sky_eq]
  exact (hp _ _ (by simpa only [add_zero] using plume_price.price.mul (hy 1))).mul (ha.price _ _ _)

/-! ## Energy and time -/

namespace Fine

variable (h : r.Fine q a)
include h

lemma axle (j ψ y) :
    Price (q-2*scale) (Mem.axle plume r.g (r.unpack a j) ψ y) := by
  rw [Mem.axle, r.stamp]
  apply Price.add
  · have hh : Price (-2*scale) r.ω := by
      simpa only [ω, zero_add] using h.valid.β.price.mul h.valid.freq.price
    simpa only [sub_eq_add_neg, add_comm, neg_mul] using hh.smul (h.price j ψ y)
  · have d := (h.valid.web h.tube j).price_deriv_ψ (h.price j) ψ y
    exact ((show Price 0 (-KC.I) by zprice []).mul d).mono (by linarith only [scale_pos])

private lemma dy (j ψ y) {b : Y} (hb : Price 0 b) :
    Price q ((-KC.I) * difZ (r.unpack a j ψ) y b) :=
  by simpa only [sub_zero, zero_add] using (show Price 0 (-KC.I) by zprice []).mul
       ((h.valid.web h.tube j).price_deriv_y (h.price j) hb ψ y)

lemma energy (j ψ y) :
    Price (q-2*scale) (r.line.energy plume r.g (r.unpack a j) ψ y) := by
  have hb : Price 0 (arr2 (1:K) 0) := by intro i; fin_cases i; exact .one; exact .zero
  apply Price.add
  · simpa only [neg_zero, zero_add] using h.valid.line.radius.inv.price.smul (h.axle j ψ y)
  exact ((h.valid.line.radius.abs.mul plume_price).inv.price.smul
    (h.dy j ψ y hb)).mono (by change _ ≤ -(0+scale)+_; linarith only [scale_pos])

lemma dens_one : r.Fine (q-2*scale) (mADens 1 a) :=
  .via h.valid (dens_laws.act_tube h.row (.const _) h.tube) (fun j ψ y _ => by
    unfold unpack Line.recover
    rw [(h.valid.tuned width).dens j _ h.tube]; simp only [Pi.one_apply, one_mul]
    exact h.energy j ψ y)

lemma time_one : r.Fine (q-2*scale) (mATime 1 a) := by
  refine .via h.valid (time_laws.act_tube h.row (.const _) h.tube) (fun j ψ y hy => ?_)
  have s : Price 0 (r.line.screen plume ψ y).1 :=
    h.valid.line.time.sub
     (((h.valid.line.radius.abs.price.mul (show ExactPrice scale plume from plume_price).price).mul
       (hy 0)).mono (by linarith only [scale_pos]))
  unfold unpack Line.recover
  rw [(h.valid.tuned width).clock j h.tube]
  apply Price.add
  · rw [←zero_add (q-2*scale)]; exact s.smul (h.energy j ψ y)
  · exact ((show Price 0 (KC.I/2) by zprice []).mul
      (h.price j ψ y)).mono (by linarith only [scale_pos])

lemma time {v} (hv : Reg v) (hp : OnBand p v) :
    r.Fine (p+(q-2*scale)) (mATime v a) := by
  rw [mATime_eq h.band.nice hv.smoothZ]
  exact h.time_one.sky hv hp

end Fine

lemma dens_eq (v) (a : Rad) : mADens v a = skyMul v (mADens 1 a) := by
  funext z
  simp only [skyMul, mADens, Pi.one_apply, one_smul]
  exact smul_comm ..

lemma Fine.dens (h : r.Fine q a) {v} (hv : Reg v) (hp : OnBand p v) :
    r.Fine (p+(q-2*scale)) (mADens v a) := by
  rw [dens_eq]
  exact h.dens_one.sky hv hp

/-! ## Angular momentum

We gain relative to the energy estimate for horizontal momentum.
-/

private lemma px {z : K} (hz : Price scale z) : ExactPrice 0 (K.sqrt (1-z^2)) := by
  have g : High 0 z := hz.high scale_pos
  have e := K.sq_sqrt (show 0 ≤ 1-z^2 from sub_nonneg.mpr (by
    rw [←one_pow 2]; exact (sq_lt_sq.mpr (g.abs_lt (by zprice []))).le))
  zprice [e, g]

private lemma linear {w : Fin 3 → K} (hw : Price 0 w) (φ : K) :
    Price 0 (w 0*K.cos φ+w 1*K.sin φ) ∧
    Price 0 (w 1*K.cos φ-w 0*K.sin φ) := by
  constructor <;> zprice [hw 0, hw 1]

lemma Fine.rang {w} (ha : r.Fine q a) (hw : Price 0 w) (hv : Price scale (w 2)) :
    r.Fine (q-scale) (Pack.rang w a) := by
  refine .via ha.valid (ang_laws.tube ha.row ha.tube _) (fun j ψ y hy => ?_)
  have e := (ha.valid.tuned width).ang j w ha.tube
  rw [show r.line.frm = 1 from rfl, rotate_one] at e
  unfold unpack Line.recover
  rw [e]
  let φ := (r.line.screen plume ψ y).2.1
  let z := (r.line.screen plume ψ y).2.2
  let h := K.sqrt (1-z^2)
  let b := w 0*K.cos φ+w 1*K.sin φ
  let d := w 1*K.cos φ-w 0*K.sin φ
  obtain ⟨hb : Price 0 b, hd : Price 0 d⟩ := linear hw φ
  have hz : Price scale z := by
    rw [←add_zero scale]
    exact plume_price.price.mul (hy 1)
  have hh : ExactPrice 0 h := px hz
  have p₁ : Price scale (w 2-z*b/h) := by zprice [hv, hz, hb, hh]

  have p₂ : Price (-scale) (-(h*d)/plume) := by
    zprice [hh, hd, show ExactPrice scale plume from plume_price]
  have pw : Price 0 (winding j) := by
    fin_cases j
    · change Price 0 (-4:K); zprice []
    · change Price 0 (4:K); zprice []
  have p₃ : Price 0 (winding j*((-b)/(2*h))) := by zprice [pw, hb, hh]
  exact ((p₁.smul (ha.axle j ψ y)).mono (by linarith only) |>.add
    ((p₂.smul (ha.dy j ψ y (b := arr2 0 1)
      (by intro i; fin_cases i; exact .zero; exact .one))).mono (by linarith only))).add
    ((p₃.smul (ha.price _ _ _)).mono (by linarith only [scale_pos]))
lemma Fine.impact {w : KS2 → Fin 3 → KC} (ha : r.Fine q a)
    (hw : RegularZ scale w Set.univ)
    (hr : ∀ i, Reg (impactWt w i)) (hp : ∀ i, OnBand p (impactWt w i))
    (hv : impactWt w 2 = 0) :
    r.Fine (p+q-scale) (mAImpact w a) := by
  rw [impact_eq ha.band.nice hw.smoothZ, ←zero_add (p+q-scale)]
  refine Fine.scaleK (.sum ha.valid (fun i _ => ?_)) (by zprice [])
  by_cases h : i = 2
  · have z (b : Rad) : skyMul 0 b = 0 := funext fun _ => zero_smul ..
    rw [h, hv, z, z, (ang_laws.lin _).zero, add_zero]
    exact .zero ha.valid
  have hi : Price 0 (Pi.single i 1 : Fin 3 → K) := by
    intro k
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  have hv' : Price scale ((Pi.single i (1:K) : Fin 3 → K) 2) := by
    rw [Pi.single_eq_of_ne (Ne.symm h)]; exact .zero
  exact ((((ha.rang hi hv').sky (hr i) (hp i)).mono (by linarith only))).add
    ((ha.sky (hr i) (hp i)).rang hi hv')

/-! ## Wider angular multipliers

Still no additional loss for the energy moment if the angular
multiplier is at a wider tier.
-/

lemma price_sky {v : KS2 → KC} (hv : Price p v) (ha : Price q (knorm2 a))
    (hi : IntegrableZ a volumeZ) (hj : IntegrableZ (skyMul v a) volumeZ) :
    Price (p+q) (knorm2 (skyMul v a)) := by
  refine Price.close (fun s hs => ?_)
  let b := mon (s-q) • a
  have pb : Price s (knorm2 b) := by
    rw [knorm2_smulK]
    exact (((Price.mon _).abs).mul ha).mono (by linarith only)
  apply pb.of_abs_le
  rw [abs_of_nonneg (knorm2_nonneg _)]
  refine (hj.knorm2_mono (g:=b) (hi.const_smul (mon (s-q))) (fun z => ?_)).trans (le_abs_self _)
  rw [skyMul, knorm_smul, show b z = mon (s-q) • a z from rfl, knorm_smulK]
  refine mul_le_mul_of_nonneg_right ?_ (knorm_nonneg _)
  have e : Price p ((v (Pack.dir z)).abs) := by zprice [hv (Pack.dir z)]
  exact (le_abs_self _).trans ((e.high (show s-q < p by linarith only [hs])).abs_lt (by zprice [])).le

lemma Fine.dens_wide {v : KS2 → KC} (ha : r.Fine q a) (hv : Price p v)
    (hi : IntegrableZ (mADens v a) volumeZ) :
    Price (p+q-scale) (knorm2 (mADens v a)) := by
  rw [dens_eq] at hi ⊢
  exact (price_sky hv ha.dens_one.norm ha.dens_one.band.band.integrableZ hi).mono (by linarith only)

end Wrap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
