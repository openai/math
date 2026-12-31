module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Race.Gown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Voice.GeoVoiceSync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Comparing the short fills

Take our filling for Trace, changing its frame by a tiny linear
retiming (more precisely replacing its time by linear time)
and a tiny rotation when going back to the regular pump. This gives
origin, parity, wall markings exact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Race

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RealArith
open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix
open Cal KCanvas Ext.G Wave.Pr Ext.G.Weave
open Shuttle

variable [Request] [Design] [Block] [Loom] [Tidy]
variable [Beacon] [Dress] [Draw] [Portal] [Solo] [Kiosk.Feedback]
variable [DressBasic] [DrawOK] [SoloTheory] [CollarTheory]
variable [ArcTheory]
variable [Stamp]

def glide (t : K) := rate * t / (1 + Stamp.d0)
def wire (t : K) := t / R.lam

def tumble (v : KV 3) := KS3.rotate (KS3.exp v)

def fly (t : K) := (glide t / 2) • Stamp.ω

def angle (t : K) := -(R.σ.Ω 2 * wire t)

def roll (t : K) := tumble (fly t) * turntable (angle t)

/-- Chart to the pump. -/
def sail (x : KV 4) := ktx (glide (x 0)) (roll (x 0) *ᵥ ksp (glass.map x))

@[instance_reducible]
def traceData : TraceData where
  fill := fill
  b := sail
  rate := rate
  spin := spin

attribute [local instance] traceData voice

lemma sync : Voice.Sync := ⟨rfl,rfl,rfl⟩

variable [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]
variable [KmanTheory] [PaletteTheory] [Transit]
variable [SecNorm] [SolverOps] [SolverTheory]
variable [WAction.Theory] [Collar.Theory] [EE.Theory]
variable [PictureTheory] [Kin.CovTheory]
variable [Hyp.API] [Hyp.ZoomAPI] [Collar.ShiftAPI]
variable [Neck.ExpansionTheory] [Neck.NeckTheory] [Neck.FamilyTheory]
variable [SS.EarOpsTheory]
variable [BraceTheory]
variable [HearTheory]
variable [Seat] [SpanTheory] [KPolarAPI]

abbrev tie := life - (c 160 : ℝ) * lumen
abbrev porch := (s 390 : ℝ)
abbrev bar := (c 156 : ℝ)
lemma fort : silver < tie - pause ∧ tie ≤ life - R.fee ∧
    pause ≤ bar ∧ bar ≤ porch ∧
    life - (c 180 : ℝ)*lumen ≤ tie - pause := by
  unfold fee
  rw [show R.rim = haze * c 135 from rfl, show R.k = (c 114:ℝ) from rfl]
  price []

scoped macro "tax" : tactic => `(tactic| rarith [R.size, costs, fort, (show silver = 45*lumen/100 from rfl),
    (show white = 44*lumen/100 from rfl)])

/-! ## Gauge error -/

lemma stamp_time : ExactPrice 0 (1 + Stamp.d0) := by
  refine exact_one ?_
  rw [add_sub_cancel_left]
  exact (recover (SpanTheory.d0.mono (by tax : silver ≤ tie)) (speed.1.mono (by tax))).high
    (by tax)

variable {t : K}

lemma wire_cost (h : Price 0 t) : Price 0 (wire t) := pdivl h R.lam_price.low

lemma glide_gap (h : Price 0 t) : Price tie (glide t - wire t) := by
  rw [glide, div_sub' stamp_time.ne_zero]
  apply pdivl _ stamp_time.low
  convert pmull (show Price tie (R.σ.d0 - Stamp.d0) from SpanTheory.d0.sub_symm) (wire_cost h)
    using 1
  unfold rate wire
  ring

lemma wind : Price 0 Stamp.ω :=
  recover (SpanTheory.omega.mono (by tax : 0 ≤ tie)) (speed.2.1.mono (by tax))

lemma fly_gap (h : Price 0 t) : Price tie (fly t - (wire t/2) • R.σ.Ω) := by
  have a : ExactPrice 0 (2:K) := by zprice []
  refine Price.sub_trans (b := (wire t/2) • Stamp.ω) ?_ ?_
  · rw [fly,← sub_smul,← sub_div]
    exact psmull (pdivl (glide_gap h) a.low) wind
  · rw [← smul_sub]
    exact psmulr (pdivl (wire_cost h) a.low) SpanTheory.omega

lemma tumble_orth (v) : (tumble v)ᵀ * tumble v = 1 := by
  have h (x y : KV 3) : x ⬝ᵥ (((tumble v)ᵀ * tumble v) *ᵥ y) = x ⬝ᵥ y := by
    rw [tumble, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      KS3.rotate_dot]
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [Matrix.one_mulVec]
  funext j
  simpa only [single_dotProduct, one_mul] using h (Pi.single j 1) (Pi.single i 1)

lemma tumble_reg : RegularZ 0 tumble Set.univ where
  lifts := tightZ_ks3_rotate.lifts.comp KS3.regularZ_exp.lifts
    (fun _ _ => subset_kThick (Set.mem_univ _))
  hol _ h := tightZ_ks3_rotate.hol.comp (KS3.regularZ_exp.hol _ h)
    (fun _ _ => subset_kThick (Set.mem_univ _))

lemma tumble_gap {v w} (h : Price tie (v-w)) : Price tie (tumble v - tumble w) :=
  ((tumble_reg.hol _ (Set.mem_univ w)).price_sub_disc
    (fun _ _ => orth_price (tumble_orth _))
    (h.high (by tax)) mem_disc_self h).mono (by rarith)

lemma tumble_angle (t) : tumble ((wire t/2) • R.σ.Ω) = turntable (-angle t) := by
  have ax (i) (h : i ≠ 2) : R.σ.Ω i = 0 := DressBasic.timing.axial _ h
  have a : R.σ.Ω = R.σ.Ω 2 • arr3 0 0 1 := by
    apply ext3 <;> simp
    · exact ax _ (by decide)
    · exact ax _ (by decide)
  rw [tumble,a,smul_smul,show wire t/2 * _ = -angle t/2 by unfold angle; ring,
    KS3.exp_az,KS3.az_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma roll_gap (h : Price 0 t) : Price tie (roll t - 1) := by
  convert pmatl (tumble_gap (fly_gap h)) (turn_price (angle t)) using 1
  rw [tumble_angle,sub_mul,← turn_add,neg_add_cancel,turn_zero]
  rfl

variable {x : KV 4}

lemma sail_gap (hx : x ∈ hall pause) (h : Price 0 (x 0)) :
    Price tie (sail x - glass.map x) := by
  have m := space_hall (hall_base (clear.maps hx))
  rw [← ktx_ksp (sail x - _),sail,Pi.sub_apply,ksp_sub,ktx_zero,ksp_ktx]
  refine ((glide_gap h).sub_trans ((old_div x).mono (by tax)).sub_symm).ktx ?_
  simpa only [Matrix.sub_mulVec, Matrix.one_mulVec,add_zero] using (roll_gap h).mulVec m

lemma sail_zero : sail 0 = 0 := by
  rw [sail,Pi.zero_apply,glide,mul_zero,zero_div,Shuttle.Frame.map,
    ksp_ktx,ksp_zero,Matrix.mulVec_zero,Matrix.mulVec_zero]
  exact ktx_ksp 0

lemma sail_even (x) : sail (parity x) = parity (sail x) := by
  rw [sail,glass_parity,sail,parity,parity,parity,ktx_zero,ksp_ktx,Matrix.mulVec_neg,
    ksp_ktx,ktx_zero]

lemma sail_radius (x) : srad (sail x) = srad x := by
  rw [srad_krad,sail,ksp_ktx,roll,krad_orth (orth_mul (tumble_orth _) (turn_orth _)),
      ← srad_krad,clear.rad]

lemma sail_guide (hx : 1 ≤ srad x) : sail x = TraceData.guide x := by
  have a : mask x = 0 := cut_far ((by norm_num : (0.4:K) ≤ 1).trans hx)
  have w : old x = wire (x 0) := by
    have h := R.clock_lab (mask_price x) (x 0)
    change R.lam * old x + mask x * _ = _ at h
    rw [a,zero_mul,add_zero] at h
    exact (eq_div_iff R.lam_price.ne_zero).mpr ((mul_comm _ _).trans h)
  have b : glass.basis x = yawRev (wire (x 0)) := by
    change wing _ _ _ = _
    rw [a,w,wing_zero]
  change ktx _ (_ *ᵥ ksp (glass.map x)) =
    ktx (glide (x 0)) (tumble (fly (x 0)) *ᵥ ksp (rot (spin * x 0) x))
  rw [Shuttle.Frame.map,ksp_ktx,b,ksp_rot,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    roll,yawRev,mul_assoc,←turn_add]
  rw [show angle _ + _ = spin * x 0 by unfold spin angle wire; ring]

/-! ## Regularity -/

lemma glide_reg : RegularZ pause (fun x => glide (x 0)) (hall pause) := by
  simp only [glide,div_eq_mul_inv]
  exact ((RegularZ.const _).mul (.apply RegularZ.id' 0)).mul (.const _)

lemma roll_reg : RegularZ pause (fun x => roll (x 0)) (hall pause) := by
  have a : RegularZ pause (fun x => angle (x 0)) (hall pause) := by
    simp only [angle,wire,div_eq_mul_inv]
    exact ((RegularZ.const _).mul ((RegularZ.id'.apply 0).mul (.const _))).neg
  have f : RegularZ pause (fun x => fly (x 0)) (hall pause) := by
    simp only [fly,div_eq_mul_inv]
    exact (glide_reg.mul (.const _)).smul (.const _)
  refine (tumble_reg.comp f (by simp) ?_).mul (turn_regular.comp a (by simp) ?_)
  · intro x _ y hy
    change High 0 (fly _ - fly _)
    rw [fly,fly,← sub_smul,← sub_div, glide,glide,←sub_div,←mul_sub]
    have rate₀ := recover (rate_blue.mono (by tax : 0 ≤ blue)) Price.one
    have p := (High.apply hy 0).price
    exact (psmull (pdivl (pdivl (pmulr rate₀ p) stamp_time.low)
      (show Low 0 (2:K) by zprice [])) wind).high (by tax)
  · intro x _ y hy
    change High 0 (angle _ - angle _)
    rw [angle,angle,neg_sub_neg,← mul_sub,wire,wire,←sub_div]
    exact (pmulr (omega_price.mono (by tax)) (pdivl (High.apply hy 0).price.sub_symm R.lam_price.low)).high (by tax)

lemma sail_reg : RegularZ pause sail (hall pause) where
  lifts := lifts_ktx glide_reg.lifts (roll_reg.lifts.mulVec (lifts_space clear.wide.lifts))
  hol _ hx _ a h := (glide_reg.hol _ hx a h).ktx
    (arc_vec (roll_reg.hol _ hx a h) (clear.wide.hol _ hx a h).ksp)

lemma sail_jac (hx : x ∈ hall pause) (h : Price 0 (x 0)) :
    Price (tie - pause) (Jac sail x - Jac glass.map x) :=
  jac_gap (sail_reg.hol _ hx) (clear.wide.hol _ hx) (fun _ hy =>
    sail_gap (disc_band hx hy) (recover ((High.apply hy 0).price.mono (by tax)) h))

lemma sail_canvas (hx : x ∈ hall pause) (h : Price 0 (x 0)) :
    Price (tie - pause) (R.canvas (sail x) - R.canvas (glass.map x)) :=
  ((R.canvas_reg.hol _ (clear.maps hx)).price_sub_disc
    (fun _ hy => R.canvas_cost (disc_band (clear.maps hx) hy))
    ((sail_gap hx h).high (by tax)) mem_disc_self (sail_gap hx h)).mono (by rarith)

/-! ## Comparison -/

lemma porch_band : hall porch ⊆ hall pause := band_anti (by tax)

lemma tube_time (hx : x ∈ TraceData.tube) : Price 0 (x 0) :=
  (show Price 0 (2:K) by zprice []).of_abs_le (hx.2.trans (le_abs_self _))

lemma sail_close (hx : x ∈ TraceData.tube) : Price silver (sail x - x) :=
  have h := porch_band hx.1
  ((sail_gap h (tube_time hx)).mono (by tax)).sub_trans (glass_gap h (tube_time hx))

lemma sail_time (hx : x ∈ TraceData.tube) : |sail x 0| ≤ 5 := by
  have a := (sail_close hx).apply 0
  rw [Pi.sub_apply] at a
  have h := (a.high (by tax)).abs_lt ExactPrice.one.low
  rw [abs_one] at h
  rw [← sub_add_cancel (sail x 0) (x 0)]
  exact (abs_add_le _ _).trans ((add_le_add h.le hx.2).trans (by norm_num))

lemma through_stamp (hx : x ∈ hall porch) : toDisk x ∈ Stamp.band := by
  have h := through (by tax : 0 ≤ bar) (band_anti (by tax) hx)
  rw [Set.mem_ofPred_eq,srad_krad] at h
  exact h

lemma pump_gap (hx : x ∈ hall porch) (t : |x 0| ≤ 5) :
    Price tie (pullback toDisk Stamp.g x - R.canvas x) := by
  rw [canvas,dye_pull,dye_pull,← dye_sub]
  apply dye_price (Transit.price_jac (hall_base (porch_band hx)))
  exact SpanTheory.gap _ (through_stamp hx) t

lemma compare (hx : x ∈ TraceData.tube) :
    Price (tie-pause) (pullback sail (pullback toDisk Stamp.g) x - fill x) := by
  have b := porch_band hx.1
  refine dye_err (by tax) (clear.jac_cost b) (R.canvas_cost (clear.maps b))
    (sail_jac b (tube_time hx)) ?_
  exact ((pump_gap (hall_same hx.1 (sail_radius x)) (sail_time hx)).mono (by tax)).sub_trans
    (sail_canvas b (tube_time hx))

lemma vacuum (hx : srad x ≤ 0.24) :
    IsUnit (phys fill x).det ∧ EE.Spot.ricci (phys fill) x + (3 : K) • phys fill x = 0 := by
  have a := K.abs_sin_le_abs (K.pi/2)
  rw [K.sin_pi_div_two,abs_one,abs_of_pos (half_pos K.pi_pos)] at a
  have h : Air (-3) (phys fill) x := clear.air (hx.trans_lt (lt_of_lt_of_le (by norm_num) a))
  rw [h.ricci,neg_smul,neg_add_cancel]
  exact ⟨h.metric.det_ne.isUnit,rfl⟩

lemma snow : 0.44 * s 600 = white := by change (0.44:ℝ) * lumen = _; unfold white; ring

lemma input : TraceInput where
  regular := (clear.regular.weaken (by tax : pause ≤ porch)).mono porch_band
  symm _ hx := clear.symm (porch_band hx)
  even x hx := by
    have h := clear.mirror (porch_band hx) glass_parity
    rw [dye,transpose_parityM] at h
    exact h
  close _ hx := by rw [snow]; exact clear.gap (porch_band hx.1)
  center {t} _ := (center t).mono (by rw [mul_comm]; change life-limit ≤ _; tax)
  vacuum h _ := vacuum h
  b_regular := (sail_reg.weaken (by tax : pause ≤ porch)).mono (fun _ h => porch_band h.1)
  b_zero := sail_zero
  b_even x _ := sail_even x
  b_radius x _ := sail_radius x
  b_guide _ := sail_guide
  b_close _ h := (sail_close h).mono (by rw [snow]; tax)
  rate_high := rate_blue.high (by tax)
  spin_high := spin_blue.high (by tax)
  compare _ h := (compare h).mono fort.2.2.2.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Bridge.Race.traceData
  SmoothBranching.ADS.Screen.Bridge.Race.sync SmoothBranching.ADS.Screen.Bridge.Race.input

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Race
