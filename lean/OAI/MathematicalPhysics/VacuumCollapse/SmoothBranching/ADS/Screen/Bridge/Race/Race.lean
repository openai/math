module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Shuttle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Span
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SoloTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Voice.GeoVoiceOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Installing the body gauge

Use the gauge for the rounded station at the distinguished dial.
Here we make the choice (including a rounding to close the loop),
and take delivery of the extracted fields.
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

lemma admit_run : Enabled Beacon.pilot (c 114) Draw.topPlan Dress.speed
    (Draw.target Dress.z₀) (some Draw.marks) Draw.χ :=
  DrawOK.enabled DressBasic.vol (DialTier.top _)

lemma controlled : Soloed Beacon.pilot (c 114) Draw.topPlan Dress.speed
    (Draw.target Dress.z₀) (some Draw.marks) Draw.χ := SoloTheory.soloed admit_run

lemma freely : Soloed Beacon.pilot (c 114) Draw.topPlan Dress.speed
    (Draw.target Dress.z₀) none 0 := SoloTheory.soloed admit_run.unmarked

def unrounded : Shuttle where
  k := c 114
  P := Draw.topPlan
  σ := Dress.speed
  p := Draw.target Dress.z₀
  q := Beacon.pilot
  b := lead Beacon.pilot Draw.topPlan.s Dress.speed (Draw.target Dress.z₀)
  a := solo Beacon.pilot Draw.topPlan.s Dress.speed (Draw.target Dress.z₀) none 0
  reader := Solo.reader Beacon.pilot
  offset := 0
  tiny := .zero
  rim := haze * c 135
  deep := by price []
  top := by price []
  base := admit_run.unmarked
  run := freely.cast
  inside := freely.quiet.toInside
  clean := (CollarTheory.ledger freely.quiet.toInside).load_off.symm.trans freely.quiet.van

def overshoot (v : K) :=
  (K.floor (v * Dress.D / 2) - v * Dress.D / 2) * 2 / Dress.D

lemma bump_price (v) : Price (5*life) (overshoot v) := by
  have a (x : K) : Price 0 (K.floor x - x) := by
    apply Price.one.of_abs_le
    rw [abs_of_nonpos (sub_nonpos.mpr x.floor_le),neg_sub,abs_one,sub_le_iff_le_add']
    exact x.lt_floor_add_one.le
  unfold overshoot
  zprice [a (v * Dress.D / 2), DressBasic.timing.price]

lemma bump_closed (v) : IntK ((v + overshoot v)*Dress.D/2) := by
  rw [overshoot,add_mul,div_mul_cancel₀ _ DressBasic.timing.pos.ne',
    add_div,mul_div_cancel_right₀ _ two_ne_zero,add_sub_cancel]
  exact IntK.floor _

/-- Gauge parameters for the final body. -/
def R : Shuttle :=
  { unrounded with offset := overshoot unrounded.yaw, tiny := bump_price _ }

lemma closed : IntK (R.yaw * Dress.D / 2) := by
  have h : R.yaw = unrounded.yaw + overshoot unrounded.yaw :=
    congrArg (· + overshoot unrounded.yaw) (add_zero _).symm
  rw [h]; exact bump_closed _

lemma closure : R.Loop Dress.D :=
  ⟨DressBasic.timing.pos,by
    rw [show Dress.D = Dress.D/2 + Dress.D/2 by rw [add_halves]]
    exact DressBasic.timing.even.add DressBasic.timing.even,
    closed⟩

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

/-! ## Budget and timing -/

abbrev limit := haze * (c 180 : ℝ)
abbrev distant := Voice.distantFee
abbrev bendFee := haze * (c 170 : ℝ)
abbrev fine := (s 840 : ℝ)
abbrev bandYaw := (s 260 : ℝ)
abbrev bandTime := (c 190 : ℝ)
abbrev white := 44*lumen / 100
abbrev blue := 0.436 * lumen
abbrev silver := 45*lumen / 100

lemma costs :
    100000 * R.k ≤ bandTime ∧
    bandTime ≤ bandYaw ∧
    100000 * R.fee ≤ distant ∧
    distant ≤ bendFee ∧
    100000*bendFee ≤ limit ∧
    100000*limit ≤ lumen ∧
    100000*life ≤ fine ∧
    blue = 436*lumen / 1000 := by
  unfold fee
  rw [show blue = 436*lumen / 1000 by unfold blue; ring]
  rw [show R.rim = haze * c 135 from rfl, show R.k = (c 114:ℝ) from rfl]
  price []

scoped macro "tariff" : tactic => `(tactic| rarith [R.size, costs, (show silver = 45*lumen/100 from rfl),
    (show white = 44*lumen/100 from rfl)])

lemma speed : Price (9*lumen/10) R.σ :=
  R.base.speed.mono (by price [])

lemma axes : R.Q = Draw.Q Dress.z₀ := R.run.axes

lemma silverQ : Price silver (R.Q - 1) := by
  rw [axes,show silver = 0.45*lumen by unfold silver; ring]
  exact DrawOK.Q_near DressBasic.vol

lemma yaw_blue : Price blue R.yaw := R.yaw_price.mono (by tariff)
lemma lam_blue : Price blue (R.lam-1) := R.lam_one.mono (by tariff)

abbrev beat := R.lam * K.pi
abbrev yaw := R.yaw * K.pi
abbrev spin := -(R.σ.Ω 2 + R.yaw) / R.lam
abbrev rate := (1+R.σ.d0) / R.lam

lemma omega_price : Price (9*lumen/10) (R.σ.Ω 2) := speed.2.1.apply 2

lemma spin_blue : Price blue spin :=
  (pdivl (omega_price.add R.yaw_price).neg R.lam_price.low).mono (by tariff)

lemma rate_blue : Price blue (rate - 1) := by
  rw [rate, div_sub_one R.lam_price.ne_zero,
    show 1 + R.σ.d0 - R.lam = R.σ.d0 - (R.lam-1) by abel]
  exact (pdivl (speed.1.sub R.lam_one) R.lam_price.low).mono (by tariff)

lemma seat [Seat] [Stamp] [SpanTheory] :
    Price (0.8 * life) (beat - Seat.t) := by
  have a := pmull R.lam_dif (show Price 0 K.pi by zprice [])
  rw [sub_mul] at a
  apply Price.sub_trans (a.mono (by rw [show (0.8:ℝ) = 8/10 by norm_num]; tariff))
  exact SpanTheory.seat.mono (by price [])

lemma cycle_eq (j) : R.cycle j = (j*beat,j*yaw) := by
  rw [beat,yaw,mul_comm j,mul_comm j,mul_assoc,mul_assoc R.yaw]; rfl

/-! ## Second order field at the pilot -/

def mist (s : K) := R.fog (s,0)
def ray (s : K) := R.twig (s,0)

lemma ray_low : ∃ s, mon (lumen+c 170) ≤ K.sqrt (ray s ⬝ᵥ ray s) := by
  apply R.twig_low (show lumen + c 169 < _ by price [])
  simp only [nest,axes]
  exact DrawOK.electric

lemma foggy (s) :
    Tide.Foggy R.q (haze * c 140) (lumen - c 170) (0.4*life)
      (haze*c 160) (mist s) (ray s) := by
  apply winter closure
  · price []
  · change _ ≤ lumen - (c 121 : ℝ) * c 114
    price []
  · unfold fee
    rw [show R.rim = haze * c 135 from rfl]
    price []

lemma mist_lifts : LiftsOn (Function.uncurry mist) (Set.univ ×ˢ extAF R.w) :=
  compose_mote R.fog_lifts (LiftsOn.id.fst.pair (.const 0)) LiftsOn.id.snd (fun _ h => h.2)

lemma mist_cycle (s j) (h : IntK j) :
    Set.EqOn (Tide.swirl (j*yaw) (mist (s+j*beat))) (mist s) (extAF R.w) := by
  intro x hx
  rw [mist,← R.fog_angle hx,mist,← R.fog_cycle h hx (s,0),cycle_eq,
    Prod.mk_add_mk,Prod.mk_add_mk,add_zero]

lemma mist_hol (s x) (hx : x ∈ extAF R.w) :
    Hol (fun p : Mark => Tide.swirl p.2 (mist p.1) x)
      (disc bandTime s ×ˢ disc bandYaw 0) := by
  simp only [mist,← R.fog_angle hx,Prod.mk_add_mk,add_zero,zero_add]
  exact (fog_hol hx (s,0)).mono fun _ h =>
    High.pair ((mem_disc.mp h.1).mono (by tariff)) ((mem_disc.mp h.2).mono (by tariff))

lemma ray_repeat (s j) (h : IntK j) :
    ray (s+j*beat) ⬝ᵥ ray (s+j*beat) = ray s ⬝ᵥ ray s :=
  R.twig_repeat h (by rw [cycle_eq])

lemma ray_reg : RegularZ bandTime ray Set.univ where
  lifts := R.twig_regular.lifts.comp (LiftsOn.id.pair (.const 0))
    (fun _ _ => subset_kThick (Set.mem_univ _))
  hol s _ := (R.twig_regular.hol (s,0) trivial).comp (Hol.id.pair (.const 0)) (fun _ h =>
    High.pair ((mem_disc.mp h).mono (by tariff)) (by rw [sub_self]; exact High.zero))

/-! ## Tapering the frame

Taper the tiny spatial and temporal motions away from the center,
retaining the long-term yaw and constant time scale all the way to
the wall. The taper of the constant rotation uses a rational
orthogonal interpolation.
-/

def lineQ (x : K) := 1 + x • (R.Q - 1)

def half (x : K) := 2⁻¹ * (1 + x)

def warpQ (x : K) := lineQ (half x) * (lineQ (1-half x))⁻¹

lemma line_price {x} (h : Price 0 x) : Price silver (lineQ x - 1) := by
  rw [lineQ,add_sub_cancel_left]; exact psmulr h silverQ

lemma line_cost {x} (h : Price 0 x) : Price 0 (lineQ x) :=
  recover ((line_price h).mono (by tariff)) Price.one

lemma line_det {x} (h : Price 0 x) : ExactPrice 0 (lineQ x).det := by
  exact exact_move (by rw [Matrix.det_one]; exact ExactPrice.one)
    ((det_gap (by tariff) Price.one (line_price h)).high (by tariff))

lemma half_cost {x} (h : Price 0 x) : Price 0 (half x) := by unfold half; zprice [h]

lemma warp_zero : warpQ 0 = 1 := by
  rw [warpQ,show 1-half 0 = half 0 by unfold half; norm_num]
  exact Matrix.mul_nonsing_inv _ (line_det (half_cost .zero)).ne_zero.isUnit

lemma warp_one : warpQ 1 = R.Q := by
  rw [warpQ,show half 1 = 1 by unfold half; norm_num]
  simp [lineQ]

lemma line_eq (x) :
    (lineQ x)ᵀ * lineQ x = (lineQ (1-x))ᵀ * lineQ (1-x) := by
  have m (z : K) : lineQ z = (1-z) • 1 + z • R.Q := by
    rw [lineQ,smul_sub,sub_smul,one_smul]; abel
  rw [m,m,sub_sub_cancel]
  simp only [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,add_mul,mul_add,
    smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one,R.Q_orth,smul_smul,mul_comm x (1-x)]
  abel

lemma warp_orth {x} (h : Price 0 x) : (warpQ x)ᵀ * warpQ x = 1 := by
  have i := Matrix.mul_nonsing_inv _ (line_det (Price.one.sub (half_cost h))).ne_zero.isUnit
  rw [warpQ,Matrix.transpose_mul,mul_assoc,← mul_assoc (lineQ _)ᵀ,line_eq,
    mul_assoc, i,mul_one,← Matrix.transpose_mul,i,Matrix.transpose_one]

lemma warp_price {x} (h : Price 0 x) : Price silver (warpQ x - 1) := by
  have a := half_cost h
  have b := Price.one.sub a
  rw [warpQ]
  convert pmull ((line_price a).sub_trans (line_price b).sub_symm)
    (((line_cost b).matrix_invZ (line_det b).low).mono (by simp)) using 1
  rw [sub_mul,Matrix.mul_nonsing_inv _ (line_det b).ne_zero.isUnit]

lemma warp_arc {f} (a : Arc f) (h : ∀ z ∈ delta, Price 0 (f z)) :
    Arc (fun z => warpQ (f z)) := by
  have l {g} (b : Arc g) : Arc (fun z => lineQ (g z)) :=
    (Arc.const _).add (b.smul (.const _))
  have t : Arc (fun z => half (f z)) := (Arc.const _).mul ((Arc.const _).add a)
  have d z hz := line_det (Price.one.sub (half_cost (h z hz)))
  exact (l t).mul ((l ((Arc.const 1).sub t)).matrix_invZ
    (fun z hz => (d z hz).price) (d _ zero_mem_delta).low)

variable {A B : Type} [Reps A B] {S : Set A}

lemma lifts_inverse {f : A → KMat 3 3} (l : LiftsOn f S) (h : ∀ z ∈ S, (f z).det ≠ 0) :
    LiftsOn (fun z => (f z)⁻¹) S :=
  let ⟨g,u⟩ := l
  ⟨fun z => (g z)⁻¹, fun z hz _ xr => (u hz xr).inv_mat (h z hz)⟩

lemma warp_lifts {f} (a : LiftsOn f S) (h : ∀ z ∈ S, Price 0 (f z)) :
    LiftsOn (fun z => warpQ (f z)) S := by
  have l {g} (b : LiftsOn g S) : LiftsOn (fun z => lineQ (g z)) S :=
    (LiftsOn.const _).add (b.smul (.const _))
  have t : LiftsOn (fun z => half (f z)) S := (LiftsOn.const _).mul ((LiftsOn.const _).add a)
  exact (l t).mul (lifts_inverse (l ((LiftsOn.const 1).sub t))
    (fun z hz => (line_det (Price.one.sub (half_cost (h z hz)))).ne_zero))

/-! ### Rotation with profile

`a` is the taper and `b` determines how deep in radius we are.
At b = 1 we have the full (spatial-argument-independent)
rotation in the pure pane covered by the fill. -/

def yawM (t : K) := turntable (R.yaw * t)
def yawRev (t : K) := turntable (-(R.yaw * t))

def latchArg (a b t : K) := -((a*b) • R.α t)

def wing (a b t : K) :=
  warpQ a * (Tip.pinion (latchArg a b t) * turntable (-R.angle a t))

lemma wing_orth {a} (ha : Price 0 a) (b t) : (wing a b t)ᵀ * wing a b t = 1 :=
  orth_mul (warp_orth ha) (orth_mul (Tip.pinion_orth _) (turn_orth _))

lemma yaw_cost (t) : Price 0 (yawRev t) := turn_price _

lemma wing_zero (b t) : wing 0 b t = yawRev t := by
  rw [wing,warp_zero,latchArg,zero_mul,zero_smul,neg_zero,Tip.pinion_zero,one_mul,one_mul,
    Shuttle.angle,zero_mul,add_zero]
  rfl

lemma yaw_motion {t u} (h : Price 0 (t-u)) : Price silver (yawRev t - yawRev u) := by
  apply turn_sub (by tariff)
  rw [neg_sub_neg, ← mul_sub]; exact (pmull R.yaw_price h.sub_symm).mono (by tariff)

lemma latchArg_price {a b} (ha : Price 0 a) (hb : Price 0 b) (t) :
    Price silver (latchArg a b t) :=
  (psmulr (pmulr ha hb) (R.price_alpha t)).neg.mono (by tariff)

lemma wing_err {a b} (ha : Price 0 a) (hb : Price 0 b) (t) :
    Price silver (wing a b t - yawRev t) := by
  rw [← one_mul (yawRev t)]
  refine pmaterr (orth_price (warp_orth ha)) (yaw_cost t) (warp_price ha) ?_
  rw [← one_mul (yawRev t)]
  refine pmaterr (Tip.pinion_price _) (yaw_cost t) ?_ ?_
  · rw [←Tip.pinion_zero]
    exact pinion_sub (by tariff) .zero (by rw [sub_zero]; exact latchArg_price ha hb t)
  · apply turn_sub (by tariff)
    rw [neg_sub_neg]
    exact (R.angle_err ha t).sub_symm.mono (by tariff)

lemma wing_cycle {j} (hj : IntK j) (a b t) :
    wing a b (t + K.pi*j) = wing a b t * turntable (-(R.yaw*(K.pi*j))) := by
  rw [wing,wing,R.angle_period _ _ _ hj,neg_add,turn_add,mul_assoc,mul_assoc,
    latchArg,Shuttle.α,R.picture.tilt.period _ _ hj]
  rfl

scoped notation "pause" => (2*R.k)

lemma wing_arc {a b t} (ha : Arc a) (hb : Arc b) (ht : Arc t)
    (pa : ∀ z ∈ delta, Price 0 (a z)) (pb : ∀ z ∈ delta, Price 0 (b z))
    {u} (m : Set.MapsTo t delta (disc pause u)) :
    Arc (fun z => wing (a z) (b z) (t z)) := by
  have n := ((Arc.const R.yaw).mul ht).add (ha.mul (R.roll_hol u ht m))
  refine (warp_arc ha pa).mul (Arc.mul ?_ (turn_hol (-R.angle 1 u) n.neg ?_))
  · refine Tip.pinion_hol Price.zero (((ha.mul hb).smul (R.alpha_hol u ht m)).neg) ?_
    intro z hz
    rw [mem_disc,sub_zero]; exact (latchArg_price (pa _ hz) (pb _ hz) _).high (by tariff)
  · intro z hz
    rw [mem_disc,neg_sub_neg]
    exact (R.angle_sub .one (pa _ hz)
      ((High.price (m hz)).sub_symm.mono (by tariff))).high (by tariff)

lemma wing_lifts {a b t} (ha : LiftsOn a S) (hb : LiftsOn b S) (ht : LiftsOn t S)
    (pa : ∀ z ∈ S, Price 0 (a z)) :
    LiftsOn (fun z => wing (a z) (b z) (t z)) S :=
  have n := ((LiftsOn.const R.yaw).mul ht).add
    (ha.mul (R.roll_bell.lifts.comp ht (fun _ _ => Set.mem_univ _)))
  (warp_lifts ha pa).mul
    ((Tip.pinion_lifts.comp
      (((ha.mul hb).smul (R.picture.tilt.lifts.comp ht (fun _ _ => Set.mem_univ _))).neg)
      (fun _ _ => Set.mem_univ _)).mul
    (turn_lifts.comp n.neg (fun _ _ => Set.mem_univ _)))

/-! ### Fill -/

def cut (r : K) := K.smoothTransition (2 - 16*r^2)
def mask (x : KV 4) := cut (srad x)

lemma cut_near {r : K} (h : |r| ≤ 0.25) : cut r = 1 :=
  K.smoothTransition.one_of_one_le (by
    linarith only [sq_le_sq.mpr (h.trans (le_abs_self _))])

lemma cut_far {r : K} (h : 0.4 ≤ r) : cut r = 0 :=
  K.smoothTransition.zero_of_nonpos (by
    linarith only [pow_le_pow_left₀ (by norm_num) h 2])

lemma cut_price (r) : Price 0 (cut r) := Price.smoothTransition _

lemma arc_cut_sq {f : K → K} (a : Arc (fun z => f z ^ 2)) (p : ∀ z ∈ delta, Price 0 (f z)) :
    Arc (fun z => cut (f z)) := by
  have u z (h : z ∈ delta) : Price 0 (2 - 16*f z^2) := by zprice [p z h]
  exact ((Arc.const 2).sub ((Arc.const 16).mul a)).smoothTransition
    (fun _ h => (u _ h).sub (u _ zero_mem_delta))

lemma cut_lifts : Lifts cut :=
  ((LiftsOn.const 2).sub ((LiftsOn.const 16).mul (LiftsOn.id.pow 2))).smoothTransition

variable {x y : KV 4}

lemma hall_base (hx : x ∈ hall pause) : x ∈ hall 0 := band_anti (by tariff) hx

lemma mask_hol : Hol mask (hall 0) := by
  refine fun _ a m => arc_cut_sq ?_ (fun _ h => price_srad_iff.mpr (space_hall (m h)))
  simp only [srad_sq]
  exact (((a.apply 1).pow 2).add ((a.apply 2).pow 2)).add ((a.apply 3).pow 2)

lemma mask_lifts : Lifts mask := by
  unfold mask cut
  simp only [srad_sq]
  have h (i : Fin 4) : Lifts (fun x : KV 4 => x i ^ 2) := (LiftsOn.id.apply i).pow 2
  exact ((LiftsOn.const 2).sub
    ((LiftsOn.const 16).mul (((h 1).add (h 2)).add (h 3)))).smoothTransition

lemma mask_price (x) : Price 0 (mask x) := cut_price _

def old (x : KV 4) := R.lab (mask x) (x 0)

lemma old_lifts : Lifts old := R.bob_good.lifts mask_lifts (LiftsOn.id.apply _) (fun _ _ => mask_price _)

lemma old_arc {f} (a : Arc f) (h : Set.MapsTo f delta (hall 0)) {t}
    (m : ∀ z ∈ delta, f z 0 ∈ disc pause t) :
    Arc (fun z => old (f z)) :=
  R.bob_good.arc (mask_hol a h) (a.apply 0) (fun _ _ => mask_price _) (@m)

lemma old_disc (h : y 0 ∈ disc pause (x 0)) : old y ∈ disc pause (old x) :=
  R.lab_mem (mask_price _) (mask_price _) h

lemma old_gap (h : Price 0 (y 0-x 0)) :
    Price (9*lumen/10) (old y - old x - (y 0-x 0)) :=
  ((R.lab_change (mask_price _) (mask_price _) h).mono (by tariff)).sub_trans (R.div_lapse h)

def glass : Shuttle.Frame where
  time := old
  basis x := wing (mask x) 1 (old x)

lemma clear : R.Good glass where
  orth _ := wing_orth (mask_price _) _ _
  clock _ h := (old_gap ((High.apply h 0).price.mono (by tariff))).mono (by tariff)
  change _ h := by
    have t := yaw_motion ((High.price (old_disc (High.apply h 0))).mono (by tariff))
    exact (((wing_err (mask_price _) .one _).sub_trans t).sub_trans
      (wing_err (mask_price _) .one _).sub_symm).mono (by tariff)
  wide := by
    have t : RegularZ pause old (hall pause) :=
      ⟨old_lifts.mono (Set.subset_univ _), fun _ hx _ a m =>
        old_arc a (fun _ h => hall_base (disc_band hx (m h)))
          (fun _ h => High.apply (m h) 0)⟩
    exact frame_wide t
      ⟨(wing_lifts mask_lifts (.const _) old_lifts (fun _ _ => mask_price _)).mono
        (Set.subset_univ _), fun _ hx _ a m =>
          wing_arc (mask_hol a (fun _ h => hall_base (disc_band hx (m h))))
            (.const _) (t.hol _ hx a m) (fun _ _ => mask_price _)
            (fun _ _ => .one) (fun _ h => old_disc (High.apply (m h) 0))⟩

def fill := R.sheet glass

lemma glass_parity (x) : glass.map (parity x) = parity (glass.map x) := by
  simp only [glass,Shuttle.Frame.map,old,mask,srad_parity]
  rw [parity,parity,ksp_ktx,ksp_ktx,Matrix.mulVec_neg]
  rfl

lemma old_div (x) : Price (life-R.fee) (old x - x 0 / R.lam) :=
  R.lab_err (mask_price x) _

lemma old_zero : Price (life-R.fee) (old 0) := by
  simpa only [Pi.zero_apply,zero_div,sub_zero] using old_div 0

lemma old_price (h : Price 0 (x 0)) : Price 0 (old x) :=
  recover ((old_div x).mono (by tariff)) (pdivl h R.lam_price.low)

lemma old_gap_time (h : Price 0 (x 0)) : Price silver (old x - x 0) := by
  have a := old_gap (x := 0) (y := x) (by simpa using h)
  rw [Pi.zero_apply,sub_zero,sub_right_comm] at a
  exact recover (a.mono (by tariff)) (old_zero.mono (by tariff))

lemma yaw_self {t : K} (h : Price 0 t) : Price silver (yawRev t - 1) := by
  rw [yawRev,← turn_zero]
  apply turn_sub (by tariff)
  rw [sub_zero]
  exact (pmull (R.yaw_price.mono (by tariff)) h).neg

lemma glass_gap (hx : x ∈ hall pause) (t : Price 0 (x 0)) :
    Price silver (glass.map x - x) := by
  rw [←ktx_ksp (glass.map x - _), Pi.sub_apply,ksp_sub,Shuttle.Frame.map,
    ktx_zero,ksp_ktx]
  apply (old_gap_time t).ktx
  have e := (wing_err (mask_price x) .one _).sub_trans (yaw_self (old_price t))
  simpa only [glass, Matrix.sub_mulVec, Matrix.one_mulVec,add_zero] using
    e.mulVec (space_hall (hall_base hx))

lemma cut_glow (hx : x ∈ glow) : mask x = 1 :=
  cut_near (by
    have a : ExactPrice 0 (0.25:K) := by zprice []
    simpa only [abs_of_pos (by norm_num : (0:K) < 0.25)] using (High.abs_lt hx a.low).le)

lemma glass_fleet (hx : x ∈ glow) : glass.map x = (R.fleet 0).map x := by
  simp only [glass,Shuttle.Frame.map,old,cut_glow hx,wing,warp_one,latchArg,
    one_mul,one_smul,fleet,helm,tiltAt,bearing,hand,plus,Prod.fst_zero,
    Prod.snd_zero,zero_add,zero_sub]

lemma fill_live (hx : x ∈ glow) : fill x = R.sheet (R.fleet 0) x :=
  pull_eq _ (clear.at_hall (hall_of_high hx))
    ⟨0, fun _ h => glass_fleet (thick_glow ⟨_,hx,h⟩)⟩

lemma center (t) : Price (life-R.fee) (fill (axis t) - keta 4) := by
  rw [fill_live (axis_glow _)]
  have p := R.live_axis 0 t
  rw [live,raw,KCanvas.phys,KCanvas.factor, show srad (axis t) = 0 from rad_line _,K.cos_zero,one_pow,
    inv_one,one_smul] at p
  exact p

lemma fill_gap (hx : x ∈ hall pause) (h : srad x ≠ 0) :
    Price blue (fill x - keta 4 - Voice.bend x) := by
  rw [sub_sub, show _ + Voice.bend x = _ from (Transit.formula (hall_base hx) h).symm]
  exact (clear.gap hx).mono (by tariff)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Race
