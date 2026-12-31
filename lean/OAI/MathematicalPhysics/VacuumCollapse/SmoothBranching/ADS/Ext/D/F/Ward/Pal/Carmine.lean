module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.PalPlate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Rail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRadar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Radial calibration of the connector waves

ADS `demit`. We choose the two launch traces in each complementary
pair of wires. The leading quadratic flow (estimated here given `Red`
observations) then gives a signed difference of squares, so we can
record the desired flow address.

## Polarizations
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal.Carmine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Spool Logic T.Glide
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

open scoped XPay ZoomCalc.ZMove ZoomCalc.ZMove.Side

open ZoomCalc.KC (cmat cvec)

section
omit [Request] [Design] [Forecast]

variable {r frame : RealM} {k : K4}

abbrev button (r frame : RealM) (k : K4) :=
  Pit.pol (cmat r) (cmat frame) (cvec k) 0

theorem button_real :
    (button r frame k).map conj = button r frame k := by
  have a (i j) : conj (Pit.screen (cmat frame) i j) = Pit.screen (cmat frame) i j := by
    simp [Pit.screen]
  have b (j) : conj (Pit.back (cmat frame) j) = Pit.back (cmat frame) j := by
    simp [Pit.back]
  have c (i j) :
      conj (Pit.co (cmat r) (cmat frame) (cvec k) i j) =
      Pit.co (cmat r) (cmat frame) (cvec k) i j := by
    simp [Pit.co, Pit.wing, Pit.pitch, Pit.gain, Matrix.mulVec, dotProduct, a, b]
  ext i j : 1
  simp [button, Pit.pol, SW.pols, Matrix.vecMulVec_apply, c]

/-- The first polarization is exactly TT, even with a non-null
covector. Orthogonality to `back` lets us pass from `nullify`. -/
theorem calibrated [SW.Theory] (G : Pit.Gram (cmat r) (cmat r⁻¹) (cmat frame))
    (h : Pit.gain (cmat frame) (cvec k) ≠ 0) :
    TT r k (button r frame k) ∧ norm r (button r frame k) = 2 := by
  have F := G.frame h
  constructor
  · obtain ⟨⟨a,b⟩,c,d⟩ := F.tt 0
    refine ⟨a,d,?_⟩
    rw [Pit.nullify, Matrix.mulVec_sub, Matrix.mulVec_smul, G.raise_lower,
      Matrix.mulVec_sub, Matrix.mulVec_smul, b, smul_zero, sub_zero,
      Pit.normalized, Matrix.mulVec_smul, Matrix.mulVec_smul] at c
    exact (smul_eq_zero.mp c).resolve_left (inv_ne_zero h)
  · rw [norm, button_real, EE.pair_comm]
    have p := F.read 0 0
    rw [SW.readTT, Pit.half_eq, inv_mul_eq_iff_eq_mul₀ (by norm_num)] at p
    rw [p]
    simp

end

/-! ## Connector geometry -/

variable (v : f.Usable) {j : f.Inside} {t y : K}

abbrev label (f : Gateway) (j : f.Inside) : f.register.Label := .note (.inr j) 1

abbrev seat (f : Gateway) (y : K) : Place := (0, f.center, y)

abbrev Active (f : Gateway) (j : f.Inside) (y : K) : Prop :=
  f.NoteStage (.inr j) (seat f y)

abbrev Outer (f : Gateway) (j : f.Inside) (t y : K) : Prop :=
  (f.inside j).Outer f.c (t,y)

def covector (f : Gateway) (j : f.Inside) (y : K) : K4 :=
  f.road.momentum (label f j) (seat f y)

def shaft (f : Gateway) (j : f.Inside) (y : K) : K4 :=
  pen f • covector f j y

def ref (f : Gateway) (y : K) : RealM := f.c.gp (seat f y)

def frame (f : Gateway) (y : K) := Geo.frame (ref f y) false

def field (f : Gateway) (j : f.Inside) (y : K) :=
  button (ref f y) (frame f y) (covector f j y)

def speed (f : Gateway) (j : f.Inside) (y : K) : K :=
  sign f j * ((ref f y)⁻¹ *ᵥ shaft f j y) 2

def beta (f : Gateway) (j : f.Inside) (y : K) : K :=
  K.sqrt (-(ref f y).det) * 2 * 2 * speed f j y * (f.pip j y)^2

theorem seat_rock (f : Gateway) (y) : seat f y ∈ f.c.rock := rock f.center_fore

theorem sign_exact (f : Gateway) (j) : ExactPrice 0 (sign f j) := by
  unfold sign
  split <;> zprice []

theorem active_of_flag (h : (f.inside j).flag y ≠ 0) : Active f j y :=
  ⟨seat_rock f y, y,h, by change Price _ (y-y); rw [sub_self]; exact Price.zero⟩

include v

theorem sound (j) : (f.inside j).Sound f.c := v.won.orchestra.valid (.inr j)

theorem pip_outer (h : f.pip j y ≠ 0) (t) : Outer f j t y :=
  (v.won.pins.inner h t).outer

theorem active (h : Outer f j t y) : Active f j y :=
  active_of_flag (((sound v j).marked h).trans_ne one_ne_zero)

theorem unique {i} (h : Outer f i t y) (k : Outer f j t y) : i = j :=
  Sum.inr.inj (v.won.orchestra.solo (i := .inr i) (j := .inr j) h k)

theorem freq (j) :
    0 < f.road.freq (label f j) ∧ IntK (f.road.freq (label f j)) := by
  rw [Road.freq_note, Int.cast_one, one_mul]
  change 0 < (f.inside j).freq ∧ IntK (f.inside j).freq
  refine ⟨(sound v j).freq_pos, ?_⟩
  simpa [v.valid.mz_pos.ne'] using (sound v j).freq_int.mul v.valid.mz_int

theorem tempo (j) : 0 < f.road.tempo (label f j) := by
  rw [Road.tempo_note, Int.cast_one, one_mul]
  exact mul_pos (mul_pos (sound v j).tone_pos v.valid.regular.pocketUnit_pos) v.valid.regular.red_pos

theorem ref_eq (y) : ref f y = mat f f.center y := gp_eq v f.center_fore

theorem good (y) : Background (Wake.mist f) (cmat (ref f y)) :=
  ref_eq v y ▸ mat_good v f.center_fore y

theorem speed_pos (h : Active f j y) : 0 < speed f j y := by
  let u := here f.center y
  obtain ⟨_, _, R⟩ := v.rig.solo.note (.inr j)
  have e : covector f j y = f.road.tempo (label f j) • (f.inside j).cone f.c u :=
    (R _ h).ray 1 rfl
  rw [speed, ref_eq v, shaft, e, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc (pen f),
    mul_left_comm]
  exact mul_pos (mul_pos (mon_pos _) (tempo v _)) (v.won.pins.orientation j u h)

private theorem note (h : Active f j y) :
    ∃ q ∈ f.c.eKeys, f.c.TrueNote (f.road.momentum (label f j)) q (seat f y) :=
  let ⟨_,a,b⟩ := v.rig.solo.note (.inr j)
  ⟨_,a,(b _ h).note one_ne_zero⟩

theorem speed_lush (h : Active f j y) : Lush (chit f) (speed f j y) := by
  obtain ⟨q,⟨l,u⟩,R⟩ := note v h
  have H := (sign_exact f j).mul ((ExactPrice.mon f.c.ω).mul R.radial)
  refine ⟨speed_pos v h, ?_, ?_⟩ <;> rw [speed, shaft, Matrix.mulVec_smul]
  · exact H.low.mono (by xpay f.c.y.pos [And.intro l u])
  · exact H.price.mono (by xpay f.c.y.pos [And.intro l u])

theorem shaft_price (h : Active f j y) : Price (-nick f) (shaft f j y) := by
  obtain ⟨q,⟨l,u⟩,R⟩ := note v h
  exact ((Price.mon f.c.ω).smul R.price).mono (by xpay f.c.y.pos [And.intro l u])

private theorem gain (h : Active f j y) :
    Pit.gain (cmat (frame f y)) (cvec (covector f j y)) ≠ 0 ∧
    Price 0 (Pit.normalized (cmat (frame f y)) (cvec (covector f j y))) := by
  obtain ⟨q,_,R⟩ := note v h
  have e : ExactPrice q (Pit.gain (cmat (frame f y)) (cvec (covector f j y))) := by
    rw [show Pit.gain (cmat (frame f y)) (cvec (covector f j y)) =
        (Pit.gain (frame f y) (covector f j y) : K) from
      (Pit.map_gain (algebraMap K KC) _ _).symm]
    exact R.gain.ofK
  have p : Price q (cvec (covector f j y)) := fun i => (R.price i).ofK
  exact ⟨e.low.ne_zero, (e.inv.price.smul p).mono (by linarith)⟩

theorem field_price (h : Active f j y) : Price 0 (field f j y) :=
  Pit.price_pol (v.rig.rock.met.price (seat_rock f y))
    (fun i k => ((v.rig.rock.frame false).price (seat_rock f y) i k).ofK) (gain v h).2 0

theorem field_tt [SW.Theory] [Geo.MeridianTheory] (h : Active f j y) :
    TT (ref f y) (shaft f j y) (field f j y) ∧ norm (ref f y) (field f j y) = 2 :=
  let ⟨a,b⟩ := calibrated (Pit.gram_frame (v.rig.rock.close (seat_rock f y)) false)
    (gain v h).1
  ⟨a.scale _, b⟩

/-- Agreement at other slow coordinates. -/
theorem momentum {z : Place} (hx : z.2.1 = f.center) (h : Active f j z.2.2) :
    f.road.momentum (label f j) z = covector f j z.2.2 := by
  obtain ⟨_,_,R⟩ := v.rig.solo.note (.inr j)
  have e : tailXY (here f.center z.2.2) = z.2 := Prod.ext hx.symm rfl
  have hz : f.NoteStage (.inr j) z := by unfold Gateway.NoteStage; rw [← e]; exact h
  exact ((R _ hz).bridge _ e).trans ((R _ h).bridge _ rfl).symm

theorem k_eq {z : Place} (hx : z.2.1 = f.center) (h : Active f j z.2.2) :
    (pen f : KC) • ED.mom f.road (label f j) z = cvec (shaft f j z.2.2) := by
  rw [shaft, KC.cvec_smul, ← momentum v hx h]
  rfl

theorem field_eq {z : Place} (hx : z.2.1 = f.center) (h : Active f j z.2.2) :
    (ED.gauge f.c false z).pols (ED.mom f.road (label f j) z) 0 = field f j z.2.2 := by
  have e : f.c.gp z = ref f z.2.2 :=
    (gp_eq v (by rw [hx]; exact f.center_fore)).trans (by rw [hx, ref_eq v])
  change button (f.c.gp z) (Geo.frame (f.c.gp z) _) (f.road.momentum _ _) = _
  rw [e, momentum v hx h]
  rfl

theorem wireK {u : Spot} (hx : depth u = f.center)
    (h : (f.inside j).Outer f.c (f.c.slot u.2.1 u.2.2)) :
    Price (-nick f) ((pen f : KC) • ED.mom f.road (.note (.inr j) 1) (cyl f u).2.2) := by
  have a := active v h
  rw [k_eq v hx a]
  exact fun i => (shaft_price v a i).ofK

/-! ## Beta normalization

Each connector trace has a profile `pip`. Its flux weight with
the orientation sign included gives a nonnegative density `beta`.
The profile is one somewhere, on a width sufficient for our prices.
We normalize by its integrated weight to make paired launch responses
cancel.
-/

omit v in
theorem lift_sign (f : Gateway) : Lifts (sign f) := by
  suffices h : Lifts (fun b : Bool => if b then (-1 : K) else 1) from
    h.comp (.snd .id) (fun _ _ => trivial)
  exact lifts_standard _

omit v in
theorem beta_zero (e : f.pip j y = 0) : beta f j y = 0 := by
  simp [beta,e]

private theorem lift_active (S : Set (f.Inside × K)) (h : ∀ p ∈ S, Active f p.1 p.2) :
    LiftsOn (Function.uncurry (beta f)) S := by
  have l : LiftsOn (fun p => seat f p.2) S := by unfold seat; zmove
  have m : LiftsOn (fun p => ((Sum.inr p.1 : f.Carrier), seat f p.2)) S :=
    .pair (.inr (.fst .id)) l
  have k := v.rig.solo.note_lift.comp m (fun p hp => h p hp)
  have k' : LiftsOn (fun p => covector f p.1 p.2) S := by
    unfold covector label
    simpa only using k
  have r : LiftsOn (fun p => ref f p.2) S :=
    v.rig.rock.gp.lifts.comp l (fun _ _ => seat_rock f _)
  obtain ⟨rd,ri⟩ := lifts_det_inv r (fun _ _ => det_neg (good v _))
  unfold Function.uncurry beta speed shaft Matrix.mulVec dotProduct
  zmove [rd, ri, k', lift_sign f, v.won.portable.pip]
  all_goals exact fun _ _ => trivial

theorem lift_beta : Lifts (Function.uncurry (beta f)) := by
  have l : Lifts (fun p : f.Inside × K => (f.inside p.1).flag p.2) :=
    v.won.orchestra.flag.comp (.pair (.inr (.fst .id)) (.snd .id)) (fun _ _ => trivial)
  refine LiftsOn.glue₂ (DetectOn.ne l (.const 0)) (DetectOn.ne l (.const 1))
    (fun _ _ => (em _).symm.imp_right (fun h => h.trans_ne zero_ne_one))
    (lift_active v _ (fun _ hp => active_of_flag hp.2)) ?_
  refine (LiftsOn.const 0).congr (fun p hp => (beta_zero ?_).symm)
  by_contra e
  exact hp.2 ((sound v _).marked (pip_outer v e 0))

theorem nonneg (j y) : 0 ≤ beta f j y := by
  rcases eq_or_ne (f.pip j y) 0 with h|h
  · exact (beta_zero h).ge
  · unfold beta
    have a := speed_pos v (active v (pip_outer v h 0))
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (K.sqrt_nonneg _) (by norm_num))
      (by norm_num)) a.le) (sq_nonneg _)

theorem beta_floor (h : f.pip j y = 1) : mon (2 * chit f) ≤ beta f j y := by
  rw [beta,h, one_pow, mul_one]
  have a := speed_lush v (active v (pip_outer v (h.trans_ne one_ne_zero) 0))
  exact ((((Lush.root (good v _) (by xpay f.c.y.pos [])).mul .two).mul .two).mul a).floor
    (by xpay f.c.y.pos [])

def pot (f : Gateway) (j : f.Inside) := ∫ᶻ u, beta f j (f.lap * u) ∂unitZ

section
variable [IntegrationTheory] [GenericTheory]

theorem lift_pot : Lifts (pot f) := by
  have h : Lifts (fun p : f.Inside × K => beta f p.1 (f.lap * p.2)) := by
    zmove [lift_beta v]; simp
  exact LiftsOn.integralZ_finite (h.mono (Set.subset_univ _))

theorem pot_low (j) : 0 < pot f j ∧ Low (chit f + 2 * chit f) (pot f j) := by
  have l : Lifts (fun u => beta f j (f.lap * u)) := by zmove [lift_beta v]; simp
  have lp : 0 < f.lap := mul_pos v.valid.regular.a.pos (mul_pos (by norm_num) K.pi_pos)
  have lp' : Price 0 f.lap := by
    unfold Gateway.lap
    have a : Price 0 f.c.b.a :=
      Price.one.of_abs_le (by
        rw [abs_of_pos v.valid.regular.a.pos, abs_one]
        exact v.valid.regular.a_le)
    zprice [a]
  let p := f.peak j / f.lap
  have pp := v.won.pins.peak j
  have p0 : 0 ≤ p := div_nonneg pp.1 lp.le
  have p1 : p ≤ 1 := (div_le_one lp).mpr pp.2
  have pk : f.lap * p = f.peak j := by rw [mul_comm]; exact div_mul_cancel₀ _ lp.ne'
  let d := mon (chit f)
  have d0 : 0 < d := mon_pos _
  have d1 : d ≤ 1 := by
    have e := ((Price.mon (chit f)).high (by xpay f.c.y.pos [] : 0 < chit f)).abs_lt ExactPrice.one.low
    simpa [abs_of_pos (mon_pos _)] using e.le
  let a := p * (1-d)
  have a0 : 0 ≤ a := mul_nonneg p0 (by linarith)
  have a1 : a+d ≤ 1 := by unfold a; nlinarith only [p1,d1]
  rw [pot, unit_box]
  refine low_box a0 a1 (by linarith) l (fun _ => nonneg v _ _) (by
    simpa using (ExactPrice.mon (chit f)).low) ?_
  rintro u ⟨u0,u1⟩
  refine beta_floor v (v.won.pins.plateau ?_)
  have e : |u-p| ≤ d := by
    unfold a at u0 u1
    exact abs_le.mpr ⟨by nlinarith only [p1,d0,u0], by nlinarith only [p0,d0,u1]⟩
  rw [← pk, ← mul_sub]
  exact (lp'.mul ((Price.mon (chit f)).of_abs_le (e.trans (le_abs_self _)))).mono
    (by xpay f.c.y.pos [])
end

/-! ## Launch traces -/

omit v

def rate (f : Gateway) (j : f.Inside) : K :=
  (K.sqrt (pot f j))⁻¹

def amount (f : Gateway) (x : WardRow f) (j : f.Inside) (w : K) : K :=
  rate f j * (1 + sign f j * x.1 j.1 w)

/-- Trace at the radial cut; we launch the first polarization. -/
def launch (f : Gateway) (x : WardRow f) (j : f.Inside) (p : Slice) : ED.Amp :=
  ![↑(wire f * (amount f x j (f.c.slowAngle p.1) * f.pip j p.2)), 0]

theorem launch_hol {x : K → WardRow f} (h : WardRow.Path f x) (t) :
    Hol (fun s => launch f (x s)) (disc 0 t) := by
  unfold launch amount
  zmove [h.hol t]; zside

variable {x : WardRow f}
include v

private theorem slow_disc (p : Pair) {q} (h : q ∈ disc f.c.η p) :
    f.c.slowAngle q ∈ disc f.c.η (f.c.slowAngle p) := by
  have s := v.valid.time.choose_spec.slow_price
  change High f.c.η (f.c.slowAngle q - f.c.slowAngle p)
  unfold Chance.slowAngle
  rw [add_sub_add_comm, ← mul_sub]
  exact (High.snd h).add ((s.mul_high (High.fst h)).mono (by xpay f.c.y.pos []))

theorem trace_at (h : WardRow.Valid f x) (j) :
    f.road.TraceAt (.inr j) (launch f x j) where
  inner := by
    intro p y n
    refine v.won.pins.inner ?_ _
    intro e
    apply n
    ext i : 1
    fin_cases i <;> simp [launch,e]
  hol p y := by
    unfold launch amount Chance.slowAngle
    zmove [h.flow.hol j.1 (f.c.slowAngle p), v.won.pins.hol j y]
    · exact fun _ _ hg _ hx => slow_disc v p (hg hx).1
    · have e : 1e-12 * f.c.ω ≤ f.c.yCore := by
        xpay f.c.y.pos [And.intro v.valid.annFee_lo v.valid.annFee_hi]
      exact fun _ _ hg _ hx => High.mono (hg hx).2 e
  period := by
    intro q y tq dy z
    have e : f.c.slowAngle (z.1 + q) = f.c.slowAngle z.1 + f.c.slowAngle q := by
      simp [Chance.slowAngle]
      ring
    have turn : Turn (f.c.slowAngle q) := tq.slow
    simp only [launch, Prod.fst_add, Prod.snd_add, amount, e,
      h.flow.deck turn, v.won.pins.deck dy]

variable [IntegrationTheory] [GenericTheory]

theorem lift_rate : Lifts (rate f) :=
  (lift_pot v).sqrt.inv (fun j _ => (K.sqrt_pos.mpr (pot_low v j).1).ne')

theorem lift_amount (h : WardRow.Valid f x) :
    Lifts (Function.uncurry (amount f x)) := by
  unfold amount
  zmove [h.flow.lifts, lift_rate v, lift_sign f] <;> zside

theorem lift_launch (h : WardRow.Valid f x) :
    Lifts (Function.uncurry (launch f x)) := by
  unfold launch Chance.slowAngle
  zmove [lift_amount v h, v.won.portable.pip] <;> zside

theorem lift_launches {x : K → WardRow f} (h : WardRow.Path f x) :
    Lifts (fun z : K × _ × _ => launch f (x z.1) z.2.1 z.2.2) := by
  unfold launch amount Chance.slowAngle
  zmove [h.lift_flow, lift_rate v, lift_sign f, v.won.portable.pip] <;> zside

theorem pay (x j w) :
    (amount f x j w)^2 * pot f j = (1 + sign f j * x.1 j.1 w)^2 := by
  have p := (pot_low v j).1
  rw [amount, rate, mul_pow, inv_pow, K.sq_sqrt p.le, mul_comm (pot f j)⁻¹,
    mul_assoc, inv_mul_cancel₀ p.ne', mul_one]

theorem amount_price (p : Price 0 x) : Price (-nick f) (amount f x) := by
  intro j w
  obtain ⟨a,b⟩ := pot_low v j
  have h := (sign_exact f j).price.mul (p.fst j.1 w)
  rw [zero_add] at h
  exact ((b.sqrt a.le).inv.mul (Price.one.add h)).mono (by xpay f.c.y.pos [])

omit [IntegrationTheory] [GenericTheory] in
theorem pip_price : Price 0 f.pip := by
  intro j y
  have h := v.won.pins.bound j y
  exact Price.one.of_abs_le (by simpa [abs_of_nonneg h.1] using h.2)

theorem sharp (p : Price 0 x) : Price (f.c.linkCash - 0.001 * f.c.ω) (launch f x) := by
  intro j z i
  fin_cases i
  · exact ((Price.mon _).mul ((amount_price v p j _).mul (pip_price v j _))).ofK.mono
      (by xpay f.c.y.pos [])
  · exact Price.zero

theorem launch_price (p : Price 0 x) : Price (Wave.fund f .trace) (launch f x) := by
  refine (sharp v p).mono ?_
  rw [Wave.fund, Token.gross]
  xpay f.c.y.pos []

/-! ## Reading the E flow -/

def color (f : Gateway) (x : WardRow f) (s : f.Inside → K) (j : f.Inside) (w : K) :=
  s j * sign f j * (amount f x j w)^2

section
omit [IntegrationTheory] [GenericTheory]

omit v [Request] [Design] [Forecast] in
private theorem first (g : ED.Gauge) (P) (a : KC) :
    g.write P ![a,0] = a • g.pols P 0 := by
  simp [ED.Gauge.write, Pit.write, SW.writeTT, Fin.sum_univ_two, ED.Gauge.pols]

variable {u : Spot} {w : K}

private def factor (f : Gateway) (u : Spot) (x : WardRow f) (j : f.Inside) (w : K) : KC :=
  KC.phase (f.road.arg (label f j) (cyl f (scanZ u 0))) *
    ((amount f x j w * f.pip j (u.2.2 3) : K) : KC)

private theorem plus (hx : depth u = f.center) (h : Active f j (u.2.2 3))
    (hw : f.c.slowAngle (cyl f u).2.2.1 = w) (s : K) :
    (ePlane f u j s (launch f x j)).plus =
      factor f u x j w • field f j (u.2.2 3) := by
  simp only [ePlane, plane, launch, hw]
  rw [first, field_eq v hx h, KC.ofK_mul, smul_smul, smul_smul,
    mul_assoc, inv_mul_cancel_left₀]
  · rfl
  · simpa [wire] using (mon_pos f.c.linkCash).ne'

end

variable [SW.Theory] [Geo.MeridianTheory]

private structure Law (f : Gateway) (r : KM) (t : Term) (a : K) : Prop where
  twin : Twin (0.09 * f.c.ω) (-nickels f) t t
  plus : Lightlike r⁻¹ t.k t.plus
  minus : Lightlike r⁻¹ t.k t.minus
  flux : (vol r * t.flux r⁻¹ 2).re = a

variable {s : f.Inside → K}

private theorem law (p : Price 0 x) (ps : Price (-chit f) s)
    {u : Spot} (hx : depth u = f.center) (h : Active f j (u.2.2 3))
    {w} (hw : f.c.slowAngle (cyl f u).2.2.1 = w) :
    Law f (cmat (ref f (u.2.2 3))) (ePlane f u j (s j) (launch f x j))
      (color f x s j w * beta f j (u.2.2 3)) := by
  let y := u.2.2 3
  let t := ePlane f u j (s j) (launch f x j)
  have k : t.k = cvec (shaft f j y) := k_eq v hx h
  have pos : t.plus = factor f u x j w • field f j y := plus v hx h hw _
  have neg : t.minus = t.plus.map conj := rfl
  obtain ⟨a,b⟩ := field_tt v h
  refine ⟨?_, by rw [pos,k]; exact a.plus _, by rw [neg,pos,k]; exact a.minus _, ?_⟩
  · have P : Price (-nickels f) t.plus := by
      rw [pos]
      exact (((Price.phase _).mul
        ((amount_price v p j w).mul (pip_price v j _)).ofK).smul (field_price v h)).mono
          (by xpay f.c.y.pos [])
    refine ⟨.refl P, conj_pair (.refl P), .refl ?_,
      .refl ((ps j).ofK.mono (by xpay f.c.y.pos [])), rfl⟩
    rw [k]
    exact (shaft_price v h).cvec.mono (by xpay f.c.y.pos [])
  · rw [flux_weight (good v _) t (s := s j) rfl k pos neg,
      factor, KC.normSq_mul, KC.normSq_phase, KC.normSq_ofK,
      weight, b]
    unfold y color beta speed sign
    split <;> ring

variable [FourierTheory]

private theorem read (p : Price 0 x) {g h} (R : Red f g h s (launch f x))
    {u : Spot} (hx : depth u = f.center)
    {w} (hw : f.c.slowAngle (cyl f u).2.2.1 = w) :
    Price (0.001 * f.c.ω) (localRead f g h 2 (wire f) u -
      ∫ᶻ j, color f x s j w * beta f j (u.2.2 3) ∂tabZ f.Inside) := by
  obtain ⟨keys,hk,H⟩ := R.localBand u hx
  have L (j) (hj : j ∈ keys) := law v p R.price hx (active v ((hk j).mp hj)) hw
  let r := cmat (ref f (u.2.2 3))
  have B : Band.Ready ⟨keys, fun j => ePlane f u j (s j) (launch f x j)⟩ r⁻¹ :=
    ⟨fun j hj => (L j hj).plus,
      fun j hj => (L j hj).minus,
      fun j _ => (freq v j).2,
      fun i hi j hj _ => unique v ((hk i).mp hi) ((hk j).mp hj),
      fun i _ j _ => (add_pos (freq v i).1 (freq v j).1).ne'⟩
  have eq : Wake.nom f u.2.2 = r := by
    change u.2.2 2 = f.center at hx
    rw [nom_eq v (by rw [hx]; exact f.center_fore), hx, ← ref_eq v]
  have P := sees_read (by rw [hx]; exact R.toObserved)
    (by xpay f.c.y.pos []) le_rfl (by xpay f.c.y.pos []) (mon_pos _).ne'
    H ((good v _).mono (by xpay f.c.y.pos []))
    (by rw [eq, sub_self]; exact Price.zero)
    (jet_twin fun j hj => (L j hj).twin) B
  dsimp only at P
  rw [Finset.mul_sum, KC.re_sum, Finset.sum_congr rfl (fun j hj => (L j hj).flux)] at P
  rw [tabInt_finset keys]
  · exact P.mono (by xpay f.c.y.pos [])
  · intro j hj
    have e : f.pip j (u.2.2 3) = 0 := by
      by_contra n
      exact hj ((hk j).mpr (pip_outer v n _))
    rw [beta_zero e, mul_zero]

theorem flow (hx : WardRow.Valid f x) (p : Price 0 x) {g h}
    (R : Red f g h s (launch f x)) :
    Price (0.001 * f.c.ω) (radial f g h - tintE f s x) := by
  intro w
  have l : Lifts (fun z : K × f.Inside =>
      color f x s z.2 w * beta f z.2 (f.lap * z.1)) := by
    unfold color
    zmove [lift_beta v, lift_amount v hx, lift_sign f, R.lifts] <;> zside
  have eq : (∫ᶻ t, (∫ᶻ j, color f x s j w * beta f j (f.lap * t) ∂tabZ f.Inside) ∂unitZ)
      = tintE f s x w := by
    rw [integralZ_swap_finite (by exact l.mono (Set.subset_univ _))]
    unfold tintE
    refine congrArg _ (funext fun j => ?_)
    rw [integralZ_const_mul, ← pot, color, mul_assoc, pay v]
  rw [Pi.sub_apply, ← eq]
  exact face_price (a := wire f) (LiftsOn.tabInt l) R.toObserved
    (w := w) (fun c => read v p R rfl (scan_slow ..))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal.Carmine
