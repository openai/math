module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.PalPlate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Rail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Kiosk

/-!
# The glider calibration

ADS `demit`. The cumulative time current, to leading quadratic order.
Here we do it as a conditional estimate given the `Gold` observations;
see `Sun.time` for the conclusion. We choose the G launch so as to
record a desired address in the current, plus a stationary pedestal,
with small error. It is important to gain from the narrow radial extent
of a glider both in the main term and in estimating the errors; we
split the latter into core and remainder.

## The reference point of a glider

Charge and apex preparation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal.Amber

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay ZoomCalc.ZMove ZoomCalc.ZMove.Side

section

open ZoomCalc Spool Logic T.Glide
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

variable {x : K} (v : f.Usable)

private theorem middle_box (h : f.Middle x) : x ∈ Set.Icc f.foreshore f.headland :=
  ⟨h.lower.le, (le_abs_self _).trans (by
    nth_rw 1 [← abs_of_pos f.headland_pos]
    exact ((h.exactPrice.price.high (by xpay f.c.y.pos [])).abs_lt f.headland_exact.low).le)⟩

include v

theorem halo_box {s} (h : f.c.Halo (f.xSlot s) x) : x ∈ Set.Icc f.foreshore f.headland :=
  middle_box (v.won.good.halo_middle v.valid.room h)

theorem slot (s) : f.xSlot s ∈ f.fore := f.in_fore (halo_box v .refl)

theorem halo_unique {s t}
    (h : f.c.Halo (f.xSlot s) x) (k : f.c.Halo (f.xSlot t) x) : s = t :=
  v.won.good.halo_unique v.valid.room h k

omit v

private theorem two (f : Gateway) : (2 : ℝ) ≤ f.c.m.v 242.1 := by xpay f.c.y.pos []

omit [Request] [Design] [Forecast] in
theorem exact_bright {x : K} (h : Glider.Bright x) : ExactPrice 0 x :=
  ⟨h.1.price, fun k => h.2 k.shadows⟩

include v

theorem fee (j : f.Glider) : Lush 0 (f.charge j) := by
  have a : Glider.LocalWord f.toKiosk j.1 (Finsupp.single j 1) := by
    classical
    intro i h; contrapose! h; exact Finsupp.single_eq_of_ne (fun e => h (congrArg _ e))
  have b := (v.geometry.clear a (by simpa using (show (1 : ℝ) ≤ f.c.m.v 242.1 from
    le_trans (by norm_num) (two f))) (by simp)).1
  exact .of_exact (exact_bright (by simpa using b)) (v.geometry.positive _)

theorem freq_int (j : f.Glider) : IntK (f.g j).freq := by
  simpa [v.valid.mz_pos.ne'] using (v.won.nails.mesh j).mul v.valid.mz_int

theorem apart {i j : f.Glider} (h : i.1 = j.1) :
    (f.g i).freq + (f.g j).freq ≠ 0 := by
  intro e
  have k := add_pos (fee v i).pos (fee v j).pos
  rw [Gateway.charge, Gateway.charge, h, ← mul_add, e, mul_zero] at k
  exact lt_irrefl _ k

theorem freq_unique {i j : f.Glider} (h : i.1 = j.1)
    (e : (f.g i).freq = (f.g j).freq) : i = j := by
  classical
  by_contra ne
  have a : Glider.LocalWord f.toKiosk i.1 (Finsupp.single i 1 - Finsupp.single j 1) := by
    intro k nz
    by_contra d
    exact nz (by
      rw [Finsupp.sub_apply,
        Finsupp.single_eq_of_ne (show k ≠ i from fun t => d (congrArg _ t)),
        Finsupp.single_eq_of_ne (show k ≠ j from fun t =>
          d ((congrArg _ t).trans h.symm)), sub_zero])
  have b := (v.geometry.clear a
    ((J.Word.len_sub_le ..).trans (by simpa using two f))
    (fun d => by simpa [ne] using DFunLike.congr_fun d i)).2.low.ne_zero
  exact b (by simp [e])

variable {A R : Type} [Reps A R]

/-- Geometry of the reference covector; its dependence only on (x,y). -/
theorem lifts_apex {x y : A → K} (hx : Lifts x) (hy : Lifts y) (h : ∀ t, x t ∈ f.fore) :
    Lifts (fun t => f.c.apex (here (x t) (y t))) := by
  have l := lifts_mat v hx hy (fun t _ => h t)
  have u : Lifts (fun t => f.c.b.vel (f.c.b.pocket (here (x t) (y t)))) := by
    have k : Lifts (fun t => (f.c.b.atDepth (x t), y t / f.c.b.a)) := by
      simp only [Ann.atDepth, div_eq_mul_inv]; zmove [hx,hy]
    exact v.valid.regular.k_reg.lifts.comp k (fun t _ =>
      f.anc_band (u := here (x t) (y t)) v.valid (f.fore_anc (h t)))
  unfold mat at l
  unfold Chance.apex Chance.tangent Matrix.mulVec dotProduct
  simp only [div_eq_mul_inv]
  zmove [l, u]

/-- Scaled central covector. -/
def aim (f : Gateway) (j : f.Glider) (y : K) : K4 :=
  f.charge j • f.c.apex (here (f.xSlot j.1) y)

def shaft (f : Gateway) (j : f.Glider) (z : Place) :=
  pen f • f.road.momentum (.primary j 1) z

theorem apex (s y) : Glider.Apex f.c (here (f.xSlot s) y) :=
  v.geometry.apex ((f.fore_price (slot v s)).mono (by xpay f.c.y.pos []))

theorem aim_price (j y) : Price (-f.c.gleamFee) (aim f j y) := by
  simpa [aim] using (fee v j).price.smul (apex v j.1 y).price

theorem shaft_eq (j) {z} (h : f.GlowStage z) :
    shaft f j z = pen f • (f.g j).momentum f.c (here z.2.1 z.2.2) := by
  rw [shaft, (v.rig.solo.primary h j).bridge 1 (u := here _ _) rfl, one_smul]

theorem shaft_price (j) {z} (h : f.GlowStage z) :
    Price (-f.c.gleamFee) (shaft f j z) := by
  rw [shaft_eq v j h]
  exact v.geometry.momentum h _

omit v

private abbrev d (f : Gateway) := 0.02 * f.c.ω

theorem glow {z : Place} (h : z.2.1 ∈ f.fore) : f.GlowStage z :=
  (f.fore_price h).mono (by xpay f.c.y.pos [])

private theorem glow_near {z z' : Place} (h : f.GlowStage z)
    (e : z' ∈ disc (d f) z) : f.GlowStage z' := by
  have t := (((show High _ _ from e).price.snd.fst).mono (by xpay f.c.y.pos [])).add h
  simpa [Gateway.GlowStage] using t

private theorem stone {z : Place} (h : f.GlowStage z) : z ∈ f.c.rock :=
  Price.mono h (by xpay f.c.y.pos [])

variable [ArcTheory]

include v in
theorem points (j) {z : Place} (h : f.c.Halo (f.xSlot j.1) z.2.1) :
    Price (0.1 * f.c.ω) (shaft f j z - aim f j z.2.2) ∧
    Price (0.1 * f.c.ω) (f.c.gp z - mat f (f.xSlot j.1) z.2.2) := by
  let z' : Place := (z.1, f.xSlot j.1, z.2.2)
  have g : f.GlowStage z' := glow (slot v _)
  have p : Price f.c.haloWidth (z - z') := by
    exact ⟨by change Price _ (_ - _); rw [sub_self]; exact .zero, h,
      by change Price _ (_ - _); rw [sub_self]; exact .zero⟩
  have p := p.mono v.valid.room.spread_halo.le
  have mem : z ∈ disc (d f) z' := p.high (by xpay f.c.y.pos [])
  constructor
  · have hol : Hol (shaft f j) (disc (d f) z') :=
      Hol.smul (.const _) (((v.rig.solo.primary g j).wide 1).mono
        (fun _ e => ⟨trivial, (show High _ _ from e).snd⟩))
    have t := hol.price_sub_disc (fun _ e => shaft_price v _ (glow_near g e))
      mem mem_disc_self p
    refine (t.mono (by xpay f.c.y.pos [])).sub_trans ?_
    rw [shaft_eq v j g]
    exact (v.geometry.focus (j := j) (u := here z'.2.1 z'.2.2) .refl).direction.mono
      (by xpay f.c.y.pos [])

  · have hol : Hol f.c.gp (disc (d f) z') :=
      (v.rig.rock.gp.wide (stone g)).mono fun _ e =>
        ⟨trivial, (show High _ _ from e).snd.mono (by xpay f.c.y.pos [])⟩
    rw [← gp_eq v (z := z') (slot v _)]
    exact (hol.price_sub_disc (fun _ e => v.rig.rock.gp.price (stone (glow_near g e)))
      mem mem_disc_self p).mono (by xpay f.c.y.pos [])

end

/-!
## Glider brightness

Gaussian envelope and TT weight.
-/

section

open ZoomCalc Spool Logic T.Glide
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

variable {q : Glider.Book f}

/-- Hot region; contains wave or Gaussian support. -/
def Hot (f : Gateway) (j : f.Glider) (x : K) : Prop :=
  Price 0 (f.across j.1 x)

/-- Data needed for the G calibration. -/
structure Sun (q : Glider.Book f) : Prop extends f.Usable where
  pilot : q.Pilot

variable (q)

/-- Complex Gaussian. -/
def arg (j : f.Glider) (x y : K) : KC :=
  -f.charge j * q.rate j.1 y * (f.across j.1 x) ^ 2

def cloud (j : f.Glider) (x y : K) : KC := KC.exp (arg q j x y)

/-- Weight without Gaussian. -/
def sun (j : f.Glider) (y : K) : K :=
  weight (mat f (f.xSlot j.1) y) (aim f j y) (q.pol j y) 0

/-- Actual glint weight. -/
def beta (j : f.Glider) (x y : K) : K :=
  sun q j y * (cloud q j x y).normSq

abbrev fleck (f : Gateway) := 1e-10 * f.c.ω

namespace Sun

variable {q} (v : Sun q)

include v

private theorem glaze (j y) : Lush 0 (f.charge j * (q.rate j.1 y).re) := by
  have h := (v.pilot.prism j.1).good y
  simpa using (fee v.toUsable j).mul (.of_exact (exact_bright h.2) h.1)

omit v in
private theorem arg_re (j x y) :
    (arg q j x y).re = -(f.charge j * (q.rate j.1 y).re * f.across j.1 x ^ 2) := by
  simp [arg, sq]

private theorem arg_neg (j x y) : (arg q j x y).re ≤ 0 := by
  rw [arg_re]
  exact neg_nonpos.mpr (mul_nonneg (v.glaze _ _).pos.le (sq_nonneg _))

theorem cloud_price (j x y) : Price 0 (cloud q j x y) := by
  have h := v.arg_neg j x y
  have p : Price 0 (arg q j x y).re.exp :=
    Price.one.of_le (K.exp_nonneg (.of_nonpos h)) (by simpa using K.exp_le_exp .zero h)
  simpa [cloud, KC.exp] using p.ofK.mul (Price.phase (arg q j x y).im)

theorem cloud_hot {j x y} (h : cloud q j x y ≠ 0) : Hot f j x := by
  have ok : ExpOK _ := .of_nonpos (v.arg_neg j x y)
  have pos : 0 < (arg q j x y).re.exp :=
    (K.exp_nonneg ok).lt_of_ne fun e => h (by simp [cloud, KC.exp, ← e])
  have p := Price.log (arg q j x y).re.exp
  rw [K.log_exp ok pos, arg_re] at p
  have g := (v.glaze j y).low
  have t : Price 0 (f.across j.1 x ^ 2) := by simpa [g.ne_zero] using p.neg.div g
  simpa [K.sqrt_sq_eq_abs, price_abs_iff, Hot] using t.sqrt

theorem core_cost {j x} (h : High 0 (f.across j.1 x)) (y) :
    Lush 0 (cloud q j x y).normSq := by
  have ok : ExpOK _ := .of_nonpos (v.arg_neg j x y)
  have p : High 0 (arg q j x y).re := by
    rw [arg_re, sq]
    simpa using ((v.glaze j y).price.mul_high (h.mul h)).neg
  have l := ExactPrice.one.add p
  have n : 0 < 1 + (arg q j x y).re := by
    have t : |(arg q j x y).re| < 1 := by simpa using p.abs_lt ExactPrice.one.low
    linarith [(abs_lt.mp t).1]
  have e : 1 + (arg q j x y).re ≤ (arg q j x y).re.exp := by
    rw [add_comm]; exact K.add_one_le_exp ok
  have a : Low 0 (arg q j x y).re.exp :=
    l.low.of_abs_le (by rwa [abs_of_pos n, abs_of_pos (n.trans_le e)])
  refine ⟨?_, ?_, ?_⟩
  · simpa [cloud, KC.exp] using pow_pos (n.trans_le e) 2
  · simpa [cloud, KC.exp, ← sq] using a.mul a
  · simpa using (v.cloud_price j x y).normSq

open ZoomCalc.KC (cmat cvec)

private theorem polar (j y) :
    Glider.Polarized f.c (here (f.xSlot j.1) y) (q.pol j y) :=
  (v.pilot.column j).polar (u := here _ _) rfl

theorem tt (j y) : TT (mat f (f.xSlot j.1) y) (aim f j y) (q.pol j y) := by
  have t := v.polar j y
  unfold aim
  apply TT.scale
  refine ⟨t.light.symm, ?_, ?_⟩
  · rw [EE.pair_comm]
    exact t.trace
  · rw [← KC.cvec_mulVec]
    exact t.transverse

omit [Request] [Design] [Forecast] v in
theorem bar {m : KM} (h : m.IsSymm) : m.map conj = star m := by
  ext i j : 1
  exact congrArg conj (h.apply j i)

private theorem lush_norm (j y) :
    Lush f.c.gleamFee (norm (mat f (f.xSlot j.1) y) (q.pol j y)) := by
  have t := v.polar j y
  rw [norm, bar t.light.symm]
  exact .of_pos t.positive

theorem sun_good (j y) : Lush (fleck f) (sun q j y) := by
  have h := mat_good v.toUsable (slot v.toUsable j.1) y
  rw [sun, weight, aim, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact ((((Lush.root h (by xpay f.c.y.pos [])).mul Lush.two).mul
    (v.lush_norm ..)).mul ((fee v.toUsable _).mul
      (.of_pos (apex v.toUsable _ _).future))).mono (by xpay f.c.y.pos [])

theorem beta_nonneg (j x y) : 0 ≤ beta q j x y :=
  mul_nonneg (v.sun_good _ _).pos.le (KC.normSq_nonneg _)

theorem beta_zero {j x} (h : ¬ Hot f j x) (y) : beta q j x y = 0 := by
  have hc : cloud q j x y = 0 := by_contra fun e => h (v.cloud_hot e)
  simp [beta, hc]

theorem beta_core {j x} (h : High 0 (f.across j.1 x)) (y) :
    Lush (fleck f) (beta q j x y) := by
  simpa [beta] using (v.sun_good j y).mul (v.core_cost h y)

theorem glint_price (j x y) : Price (-f.c.gleamFee) (q.glint j (x,y)) :=
  ((v.cloud_price j x y).smul ((v.pilot.column j).price y)).mono (by linarith)

theorem wave_price : Price (-nick f) q.wave := by
  intro j z
  have g : Price (-nick f) (q.glint j z) :=
    (v.glint_price j z.1 z.2).mono (by xpay f.c.y.pos [])
  simpa using (((v.pilot.column j).approximation z).mono (by xpay f.c.y.pos [])).add g

theorem lift_beta : Lifts (fun t : f.Glider × K × K => beta q t.1 t.2.1 t.2.2) := by
  let A := f.Glider × K × K
  have charge : Lifts (fun t : A => f.charge t.1) := by zmove [v.geometry.charges]; zside
  have xs : Lifts (fun t : A => f.xSlot t.1.1) := by zmove [v.won.good.lift_x]; zside
  have y : Lifts (fun t : A => t.2.2) := LiftsOn.id.snd.snd
  have aim := charge.smul (lifts_apex v.toUsable xs y (fun _ => slot v.toUsable _))
  refine LiftsOn.mul (lifts_weight (lifts_mat v.toUsable xs y (fun _ _ => slot v.toUsable _))
    aim ?_ (fun _ _ => det_mat v.toUsable (slot v.toUsable _) _) 0) ?_
  · zmove [v.pilot.lift_pol]; zside
  · apply LiftsOn.normSq
    apply LiftsOn.cexp
    · unfold arg Kiosk.across
      simp only [div_eq_mul_inv]
      zmove [charge, xs, v.pilot.lift_rate]; zside
    · exact fun _ _ => .of_nonpos (v.arg_neg ..)

end Sun

abbrev coreFee (f : Gateway) := 0.500000001 * f.c.ω
abbrev edgeFee (f : Gateway) := 0.4999 * f.c.ω

variable (v : f.Usable)
include v

theorem edge {x j} (h : Hot f j x) : High (edgeFee f) (x - f.xSlot j.1) := by
  have a := Lush.of_pos v.valid.regular.a
  have k := Price.mul h (a.price.mul (Price.mon (f.c.ω * 0.5)))
  unfold Kiosk.across Chance.penScale at k
  rw [div_mul_cancel₀ _ (mul_ne_zero a.pos.ne' (mon_pos _).ne')] at k
  exact k.high (by xpay f.c.y.pos [])

theorem core {x} {j : f.Glider} (h : Price (coreFee f) (x - f.xSlot j.1)) :
    High 0 (f.across j.1 x) :=
  (h.div ((Lush.of_pos v.valid.regular.a).low.mul ((ExactPrice.mon _).low))).high (by xpay f.c.y.pos [])

theorem halo {x j} (h : Hot f j x) : f.c.Halo (f.xSlot j.1) x :=
  v.valid.room.beam_halo ((edge v h).price.mono (by xpay f.c.y.pos []))

end

/-!
## Local gold reading

Read off glider weights along an axial period, correcting to exactly TT.
-/

section

open ZoomCalc Spool Logic T.Glide
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

open ZoomCalc.KC (cmat cvec)

variable {q : Glider.Book f} {u : Spot}

def carrier (f : Gateway) (u : Spot) (j : f.Glider) :=
  KC.phase (f.road.arg (.primary j 1) (cyl f (scanZ u 0)))

def correct (q : Glider.Book f) (u : Spot) (j : f.Glider) (s a : K) : Term :=
  let y := u.2.2 3
  let p := (carrier f u j * a) • q.glint j (depth u,y)
  { k := cvec (aim f j y)
    freq := (f.g j).freq
    plus := p
    minus := p.map conj
    charge := s }

def given (f : Gateway) (u : Spot) (pin : K → KC) :=
  pin (f.c.slowAngle (cyl f u).2.2.1) / lamp f

private theorem actual (q : Glider.Book f) (u : Spot) (j : f.Glider) (s pin) :
    gPlane f q u j s pin =
    let p := (carrier f u j * given f u pin) • q.wave j (depth u, u.2.2 3)
    { k := cvec (shaft f j (cyl f u).2.2)
      freq := (f.g j).freq
      plus := p
      minus := p.map conj
      charge := s } := by
  unfold shaft gPlane plane
  simp only [KC.cvec_smul, Road.freq_primary, Int.cast_one, one_mul, smul_smul]
  rfl

abbrev flash (f : Gateway) := 0.04 * f.c.ω

namespace Sun

variable (v : Sun q)
include v

private theorem twin [ArcTheory] (fore : depth u ∈ f.fore)
    (j) (h : f.c.Halo (f.xSlot j.1) (depth u))
    {s a : K} {pin} (hs : Price (-chit f) s) (ha : Price 0 a)
    (e : given f u pin = a) :
    Twin (flash f) (-nickels f) (gPlane f q u j s pin) (correct q u j s a) := by
  have k : PairPay (flash f) (-nickels f)
      (cvec (shaft f j (cyl f u).2.2)) (cvec (aim f j (u.2.2 3))) :=
    ⟨(shaft_price v.toUsable _ (glow fore)).cvec.mono (by xpay f.c.y.pos []),
      (aim_price v.toUsable _ _).cvec.mono (by xpay f.c.y.pos []),
      by rw [← KC.cvec_sub]
         exact (points v.toUsable j h).1.cvec.mono (by xpay f.c.y.pos [])⟩
  let z := carrier f u j * a
  have p : Price (0+0) z := (Price.phase _).mul ha.ofK
  have w (x y) : PairPay (flash f) (-nickels f)
      (z • q.wave j (x,y)) (z • q.glint j (x,y)) :=
    ⟨(p.smul (v.wave_price j _)).mono (by xpay f.c.y.pos []),
      (p.smul (v.glint_price _ _ _)).mono (by xpay f.c.y.pos []),
      by rw [← smul_sub]
         exact (p.smul ((v.pilot.column j).approximation _)).mono (by xpay f.c.y.pos [])⟩
  rw [actual, e]
  exact ⟨w _ _, conj_pair (w _ _), k, .refl (hs.ofK.mono (by xpay f.c.y.pos [])), rfl⟩

omit v in
private theorem plus (u j s a) :
    (correct q u j s a).plus =
      (carrier f u j * a * cloud q j (depth u) (u.2.2 3)) • q.pol j (u.2.2 3) :=
  smul_smul _ _ _

omit v in
private theorem minus (u j s a) :
    (correct q u j s a).minus = (correct q u j s a).plus.map conj := rfl

private theorem flux (u j s a) :
    let r := cmat (mat f (f.xSlot j.1) (u.2.2 3))
    (vol r * (correct q u j s a).flux r⁻¹ 0).re =
      s * a^2 * beta q j (depth u) (u.2.2 3) := by
  dsimp only
  rw [flux_weight (mat_good v.toUsable (slot v.toUsable _) _) _
    (s := s) (k := aim f j (u.2.2 3)) rfl rfl (plus ..) (minus ..)]
  simp only [carrier, KC.normSq_mul, KC.normSq_ofK, KC.normSq_phase, beta, sun]
  ring

variable {s a : f.Glider → K}

private theorem ready (u) {keys : Finset f.Glider} {i}
    (h : ∀ j ∈ keys, j.1 = i) :
    Band.Ready ⟨keys, fun j => correct q u j (s j) (a j)⟩
      (cmat (mat f (f.xSlot i) (u.2.2 3)))⁻¹ := by
  constructor <;> dsimp only
  · intro j hj
    rw [← h j hj, plus]
    exact (v.tt ..).plus _
  · intro j hj
    rw [← h j hj, minus, plus]
    exact (v.tt ..).minus _
  · exact fun _ _ => freq_int v.toUsable _
  · exact fun j hj k hk => freq_unique v.toUsable ((h j hj).trans (h k hk).symm)
  · exact fun j hj k hk => apart v.toUsable ((h j hj).trans (h k hk).symm)

end Sun

/-- Predicted local reading at a set of amplitudes. -/
def expect (q : Glider.Book f) (s a : f.Glider → K) (x y : K) :=
  ∫ᶻ j, s j * a j ^ 2 * beta q j x y ∂tabZ f.Glider

open Classical in
def color (f : Gateway) (x : K) : ℝ :=
  if ∃ j, Hot f j x then 0.03 * f.c.ω else 0.29 * f.c.ω

theorem Sun.dawn [ArcTheory] [GenericTheory] [FourierTheory]
    (v : Sun q) {g h pin} {s a : f.Glider → K} (G : Gold f g h q s pin)
    (ha : Price 0 a) (fore : depth u ∈ f.fore)
    (e : ∀ j, given f u (pin j) = a j) :
    Price (color f (depth u)) (localRead f g h 0 (lamp f) u -
      expect q s a (depth u) (u.2.2 3)) := by
  obtain ⟨keys,hk,H⟩ := G.localBand u fore
  have o := G.toObserved.mono (Gateway.slice_subset fore)
  unfold color
  split
  · rename_i hot
    obtain ⟨i, hi⟩ := hot
    have yi := halo v.toUsable hi
    have eq (j) (hj : j ∈ keys) := halo_unique v.toUsable ((hk j).mp hj) yi
    have p := sees_read o (d := flash f) (by xpay f.c.y.pos [])
      (by xpay f.c.y.pos []) (by xpay f.c.y.pos []) (lamp_ne f)
      H (mat_sound v.toUsable (slot v.toUsable i.1) (u.2.2 3))
    have k : Price (flash f)
        (Wake.nom f u.2.2 - cmat (mat f (f.xSlot i.1) (u.2.2 3))) := by
      let z : Place := (0,u.2.2 2,u.2.2 3)
      rw [nom_eq v.toUsable fore, ← KC.cmat_sub, ← gp_eq v.toUsable (z := z) fore]
      exact (points v.toUsable i (z := z) yi).2.cmat.mono (by xpay f.c.y.pos [])
    specialize p k
      (jet_twin fun j hj =>
        v.twin fore j ((hk j).mp hj) (G.price j) (ha j) (e j)) (v.ready u eq)
    dsimp only at p
    rw [Finset.mul_sum, KC.re_sum] at p
    rw [expect, tabInt_finset keys]
    · refine Price.mono ?_ (show _ ≤ flash f - 80 * bill f by xpay f.c.y.pos [])
      convert p using 2
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← eq j hj]
      exact (v.flux ..).symm
    · intro j hj
      rw [v.beta_zero (fun hot => hj ((hk j).mpr (halo v.toUsable hot))), mul_zero]
  · rename_i cool
    push Not at cool
    rw [expect, tabInt_zero, sub_zero]
    · refine (sees_quiet o (by xpay f.c.y.pos []) (by xpay f.c.y.pos []) (lamp_ne f)
        H (nom_sound v.toUsable fore) ?_).mono (by xpay f.c.y.pos [])
      intro j _
      have z (y) : q.wave j (depth u,y) = 0 :=
        by_contra fun n => cool j ((v.pilot.column j).core (.inl n))
      simp [actual, z]
    · intro j
      rw [v.beta_zero (cool j), mul_zero]

theorem shaft_budget (v : f.Usable) (u : Spot) (j : f.Glider) (h : depth u ∈ f.fore) :
    Price (-nick f) ((pen f : KC) • ED.mom f.road (.primary j 1) (cyl f u).2.2) := by
  have p := (shaft_price v j (z := (cyl f u).2.2) (glow h)).cvec
  rw [shaft, KC.cvec_smul] at p
  exact p.mono (by xpay f.c.y.pos [])

end

/-!
## Accounting for the narrow width

Integrate errors at hot slots separately with a bump majorant.
-/

section

open ZoomCalc Spool Logic T.Glide
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

open Set

abbrev court (f : Gateway) := boxZ f.foreshore f.headland

theorem grounds (f : Gateway) :
    (court f).set = Icc f.foreshore f.headland :=
  (boxZ_set_k ..).trans (uIcc_of_le f.foreshore_headland)

abbrev radius (f : Gateway) := mon (edgeFee f)

/-- Majorant for a hot slot. -/
def shade (f : Gateway) (j : f.Glider) (x : K) :=
  K.smoothTransition (1 - ((x - f.xSlot j.1)/radius f)^2)

variable {j : f.Glider} {x : K}

theorem shade_nonneg : 0 ≤ shade f j x := K.smoothTransition.nonneg _

theorem shade_hot (v : f.Usable) (h : Hot f j x) : shade f j x = 1 := by
  have e := Amber.edge v h
  apply K.smoothTransition.one_of_small
  rw [sub_sub_cancel, sq]
  have t : High 0 ((x - f.xSlot j.1)/radius f) := by
    simpa using e.div (ExactPrice.mon (edgeFee f)).low
  simpa using t.mul t

theorem lifts_shade (v : f.Usable) : Lifts (Function.uncurry (shade f)) := by
  unfold Function.uncurry shade
  simp only [div_eq_mul_inv]
  zmove [v.won.good.lift_x]; zside

variable (v : f.Usable) [GenericTheory] [IntegrationTheory]
include v

theorem shade_mass (j : f.Glider) :
    Price (edgeFee f) (integralZ (court f) (shade f j)) := by
  let a := f.xSlot j.1 - radius f
  let b := f.xSlot j.1 + radius f
  have rad : 0 < radius f := mon_pos _
  have support (x) (h : shade f j x ≠ 0) : |x - f.xSlot j.1| ≤ radius f := by
    have k : ((x - f.xSlot j.1)/radius f)^2 ≤ 1 :=
      le_of_not_gt fun g => h (K.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr g.le))
    have e : |(x - f.xSlot j.1)/radius f| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rwa [abs_div, abs_of_pos rad, div_le_one rad] at e
  have l : Lifts (shade f j) := by
    change Lifts (fun x => shade f j x); zmove [lifts_shade v]; zside
  rw [← int_restrict l f.foreshore_headland, int_restrict l (show a ≤ b by
    unfold a b; linarith)]
  · rw [← add_zero (edgeFee f)]
    refine price_integralZ_finite ?_ (l.mono (subset_univ _)) (fun _ _ => Price.smoothTransition _)
    rw [boxZ_mass_k, show b-a = radius f + radius f by unfold a b; ring]
    exact (Price.mon _).add (Price.mon _)
  · intro x h
    have e := abs_le.mp (support x h)
    unfold a b; constructor <;> linarith
  · intro x h
    apply halo_box v (s := j.1)
    have p : Price (edgeFee f) (x - f.xSlot j.1) :=
      price_abs_iff.mp ((Price.mon _).of_le (abs_nonneg _) (support x h))
    exact v.valid.room.beam_halo (p.mono (by xpay f.c.y.pos []))

omit [GenericTheory] [IntegrationTheory] in
theorem glider_cost : Price (-chit f) (tabCard f.Glider) :=
  v.won.good.glider_cost.mono (by xpay f.c.y.pos [])

/-- Integrate an error charged at the local temperature. -/
theorem account {e : K → K} (l : LiftsOn e (court f).set)
    (h : ∀ x ∈ (court f).set, Price (color f x) (e x)) :
    Price (0.51 * f.c.ω) (integralZ (court f) e) := by
  let sh := shade f
  let d := mon (0.02 * f.c.ω)
  let c := mon (0.28 * f.c.ω)
  let sum x := ∫ᶻ j, sh j x ∂tabZ f.Glider
  have ls : Lifts (fun p : K × f.Glider => sh p.2 p.1) := by
    zmove [show Lifts (Function.uncurry sh) from lifts_shade v]; zside
  have m : Lifts sum := LiftsOn.tabInt ls
  let cap x := c + d * sum x
  have lc : LiftsOn cap (court f).set :=
    LiftsOn.add (.const _) (.mul (.const _) (m.mono (subset_univ _)))
  have bound (x) (hx : x ∈ (court f).set) : |e x| ≤ cap x := by
    have k := h x hx
    have l : Lifts (fun j => sh j x) := by
      unfold sh; zmove [lifts_shade v]; zside
    have dp : 0 < d := mon_pos _
    have cp : 0 < c := mon_pos _
    unfold color at k
    split at k
    · rename_i hot
      obtain ⟨j,hj⟩ := hot
      have s : 1 ≤ sum x :=
        (shade_hot v hj).symm.trans_le (le_tabInt l (fun _ => shade_nonneg) j)
      have bd : |e x| < |d| :=
        (k.high (by xpay f.c.y.pos [])).abs_lt (ExactPrice.mon _).low
      rw [abs_of_pos dp] at bd
      exact le_add_of_nonneg_of_le cp.le (bd.le.trans (le_mul_of_one_le_right dp.le s))
    · have s : 0 ≤ sum x := tabInt_nonneg l (fun _ => shade_nonneg)
      have bc : |e x| < |c| :=
        (k.high (by xpay f.c.y.pos [])).abs_lt (ExactPrice.mon _).low
      rw [abs_of_pos cp] at bc
      exact le_add_of_le_of_nonneg bc.le (mul_nonneg dp.le s)
  have mass : 0 ≤ (court f).mass := by rw [boxZ_mass_k]; exact sub_nonneg.mpr f.foreshore_headland
  have b : |integralZ (court f) e| ≤ integralZ (court f) cap := by
    apply abs_le'.mpr
    constructor
    · exact integralZ_mono_finite mass l lc (fun x h => (le_abs_self _).trans (bound x h))
    · rw [← integralZ_neg]
      exact integralZ_mono_finite mass l.neg lc (fun x h => (neg_le_abs _).trans (bound x h))
  refine price_abs_iff.mp (Price.of_le ?_ (abs_nonneg _) b)
  have summer : Price (-chit f + edgeFee f) (integralZ (court f) sum) := by
    unfold sum
    rw [integralZ_swap_finite (by exact ls.mono (subset_univ _))]
    refine price_tabInt (glider_cost v)
      (LiftsOn.integralZ_finite (by exact (lifts_shade v).mono (subset_univ _))) (shade_mass v)
  have len := (f.fore_price f.headland_fore).sub (f.fore_price f.foreshore_fore)
  unfold cap c d
  rw [integralZ_add, integralZ_const, integralZ_const_mul, smul_eq_mul, boxZ_mass_k]
  exact ((len.mul (Price.mon _)).mono (by xpay f.c.y.pos [])).add
    (((Price.mon _).mul summer).mono (by xpay f.c.y.pos []))

omit v

variable {q : Glider.Book f}

/-- y-averaged brightness. -/
def heat (q : Glider.Book f) (j : f.Glider) (x : K) :=
  ∫ᶻ r, beta q j x (f.lap * r) ∂unitZ

/-- Integrated brightness. -/
def pedestal (q : Glider.Book f) (j : f.Glider) :=
  integralZ (court f) (heat q j)

abbrev pedestalFee (f : Gateway) := coreFee f + 1e-9 * f.c.ω

namespace Sun

variable (u : Sun q)
include u

omit [GenericTheory] [IntegrationTheory] in
theorem day : Lifts (fun t : (f.Glider × K) × K => beta q t.1.1 t.1.2 (f.lap * t.2)) := by
  zmove [u.lift_beta]; zside

theorem lift_heat : Lifts (Function.uncurry (heat q)) :=
  LiftsOn.integralZ_finite (u.day.mono (subset_univ _))

theorem lift_pedestal : Lifts (pedestal q) :=
  LiftsOn.integralZ_finite (u.lift_heat.mono (subset_univ _))

theorem pedestal_low (j) : Low (pedestalFee f) (pedestal q j) := by
  have l : Lifts (heat q j) := by zmove [u.lift_heat]; zside
  have b (x) : Lifts (fun r => beta q j x (f.lap * r)) := by zmove [u.lift_beta]; zside
  let d := mon (coreFee f)
  let x := f.xSlot j.1
  have dx : Price (coreFee f) (x + d - x) := by rw [add_sub_cancel_left]; exact Price.mon _
  have h := u.valid.room.beam_halo (dx.mono (by xpay f.c.y.pos []))
  have lo : f.foreshore ≤ x := (halo_box u.toUsable .refl).1
  refine (low_box lo (halo_box u.toUsable h).2
    (lt_add_of_pos_right _ (mon_pos _)) l
    (fun z => unit_floor (b z) (fun _ => u.beta_nonneg ..))
    (by rw [add_sub_cancel_left]; exact (ExactPrice.mon _).low) ?_).2
  intro z hz
  have p := dx.of_le (sub_nonneg.mpr hz.1) (sub_le_sub hz.2 le_rfl)
  exact unit_floor (b z) (fun _ =>
    (u.beta_core (core u.toUsable (j := j) p) _).floor (by xpay f.c.y.pos []))

variable {s a : f.Glider → K}

private theorem prediction (ls : Lifts s) (la : Lifts a) :
    ∃ t : K → K, Lifts t ∧
      integralZ (court f) t =
        (∫ᶻ j, s j * a j ^ 2 * pedestal q j ∂tabZ f.Glider) ∧
      ∀ x, Lifts (fun r => expect q s a x (f.lap * r)) ∧
            t x = ∫ᶻ r, expect q s a x (f.lap * r) ∂unitZ := by
  let k j := s j * a j ^ 2
  have l : Lifts (fun t : K × f.Glider => k t.2 * heat q t.2 t.1) := by
    zmove [ls, la, u.lift_heat] <;> zside
  refine ⟨fun x => ∫ᶻ j, k j * heat q j x ∂tabZ f.Glider, LiftsOn.tabInt l, ?_, ?_⟩
  · rw [integralZ_swap_finite (by exact l.mono (subset_univ _))]
    simp only [integralZ_const_mul]
    rfl
  intro x
  unfold expect
  have b : Lifts (fun t : K × f.Glider => s t.2 * a t.2 ^ 2 * beta q t.2 x (f.lap * t.1)) := by
    zmove [ls, la, u.lift_beta] <;> zside
  refine ⟨LiftsOn.tabInt b, ?_⟩
  symm
  rw [integralZ_swap_finite (by exact b.mono (subset_univ _))]
  simp only [integralZ_const_mul]
  rfl

theorem time_read [ArcTheory] [FourierTheory]
    {g h pin} (G : Gold f g h q s pin)
    (la : Lifts a) (pa : Price 0 a) (w)
    (pin_amp : ∀ j, pin j w / lamp f = a j) :
    Price (0.51 * f.c.ω)
      (time f g h w - ∫ᶻ j, s j * a j ^ 2 * pedestal q j ∂tabZ f.Glider) := by
  obtain ⟨t,l,it,r⟩ := u.prediction G.lifts la
  rw [time_eq, ← it, ← integralZ_sub]
  have sub : (court f).set ⊆ f.fore := (grounds f).symm ▸ f.in_fore
  refine account u.toUsable
    (((face_lifts G.toObserved _ _ w).mono sub).sub (l.mono (subset_univ _))) ?_
  intro x hx
  rw [(r x).2]
  refine face_price (r x).1 (G.toObserved.mono (Gateway.slice_subset (sub hx))) ?_
  intro c
  exact u.dawn G pa (u := f.scan x w c) (sub hx)
    (fun j => by rw [given, scan_slow, pin_amp])

end Sun

end

/-!
## Gold launch

Vary amplitude at first order using integrated brightness.
-/

open ZoomCalc Spool Logic T.Glide
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

variable (q : Glider.Book f)

def rate (j : f.Glider) : K :=
  cent f / 2 / pedestal q j

def amount (x : WardRow f) (j : f.Glider) (w : K) : K :=
  1 + rate q j * x.2 j w

def pin (x : WardRow f) (j : f.Glider) (w : K) : KC :=
  (amount q x j w * lamp f : K)

theorem pin_amount (x j w) : pin q x j w / lamp f = amount q x j w := by
  simp [pin, lamp_ne]

variable {q} {x : WardRow f}

theorem pin_hol {x : K → WardRow f} (h : WardRow.Path f x) (q : Glider.Book f) (t) :
    Hol (fun s => pin q (x s)) (disc 0 t) := by
  unfold pin amount
  zmove [h.hol t]; zside

theorem pin_beats (h : WardRow.Valid f x) (q : Glider.Book f) (j) :
    Glider.Beats f.c (pin q x j) where
  regular := by
    unfold pin amount
    exact ⟨by zmove [h.current.lifts]; zside, fun w => by
      zmove [h.current.hol j w]; zside⟩
  deck ht w := by rw [pin, pin, amount, amount, h.current.deck ht]

variable [GenericTheory] [IntegrationTheory]

namespace Sun
variable (v : Sun q)
include v

theorem lift_rate : Lifts (rate q) := by
  unfold rate
  zmove [v.lift_pedestal]
  exact fun j _ => (v.pedestal_low j).ne_zero

theorem lift_amount (h : WardRow.Valid f x) : Lifts (Function.uncurry (amount q x)) := by
  unfold amount
  zmove [v.lift_rate, h.current.lifts]; zside

theorem lift_pin (h : WardRow.Valid f x) : Lifts (Function.uncurry (pin q x)) := by
  unfold pin
  zmove [v.lift_amount h]

theorem lift_pins {x : K → WardRow f} (h : WardRow.Path f x) :
    Lifts (fun z : K × _ × _ => pin q (x z.1) z.2.1 z.2.2) := by
  unfold pin amount
  zmove [v.lift_rate, h.lift_current]; zside

theorem rate_price : Price (0.000009 * f.c.ω) (rate q) := by
  intro j
  have p : Price (0.50001 * f.c.ω) (cent f / 2) := by zprice []
  exact (p.div (v.pedestal_low j)).mono (by xpay f.c.y.pos [])

theorem amount_price (p : Price 0 x) : Price 0 (amount q x) :=
  fun j w => Price.one.add (((v.rate_price j).mul (p.snd j w)).mono (by xpay f.c.y.pos []))

theorem pin_flat (p : Price 0 x) : FlatPin f (pin q x) where
  real _ _ := KC.ofK_im _
  flat j w := by
    rw [pin, KC.ofK_re, ← lamp,
      mul_div_cancel_right₀ _ (lamp_ne f), amount, add_sub_cancel_left]
    exact ((v.rate_price j).mul (p.snd j w)).mono (by xpay f.c.y.pos [])

theorem pin_price (p : Price 0 x) : Price (Wave.fund f .pin) (pin q x) := by
  refine (flat_full (v.pin_flat p)).mono ?_
  rw [Wave.fund, Token.gross]
  xpay f.c.y.pos []

theorem time [ArcTheory] [FourierTheory] (hx : WardRow.Valid f x) (px : Price 0 x)
    {g h s} (G : Gold f g h q s (pin q x)) :
    Price (0.500011 * f.c.ω) (time f g h - tintG f (pedestal q) s x) := by
  intro w
  have la : Lifts (fun j => amount q x j w) := by zmove [v.lift_amount hx]; zside
  have p := v.time_read G la (fun _ => v.amount_price px _ _) w (fun _ => pin_amount ..)
  refine (p.mono (by xpay f.c.y.pos [])).sub_trans ?_
  rw [tintG, ← integralZ_sub]
  have e (j) :
      s j * amount q x j w ^ 2 * pedestal q j -
        s j * (pedestal q j + cent f * x.2 j w) =
      s j * (cent f / 2) * rate q j * (x.2 j w)^2 := by
    have nz := (v.pedestal_low j).ne_zero
    unfold amount rate
    field_simp
    ring
  simp_rw [e]
  refine (price_tabInt (glider_cost v.toUsable) ?_ (p := -chit f)
    (q := 0.500018 * f.c.ω) (fun j => ?_)).mono (by xpay f.c.y.pos [])
  · zmove [G.lifts, v.lift_rate, hx.current.lifts]; zside
  · have c : Price (0.50001 * f.c.ω) (cent f / 2) := by zprice []
    exact ((((G.price j).mul c).mul (v.rate_price j)).mul
      ((px.snd j w).pow _)).mono (by xpay f.c.y.pos [])

end Sun

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal.Amber
