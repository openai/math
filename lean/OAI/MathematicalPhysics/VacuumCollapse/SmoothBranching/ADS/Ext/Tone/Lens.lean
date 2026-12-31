module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Sampling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Model

/-!
# Angular kernel averaging

This file first develops the lens geometry, prices, regularity and
symmetries on the sampler; then performs the moment calculation;
then uses these to solve for inputs of the averaging operator.
-/

/-!
# The angular lens

We aim with a pair of thin shells of carriers, in a Lorentz frame.
A point k of our sampler has time and spatial radius both very close
to one. The carriers at k are shifted off the light cone (two speeds;
time component increased by r or 2r), with r of price 2ℓ, where
ℓ > 0 sets the angular resolution.

Here we work out size and regularity estimates on the shell. In
particular the speed denominator against a direction P has price twice
a "resolution at k" exponent q, between 0 and ℓ, and the spatial
part of k differs from P through price q.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Set
open scoped Matrix

structure Lens where
  ell : ℝ
  pos : 0 < ell

namespace Lens

variable [Zoom] (s : Lens)

def r : K := mon (2 * s.ell)
def delay (b : Bool) : K := if b then 2 * s.r else s.r
def step (b : Bool) : K4 := ktx (s.delay b) 0
def t (b : Bool) (k : K4) : K := k 0 + s.delay b

theorem step_eq (k : K4) (b) : k + s.step b = ktx (s.t b k) (ksp k) := by
  apply ktx_ext
  · rfl
  · rw [ksp_add, step, ksp_ktx, add_zero, ksp_ktx]

/-- Radius squared and radius. -/
def zz (k : K4) : K := ksp k ⬝ᵥ ksp k
def radius (k : K4) : K := K.sqrt (zz k)
def aim (k : K4) : KV 3 := (radius k)⁻¹ • ksp k

/-- Region surrounding the sampler, also used for points with nearby emission. -/
structure Band (k : K4) : Prop where
  time : Price (3*s.ell) (k 0 - 1)
  space : Price (3*s.ell) (zz k - 1)

def shell : Set K4 := {k | s.Band k}

/-- A quadratic test gives the cutoff. -/
def score (k : K4) : K :=
  mon (-(6*s.ell)) * ((k 0 - 1)^2 + (zz k - 1)^2)

def mask (k : K4) : K := K.smoothTransition (1 - s.score k)

def weight (k : K4) : K := s.mask k ^ 2

abbrev mean (f : K4 → K) : K := meter s.weight f

/-! ## Sizes and clearance -/

theorem r_pos : 0 < s.r := mon_pos _

theorem r_val : ExactPrice (2*s.ell) s.r := .mon _

theorem delay_pos (b) : 0 < s.delay b := by
  cases b
  · exact s.r_pos
  · exact mul_pos (by norm_num) s.r_pos

theorem delay_val (b) : ExactPrice (2*s.ell) (s.delay b) := by
  cases b
  · exact s.r_val
  · simpa only [zero_add] using! (num_exact 2).mul s.r_val

theorem time_gap (k) : s.t true k = s.t false k + s.r := by
  change k 0 + 2*s.r = k 0 + s.r + s.r
  rw [two_mul, add_assoc]

/-- Positive of a definite price. -/
structure Bright (p : ℝ) (x : K) : Prop where
  pos : 0 < x
  exactVal : ExactPrice p x

namespace Bright
variable {p q r : ℝ} {x y : K}

theorem price (h : Bright p x) : Price p x := h.exactVal.price
theorem low (h : Bright p x) : Low p x := h.exactVal.low

theorem one : Bright 0 (1 : K) := ⟨zero_lt_one,.one⟩
theorem two : Bright 0 (2 : K) := ⟨by norm_num,num_exact _⟩
theorem four : Bright 0 (4 : K) := ⟨by norm_num,num_exact _⟩

theorem ge (h : Bright p x) (hy : x ≤ y) : Low p y := by
  refine h.low.of_abs_le ?_
  rw [abs_of_pos h.pos]
  exact hy.trans (le_abs_self _)

theorem move (h : Bright p x) (d : High p (y-x)) : Bright p y := by
  constructor
  · have d' := d.abs_lt h.low
    rw [abs_of_pos h.pos] at d'
    simpa only [neg_add_cancel, sub_add_cancel] using add_lt_add_left ((abs_lt.mp d').1) x
  · simpa only [sub_sub_cancel] using h.exactVal.sub d.sub_symm

theorem add (h : Bright p x) (g : Price p y) (hy : 0 ≤ y) : Bright p (x+y) :=
  ⟨add_pos_of_pos_of_nonneg h.pos hy,
    ⟨h.price.add g,h.ge (le_add_of_nonneg_right hy)⟩⟩

theorem mul (h : Bright p x) (g : Bright q y) (eq : p+q = r) : Bright r (x*y) :=
  eq ▸ ⟨mul_pos h.pos g.pos,h.exactVal.mul g.exactVal⟩

theorem div (h : Bright p x) (g : Bright q y) (eq : p-q = r) : Bright r (x/y) :=
  eq ▸ ⟨div_pos h.pos g.pos,h.exactVal.div g.exactVal⟩

theorem sqrt (h : Bright p x) (eq : p/2 = r) : Bright r x.sqrt :=
  eq ▸ ⟨K.sqrt_pos.mpr h.pos,h.exactVal.sqrt h.pos.le⟩

end Bright

variable {s} {k : K4}

namespace Band
variable (h : s.Band k)
include h

theorem time_val : Bright 0 (k 0) :=
  Bright.one.move (h.time.high (mul_pos (by norm_num) s.pos))

theorem space_val : Bright 0 (zz k) :=
  Bright.one.move (h.space.high (mul_pos (by norm_num) s.pos))

theorem price_sp : Price 0 (ksp k) := price_of_dot0 h.space_val.price

theorem price : Price 0 k := by
  rw [← ktx_ksp k]
  exact h.time_val.price.ktx h.price_sp

theorem radius_val : Bright 0 (radius k) := h.space_val.sqrt (zero_div _)

theorem t_val (b) : Bright 0 (s.t b k) :=
  h.time_val.add ((s.delay_val _).price.mono (mul_nonneg (by norm_num) s.pos.le)) (s.delay_pos _).le

theorem radius_gap : High (2*s.ell) (radius k - 1) := by
  have h' : Near (2*s.ell) (zz k) 1 :=
    ⟨h.space_val.price,.one,h.space.high (by linarith only [s.pos])⟩
  simpa only [K.sqrt_one] using! (h'.sqrt h.space_val.pos.le zero_le_one Bright.one.low).high

theorem radius_sq : radius k ^ 2 = zz k := K.sq_sqrt h.space_val.pos.le

theorem margin (b) : Bright (2*s.ell) (s.t b k - radius k) := by
  apply (show Bright _ _ from ⟨s.delay_pos b,s.delay_val b⟩).move
  rw [t,add_sub_right_comm,add_sub_cancel_right]
  exact (h.time.high (by linarith only [s.pos])).sub_trans h.radius_gap.sub_symm

/-- Timelike. -/
theorem mass (b) : Bright (2*s.ell) (s.t b k ^ 2 - zz k) := by
  rw [← h.radius_sq, sq_sub_sq]
  exact ((h.t_val b).add h.radius_val.price h.radius_val.pos.le).mul (h.margin b) (zero_add _)

theorem aim_mem : aim k ∈ sphere := by
  change aim k ⬝ᵥ aim k = 1
  rw [aim, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ←mul_assoc, ←sq, inv_pow, h.radius_sq]
  exact inv_mul_cancel₀ h.space_val.pos.ne'

theorem along : radius k • aim k = ksp k := smul_inv_smul₀ h.radius_val.pos.ne' _

/-- The two shells don't overlap. -/
theorem disjoint {l} (hl : s.Band l) : k + s.step false ≠ l + s.step true := by
  intro e
  rw [step_eq,step_eq] at e
  have e₁ : k 0 + s.r = l 0 + 2 * s.r := congrFun e 0
  have e₂ : s.r = k 0 - l 0 := by
    rw [two_mul, ← add_assoc] at e₁
    rw [add_right_cancel e₁, add_sub_cancel_left]
  apply s.r_val.low
  rw [e₂]
  exact (h.time.sub_trans hl.time.sub_symm).high (by linarith only [s.pos])

theorem near {k'} (e : High (3*s.ell) (k'-k)) : s.Band k' := by
  have hk := Near.of_high (by linarith only [s.pos]) e h.price
  exact ⟨(hk.apply 0).high.price.sub_trans h.time,
    (hk.sp.dot hk.sp).high.price.sub_trans h.space⟩

theorem near_aim {k'} (e : High (3*s.ell) (k'-k)) :
    Near (3*s.ell) (aim k') (aim k) := by
  have hz := (Near.of_high (by linarith only [s.pos]) e h.price).sp
  have h' := h.near e
  have hn : Near (3*s.ell) (radius k') (radius k) :=
    (hz.dot hz).sqrt h'.space_val.pos.le h.space_val.pos.le h.space_val.low
  exact (hn.inv h'.radius_val.low h.radius_val.low).smul hz

end Band

variable (s)

theorem price_mask (k) : Price 0 (s.mask k) := Price.smoothTransition _

theorem score_nonneg (k) : 0 ≤ s.score k :=
  mul_nonneg (mon_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem score_price (h : s.Band k) : Price 0 (s.score k) :=
  ((Price.mon _).mul ((h.time.pow 2).add (h.space.pow 2))).mono (by push_cast; linarith)

theorem of_score (h : s.score k ≤ 1) : s.Band k := by
  have sc := (Price.mon (6*s.ell)).mul (Price.one.of_le (s.score_nonneg k) h)
  rw [score, mon_neg, mul_inv_cancel_left₀ (mon_pos _).ne', add_zero] at sc
  have key (x) (hx : x^2 ≤ (k 0 - 1)^2 + (zz k - 1)^2) : Price (3*s.ell) x := by
    have := (sc.of_le (sq_nonneg x) hx).sqrt
    rw [K.sqrt_sq_eq_abs] at this
    exact (this.mono (by linarith only)).of_abs_le (by rw [abs_abs])
  exact ⟨key _ (le_add_of_nonneg_right (sq_nonneg _)),
    key _ (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem of_mask (h : s.mask k ≠ 0) : s.score k < 1 :=
  lt_of_not_ge fun h' => h (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h'))

theorem support (h : s.mask k ≠ 0) : s.Band k := s.of_score (s.of_mask h).le

theorem mask_unit {z} (h : z ∈ sphere) : s.mask (ktx 1 z) = 1 := by
  change z ⬝ᵥ z = 1 at h
  rw [mask, score, ktx_zero, zz, ksp_ktx, h]
  simp

theorem lifts_score : Lifts s.score :=
  let hz := lifts_sp (m:=3) (d:=univ) LiftsOn.id
  (LiftsOn.const _).mul (((LiftsOn.id.apply _).sub (.const _)).pow _ |>.add
    (((lifts_dot hz hz).sub (.const _)).pow _))

theorem lifts_mask : Lifts s.mask :=
  ((LiftsOn.const _).sub s.lifts_score).smoothTransition

theorem scanner [GenericTheory] [IntegrationTheory] : Scanner s.shell s.weight := by
  refine ⟨fun _ h => Band.price h,
    (fun _ => ((s.price_mask _).pow 2).mono (by rw [mul_zero])),
    s.lifts_mask.pow _, fun _ => sq_nonneg _, ?_⟩
  refine cage_of_test (p:=0) s.lifts_score (fun _ h => ?_) (fun _ => s.of_score)
  have : s.mask _ ≠ 0 := mt sq_eq_zero_iff.mpr h
  exact ⟨(s.support this).price,s.of_mask this⟩

theorem arc_mask [ElemTheory] {k : K → K4} (a : Arc k) (h : MapsTo k delta s.shell) :
    Arc (fun t => s.mask (k t)) := by
  have sc : Arc (fun t => s.score (k t)) :=
    (Arc.const _).mul ((((a.apply _).sub (.const _)).pow _).add
      (((arc_dot a.ksp a.ksp).sub (.const _)).pow _))
  have hp t (ht : t ∈ delta) := Price.one.sub (s.score_price (h ht))
  exact ((Arc.const _).sub sc).smoothTransition fun t ht => (hp t ht).sub (hp _ zero_mem_delta)

theorem lifts_radius : Lifts radius :=
  (lifts_dot (lifts_sp .id) (lifts_sp .id)).sqrt

theorem lifts_aim : LiftsOn aim s.shell :=
  ((lifts_radius.mono (subset_univ _)).inv (fun _ h => (Band.radius_val h).pos.ne')).smul
    (lifts_sp .id)

theorem arc_aim [ArcTheory] [ElemTheory] {k : K → K4}
    (a : Arc k) (h : MapsTo k delta s.shell) : Arc (fun t => aim (k t)) := by
  have sq t (ht : t ∈ delta) := Band.space_val (h ht)
  have r t (ht : t ∈ delta) := Band.radius_val (h ht)
  have ar : Arc (fun t => radius (k t)) :=
    (arc_dot a.ksp a.ksp).sqrt (sq _ zero_mem_delta).low
      fun _ ht => (sq _ ht).price.sub (sq _ zero_mem_delta).price
  exact (ar.inv (fun _ ht => (r _ ht).price) (r _ zero_mem_delta).low).smul a.ksp

/-! ## Speeds and angular factors -/

def y (P : KV 3) (k : K4) : K := P ⬝ᵥ ksp k
def tau (P : KV 3) (k : K4) : KV 3 := ksp k - y P k • P

/-- Denominator and reciprocal. -/
def d (b : Bool) (P : KV 3) (k : K4) : K := s.t b k - y P k
def i (b : Bool) (P : KV 3) (k : K4) : K := (s.d b P k)⁻¹

def tt (P : KV 3) (k : K4) : K := tau P k ⬝ᵥ tau P k

def R (P : KV 3) (k : K4) : K := s.r * s.i false P k * s.i true P k

/-- Angular kernel. -/
def L (P : KV 3) (k : K4) : K :=
  s.R P k * (s.t false k / 2 + tt P k * (s.i false P k + s.i true P k) / 4)

def S (b : Bool) (P : KV 3) (k : K4) : K :=
  s.t b k * s.i b P k / 2 - 1/4 + tt P k * s.i b P k ^ 2 / 4

/-- The moment involves a 3/2 power. -/
def w (P : KV 3) (k : K4) : K :=
  s.i false P k * K.sqrt (s.i false P k)

def M (P : KV 3) (k : K4) : K :=
  s.w P k * (s.t false k + s.d false P k / 2)

def J (P : KV 3) (k : K4) : K :=
  s.w P k * ((s.t false k ^ 2 - zz k) * s.i false P k) * (3/2)

variable {s} {P : KV 3} {q : ℝ}

theorem sphere_price (h : P ∈ sphere) : Price 0 P := by
  apply price_of_dot0
  rw [show P ⬝ᵥ P = 1 from h]
  exact .one

theorem d_gap : s.d true P k = s.d false P k + s.r := by
  rw [d, d, time_gap, add_sub_right_comm]

theorem tt_eq (h : P ∈ sphere) :
    tt P k = zz k - y P k ^ 2 := by
  rw [tt,tau, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, show P ⬝ᵥ P = 1 from h, dotProduct_comm (ksp k) P]
  simp only [smul_eq_mul,zz,y]
  ring

namespace Band
variable (h : s.Band k) (hp : P ∈ sphere)
include h hp

theorem shadow : y P k ≤ radius k :=
  le_of_sq_le_sq
    (by rw [h.radius_sq]; exact sub_nonneg.mp (by rw [←tt_eq hp]; exact dot_nonneg _))
    h.radius_val.pos.le

theorem price_y : Price 0 (y P k) :=
  (price_dot (sphere_price hp) h.price_sp).mono (zero_add _).ge

theorem d_pos (b) : 0 < s.d b P k :=
  (h.margin b).pos.trans_le (sub_le_sub_left (h.shadow hp) _)

theorem d_low (b) : Low (2*s.ell) (s.d b P k) :=
  (h.margin b).ge (sub_le_sub_left (h.shadow hp) _)

end Band

/-- `q` records half the denominator price. -/
structure Resolution (s : Lens) (P : KV 3) (k : K4) (q : ℝ) : Prop where
  hp : P ∈ sphere
  band : s.Band k
  dval : Bright (2*q) (s.d false P k)

theorem Band.resolution (h : s.Band k) (hp : P ∈ sphere) : ∃ q, Resolution s P k q := by
  obtain ⟨p,e⟩ := exists_exact (h.d_pos hp false).ne'
  exact ⟨p/2,hp,h,h.d_pos hp false,by rwa [show 2*(p/2)=p by ring]⟩

namespace Resolution
variable (e : Resolution s P k q)
include e

theorem nonneg : 0 ≤ q := by
  have p : Price 0 (s.d false P k) :=
    (e.band.t_val _).price.sub (e.band.price_y e.hp)
  linarith only [p.le e.dval.low]

theorem le : q ≤ s.ell := by linarith only [e.dval.price.le (e.band.d_low e.hp false)]

theorem d_both (b) : Bright (2*q) (s.d b P k) := by
  cases b
  · exact e.dval
  · rw [d_gap]
    exact e.dval.add (s.r_val.price.mono (by linarith only [e.le])) s.r_pos.le

theorem i_val (b) : Bright (-(2*q)) (s.i b P k) :=
  ⟨inv_pos.mpr (e.d_both b).pos,(e.d_both b).exactVal.inv⟩

theorem offset : Price (2*q) (radius k - y P k) := by
  exact e.dval.price.of_le (sub_nonneg.mpr (e.band.shadow e.hp))
    (sub_le_sub_right (sub_nonneg.mp (e.band.margin false).pos.le) _)

theorem price_tt : Price (2*q) (tt P k) := by
  rw [tt_eq e.hp, ← e.band.radius_sq, sq_sub_sq]
  exact ((e.band.radius_val.price.add (e.band.price_y e.hp)).mul e.offset).mono (zero_add _).ge

theorem price_tau : Price q (tau P k) :=
  (price_of_dot e.price_tt).mono (by linarith only)

theorem dist : Price q (aim k - P) := by
  have h : Price q (radius k • (aim k - P)) := by
    rw [smul_sub, e.band.along]
    refine e.price_tau.sub_trans ?_
    rw [← sub_smul]
    exact (e.offset.sub_symm.smul (sphere_price e.hp)).mono (by linarith only [e.nonneg])
  have := e.band.radius_val.low.inv.smul h
  rwa [inv_smul_smul₀ e.band.radius_val.low.ne_zero, neg_zero, zero_add] at this

theorem R_val : Bright (2*s.ell - 4*q) (s.R P k) :=
  let r : Bright (2*s.ell) s.r := ⟨s.r_pos,s.r_val⟩
  (r.mul (e.i_val _) rfl).mul (e.i_val _) (by ring)

theorem L_val : Bright (2*s.ell - 4*q) (s.L P k) := by
  refine e.R_val.mul ?_ (add_zero _)
  refine ((e.band.t_val _).div .two (sub_zero _)).add ?_ ?_
  · exact ((e.price_tt.mul ((e.i_val _).price.add (e.i_val _).price)).div
      Bright.four.low).mono (by rw [sub_zero, add_neg_cancel])
  · exact div_nonneg (mul_nonneg (dot_nonneg _) (add_nonneg (e.i_val _).pos.le
      (e.i_val _).pos.le)) (by norm_num)

theorem w_val : Bright (-3*q) (s.w P k) :=
  (e.i_val _).mul ((e.i_val _).sqrt rfl) (by ring)

theorem M_val : Bright (-3*q) (s.M P k) :=
  let d := e.dval.div .two (sub_zero _)
  e.w_val.mul ((e.band.t_val _).add (d.price.mono (by linarith only [e.nonneg]))
    d.pos.le) (add_zero _)

theorem price_J : Price (2*s.ell - 5*q) (s.J P k) :=
  ((e.w_val.price.mul ((e.band.mass _).price.mul (e.i_val _).price)).mul
    ((num_exact _).price.div Bright.two.low)).mono (by linarith only)

theorem price_S (b) : Price (-(2*q)) (s.S b P k) := by
  have i := (e.i_val b).price
  apply Price.add
  · exact (((e.band.t_val _).price.mul i |>.div Bright.two.low).mono
        (by linarith only)).sub
      ((Price.one.div Bright.four.low).mono (by linarith only [e.nonneg]))
  · exact ((e.price_tt.mul (i.pow _)).div Bright.four.low).mono (by push_cast; linarith only)

end Resolution

/-! ## Regularity -/

variable (s) {X B : Type} [Reps X B] {U : Set X}

structure ReadsAt (U : Set X) (P : X → KV 3) (k : X → K4) : Prop where
  sphere : MapsTo P U sphere
  band : MapsTo k U s.shell
  lp : LiftsOn P U
  lk : LiftsOn k U

namespace ReadsAt
variable {s} {P : X → KV 3} {k : X → K4}
variable (h : s.ReadsAt U P k)
include h

theorem lt (b) : LiftsOn (fun x => s.t b (k x)) U :=
  (h.lk.apply _).add (.const _)

theorem ly : LiftsOn (fun x => y (P x) (k x)) U :=
  lifts_dot h.lp (lifts_sp h.lk)

theorem ld (b) : LiftsOn (fun x => s.d b (P x) (k x)) U :=
  (h.lt b).sub h.ly

theorem li (b) : LiftsOn (fun x => s.i b (P x) (k x)) U :=
  (h.ld b).inv (fun _ hx => (Band.d_pos (h.band hx) (h.sphere hx) _).ne')

theorem ltau : LiftsOn (fun x => tau (P x) (k x)) U :=
  (lifts_sp h.lk).sub (h.ly.smul h.lp)

theorem ltt : LiftsOn (fun x => tt (P x) (k x)) U :=
  lifts_dot h.ltau h.ltau

theorem lw : LiftsOn (fun x => s.w (P x) (k x)) U :=
  (h.li _).mul (h.li _).sqrt

theorem lR : LiftsOn (fun x => s.R (P x) (k x)) U :=
  ((LiftsOn.const _).mul (h.li _)).mul (h.li _)

theorem lL : LiftsOn (fun x => s.L (P x) (k x)) U := by
  simp only [L, div_eq_mul_inv]
  exact h.lR.mul (((h.lt _).mul (.const _)).add
    ((h.ltt.mul ((h.li _).add (h.li _))).mul (.const _)))

theorem lS (b) : LiftsOn (fun x => s.S b (P x) (k x)) U := by
  simp only [S, div_eq_mul_inv]
  exact ((((h.lt _).mul (h.li _)).mul (.const _)).sub (.const _)).add
    ((h.ltt.mul ((h.li _).pow _)).mul (.const _))

theorem lM : LiftsOn (fun x => s.M (P x) (k x)) U := by
  simp only [M, div_eq_mul_inv]
  exact h.lw.mul ((h.lt _).add ((h.ld _).mul (.const _)))

theorem lJ : LiftsOn (fun x => s.J (P x) (k x)) U :=
  (h.lw.mul ((((h.lt _).pow _).sub (lifts_dot (lifts_sp h.lk) (lifts_sp h.lk))).mul
    (h.li _))).mul (.const _)

end ReadsAt

theorem read (hp : P ∈ sphere) : s.ReadsAt s.shell (fun _ => P) (fun k => k) :=
  ⟨fun _ _ => hp, fun _ h => h, .const _, .id⟩

structure Curve (P : K → KV 3) (k : K → K4) : Prop where
  sphere : MapsTo P delta sphere
  band : MapsTo k delta s.shell
  ap : Arc P
  ak : Arc k
  dp : ∀ x ∈ delta, High (3*s.ell) (P x - P 0)
  dk : ∀ x ∈ delta, High (3*s.ell) (k x - k 0)

namespace Curve
variable {s} {P : K → KV 3} {k : K → K4}
variable (h : s.Curve P k)
include h

theorem speed (b) :
    ∃ p, ∀ x ∈ delta, ExactPrice p (s.d b (P x) (k x)) := by
  obtain ⟨q,e⟩ := Band.resolution (h.band zero_mem_delta) (h.sphere zero_mem_delta)
  refine ⟨_, fun x hx => ((e.d_both b).move ?_).exactVal⟩
  have np : Near _ (P x) (P 0) :=
    ⟨sphere_price (h.sphere hx),sphere_price e.hp,h.dp x hx⟩
  have nk : Near _ (k x) (k 0) :=
    ⟨Band.price (h.band hx),e.band.price,h.dk x hx⟩
  have nt : High (3*s.ell) (s.t b (k x) - s.t b (k 0)) := by
    rw [t,t,add_sub_add_right_eq_sub]; exact (nk.apply 0).high
  rw [d,d,sub_sub_sub_comm]
  exact (nt.sub (np.dot nk.sp).high).mono (by linarith only [e.le,s.pos])

theorem atime (b) : Arc (fun x => s.t b (k x)) :=
  (h.ak.apply _).add (.const _)

theorem ay : Arc (fun x => y (P x) (k x)) :=
  arc_dot h.ap h.ak.ksp

theorem ad (b) : Arc (fun x => s.d b (P x) (k x)) :=
  (h.atime b).sub h.ay

theorem atau : Arc (fun x => tau (P x) (k x)) :=
  h.ak.ksp.sub (h.ay.smul h.ap)

variable [ArcTheory]

theorem ai (b) : Arc (fun x => s.i b (P x) (k x)) :=
  let ⟨_,e⟩ := h.speed b
  (h.ad b).inv (fun _ ht => (e _ ht).price) (e _ zero_mem_delta).low

theorem aw [ElemTheory] : Arc (fun x => s.w (P x) (k x)) :=
  let ⟨_,e⟩ := h.speed false
  (h.ai _).mul ((h.ai _).sqrt (e _ zero_mem_delta).inv.low
    (fun _ hx => (e _ hx).inv.price.sub (e _ zero_mem_delta).inv.price))

end Curve

/-- A narrow trail near the sampler is in the band as soon as it hits it. -/
theorem enters {k : K → K4} (hd : ∀ x ∈ delta, High (3*s.ell) (k x - k 0))
    {x : K} (hx : x ∈ delta) (hk : s.Band (k x)) : MapsTo k delta s.shell :=
  fun _ ht => hk.near ((hd _ ht).sub_trans (hd x hx).sub_symm)

theorem hol_weight [ElemTheory] (k) : Hol s.weight (disc (3*s.ell) k) := by
  intro f a h
  have d x (hx : x ∈ delta) : High (3*s.ell) (f x - f 0) :=
    (mem_disc.mp (h hx)).sub_trans (mem_disc.mp (h zero_mem_delta)).sub_symm
  by_cases e : ∃ x ∈ delta, s.mask (f x) ≠ 0
  · obtain ⟨_,hx,hk⟩ := e
    exact (s.arc_mask a (s.enters d hx (s.support hk))).pow _
  push Not at e
  exact ((Arc.const 0).congr (fun _ hx => (e _ hx).symm)).pow _

/-! ## Isotropy -/

variable {A : KMat 3 3}

theorem rotates (h : Ortho A) (hp : P ∈ sphere) : A *ᵥ P ∈ sphere := (h.dot _ _).trans hp

theorem time_rot (A : KMat 3 3) (k) : (block A *ᵥ k) 0 = k 0 := by rw [block_apply,ktx_zero]
theorem sp_rot (A : KMat 3 3) (k) : ksp (block A *ᵥ k) = A *ᵥ ksp k := by rw [block_apply,ksp_ktx]

theorem t_rot (A : KMat 3 3) (k) (b) : s.t b (block A *ᵥ k) = s.t b k := by
  rw [t,time_rot]; rfl

section
variable (h : Ortho A)
include h

theorem zz_rot (k) : zz (block A *ᵥ k) = zz k := by rw [zz,sp_rot,h.dot]; rfl

theorem band_rot : s.Band k → s.Band (block A *ᵥ k) :=
  fun hk => ⟨by rw [time_rot]; exact hk.time, by rw [zz_rot h]; exact hk.space⟩

theorem aim_rot (k) : aim (block A *ᵥ k) = A *ᵥ aim k := by
  rw [aim,radius,zz_rot h,sp_rot, ← Matrix.mulVec_smul]; rfl

theorem mask_rot (k) : s.mask (block A *ᵥ k) = s.mask k := by
  rw [mask,score,time_rot,zz_rot h]; rfl

theorem y_rot (P k) : y (A *ᵥ P) (block A *ᵥ k) = y P k := by rw [y,sp_rot,h.dot]; rfl

theorem tau_rot (P k) : tau (A *ᵥ P) (block A *ᵥ k) = A *ᵥ tau P k := by
  rw [tau,y_rot h,sp_rot, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]; rfl

theorem tt_rot (P k) : tt (A *ᵥ P) (block A *ᵥ k) = tt P k := by
  rw [tt,tau_rot h,h.dot]; rfl

theorem d_rot (b P k) : s.d b (A *ᵥ P) (block A *ᵥ k) = s.d b P k := by
  rw [d,t_rot,y_rot h]; rfl

theorem i_rot (b P k) : s.i b (A *ᵥ P) (block A *ᵥ k) = s.i b P k := by
  rw [i,s.d_rot h]; rfl

theorem w_rot (P k) : s.w (A *ᵥ P) (block A *ᵥ k) = s.w P k := by
  rw [w,s.i_rot h]; rfl

theorem R_rot (P k) : s.R (A *ᵥ P) (block A *ᵥ k) = s.R P k := by
  rw [R,s.i_rot h,s.i_rot h]; rfl

theorem S_rot (b P k) : s.S b (A *ᵥ P) (block A *ᵥ k) = s.S b P k := by
  rw [S,t_rot,s.i_rot h,tt_rot h]; rfl

theorem L_rot (P k) : s.L (A *ᵥ P) (block A *ᵥ k) = s.L P k := by
  rw [L,s.R_rot h,t_rot,tt_rot h,s.i_rot h,s.i_rot h]; rfl

theorem rotate [GenericTheory] [IntegrationTheory] [Pack.LinChangeTheory]
    {f : K4 → K} (hl : LiftsOn f s.shell) :
    s.mean f = s.mean (fun k => f (block A *ᵥ k)) :=
  (h.block.meter_eq s.scanner (fun _ => by rw [weight,s.mask_rot h]; rfl) hl).symm

end

theorem axial (hp : P ∈ sphere) : axis P *ᵥ P = P := by
  rw [axis_apply, show P ⬝ᵥ P = 1 from hp, inv_one,mul_one,mul_one,two_smul,add_sub_cancel_right]

theorem transverse (hp : P ∈ sphere) (k) : tau P (block (axis P) *ᵥ k) = -tau P k := by
  have a := tau_rot (axis_ortho P) P k
  have z : P ⬝ᵥ tau P k = 0 := by
    rw [tau,dotProduct_sub,dotProduct_smul,show P ⬝ᵥ P = 1 from hp,
      smul_eq_mul,mul_one,y,sub_self]
  rwa [axial hp,axis_apply,z,mul_zero,zero_smul,zero_sub] at a

def unit (j : Fin 3) : KV 3 := Pi.single j 1

theorem unit_dot (j : Fin 3) (P : KV 3) : unit j ⬝ᵥ P = P j := by
  rw [unit,dotProduct_comm,dotProduct_single,mul_one]

theorem unit_mem (j) : unit j ∈ sphere := by
  change unit j ⬝ᵥ unit j = 1
  rw [unit_dot,unit,Pi.single_eq_same]

/-! ## Angular constants -/

def mass : K := s.mean (s.L (unit 0))
def level (b : Bool) : K := s.mean (s.S b (unit 0))
def total : K := s.mean (fun _ => 1)

variable [GenericTheory] [IntegrationTheory]

theorem invariant [Pack.LinChangeTheory] {Q : KV 3} {f : KV 3 → K4 → K}
    (hp : P ∈ sphere) (hq : Q ∈ sphere) (hl : LiftsOn (f P) s.shell)
    (h : ∀ {A}, Ortho A → ∀ P k, f (A *ᵥ P) (block A *ᵥ k) = f P k) :
    s.mean (f P) = s.mean (f Q) := by
  rw [s.rotate (axis_ortho (Q+P)) hl]
  have e : axis (Q+P) *ᵥ Q = P := axis_swap
    ((show Q ⬝ᵥ Q = 1 from hq).trans (show P ⬝ᵥ P = 1 from hp).symm)
  exact s.scanner.congr (fun k _ => by simpa only [e] using h (axis_ortho (Q+P)) Q k)

theorem mean_L [Pack.LinChangeTheory] (hp : P ∈ sphere) : s.mean (s.L P) = s.mass :=
  s.invariant hp (unit_mem _) (s.read hp).lL (fun h => s.L_rot h)

theorem mean_S [Pack.LinChangeTheory] (b) (hp : P ∈ sphere) :
    s.mean (s.S b P) = s.level b :=
  s.invariant hp (unit_mem _) ((s.read hp).lS _) (fun h => s.S_rot h _)

theorem level_price (b) : Price (-(2*s.ell)) (s.level b) := by
  refine s.scanner.price ((s.read (unit_mem _)).lS _) fun k hk => ?_
  obtain ⟨_,e⟩ := Band.resolution hk (unit_mem 0)
  exact (e.price_S b).mono (by linarith only [e.le])

theorem total_price : Price 0 s.total :=
  s.scanner.price (.const _) fun _ _ => .one

theorem mass_nonneg : 0 ≤ s.mass := by
  apply volumeZ_nonneg (s.scanner.integ (s.read (unit_mem 0)).lL)
  intro k
  by_cases e : s.weight k = 0
  · rw [e, zero_mul]
  obtain ⟨_,h⟩ := Band.resolution (s.scanner.mem e) (unit_mem 0)
  exact mul_nonneg (s.scanner.nonneg _) h.L_val.pos.le

omit [GenericTheory] [IntegrationTheory] in
theorem edge {x y : K} {a b r : ℝ} (hx : Price a x) (hy : Low b y)
    (le : r ≤ a-b) : Edge r x y :=
  Edge.of_quotient ((hx.div hy).mono le) hy.ne_zero

theorem total_edge : Edge (-(2*s.ell)) s.total s.mass := by
  refine s.scanner.edge (.const _) (s.read (unit_mem _)).lL ?_ ?_
  · intro _ hk; obtain ⟨_,h⟩ := Band.resolution hk (unit_mem 0); exact h.L_val.pos.le
  intro _ hk; obtain ⟨_,h⟩ := Band.resolution hk (unit_mem 0)
  exact edge .one h.L_val.low (by linarith only [h.nonneg])

omit [GenericTheory] [IntegrationTheory] in
theorem dim4 : Nat.card (Cart.Index K4) = 4 :=
  (Nat.card_congr (Equiv.sigmaUnique (Fin 4) (fun _ => Unit))).trans (Nat.card_fin _)

variable [ElemTheory] [FourierTheory]

theorem total_low : Low (16*s.ell) s.total := by
  have hx : Low 0 (s.weight (ktx 1 (unit 0))) := by
    rw [weight,s.mask_unit (unit_mem _),one_pow]
    exact Bright.one.low
  have hi : IntegrableZ s.weight volumeZ := by
    simpa only [mul_one] using s.scanner.integ (.const 1)
  have lo := volume_low hi s.hol_weight s.scanner.nonneg
    (show 3*s.ell < 4*s.ell by linarith only [s.pos]) hx
  rw [dim4] at lo
  unfold total mean meter
  simp only [mul_one]
  exact lo.mono (by push_cast; linarith only)

theorem mass_low : Low (18*s.ell) s.mass := by
  intro h
  apply s.total_low
  obtain ⟨_,p,e⟩ := s.total_edge
  rw [e]
  exact (p.mul_high h).mono (by linarith only)

theorem mass_pos : 0 < s.mass := lt_of_le_of_ne s.mass_nonneg (Ne.symm s.mass_low.ne_zero)

end Lens

end

/-!
# Moment calculation for the angular kernel

Here we show that averaging against L (and dividing by its mass)
gives a price gain of ℓ on an observable which has price q pointwise
(at angular resolution q, see `Lens.Resolution`). See `moment_bound`.

We use axial symmetry via differentiation: a transverse integral
with a speed weight is zero by reflection; differentiating gives
the identity of the means of M and J. At the level of prices M is
like the kernel times a price q factor (up to overall normalization),
and J saves at least the full gain ℓ.

Next, the angular averaging operator `T` and its approximate inverse
by finite Neumann series. A width is an exponent through which
we have arc regularity. The operator preserves angular width
(during an arc test, one straightens the output angle by rotating,
so the small denominators in L are no problem). Its difference
from the identity gains in price by ℓ minus the width, using the
above moment calculation and an angular Lipschitz estimate.

`Family.residual_steady`, `Family.solve_steady` are the iteration
bounds, allowing dependence on parameters as well. We also record
the equivariance under orthogonal transformations.
-/

namespace Lens
open ZoomCalc Set
open scoped Matrix

variable [Zoom] {P : KV 3}

section momentCalculation
section
variable {s : Lens} {A : KMat 3 3} {g : K4 → K}

theorem odd [IntegrationTheory] [GenericTheory] [Pack.LinChangeTheory]
    (h : Ortho A) (hl : LiftsOn g s.shell)
    (he : ∀ k ∈ s.shell, g (block A *ᵥ k) = -g k) :
    s.mean g = 0 :=
  eq_zero_of_neg_eq ((meter_neg _ _).symm.trans
    (((s.rotate h hl).trans (s.scanner.congr he)).symm))

end

def towards (j : Fin 3) (x : K) : KV 3 := x.cos • unit 0 + x.sin • unit j

theorem towards_dot (j) (x) (P) :
    towards j x ⬝ᵥ P = x.cos * P 0 + x.sin * P j := by
  rw [towards, add_dotProduct, smul_dotProduct, smul_dotProduct, unit_dot, unit_dot]; rfl

variable {j : Fin 3}

theorem towards_j (hj : j ≠ 0) (x) : towards j x j = x.sin := by
  simp [towards,unit,hj]

theorem towards_mem (hj : j ≠ 0) (x) : towards j x ∈ sphere := by
  have h : towards j x 0 = x.cos := by simp [towards,unit,hj.symm]
  change _ ⬝ᵥ _ = 1
  rw [towards_dot,h,towards_j hj,←sq,←sq,add_comm,K.sin_sq_add_cos_sq]

variable (s : Lens)

def spin (j) (x : K) := towards j (mon (4*s.ell)*x)

theorem spin_zero (j) : s.spin j 0 = unit 0 := by simp [spin,towards]

theorem spin_curve [ElemTheory] (hj : j ≠ 0) {k} (hk : s.Band k) :
    s.Curve (s.spin j) (fun _ => k) := by
  let f (x : K) := mon (4*s.ell) * x
  have p x (hx : x ∈ delta) : Price (4*s.ell) (f x - f 0) := by
    rw [show f 0 = 0 from mul_zero _, sub_zero]
    exact ((Price.mon _).mul (mem_delta.mp hx).price).mono (add_zero _).ge
  have a : Arc f := (Arc.const _).mul .id
  have p' x (hx : x ∈ delta) := (p x hx).mono (by linarith only [s.pos] : 0 ≤ 4*s.ell)

  refine ⟨fun _ _ => towards_mem hj _, fun _ _ => hk,
    ((a.cos p').smul (.const _)).add ((a.sin p').smul (.const _)),
    .const _, ?_, fun _ _ => by rw [sub_self]; exact .zero⟩
  intro x hx
  rw [spin,spin,towards,towards, add_sub_add_comm, ←sub_smul, ←sub_smul]
  exact (((p x hx).cos_sub.smul (sphere_price (unit_mem _))).add
    ((p x hx).sin_sub.smul (sphere_price (unit_mem _)))).high (by linarith only [s.pos])

def slope (j : Fin 3) (k : K4) : K :=
  s.w (unit 0) k * (- y (unit 0) k + 3/2 * (ksp k j)^2 * s.i false (unit 0) k)

variable [ElemTheory]

theorem power_dif {f : K → K} {a v}
    (hf : HasDifZ f 0 v a) (hp : 0 < f 0) :
    HasDifZ (fun x => (f x)⁻¹ * K.sqrt ((f x)⁻¹)) 0 v
      ((f 0)⁻¹ * K.sqrt ((f 0)⁻¹) * (-(3/2) * a * (f 0)⁻¹)) := by
  have h := hf.inv hp.ne'
  have p := inv_pos.mpr hp
  have e := K.sq_sqrt p.le
  have ne := (K.sqrt_pos.mpr p).ne'
  convert! h.mul (h.sqrt p) using 1

  generalize K.sqrt ((f 0)⁻¹) = b at *
  have z : b^2 * f 0 = 1 := by rw [e,inv_mul_cancel₀ hp.ne']
  field_simp
  rw [mul_comm (f 0) (b^2), z]
  ring

theorem slope_dif (hj : j ≠ 0) {k} (hk : s.Band k) :
    HasDifZ (fun x => s.w (s.spin j x) k * tau (s.spin j x) k j)
      0 (mon (4*s.ell))⁻¹ (s.slope j k) := by
  let a := mon (4*s.ell)
  have da : HasDifZ (fun x => a*x) 0 a⁻¹ 1 := by
    simpa only [zero_mul, zero_add, mul_inv_cancel₀ (show a ≠ 0 from (mon_pos _).ne')] using
      (HasDifZ.const a).mul (HasDifZ.id (x:=0) (v:=a⁻¹))
  have dj : HasDifZ (fun x => s.spin j x j) 0 a⁻¹ 1 := by
    simp only [spin,towards_j hj]
    simpa only [mul_zero,mul_one,K.cos_zero] using da.sin
  have hj0 : unit 0 j = 0 := Pi.single_eq_of_ne hj _
  have dy : HasDifZ (fun x => y (s.spin j x) k) 0 a⁻¹ (ksp k j) := by
    simp only [spin,y,towards_dot]
    simpa using (da.cos.mul (.const (ksp k 0))).add (da.sin.mul (.const (ksp k j)))
  have dt : HasDifZ (fun x => tau (s.spin j x) k j) 0 a⁻¹ (-y (unit 0) k) := by
    simpa only [s.spin_zero,hj0,mul_zero,mul_one,zero_add,zero_sub] using!
      (HasDifZ.const (ksp k j)).sub (dy.mul dj)

  have dd : HasDifZ (fun x => s.d false (s.spin j x) k) 0 a⁻¹ (0-ksp k j) :=
    (HasDifZ.const _).sub dy
  have dw := power_dif dd (hk.d_pos (towards_mem hj _) _)
  convert! dw.mul dt using 1
  rw [s.spin_zero,slope,tau,Pi.sub_apply,Pi.smul_apply,hj0,smul_zero]
  simp only [w,i]
  ring

omit [ElemTheory] in
theorem slope_sum {k} (hk : s.Band k) :
    s.slope 1 k + s.slope 2 k = s.M (unit 0) k - s.J (unit 0) k := by
  let t := s.t false k
  have hd : t - ksp k 0 ≠ 0 := by
    simpa only [d,y,unit_dot] using (hk.d_pos (unit_mem 0) false).ne'
  unfold slope M J
  simp only [zz,dotProduct,Fin.sum_univ_three,i,d]
  simp only [y, unit_dot]
  unfold t at hd
  field_simp
  ring

variable [IntegrationTheory] [GenericTheory] [Pack.LinChangeTheory] [ArcTheory]

theorem mean_slope (hj : j ≠ 0) : s.mean (s.slope j) = 0 := by
  let F x k := s.w (s.spin j x) k * tau (s.spin j x) k j
  have hp x : s.spin j x ∈ sphere := towards_mem hj _
  have arc k (hk : k ∈ s.shell) : Arc (fun x => F x k) :=
    let c := s.spin_curve hj hk
    c.aw.mul (c.atau.apply j)
  have lift x : LiftsOn (F x) s.shell :=
    (s.read (hp x)).lw.mul ((s.read (hp x)).ltau.apply j)
  have nil x : meter s.weight (F x) = 0 := by
    refine odd (axis_ortho (s.spin j x)) (lift x) fun k _ => ?_
    have e := s.w_rot (axis_ortho (s.spin j x)) (s.spin j x) k
    rw [axial (hp x)] at e
    unfold F
    rw [e, transverse (hp x), Pi.neg_apply, mul_neg]

  have d := s.scanner.dif arc (fun x _ => lift x) (fun _ hk => s.slope_dif hj hk)
  have e := d.difZ
  simp only [nil,difZ_const] at e
  exact e.symm

theorem moment (hp : P ∈ sphere) : s.mean (s.M P) = s.mean (s.J P) := by
  have eM : s.mean (s.M P) = s.mean (s.M (unit 0)) := by
    refine s.invariant hp (unit_mem _) (s.read hp).lM fun h _ _ => ?_
    rw [M, s.w_rot h, t_rot, s.d_rot h]; rfl
  have eJ : s.mean (s.J P) = s.mean (s.J (unit 0)) := by
    refine s.invariant hp (unit_mem _) (s.read hp).lJ fun h _ _ => ?_
    rw [J, s.w_rot h, t_rot, zz_rot h, s.i_rot h]; rfl
  rw [eM, eJ]
  apply sub_eq_zero.mp
  rw [← meter_sub, ← s.scanner.congr (fun _ hk => s.slope_sum hk), meter_add,
    ← mean, ← mean, s.mean_slope (by decide), s.mean_slope (by decide), add_zero]

/-- Compare a mean with the mass. The pointwise price hypothesis
incorporates one power of distance (resolution price) relative to
the price of L. In the mean that yields an ℓ gain. -/
theorem moment_bound {p : ℝ} {f : K4 → K} (hp : P ∈ sphere) (hl : LiftsOn f s.shell)
    (h : ∀ k q, Resolution s P k q → Price (p + 2*s.ell - 3*q) (f k)) :
    Edge (p + s.ell) (s.mean f) s.mass := by
  have em : Edge (p + 2*s.ell) (s.mean f) (s.mean (s.M P)) := by
    refine s.scanner.edge hl (s.read hp).lM ?_ ?_
    · intro _ hk; obtain ⟨_,e⟩ := Band.resolution hk hp; exact e.M_val.pos.le
    intro _ hk
    obtain ⟨_,e⟩ := Band.resolution hk hp
    exact edge (h _ _ e) e.M_val.low (by linarith only)

  have ej : Edge (-s.ell) (s.mean (s.J P)) (s.mean (s.L P)) := by
    refine s.scanner.edge (s.read hp).lJ (s.read hp).lL ?_ ?_
    · intro _ hk; obtain ⟨_,e⟩ := Band.resolution hk hp; exact e.L_val.pos.le
    intro _ hk
    obtain ⟨_,e⟩ := Band.resolution hk hp
    exact edge e.price_J e.L_val.low (by linarith only [e.le])

  rw [s.moment hp] at em
  rw [s.mean_L hp] at ej
  exact (em.trans ej).mono (by linarith only)

end momentCalculation

/-! ## The angular averaging operator -/

variable {a p q : ℝ}

/-- Range of an angular trial. -/
structure Track (a : ℝ) (F : K → KV 3) : Prop where
  arc : Arc F
  mem : MapsTo F delta sphere
  near : ∀ t ∈ delta, Near a (F t) (F 0)

def angular (a : ℝ) : Trials (KV 3) where
  set := sphere
  run := Track a
  stays h := h.mem

abbrev Angular (a p : ℝ) (f : KV 3 → K) : Prop := Steady (angular a) p f

variable {f g : KV 3 → K}

theorem angular_lip [ArcTheory] {Q : KV 3}
    (ha : 0 ≤ a) (h : Angular a p f)
    (hp : P ∈ sphere) (hq : Q ∈ sphere) (hd : Price q (Q-P)) :
    Price (p+(q-a)) (f Q - f P) := by
  rcases le_or_gt q a with le|gt
  · exact ((h.price hq).sub (h.price hp)).mono (by linarith only [le])
  let r := mon (q-a)
  let v := r⁻¹ • (Q-P)
  let Y (t : K) := P + t • v
  let Z t := axis (Y 0 + Y t) *ᵥ P
  have y₀ : Y 0 = P := by simp only [Y, zero_smul, add_zero]
  have yr : Y r = Q := by
    unfold Y v
    rw [smul_inv_smul₀ (show r ≠ 0 from (mon_pos _).ne'),add_sub_cancel]
  have vp : Price a v :=
    (((ExactPrice.mon _).low.inv).smul hd).mono (by linarith only)
  have yn t (ht : t ∈ delta) : Near a (Y t) (Y 0) := by
    rw [y₀]
    refine Near.of_high ha ?_ (sphere_price hp)
    unfold Y; rw [add_sub_cancel_left]
    exact ((mem_delta.mp ht).smul_price vp).mono (zero_add _).ge
  have hy : Y 0 ∈ sphere := y₀.symm ▸ hp
  have ya : Arc Y := .add (.const _) (.smul .id (.const _))
  have tr : Track a Z :=
    let ⟨ar,n⟩ := axis_arc ya ha yn hy (sphere_price hp)
    ⟨ar,(fun _ _ => rotates (axis_ortho _) hp),n⟩

  have z₀ : Z 0 = P := by unfold Z; rw [y₀]; exact axis_swap rfl
  have zr : Z r = Q := by
    unfold Z; rw [y₀,yr]
    exact axis_swap ((show P ⬝ᵥ P = 1 from hp).trans (show Q ⬝ᵥ Q = 1 from hq).symm)
  rw [← zr, ← z₀]
  exact (h.arc tr).price_sub (fun _ ht => h.price (tr.mem ht))
    (mem_delta.mpr ((Price.mon _).high (by linarith only [gt]))) zero_mem_delta
    (by rw [sub_zero]; exact .mon _)

variable (s : Lens)

/-- The normalized averaging operator. -/
def T (f : KV 3 → K) (P : KV 3) :=
  s.mean (fun k => f (aim k) * s.L P k) / s.mass

def solve (f : KV 3 → K) : ℕ → KV 3 → K
  | 0 => 0
  | n+1 => solve f n + (f - s.T (solve f n))

theorem T_add : s.T (f+g) = s.T f + s.T g := by
  funext P; simp only [T,mean,Pi.add_apply,add_mul,meter_add,add_div]

theorem T_zero : s.T 0 = 0 := by
  funext P; simp only [T,mean,Pi.zero_apply,zero_mul,meter_zero,zero_div]

theorem residual (n) :
    f - s.T (s.solve f (n+1)) =
      (f - s.T (s.solve f n)) - s.T (f - s.T (s.solve f n)) := by
  rw [solve,T_add, sub_add_eq_sub_sub]

theorem aim_lift (h : LiftsOn f sphere) :
    LiftsOn (fun k => f (aim k)) s.shell :=
  h.comp s.lifts_aim fun _ hk => Band.aim_mem hk

variable {A : KMat 3 3}

theorem T_rotate [GenericTheory] [IntegrationTheory] [Pack.LinChangeTheory]
    (h : Ortho A) (hp : P ∈ sphere) (hf : LiftsOn f sphere)
    (e : ∀ Q ∈ sphere, f (A *ᵥ Q) = g Q) :
    s.T f (A *ᵥ P) = s.T g P := by
  unfold T
  rw [s.rotate h ((s.aim_lift hf).mul (s.read (rotates h hp)).lL)]
  refine congrArg (· / s.mass) (s.scanner.congr (fun k hk => ?_))
  rw [aim_rot h, s.L_rot h, e _ (Band.aim_mem hk)]

theorem price_error [ElemTheory] [FourierTheory] [ArcTheory]
    [IntegrationTheory] [GenericTheory] [Pack.LinChangeTheory]
    (hp : P ∈ sphere) (ha : 0 ≤ a) (hf : Angular a p f) :
    Price (p+s.ell-a) (f P - s.T f P) := by
  have e : Edge ((p-a)+s.ell)
      (s.mean (fun k => (f P - f (aim k)) * s.L P k)) s.mass := by
    apply s.moment_bound hp (((LiftsOn.const _).sub (s.aim_lift hf.lifts)).mul
      (s.read hp).lL)
    intro _ _ h
    have d := angular_lip ha hf hp h.band.aim_mem h.dist
    exact (d.sub_symm.mul h.L_val.price).mono (by linarith only)
  simp only [sub_mul,mean,meter_sub,meter_mul] at e
  rw [← mean,s.mean_L hp] at e
  have b := e.quotient
  rw [sub_div,mul_div_cancel_right₀ _ s.mass_pos.ne'] at b
  exact b.mono (by linarith only)

variable {X B : Type} [Reps X B] {D : Trials X} {F : X → KV 3 → K}

abbrev Family (D : Trials X) (a p : ℝ) (F : X → KV 3 → K) : Prop :=
  Steady (D.pair (angular a)) p (Function.uncurry F)

/-- Allow constant trials. -/
def Constant (D : Trials X) : Prop :=
  ∀ x ∈ D.set, D.run (fun _ => x)

namespace Family
variable (hd : Constant D)

theorem at_point (h : Family D a p F) (hd : Constant D) {x} (hx : x ∈ D.set) :
    Angular a p (F x) := by
  have ht : Trips (angular a) D (fun _ => x) :=
    ⟨fun _ _ => hx, fun _ => hd _ hx,.const _⟩
  exact h.comp (ht.pair .id)

variable [GenericTheory] [IntegrationTheory]

theorem T_lift (h : Family D a p F) :
    LiftsOn (fun z => s.T (F z.1) z.2) (D.pair (angular a)).set := by
  simp only [T,div_eq_mul_inv]
  refine LiftsOn.mul (s.scanner.lift (p:=p - 2*s.ell) ?_ ?_) (.const _)
  · let U := (D.pair (angular a)).set ×ˢ s.shell
    have read : s.ReadsAt U (fun z => z.1.2) Prod.snd :=
      ⟨fun _ hz => hz.1.2, fun _ hz => hz.2, LiftsOn.id.fst.snd, LiftsOn.id.snd⟩
    exact (h.lifts.comp (LiftsOn.id.fst.fst.pair
      (s.lifts_aim.comp read.lk read.band)) (fun _ hz =>
        ⟨hz.1.1,Band.aim_mem hz.2⟩)).mul read.lL
  · rintro ⟨⟨x,P⟩,k⟩ ⟨⟨hx,hp⟩,hk⟩
    obtain ⟨_,e⟩ := Band.resolution hk hp
    have pv : Price p (F x (aim k)) :=
      h.price (x:=(x,aim k)) ⟨hx,e.band.aim_mem⟩
    exact (pv.mul e.L_val.price).mono (by linarith only [e.le])

variable [ArcTheory] [Pack.LinChangeTheory]
include hd

theorem T_arc (ha : 0 ≤ a) (h : Family D a p F) {x : K → X} {P : K → KV 3}
    (hx : D.run x) (hp : Track a P) :
    Arc (fun t => s.T (F (x t)) (P t)) := by
  let A t := axis (P 0 + P t)
  let G t Q := F (x t) (A t *ᵥ Q)
  have rot t : Ortho (A t) := axis_ortho _
  have h₀ := hp.mem zero_mem_delta
  have lift t (ht : t ∈ delta) : LiftsOn (F (x t)) sphere :=
    (at_point h hd (D.stays hx ht)).lifts
  have e t (ht : t ∈ delta) :
      s.T (G t) (P 0) = s.T (F (x t)) (P t) := by
    have eq : A t *ᵥ P 0 = P t :=
      axis_swap ((show P 0 ⬝ᵥ P 0 = 1 from h₀).trans
        (show P t ⬝ᵥ P t = 1 from hp.mem ht).symm)
    have m := s.T_rotate (g:=G t) (rot t) h₀ (lift t ht) (fun _ _ => rfl)
    rwa [eq, eq_comm] at m
  refine Arc.congr ?_ e
  simp only [T,div_eq_mul_inv]
  refine Arc.mul (s.scanner.arc ?_ ?_) (.const _)
  · intro k hk
    obtain ⟨ar,n⟩ := axis_arc hp.arc ha hp.near h₀ (sphere_price (Band.aim_mem hk))
    have hg : Track a (fun t => A t *ᵥ aim k) :=
      ⟨ar,(fun t _ => rotates (rot t) (Band.aim_mem hk)),n⟩
    exact (h.arc (x:=fun t => (x t,A t *ᵥ aim k)) ⟨hx,hg⟩).mul (.const _)
  · intro t ht
    exact ((lift t ht).comp ((LiftsOn.const _).mulVec s.lifts_aim)
      (fun _ hk => rotates (rot t) (Band.aim_mem hk))).mul (s.read h₀).lL

variable [ElemTheory] [FourierTheory]

theorem error (ha : 0 ≤ a) (h : Family D a p F) :
    Family D a (p+s.ell-a) (fun x => F x - s.T (F x)) :=
  ⟨fun hz => s.price_error hz.2 ha (at_point h hd hz.1),
    fun hz => (h.arc hz).sub (T_arc s hd ha h hz.1 hz.2),
    h.lifts.sub (T_lift s h)⟩

theorem residual_steady (ha : 0 ≤ a) (h : Family D a p F) (n : ℕ) :
    Family D a (p+n*(s.ell-a)) (fun x => F x - s.T (s.solve (F x) (n : ℕ))) := by
  induction n with
  | zero =>
    simp only [solve,T_zero,sub_zero,Nat.cast_zero,zero_mul,add_zero]
    exact h
  | succ n ih =>
    simp only [residual]
    exact (error s hd ha ih).mono (by push_cast; linarith only)

theorem solve_steady (ha : 0 ≤ a) (le : a ≤ s.ell) (h : Family D a p F) (n : ℕ) :
    Family D a p (fun x => s.solve (F x) n) := by
  induction n with
  | zero =>
    simp only [solve]
    exact Steady.zero
  | succ n ih =>
    simp only [solve]
    exact ih.add ((residual_steady s hd ha h n).mono (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr le))))

theorem solve_rotate (ha : 0 ≤ a) (le : a ≤ s.ell) (h : Family D a p F)
    (hr : Ortho A) {x} (hx : x ∈ D.set) (e : ∀ P ∈ sphere, F x (A *ᵥ P) = g P) (n) :
    ∀ P ∈ sphere, s.solve (F x) n (A *ᵥ P) = s.solve g n P := by
  induction n with
  | zero => intro P _; rw [solve,solve]; rfl
  | succ n ih =>
    intro P hp
    have lift := (at_point (solve_steady s hd ha le h n) hd hx).lifts
    simp only [solve]
    rw [ Pi.add_apply,Pi.add_apply,ih P hp,Pi.sub_apply,Pi.sub_apply,
      e P hp, s.T_rotate hr hp lift ih]

end Family

end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
