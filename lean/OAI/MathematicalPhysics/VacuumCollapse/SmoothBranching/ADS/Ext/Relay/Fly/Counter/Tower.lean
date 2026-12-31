module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Constants and standing estimates for flights

One ordinary-real meter, covering the scale-free estimates
in the connector test and in the stability hypotheses.
We can choose large ordinary constants still beyond this,
including stability output constants.

One faster meter for crude bounds, starting at an inverse power
of d. It can absorb all these ordinary constants by decreasing the
station threshold once. Still fits into any slightly later slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped KSolve KArith

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [Zoom]

private theorem slot_jump {n : ℕ} (hn : n ≤ 100000) :
    (s 600 : ℝ) * 2 ^ n ≤ s 600.1 := by
  have h : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  price [hn,h]

/-- The station packet. -/
structure Tower where
  h : Hall K
  dw : ℝ
  m : Model
  mag : T.Magnitude
  valid : mag.Valid dw
  d_eq : mag.pow 1 = h.d
  h_eq : mag.h = h.h
  small : h.d ≤ 0.5
  main : h.lane = .main
  raw : Hy (Ann ℝ)
  w : ℝ
  wle : w ≤ dw * s 602
  echo : Echoed ⟨mag,.main⟩ h.ann raw w
  R : Meter
  cap : Cap.limit ≤ R 0
  M : Meter
  bottom : major mag ≤ M 0
  top' (n) : n ≤ 100000 → M n ≤ (h.d ^ s 600.1)⁻¹
  A : ℝ
  C : ℝ
  D : ℝ
  stability : Stability A C
  sensitivity : Sensitivity A D
  room' (n) : n ≤ 100000 → R n ≤ K.real A
  capA : K.real A ≤ M 0
  capC : K.real C ≤ M 0
  capD : K.real D ≤ M 0
  capExp : K.real (Real.exp A) ≤ M 0

private theorem large_meter (h : Hall K) (mag : T.Magnitude)
    {dw : ℝ} (hv : mag.Valid dw)
    (e : mag.pow 1 = h.d) (hs : h.d ≤ 0.5) :
    ∃ M : Meter, major mag ≤ M 0 ∧
      ∀ n, n ≤ 100000 → M n ≤ (h.d ^ s 600.1)⁻¹ := by
  let f (n : ℕ) := mag.pow (-((s 600 : ℝ) * 2 ^ n))
  have hd : KSolve.Dial h.d mag.pow := ⟨hv.add,hv.pos,hv.anti.antitone,e,hs⟩
  have he : major mag = f 0 := by simp only [major,f,pow_zero,mul_one]
  refine ⟨⟨f, fun n => ?_, fun n => ?_⟩, he.le, fun n hn => ?_⟩
  · refine le_trans (b := mag.pow (-(s 600 : ℝ))) ?_ ?_
    · ksolve (dial := hd) []
    · exact hv.anti.antitone <| neg_le_neg <|
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · dsimp only [f]
    rw [← hv.add]
    exact (congrArg mag.pow (by rw [pow_succ];ring)).le
  · refine le_trans (hv.anti.antitone (neg_le_neg (slot_jump hn))) ?_
    ksolve (dial := hd) []

omit [Zoom] in
private theorem real_sequence (a : ℝ) (ha : 100 ≤ a) :
    ∃ (f : ℕ → ℝ) (A : ℝ), a ≤ f 0 ∧
      (∀ n, 100 ≤ f n) ∧ (∀ n, f n * f n ≤ f (n+1)) ∧ (∀ n, n ≤ 100000 → f n ≤ A) := by
  -- First get a sequence; then take a bound.
  obtain ⟨f,h0,hb,hs⟩ : ∃ f : ℕ → ℝ, a ≤ f 0 ∧ (∀ n, 100 ≤ f n) ∧
      (∀ n, f n * f n ≤ f (n+1)) := by
    refine ⟨fun n => a ^ ((2 : ℕ)^n), by simp, fun n => ?_, fun n => ?_⟩
    · exact ha.trans (le_self_pow₀ (by linarith) (by positivity))
    · dsimp only
      rw [pow_succ (2 : ℕ),mul_two,pow_add]
  have hm : Monotone f := monotone_nat_of_le_succ fun n => by
    have h1 : 1 ≤ f n := le_trans (by norm_num) (hb n)
    exact (le_mul_of_one_le_right (zero_le_one.trans h1) h1).trans (hs n)
  exact ⟨f, f 100000,h0,hb,hs,fun _ hn => hm hn⟩

omit [Zoom] in
theorem towers [Geod.Theory] (L : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ [Zoom] {h : Hall K} {dw : ℝ},
      Station h dw b → ∀ m, ∃ c : Tower, c.h = h ∧ c.dw = dw ∧ c.m = m ∧ K.real L ≤ c.M 0 := by
  obtain ⟨f,A,h0,hb,hs,hA⟩ := real_sequence (max 100 Cap.C) (le_max_left ..)
  obtain ⟨C,hC⟩ := stability A
  obtain ⟨D,hD⟩ := sensitivity A
  obtain ⟨Z,za,zc,zd,ze,zl,z2⟩ :
      ∃ Z, A ≤ Z ∧ C ≤ Z ∧ D ≤ Z ∧ Real.exp A ≤ Z ∧ L ≤ Z ∧ 2 ≤ Z := by
    refine ⟨max A (max C (max D (max (Real.exp A) (max L 2)))), ?_⟩
    simp
  have zp : 0 < Z := lt_of_lt_of_le (by norm_num) z2
  refine ⟨Z⁻¹,inv_pos.mpr zp, ?_⟩
  intro _ h dw H m
  obtain ⟨mag,r,w,hv,e,eh,hw,hE⟩ := H.data
  have half : h.d ≤ 0.5 := H.small.trans <| by
    rw [map_inv₀]
    have h2 : (2 : K) ≤ K.real Z := by simpa only [map_ofNat] using K.real_strictMono.monotone z2
    exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
  have dial : KSolve.Dial h.d mag.pow := ⟨hv.add,hv.pos,hv.anti.antitone,e,half⟩
  have cost {x : ℝ} (hx : x ≤ Z) : K.real x ≤ major mag := by
    refine (K.real_strictMono.monotone hx).trans ?_
    have hzp : 0 < K.real Z := by simpa using K.real_strictMono zp
    have hh := H.small
    rw [map_inv₀] at hh
    rw [major]
    have msmall : mag.pow (s 600) ≤ h.d := (hv.anti.antitone (show (1:ℝ) ≤ s 600 by price [])).trans_eq e
    ksolve (dial := dial) [hzp,hh,msmall]
  obtain ⟨M,M0,Mtop⟩ := large_meter h mag hv e half
  let R : Meter := {
    read n := K.real (f n)
    big n := by simpa only [map_ofNat] using K.real_strictMono.monotone (hb n)
    jump n := by simpa using K.real_strictMono.monotone (hs n)
  }
  exact ⟨⟨h,dw,m, mag,hv,e,eh,half,H.main,r,w,hw,hE,
    R,K.real_strictMono.monotone ((le_max_right ..).trans h0),
    M,M0,Mtop,A,C,D,hC,hD,
    fun n hn => K.real_strictMono.monotone (hA n hn),
    (cost za).trans M0, (cost zc).trans M0, (cost zd).trans M0,
    (cost ze).trans M0⟩,rfl,rfl,rfl,(cost zl).trans M0⟩

export T.Glide (jac pair)
namespace Tower

variable (c : Tower)

abbrev b : Spine K := c.h.ann.toSpine
abbrev tag (q : ℚ) : K := c.h.d ^ s q
abbrev fee (q : ℚ) : ℝ := c.dw * s q

theorem reg : c.b.Regular c.w := c.echo.regular.toRegular

theorem slim : c.b.Slim c.mag Cap.limit := c.echo.slim

theorem flown : c.b.Flown c.w := c.echo.flown

theorem width : 0 ≤ c.w := c.reg.width
theorem weight : 0 ≤ c.dw := c.valid.weight

theorem fee_pos (q : ℚ) : 0 ≤ c.fee q := mul_nonneg c.weight (by positivity)

theorem room (n : ℕ) (hn : n ≤ 100000 := by decide) : c.R n ≤ K.real c.A :=
  c.room' n hn

theorem change (n : ℕ) (hn : n ≤ 100000 := by decide) : c.R n ≤ c.M 0 :=
  (c.room n hn).trans c.capA

theorem top (n : ℕ) (hn : n ≤ 100000 := by decide) : c.M n ≤ (c.tag 600.1)⁻¹ :=
  c.top' n hn

theorem dial : KSolve.Dial c.h.d c.mag.pow :=
  ⟨c.valid.add,c.valid.pos,c.valid.anti.antitone,c.d_eq,c.small⟩

theorem tag_pos (q : ℚ) : 0 < c.tag q := pow_pos (c.d_eq ▸ c.valid.pos _) _

theorem tag_exact (q : ℚ) : ExactPrice (c.fee q) (c.tag q) := by
  have hd := c.valid.exactPrice 1
  rw [c.d_eq,mul_one] at hd
  simpa only [fee,mul_comm] using hd.pow (s q)

theorem toll_cap (n : ℕ) (hn : n ≤ 100000 := by decide) : c.M n ≤ toll c.h := by
  refine (c.top n hn).trans ?_
  rw [toll]
  ksolve (dial := c.dial) []

section
variable [GenericTheory]
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable {n : ℕ} {x : X}

theorem cost (hx : c.M.OK n x) (hn : n ≤ 100000 := by decide) :
    Price (-c.fee 602) x := by
  apply price_size.mp
  refine (c.tag_exact 602).inv.price.of_abs_le ?_
  rw [abs_of_nonneg (size_nonneg _)]
  refine hx.sz.trans ((c.top n hn).trans ?_)
  ksolve (dial := c.dial) []

theorem low {a} (ha : c.M.Box n |a|) (hn : n ≤ 100000 := by decide) :
    Low (c.fee 602) a := by
  simpa using (c.cost ha.ok_inv hn).inv (inv_ne_zero ha.ne)
end

section
open scoped PairLift
variable [GenericTheory]

lemma major_pos : 0 < major c.mag := c.valid.pos _

lemma coarseBox {a} (ha : Between (major c.mag) a) : c.M.Box 0 a :=
  ⟨(one_div_le_one_div_of_le c.major_pos c.bottom).trans ha.1,ha.2.trans c.bottom⟩

lemma slimBox {a} (ha : Between Cap.limit a) : c.R.Box 0 a :=
  ⟨(one_div_le_one_div_of_le (zero_lt_one.trans_le c.slim.constant) c.cap).trans ha.1,
    ha.2.trans c.cap⟩

lemma len : c.M.Box 0 c.b.len := c.coarseBox c.echo.coarse.len
lemma a : c.M.Box 0 c.b.a := c.coarseBox c.echo.coarse.a
lemma wide : c.M.Box 0 c.b.wide := c.coarseBox c.echo.coarse.wide
lemma near : c.M.Box 0 c.b.near := c.coarseBox c.echo.coarse.near
lemma quiet : c.M.Box 0 c.b.quiet := c.coarseBox c.echo.coarse.quiet
lemma ut : c.M.Box 0 c.b.ut := c.coarseBox c.echo.coarse.ut
lemma uz : c.M.Box 0 c.b.uz := c.coarseBox c.echo.coarse.uz
lemma vz : c.M.Box 0 c.b.vz := c.coarseBox c.echo.coarse.vz

abbrev U := c.b.len / c.h.h

lemma orient : c.b.orient = -1 :=
  by simpa using c.echo.position.orient

lemma hbox : c.M.Box 0 c.h.h := by
  rw [← c.h_eq]
  apply c.coarseBox
  unfold Between major
  ksolve (dial := c.dial) []

lemma h_le : c.h.h ≤ 1 := by
  rw [← c.h_eq]; ksolve (dial := c.dial) []

lemma unitBox : c.M.Box 1 c.U := c.len.div c.hbox

/-! ## A broad band -/

open Meter Set

/-- Aisle in pitch. -/
def aisle : Set K :=
  bank (c.fee 602) {p | |c.h.ann.x p| ≤ c.tag 600.5}

/-- And in coordinates. -/
def road : Set K4 := {q | q 2 ∈ c.aisle}

/-- Cartesian. -/
def town : Set K4 :=
  bank (c.fee 602) {x | |c.h.level x| ≤ c.tag 600.5}

theorem tip_pos : 0 < tip c.h := c.tag_pos _

theorem hundred : 100 * tip c.h ≤ c.tag 600.5 := by
  unfold tip
  ksolve (dial := c.dial) []

section
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

theorem tag_control {q} {x : K} (hi : High (c.fee q) x) : |x| < c.tag q := by
  simpa only [abs_of_pos (c.tag_pos q)] using hi.abs_lt (c.tag_exact q).low

theorem tag_size {q} {x : X} (hi : High (c.fee q) x) : size x < c.tag q :=
  (le_abs_self _).trans_lt (c.tag_control (high_size.mpr hi))

/-- All errors with the indicated budget lie well below the reciprocal meter scale. -/
theorem tiny {ε : K} {n : ℕ} {x : X} (he : ε ≤ c.tag 600.5) (hx : c.M.O ε n x)
    (hn : n ≤ 100000 := by decide) : size x ≤ c.tag 600.4 := by
  refine hx.bd.trans ((mul_le_mul (c.top n hn) he hx.nn ?_).trans ?_)
  · exact inv_nonneg.mpr (c.tag_pos _).le
  ksolve (dial := c.dial) []

theorem tiny_le (n : ℕ) (hn : n ≤ 100000 := by decide) :
    c.tag 600.4 ≤ 1 / c.M n := by
  refine le_trans ?_ (one_div_le_one_div_of_le (c.M.pos _) (c.top n hn))
  ksolve (dial := c.dial) []

end

variable {p p' : K} {x y : K4} {ε : K} {n : ℕ}

theorem tiny_le_lt (n : ℕ) (hn : n < 100000 := by decide) :
    2 * c.tag 600.4 < 1 / c.M n := by
  refine lt_of_lt_of_le ?_ (one_div_le_one_div_of_le (c.M.pos _) (c.top n hn.le))
  ksolve (dial := c.dial) []

theorem tiny_abs (he : ε ≤ c.tag 600.5) (hp : c.M.O ε n p)
    (hn : n ≤ 100000 := by decide) : |p| ≤ c.tag 600.4 :=
  (size_k _).symm.trans_le (c.tiny he hp hn)

theorem perturb {k} (he : ε ≤ c.tag 600.5) (hp : c.M.Box k p)
    (hd : c.M.O ε n (p'-p))
    (hk : k < 100000 := by decide) (hn : n ≤ 100000 := by decide) :
    c.M.Box (k+1) p' :=
  hp.perturb ((c.tiny_abs he hd hn).trans (c.tiny_le (k+1) hk))

theorem x_sub : c.h.ann.x p - c.h.ann.x p' = c.b.a * (p-p') := by
  rw [Ann.x,Ann.x,← mul_sub,sub_sub_sub_cancel_right]

theorem pitch_gap (h : c.M.O ε n (p - p')) :
    c.M.O ε (n+1) (c.h.ann.x p - c.h.ann.x p') := by
  rw [c.x_sub]
  exact (c.a.ok.mul h).up

theorem cart_pitch_gap (h : c.M.O ε n (x-y)) :
    c.M.O ε (n+2) (c.b.pitch x - c.b.pitch y) := by
  have d := c.reg.pitch_lip x y (size (x-y)) (fun i => by
    simpa only [Pi.sub_apply,size_k] using size_pi.mp (le_refl (size (x-y))) i)
  rw [div_eq_inv_mul] at d
  exact ((c.len.inv.ok.mul ((c.M.const 100).mul h.sized)).capAbs d).up

theorem level_gap (h : c.M.O ε n (x-y)) :
    c.M.O ε (n+3) (c.h.level x - c.h.level y) :=
  c.pitch_gap (c.cart_pitch_gap h)

theorem x_zero : c.h.ann.x c.h.ann.pdag = 0 := by simp [Ann.x]

theorem pitch_quiet (h : c.M.O (c.tag 600.5) n (c.h.ann.x p))
    (hn : n < 100000 := by decide) : c.b.Quiet p := by
  have e : c.M.O (c.tag 600.5) (n+1) (p - c.h.ann.pdag) := by
    rw [← inv_mul_cancel_left₀ c.a.pos.ne' (p - _)]
    exact (c.a.inv.ok.mul h).up
  have s : 2 * c.tag 600.4 < c.b.quiet := (c.tiny_le_lt 0).trans_le c.quiet.1
  have r : |c.h.ann.pdag - c.b.p₀| ≤ c.b.quiet / 8 := c.echo.regular.pdag
  refine (abs_sub_le p c.h.ann.pdag _).trans_lt ((add_le_add
    (c.tiny_abs le_rfl e hn) r).trans_lt ?_)
  karith [s,c.quiet.pos]

private theorem step : c.tag 602 ≤ c.tag 600.5 := by ksolve (dial := c.dial) []

theorem aisle_quiet (h : p ∈ c.aisle) : c.b.Quiet p := by
  obtain ⟨r,hr,e⟩ := h
  have d := c.M.unit_abs ((c.tag_control (mem_disc.mp e)).le.trans c.step)
  exact c.pitch_quiet ((c.M.unit_abs hr).plus_dist (c.pitch_gap d))

theorem aisle_near (h : p ∈ c.aisle) : c.b.Near p :=
  c.reg.quiet_near (c.aisle_quiet h)

theorem aisle_wide (h : p ∈ c.aisle) : c.b.Wide p :=
  c.reg.near_wide (c.aisle_near h)

theorem town_tube : c.town ⊆ c.b.tube := by
  rintro x ⟨y,hy,e⟩
  have d := c.M.unit ((c.tag_size (mem_disc.mp e)).le.trans c.step)
  have q := (c.M.unit_abs hy).plus_dist (c.level_gap d)
  exact c.reg.near_wide (c.reg.quiet_near (c.pitch_quiet q))

theorem road_band : c.road ⊆ c.b.band :=
  fun _ h => c.aisle_wide h

theorem road_wide : WideZ c.road :=
  ⟨c.fee 602, fun _ h _ e => bank_disc h (High.apply (mem_disc.mp e) 2)⟩

theorem aisle_in (h : |c.h.ann.x p| ≤ c.tag 600.5) : p ∈ c.aisle :=
  into_bank h

theorem town_in (h : |c.h.level x| ≤ c.tag 600.5) : x ∈ c.town :=
  into_bank h

theorem road_seg
    (h : |c.h.ann.x (x 2)| ≤ c.tag 600.5)
    (k : |c.h.ann.x (y 2)| ≤ c.tag 600.5) :
    Seg c.road x y := by
  intro t ht
  apply c.aisle_in
  have e : c.h.ann.x ((y + t • (x-y)) 2) =
      (1-t) * c.h.ann.x (y 2) + t * c.h.ann.x (x 2) := by
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Ann.x]
    karith
  rw [e]
  pairlift [h,k,ht.1,ht.2]

theorem into_cost (he : ε ≤ c.tag 601) (h : c.M.O ε n p)
    (hn : n ≤ 100000 := by decide) :
    |p| ≤ c.tag 600.5 := by
  refine h.abs.trans ((mul_le_mul (c.top n hn) he h.nn ?_).trans ?_)
  · exact inv_nonneg.mpr (c.tag_pos _).le
  ksolve (dial := c.dial) []

theorem town_seg (hy : |c.h.level y| ≤ 100 * tip c.h) (he : ε ≤ c.tag 601)
    (h : c.M.O ε n (x-y)) (hn : n ≤ 99990 := by decide) :
    Seg c.town x y := by
  intro t ht
  let z := y + t • (x-y)
  have d : c.M.O (c.tag 601) (n+1) (z-y) := by
    dsimp only [z]
    rw [add_sub_cancel_left]
    exact ((c.M.const t (by pairlift [ht.1,ht.2])).smul (h.relax he)).up
  have bound : 100 * tip c.h ≤ c.tag 601 := by
    unfold tip; ksolve (dial := c.dial) []
  exact c.town_in (c.into_cost le_rfl
    ((c.M.unit_abs (hy.trans bound)).plus_dist (c.level_gap d)) (by omega))

/-! ## Principal array controls -/

variable [ArcTheory]

theorem chart_dep : c.M.Depth 0 3 c.road c.b.chart :=
  ⟨c.road_wide, ⟨_, c.reg.chart_reg.toAdapted.restrict c.road_band⟩,
    fun z hz k hk h3 v hv => (c.slim.der_chart z (c.road_band hz) k hk h3 v hv).trans c.bottom⟩

theorem vel_rate : Rate c.w c.b.band c.b.vel := by
  have hi := ShiftRate.id (U := c.b.band) le_rfl
  have h := c.reg.k_reg.comp_shift ((hi.apply 2).pair (hi.apply 3))
    (fun _ hz => hz) le_rfl c.width
  rw [zero_add] at h
  exact h

theorem vel_dep : c.M.Depth 0 3 c.road c.b.vel :=
  ⟨c.road_wide, ⟨_, c.vel_rate.toAdapted.restrict c.road_band⟩,
    fun z hz k hk h3 v hv => (c.slim.der_vel z (c.road_band hz) k hk h3 v hv).trans c.bottom⟩

theorem cart_dep : c.M.Depth 0 3 c.town c.b.gCart :=
  ⟨bank_wide, ⟨_, c.reg.cart_reg.toAdapted.restrict c.town_tube⟩,
    fun z hz k hk h3 v hv => (c.slim.der_cart z (c.town_tube hz) k hk h3 v hv).trans c.bottom⟩

theorem cartR (hx : x ∈ c.b.tube) : c.R.OK 0 (c.b.gCart x) := by
  have h := c.slim.cart hx 0 (by decide) (fun _ => 0) (fun i => Fin.elim0 i)
  rw [pow_zero,one_mul,iterZ_zero] at h
  exact c.R.ok 0 (h.trans c.cap)

theorem cartOK (hx : x ∈ c.b.tube) : c.M.OK 0 (c.b.gCart x) :=
  (c.cartR hx).weaker (c.change _)

theorem velOK (hx : x ∈ c.b.band) : c.M.OK 0 (c.b.vel x) :=
  c.M.ok 0 ((c.slim.vel hx).trans (c.cap.trans (c.change _)))

theorem jacR (hx : x ∈ c.b.band) : c.R.OK 0 (jac c.b.chart x) :=
  .matrix fun i j => c.R.const _ (c.reg.pilot_jac_bound hx i j)

theorem jacOK (hx : x ∈ c.b.band) : c.M.OK 0 (jac c.b.chart x) :=
  (c.jacR hx).weaker (c.change _)

theorem jacDet (hx : x ∈ c.b.band) :
    c.M.Box 40 |(jac c.b.chart x).det| := by
  have k : c.M.OK 1 (jac c.b.chart x)⁻¹ := by
    refine Meter.O.matrix fun i j => ?_
    have e := c.reg.pilot_inv_jac_bound hx i j
    rw [div_eq_mul_inv] at e
    exact ((c.M.const 100).mul c.len.inv.ok).capAbs e
  exact ((c.jacOK hx).det_floor k (c.reg.chart_det hx)).up

variable [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem jac_slope (s : Seg c.road x y) (h : c.M.O ε n (x-y)) :
    c.M.Slope ε (n+1) x y (jac c.b.chart) (jac c.b.chart) := by
  have col := fun j => (c.chart_dep.dif (basis_size j)).slope s h
  have hx := c.chart_dep.hol s.left
  have hy := c.chart_dep.hol s.right
  have basis (A : KMat 4 4) (i j : Fin 4) :
      A i j = (A *ᵥ Pi.single j 1) i := by
    rw [Matrix.mulVec_single_one]
    rfl
  refine ⟨jac_holAt hx, jac_holAt hy, .matrix fun i j => ?_,
    fun u hu => .matrix fun i j => ?_⟩
  · rw [basis (_ - _) i j, Matrix.sub_mulVec,jac_mulVec hx,jac_mulVec hy]
    exact ((col j).gap.eval i).up
  · rw [basis (difZ _ x _) i j, basis (difZ _ y _) i j, difZ_jac hx, difZ_jac hy]
    exact (((col j).test u hu).eval i).up

end -- section

/-! ## Estimates inside the actual working depth -/

open Meter
variable [GenericTheory]

def Local (p : K) := |c.h.ann.x p| ≤ 100 * tip c.h

variable {c} {p : K} {x y : K4} {n : ℕ} {ε : K}

theorem Local.aisle (h : c.Local p) : p ∈ c.aisle :=
  c.aisle_in (h.trans c.hundred)

theorem Local.road (h : c.Local (x 2)) : x ∈ c.road := h.aisle

theorem Local.quiet (h : c.Local p) : c.b.Quiet p := c.aisle_quiet h.aisle
theorem Local.near (h : c.Local p) : c.b.Near p := c.aisle_near h.aisle
theorem Local.wide (h : c.Local p) : c.b.Wide p := c.aisle_wide h.aisle

theorem Local.band (h : c.Local (x 2)) : x ∈ c.b.band := h.wide
theorem Local.tube (h : c.Local (x 2)) : c.b.chart x ∈ c.b.tube :=
  c.reg.toCharted.into h.band

theorem Local.pitch (h : c.Local (x 2)) : c.b.pitch (c.b.chart x) = x 2 :=
  c.reg.pitch_chart h.band

theorem Local.level (h : c.Local (x 2)) : |c.h.level (c.b.chart x)| ≤ 100 * tip c.h := by
  change c.Local (c.b.pitch _)
  rwa [h.pitch]

theorem pole (c : Tower) : c.Local c.h.ann.pdag := by
  rw [Local,c.x_zero,abs_zero]
  exact mul_nonneg (by norm_num) c.tip_pos.le

theorem Local.pOK (h : c.Local p) : c.M.OK 1 p := by
  have s := c.slim.p₀.trans (c.cap.trans (c.change _))
  have d : |p - c.b.p₀| ≤ c.M 0 := h.wide.le.trans c.wide.2
  exact (c.M.ok_abs 0 s).plus_dist (c.M.ok_abs 0 d)

theorem Local.ell (h : c.Local p) : c.M.Box 0 (c.b.ℓ p) := by
  refine c.M.box_const _ ?_
  rcases c.reg.ℓ_pos h.wide with ⟨h1,h2⟩
  exact ⟨by karith [h1], by karith [h2]⟩

theorem Local.cu (h : c.Local p) : c.M.Box 1 (c.b.cu p) :=
  c.vz.div h.ell

theorem Local.ct (h : c.Local p) : c.M.Box 2 (c.b.ct p) := by
  rw [Spine.ct,c.orient,neg_neg,one_div]
  exact (h.ell.inv.mul c.ut).up

structure Along (c : Tower) (ε : K) (n : ℕ) (x y : K4) : Prop where
  l : c.Local (x 2)
  r : c.Local (y 2)
  depth : n ≤ 20000
  small : ε ≤ c.tag 601
  diff : c.M.O ε n (x-y)

theorem Local.alone (h : c.Local (x 2)) : c.Along 0 0 x x :=
  ⟨h,h,by decide,(c.tag_pos _).le, by rw [sub_self];exact c.M.mod_zero le_rfl⟩

namespace Along

variable (h : c.Along ε n x y)
include h

theorem nn : 0 ≤ ε := h.diff.nn
theorem small_one : ε ≤ 1 := h.small.trans (by ksolve (dial := c.dial) [])
theorem segment : Seg c.road x y :=
  c.road_seg (h.l.trans c.hundred) (h.r.trans c.hundred)

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem chart : c.M.Slope ε (n+1) x y c.b.chart c.b.chart :=
  (c.chart_dep.slope h.segment h.diff).up

theorem vel : c.M.Slope ε (n+1) x y c.b.vel c.b.vel :=
  (c.vel_dep.slope h.segment h.diff).up

theorem jac_chart : c.M.Slope ε (n+1) x y (jac c.b.chart) (jac c.b.chart) :=
  c.jac_slope h.segment h.diff

theorem cart_segment : Seg c.town (c.b.chart x) (c.b.chart y) :=
  c.town_seg h.r.level h.small h.chart.gap (by have := h.depth; omega)

theorem cart : c.M.Slope ε (n+2) (c.b.chart x) (c.b.chart y) c.b.gCart c.b.gCart :=
  (c.cart_dep.slope h.cart_segment h.chart.gap).up

variable {u v : K4} (d : c.M.Both ε n u v)
include d

theorem velJet : c.M.Jet ε x y u v (n+5) c.b.vel c.b.vel :=
  (h.vel.jet d (c.velOK h.r.band) h.small_one).up

theorem gJet : c.M.Jet ε x y u v (n+40) c.b.g c.b.g := by
  have C := ((h.cart.comp h.chart).jet d (c.cartOK h.r.tube) h.small_one).pad (n+10)
  have H := (h.jac_chart.jet d (c.jacOK h.r.band) h.small_one).pad (n+5)
  exact ((Meter.Jet.const (c.len.sq.inv.ok.refl h.nn)).smul
    ((H.transpose.mm C).mm H)).up

end Along
end Tower

/-- The stationary momentum evaluated on a direction in chart coordinates
(unscaled chart metric convention as for `b.g`, i.e. glider units). -/
def lower (b : Spine K) (v x : K4) : K :=
  pair (b.g x) (b.vel x) v

/-- Unit vector. -/
abbrev axis (i : Fin 4) : K4 := Pi.single i 1

section
variable (b : Spine K)

theorem lower_smul (s : K) (v x : K4) : lower b (s • v) x = s * lower b v x := by
  rw [lower,pair,Matrix.mulVec_smul,dotProduct_smul];rfl

theorem lower_add (u v x : K4) : lower b (u+v) x = lower b u x + lower b v x :=
  Jacobian.pair_right_add _ _ _ _

theorem lower_neg (v x : K4) : lower b (-v) x = -lower b v x := by
  rw [lower,pair,Matrix.mulVec_neg,dotProduct_neg];rfl

end

namespace Tower

variable [GenericTheory] {c : Tower} {x y : K4} {n : ℕ} {ε : K}

theorem axis_ok (c : Tower) (i : Fin 4) : c.M.OK 0 (axis i) :=
  c.M.unit (basis_size _)

theorem Local.dirU (h : c.Local (x 2)) :
    lower c.b (c.b.dirU (x 2)) x = 1 :=
  (c.reg.momenta h.band).2

theorem Local.dirY (h : c.Local (x 2)) :
    lower c.b (c.b.dirY (x 2)) x = 0 :=
  (c.reg.momenta h.band).1

theorem eU (c : Tower) (p : K) : c.b.dirU p = c.b.cu p • axis 1 := by
  ext i; fin_cases i <;> simp [Spine.dirU,axis]

theorem eY (c : Tower) (p : K) :
    c.b.dirY p = c.b.ct p • axis 0 + c.b.cz p • axis 1 := by
  ext i; fin_cases i <;> simp [Spine.dirY,axis]

theorem Local.lowerZ (h : c.Local (x 2)) :
    lower c.b (axis 1) x = (c.b.cu (x 2))⁻¹ := by
  apply mul_left_cancel₀ h.cu.pos.ne'
  rw [mul_inv_cancel₀ h.cu.pos.ne',← lower_smul,← c.eU,h.dirU]

theorem Local.ell_eq (h : c.Local (x 2)) :
    c.b.ℓ (x 2) = c.b.vz * lower c.b (axis 1) x := by
  rw [h.lowerZ,Spine.cu,inv_div]
  exact (mul_div_cancel₀ _ c.vz.pos.ne').symm

theorem cz (c : Tower) (p : K) :
    c.b.cz p = c.b.ct p * slope c.h.ann (c.h.ann.x p) := by
  rw [Spine.cz,Spine.ct,slope,c.h.ann.atDepth_x c.a.pos.ne',Spine.E,c.orient,
    neg_neg,one_mul,mul_assoc]
  congr 1
  exact (mul_div_cancel₀ _ c.ut.pos.ne').symm

theorem Local.lowerT (h : c.Local (x 2)) :
    lower c.b (axis 0) x =
      -(slope c.h.ann (c.h.ann.x (x 2)) * lower c.b (axis 1) x) := by
  apply mul_left_cancel₀ h.ct.pos.ne'
  rw [mul_neg,← mul_assoc,← c.cz,eq_neg_iff_add_eq_zero,
      ← lower_smul, ← lower_smul, ← lower_add, ← c.eY,h.dirY]

namespace Along

variable (h : c.Along ε n x y)
include h

theorem pitch : c.M.Both ε (n+1) (x 2) (y 2) :=
  ⟨h.l.pOK.up,h.r.pOK.up,(h.diff.eval 2).up⟩

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem lowerJet {u v} (d : c.M.Both ε n u v) (i : Fin 4) :
    c.M.Jet ε x y u v (n+60) (lower c.b (axis i)) (lower c.b (axis i)) :=
  ((h.velJet d).dot ((h.gJet d).mv
    (Meter.Jet.const ((c.axis_ok i).refl h.nn)))).up

theorem gVal : c.M.Both ε (n+40) (c.b.g x) (c.b.g y) :=
  (h.gJet ((c.M.ok_zero.refl h.nn).pad n)).val

theorem lowVal (i : Fin 4) :
    c.M.Both ε (n+60) (lower c.b (axis i) x) (lower c.b (axis i) y) :=
  (h.lowerJet ((c.M.ok_zero.refl h.nn).pad n) i).val

theorem ell : c.M.Both ε (n+62) (c.b.ℓ (x 2)) (c.b.ℓ (y 2)) := by
  rw [h.l.ell_eq,h.r.ell_eq]
  exact ((c.vz.ok.refl h.nn).mul (h.lowVal _)).up

theorem inv_ell : c.M.Both ε (n+64) (c.b.ℓ (x 2))⁻¹ (c.b.ℓ (y 2))⁻¹ :=
  (h.ell.inv h.l.ell h.r.ell).up

theorem cu : c.M.Both ε (n+66) (c.b.cu (x 2)) (c.b.cu (y 2)) := by
  simp only [Spine.cu,div_eq_mul_inv]
  exact ((c.vz.ok.refl h.nn).mul h.inv_ell).up

theorem ct : c.M.Both ε (n+66) (c.b.ct (x 2)) (c.b.ct (y 2)) := by
  simp only [Spine.ct,c.orient,neg_neg,one_div]
  exact (h.inv_ell.mul (c.ut.ok.refl h.nn)).up

theorem cz : c.M.Both ε (n+66) (c.b.cz (x 2)) (c.b.cz (y 2)) := by
  simp only [Spine.cz,Spine.E,c.orient,neg_neg,one_div,one_mul]
  exact (h.inv_ell.mul ((c.uz.ok.refl h.nn).add
    (h.pitch.mul (c.vz.ok.refl h.nn)))).up

theorem Y : c.M.Both ε (n+69) (c.b.dirY (x 2)) (c.b.dirY (y 2)) := by
  rw [c.eY,c.eY]
  exact ((h.ct.smul ((c.axis_ok 0).refl h.nn)).add
    (h.cz.smul ((c.axis_ok 1).refl h.nn))).up

theorem dirU : c.M.Both ε (n+68) (c.b.dirU (x 2)) (c.b.dirU (y 2)) := by
  rw [c.eU,c.eU]
  exact (h.cu.smul ((c.axis_ok 1).refl h.nn)).up

end Along

/-! ## Velocity units -/

variable (c : Tower) [ArcTheory]

private theorem sized_vel {v : K} (h : Between Cap.limit (v * c.mag.h / c.b.len)) :
    c.R.O c.U 0 v := by
  rw [c.h_eq] at h
  have d := (c.slimBox h).ok.ab
  have e : v * c.h.h / c.b.len = v / c.U := by
    unfold U
    rw [div_div_eq_mul_div]
  rw [e,abs_div,abs_of_pos c.unitBox.pos] at d
  exact Meter.of_abs ((div_le_iff₀ c.unitBox.pos).mp d)

theorem len_unit : c.b.len ≤ c.U :=
  (le_div_iff₀ c.hbox.pos).mpr (mul_le_of_le_one_right c.len.pos.le c.h_le)

theorem cart_vel (hx : x ∈ c.b.band) :
    c.R.O c.U 5 (difZ c.b.chart x (c.b.vel x)) := by
  rw [← jac_mulVec (c.reg.pilot_chart hx)]
  refine .pi fun i => Meter.O.sum_fin (n := 1) fun j => ?_
  have col := (c.jacR hx).entry i
  fin_cases j
  · exact (col 0).mul (c.sized_vel (c.slim.vel_t hx))
  · exact (col 1).mul (c.sized_vel (c.slim.vel_z hx))
  · change c.R.O _ 1 (jac c.b.chart x i 2 * c.b.vel x 2)
    rw [c.reg.vel_p hx,mul_zero]
    exact (c.R.mod_zero c.unitBox.pos.le).up
  · change c.R.O _ 1 (jac c.b.chart x i 3 * c.b.vel x 3)
    rw [c.reg.vel_s hx,mul_one]
    refine Meter.of_abs ((c.echo.position.jac hx i 3 (by decide)).trans ?_)
    exact mul_le_mul (by karith [c.R.big 1]) c.len_unit c.len.pos.le (c.R.pos _).le

end Tower

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter
