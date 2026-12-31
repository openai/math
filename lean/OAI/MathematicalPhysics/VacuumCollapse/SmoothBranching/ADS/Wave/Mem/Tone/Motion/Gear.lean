module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ImagePigment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion.Pressed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitudeHol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3.WaveMachineMainAzimuth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Verifying the torque and stress models

Reflecting proof, ADS hcell. Use the membrane torque formula in the body frame,
and the two-term stress model. Plugging these into the two chart criteria
completes our construction of the palette.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion.Gear

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section

open ZoomCalc Ultra WGeo Hart Tine

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [RimTheory]
variable [Through] [Limit] [Selection] [Hart.Theory] [Stages] [Deck]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [ElemTheory] [KmanTheory]

-- Uniform parameters on this internal namespace

set_option linter.unusedSectionVars false

/-- Power-accurate equatorial torque model. -/
structure Wheel : Prop where
  model {p : Reel} : p.Reach → Price (500*flare)
    (p.knob 0/p.σ^2 - (p.w * p.j * p.s + p.c * pluck p / p.σ))
  arc {p : K → Reel} : Reel.Sweep 3 p → After (fun t => (p t).knob 0)

/-! ## Torque normalization -/

def gust (x : Spot) := x.d + pluck x.cell/P

theorem Wheel.spot (v : Wheel) {x : Spot} (g : x.Good) :
    Price (400*flare) (first .torque (fun p => p.knob 0) x - x.Q*gust x) := by
  have e : x.w * x.cell.j * x.s + x.c * pluck x.cell / x.σ =
      x.Q*gust x * x.s := by
    rw [g.wj,Spot.c,Spot.C,gust]
    rw [mul_div_assoc x.σ,mul_assoc x.σ,mul_assoc x.σ,mul_div_cancel_left₀ _ g.σpos.ne',mul_add,add_mul]
    ring
  have i := v.model g.reach
  change Price _ (_ - (x.w * x.cell.j * x.s + x.c * pluck x.cell / x.σ)) at i
  rw [first, Side.n, pow_one]
  rw [e] at i
  have j := i.div g.s.priceu.low
  rw [sub_div,mul_div_cancel_right₀ _ x.spos.ne'] at j
  exact j.mono (by unfold flare; price [])

theorem gust_lead {x} (l : Spot.Path x) :
    Lead (fun t => gust (x t)) (fun t => (x t).d-1) := by
  have h := pluck_near l.sweep (fun t _ => (x t).spos) (fun t ht => (l.good t ht).s)
  have c : Fair (fun _ => P⁻¹) := .constK Psame.invu.1
  exact ⟨l.d.sub (.num 1), (h.mul_fog c).congr (fun _ _ => by
    simp only [gust,add_mul,mul_inv_cancel₀ Ppos.ne',div_eq_mul_inv]
    ring)⟩

theorem Wheel.rough (v : Wheel) {p : Reel} (h : p.Reach) :
    Price 0 (p.knob 0/p.σ^2 - p.w * p.j * p.s) := by
  have b := haze_price (pluck_fog (ClothCalc.sweep_const h)).zero_val
  have e := (ClothCalc.price_c h).mul b |>.div (ClothCalc.mass_same h).priceu.low
  rw [add_zero,sub_zero] at e
  have i := ((v.model h).mono (by unfold flare; price [])).add e
  rwa [← sub_sub, sub_add_cancel] at i

theorem Wheel.tower (v : Wheel) {x : Tower} {z} (g : x.Good) (w : Tower.Wide z)
    (s : Low Tower.threshold x.s) :
    Price Tower.saving ((x.cell z).knob 0 / x.den .torque / x.s^1 - z.1) := by
  have d := ((ExactPrice.mon vmax).low.mul Tower.priceJ.low).mul s
  change Low _ (V*Tower.J*x.s) at d
  have i := (v.rough (g.reach w)).div d
  change Price _ ((_ - V * (z.1*Tower.J)*x.s)/(V*Tower.J*x.s)) at i
  rw [mul_left_comm V,mul_assoc z.1,sub_div,mul_div_cancel_right₀ _ d.ne_zero] at i
  rw [pow_one,Tower.den,div_div, mul_assoc (x.σ^2) V, mul_assoc,
    ← div_div]
  exact i.mono (by unfold Tower.saving Tower.threshold vmax flare; price [])

theorem Wheel.law (v : Wheel) :
    Law .torque (fun p => p.knob 0) (fun x => x.d-1) gust (fun _ z => z.1) where
  joint l h := (Deck.joint h l (.const 0)).knob
  arc := v.arc
  half r a b := ((Deck.station r 0).half_zero a b).1
  pole r a := ((Deck.station r 0).pole_zero a).1
  even := nofun
  bridge := v.spot
  lead := gust_lead
  tower := v.tower
  cap _ m := ⟨m.fst,Speck.zero.congr (fun _ _ => (sub_self _).symm)⟩

/-! ## Stress normalization -/

section
variable [Stress]

def mix (b : Width) : Recipe :=
  have : Nonempty Recipe := ⟨⟨0,0,0,0,0⟩⟩
  Classical.epsilon fun r => Grain r b.ell b.ts

theorem grain (b) : Grain (mix b) b.ell b.ts :=
  Classical.epsilon_spec (Stress.recipe b.ell b.ts)

theorem coeff (b) : Bridge.Coeff (mix b).D (mix b).d (mix b).C :=
  ⟨(grain b).D_pos, (grain b).D, (grain b).d, (grain b).C.trans (by norm_num)⟩

namespace BeltScale

def target (x : Spot) := x.profile (mix x.b).D (mix x.b).d (mix x.b).C

def longitude (x : Spot) :=
  let r := mix x.b
  x.X * ((r.D/x.σ^2) * (x.Y - r.d + r.C*x.s/x.σ + r.late x.cell))

def slant (x : Spot) :=
  (1-x.X) * (x.Y-1 + (mix x.b).tilt x.cell/(x.R*x.L))

def top (x) := longitude x + slant x

theorem zeta {x : Spot} (g : x.Good) : x.cell.ζ = x.ζ :=
  g.width.untune x.ζ

theorem belt {x : Spot} (g : x.Good) : Belt x.cell where
  reach := g.reach
  zeta := by rw [zeta g]; exact g.ζ
  jk := by rw [g.jk]; exact (g.J.mulu g.h).1
  pos := x.spos
  sine := g.s

theorem long {x : Spot} (g : x.Good) :
    x.cell.c * (mix x.b).long x.cell = x.Q * longitude x * (x.N*x.L) := by
  rw [Recipe.long,g.Y_eq,g.k,mul_pow]
  have u : x.X * x.N = 1/x.M^3 := div_mul_cancel₀ _ g.Npos.ne'
  simp only [longitude, show x.cell.c = x.σ*x.Q/P*x.s from rfl,
    show x.cell.σ = x.σ from rfl, show x.cell.s = x.s from rfl]
  generalize (mix x.b).D / x.σ^2 = a,
    x.Y - (mix x.b).d + (mix x.b).C * x.s / x.σ + (mix x.b).late x.cell = b
  rw [Spot.L]
  linear_combination x.Q * x.σ / P * x.s * a * b /x.h^3 * (-u)

theorem skew {x : Spot} (g : x.Good) :
    (mix x.b).skew x.cell = x.Q * slant x * (x.N*x.L) := by
  rw [Recipe.skew,mul_div_assoc,zeta g,slant,g.compl]
  change x.b.ell * (x.M*(x.Q/x.R)) * x.b.g * (x.R*x.L*(x.Y-1) + _) = _
  conv_lhs =>
    rw [← mul_div_cancel_left₀ ((mix x.b).tilt x.cell) (mul_pos g.Rpos g.Lpos).ne',
      mul_div_assoc (x.R*x.L),← mul_add,← mul_assoc,← mul_assoc,
      mul_right_comm _ x.b.g x.R,mul_assoc _ _ x.R,mul_assoc _ _ x.R,div_mul_cancel₀ _ g.Rpos.ne']
  conv_rhs =>
    rw [mul_assoc x.Q,← mul_assoc _ x.N,mul_right_comm _ _ x.N,div_mul_cancel₀ _ g.Npos.ne']
  ac_rfl

theorem bridge {x : Spot} (g : x.Good) :
    Price (400*flare) (first .stress (fun p => p.stress 0) x - x.Q*top x) := by
  have e := ((grain x.b).eq (belt g) rfl rfl).trans (.mul .rfl g.scale)
  rw [long g,skew g,← add_mul,← mul_add] at e
  let d := x.N*x.L * x.s^2
  have z : d ≠ 0 := mul_ne_zero (mul_ne_zero g.Npos.ne' g.Lpos.ne')
    (pow_ne_zero _ x.spos.ne')
  have k : x.N ≲ₖ d := by
    simpa only [mul_one] using (((KBound.rfl (x := x.N)).mul g.L.2).mul (g.s.powu 2).2)
  apply Price.mono _ (by unfold flare; price [] : 400*flare ≤ 500*flare)
  rw [first, Spot.den, Side.n,mul_assoc, div_div,mul_assoc, ← div_div]
  rw [← mul_div_cancel_right₀ (x.Q*top x) z,← sub_div,price_iff_kbound,div_kbound_iff z]
  rw [mul_comm (x.cell.s^2),mul_assoc] at e
  exact e.trans (.mul .rfl k.up)

theorem lead {x} (l : Spot.Path x) : Lead (fun t => top (x t)) (fun t => target (x t)) := by
  have B t ht := belt (l.good t ht)
  have Z : Fair (fun t => (x t).cell.ζ) :=
    l.ζ.congr (fun t ht => (zeta (l.good t ht)).symm)
  have g := grain (x 0).b
  have a := g.late l.sweep B rfl rfl (l.jk.up (Budget.base_le _)) (Z.up (Budget.base_le _))
  have b := g.tilt l.sweep (fun t ht => (B t ht).toCross) rfl rfl (Z.down (by decide))
  have v := l.center
  have m := a.mul_fog (l.X.mul_right
    ((Fog.constK g.D.1).divu (l.σ.powu 2) (v.σsame.powu 2).2))
  have n := b.mul_fog (((Fog.num 1).sub l.X).divu (l.R.mul_right l.L)
    (v.Rsame.mulu v.L).2)
  constructor
  · refine ((coeff (x 0).b).fair l).congr (fun t ht => ?_)
    simp only [target,l.b t ht]
  · refine (m.add n).congr (fun t ht => ?_)
    simp only [top,longitude,slant,target,Spot.profile,l.b t (patch_subset ht)]
    rw [mul_add _ _ ((mix _).late _),mul_add (x t).X,
      mul_add (1-(x t).X)]
    ring

end BeltScale

namespace PoleScale

def cap (x : Tower) (z : K × K) := z.2 + (mix x.b).tilt (x.cell z)

theorem zeta {x : Tower} (g : x.Good) (z) : (x.cell z).ζ = z.2 :=
  g.width.untune z.2

theorem pol {x : Tower} (g : x.Good) {z} (w : Tower.Wide z) : Pol (x.cell z) where
  reach := g.reach w
  zeta := by rw [zeta g]; exact w.2
  wind := rfl
  cos := g.cosine
  imbal := g.imbal w

theorem lead {x z} (l : Tower.Path x) (v : Tower.Line z) :
    Lead (fun t => cap (x t) (z t)) (fun t => (z t).2) := by
  have a := (grain (x 0).b).tilt (l.sweep v)
    (fun t ht => (pol (l.good t ht) (v.wide ht)).toCross) rfl rfl
    ((v.snd.congr (fun t ht => (zeta (l.good t ht) (z t)).symm)).down (by decide))
  refine ⟨v.snd, a.congr (fun t ht => ?_)⟩
  simp only [cap,l.b t (patch_subset ht),add_sub_cancel_left]

theorem skew {x : Tower} (g : x.Good) (z) :
    (mix x.b).skew (x.cell z) = x.N * cap x z := by
  rw [Recipe.skew,zeta g,mul_div_assoc]
  rfl

/-- The weak loss near polar smoothing scale can be paid out of the savings. -/
theorem ratio {x : Tower} (s : Low Tower.threshold x.s) :
    Price (-60*flare) (x.size/x.s) := by
  rw [Tower.size,add_div]
  have b : |x.s|/x.s ≲ₖ 1 := (div_kbound_iff s.ne_zero).mpr (by rw [one_mul]; exact .abs .rfl)
  exact (b.priceu.mono (by unfold flare; price [])).add
    ((plume_price.price.div s).mono (by unfold Tower.threshold; exact le_of_eq (by ring)))

theorem size {x : Tower} (g : x.Good) (s : Low Tower.threshold x.s) :
    Price Tower.saving (mon (500*flare)*(x.size^2*x.b.ell*V)/(x.N*x.s^2)) := by
  rw [mul_assoc (x.size^2),mul_comm x.N,mul_div_assoc,mul_div_mul_comm, ← div_pow,Tower.N,
    ← div_div, div_self (mul_pos g.width.ellpos (show 0 < V from mon_pos _)).ne',one_div]
  exact ((Price.mon _).mul (((ratio s).pow 2).mul g.width.price_g.inv.price)).mono
    (by unfold Tower.saving flare; price [])

theorem tower {x : Tower} (g : x.Good) {z} (w : Tower.Wide z)
    (s : Low Tower.threshold x.s) :
    Price Tower.saving ((x.cell z).stress 0 / x.den .stress / x.s^2 - cap x z) := by
  have d := mul_ne_zero g.Npos.ne' (pow_ne_zero 2 s.ne_zero)
  have b := size g s
  rw [price_iff_kbound,div_kbound_iff d] at b
  have e := ((grain x.b).pol (pol g w) rfl rfl).trans b
  rw [skew g,mul_comm x.N,mul_comm ((x.cell z).s^2),mul_assoc] at e
  rw [Tower.den, div_div, mul_assoc, ← div_div, ← mul_div_cancel_right₀ (cap x z) d,
    ← sub_div,price_iff_kbound,div_kbound_iff d]
  exact e

end PoleScale

theorem law :
    Law .stress (fun p => p.stress 0) BeltScale.target BeltScale.top PoleScale.cap where
  joint l h := (Deck.joint h l (.const 0)).stress
  arc := Stress.arc
  half r a b := ((Deck.station r 0).half_zero a b).2
  pole r a := ((Deck.station r 0).pole_zero a).2
  even _ _ r := (Deck.station r 0).flip
  bridge := BeltScale.bridge
  lead := BeltScale.lead
  tower g := PoleScale.tower g
  cap := PoleScale.lead

def work : Play where
  f
  | .torque, p => p.knob 0
  | .stress, p => p.stress 0
  top
  | .torque => gust
  | .stress => BeltScale.top
  cap
  | .torque => fun _ z => z.1
  | .stress => PoleScale.cap
  D b := (mix b).D
  d b := (mix b).d
  H b := (mix b).C

theorem works (v : Wheel) : work.Works where
  torque _ := rfl
  stress _ := rfl
  coeff b _ := coeff b
  law
  | .torque => v.law
  | .stress => law

end

/-! ## Equatorial reduction of torque

We now obtain the input `Wheel`. There are two contributions:

* rotation speed times a component of the angular momentum;
* external field derivative, integrated against the actual density.

Re-express both in the inclined body frame, and use portrait estimates
to reduce the second to an equatorial integral against just the principal
longitude density.
-/

variable [KBridgeTheory] [SingleTheory]

namespace Equator

open scoped Matrix
open ClothCalc

def sky (p : Reel) (n : KS2) :=
  (p.stem 0).toBud.ρ (KS2.rotate p.frm n)

def spin (p : Reel) :=
  p.frm.rotateᵀ *ᵥ (p.stem 0).toBud.Ω

def aim (p : Reel) (n : KS2) := p.c * n.1 0 - p.s * n.1 2
def target (p : Reel) (n : KS2) :=
  Polar.D 1 (climb p n) * aim p n
def test (p : Reel) (n : KS2) := target p n * sky p n

def field (p : Reel) := integralZ kProb2 (test p)
def roll (p : Reel) := p.beta * (p.s * spin p 2 - p.c * spin p 0)

def world (n : KS2) := Polar.D 1 (n.1 2) * n.1 0

theorem world_eq (n : KS2) :
    Pi.single 1 (-1) ⬝ᵥ (fun i => kRderiv i Prime.stem.W n) = world n := by
  simp [Polar.kR,kRframe,cross3,world]

theorem lifts_world : Lifts world :=
  ((Polar.liftsD 1).comp (LiftsOn.id.ksph_val.apply 2)
    (fun n _ => abs_le.mp (KSph.abs_le_one n _))).mul (LiftsOn.id.ksph_val.apply 0)

variable {p : Reel}

theorem target_eq (h : p.Reach) (n) :
    world (KS2.rotate p.frm n) = target p n := by
  rw [world,target, climb_eq h]
  congr 1
  change p.frm.rotate 0 ⬝ᵥ n.1 = _
  rw [FrameCalc.matrix h]
  simp [dotProduct,Fin.sum_univ_succ,aim,sub_eq_add_neg]

theorem lifts_ρ (h : p.Reach) : Lifts (p.stem 0).toBud.ρ := by
  have a := (Deck.station h 0).ready
  have ⟨_,_,c,b⟩ := a.fits.X.cased (a.deck.housed le_rfl)
  exact (SingleTheory.moments.tight c _ b).first.lifts

theorem lifts_rot (r : KS3) : Lifts (KS2.rotate r) :=
  ⟨_, fun _ _ _ h => (Reads.rep r).ks2_rotate h⟩

theorem lifts_test (h : p.Reach) : Lifts (test p) :=
  ((lifts_rot _).post (lifts_world.mul (lifts_ρ h))).congr
    (fun n _ => congrArg₂ (· * ·) (target_eq h n) rfl)

theorem turn (h : p.Reach) :
    p.s * spin p 2 - p.c * spin p 0 = -(p.stem 0).toBud.Ω 0 := by
  simp [spin,FrameCalc.matrix h, Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  linear_combination -(p.stem 0).toBud.Ω 0 * h.circle

theorem knob (h : p.Reach) : p.knob 0 = roll p + field p := by
  rw [(Deck.station h 0).gust,Reel.gust,roll, turn h]
  simp only [neg_mul,mul_neg,whisk, world_eq, field]
  have l := lifts_world.mul (lifts_ρ h)
  rw [kProb_integral l,kProb_integral (lifts_test h),← kArea2_rotate p.frm l]
  simp only [target_eq h]; rfl

theorem price_aim (h : p.Reach) (n) : Price 0 (aim p n) := by
  simpa only [aim,add_zero] using
    ((price_c h).mul (coord n 0)).sub ((price_s h).mul (coord n 2))

theorem price_target (h : p.Reach) (n) : Price 0 (target p n) := by
  simpa only [target,add_zero] using (dp h n).mul (price_aim h n)

def ray (p : Reel) (φ y : K) := KS2.longitude φ (p.ell*y)

theorem equator (p : Reel) (φ : K) :
    target p (ray p φ 0) = p.c * Tine.test p φ := by
  simp [target,ray,aim,climb,Tine.test,KS2.longitude_val',Polar.Z]
  ring

theorem price_aim_sub (h : p.Reach) {n m : KS2} {r}
    (d : Price r (n.1 - m.1)) : Price r (aim p n - aim p m) := by
  rw [aim,aim, sub_sub_sub_comm,← mul_sub,← mul_sub]
  simpa only [zero_add, Pi.sub_apply] using
    ((price_c h).mul (d.apply 0)).sub ((price_s h).mul (d.apply 2))

theorem price_target_sub (h : p.Reach) {n m : KS2}
    (d : Price 1 (n.1 - m.1)) :
    Price (500*flare) (target p n - target p m) := by
  have v := Polar.priceD_sub (unit h m) (unit h n) (price_climb h d)
  rw [target,target, ← sub_add_sub_cancel _ (Polar.D 1 (climb p m)*aim p n), ← sub_mul,← mul_sub]
  exact ((v.mul (price_aim h _)).mono (by unfold flare; price [])).add
    (((dp h m).mul (price_aim_sub h d)).mono (by unfold flare; price []))

theorem price_ray (h : p.Reach) (φ) {y} (b : Price 0 y) :
    Price 1 ((ray p φ y).1 - (ray p φ 0).1) := by
  have j := h.ell_price.price.mul b
  rw [add_zero] at j
  rw [ray,ray,mul_zero]
  exact KS2.price_longitude_sub ((j.mono h.r_lo).high zero_lt_one) .zero
    (by rw [sub_self]; exact .zero) (by rw [sub_zero]; exact j.mono h.r_lo)

theorem arc_target {p} (a : Reel.Sweep 3 p) (n : KS2) (d : Price 1 (n.1 2)) :
    Arc (fun t => target (p t) n) := by
  have z := high_iff_kstrict.mp (d.high (by price [] : 1-a₀ < 1))
  have j := fog_climb a.s a.c (n := n) z.down.bound.up
  exact (Polar.fogD1 (fun t ht => unit (a.reach t ht) n) j le_rfl).arc.mul
    ((a.c.arc.mul (.const _)).sub (a.s.arc.mul (.const _)))

def band (p : Reel) (φ y) := p.ell/2 * sky p (ray p φ y)

def bar (p : Reel) (φ y) := p.ell/2 * test p (ray p φ y)

theorem bar_eq (p : Reel) (φ y) :
    bar p φ y = target p (ray p φ y) * band p φ y :=
  mul_left_comm ..

/-- The portrait inputs used for torque. -/
structure Leaf (p : Reel) (f : K → K → K) : Prop where
  reach : p.Reach
  support (n) : sky p n ≠ 0 → Price p.r (n.1 2)
  lift (φ) : Lifts (f φ)
  band_support (φ y) : f φ y ≠ 0 → Price 0 y
  marginal (φ) : (∫ᶻ y, f φ y) = Tine.mat p φ
  value (φ y) : Price 0 (f φ y)
  near (φ y) : Price (500*flare) (band p φ y - f φ y)
  spin : Price (1-40*flare) (spin p - Pi.single 2 (p.σ*p.j))

namespace Leaf
variable {f} (g : Leaf p f)
include g

theorem far_zero {n} (d : ¬Price 1 (n.1 2)) :
    test p n = 0 := by
  rw [test, show sky p n = 0 from by
    by_contra v; exact d ((g.support n v).mono g.reach.r_lo),mul_zero]

theorem far (φ z) (h : test p (KS2.longitude φ z) ≠ 0) :
    Price p.r z := by
  have v := g.support _ (right_ne_zero_of_mul h)
  rwa [KS2.longitude_z_of_high ((v.mono g.reach.r_lo).high zero_lt_one)] at v

theorem support_bar (φ y) (h : bar p φ y ≠ 0) : Price 0 y := by
  have v := (g.far φ (p.ell*y) (right_ne_zero_of_mul h)).div g.reach.ell_price.low
  rwa [mul_div_cancel_left₀ _ g.reach.ell_pos.ne',sub_self] at v

theorem lifts_bar (φ) : Lifts (bar p φ) :=
  (LiftsOn.const _).mul
    (((LiftsOn.const _).longitude ((LiftsOn.const _).mul .id)).post (lifts_test g.reach))

theorem price_bar (φ y) :
    Price (500*flare) (bar p φ y - target p (ray p φ 0) * f φ y) := by
  have a := (price_target g.reach (ray p φ y)).mul (g.near φ y)
  rw [zero_add,mul_sub, ← bar_eq] at a
  by_cases v : f φ y = 0
  · simpa only [v,mul_zero] using a
  have b := (price_target_sub g.reach (price_ray g.reach φ (g.band_support φ y v))).mul
    (g.value φ y)
  rw [add_zero,sub_mul] at b
  simpa only [sub_add_sub_cancel] using a.add b

theorem price_int (φ) :
    Price (500*flare) ((∫ᶻ y, bar p φ y) - p.c * Tine.test p φ * Tine.mat p φ) := by
  rw [← equator, ← g.marginal, ← integralZ_const_mul, ← integralZ_sub]
  have s y (h : bar p φ y - target p (ray p φ 0) * f φ y ≠ 0) : Price 0 y := by
    by_cases v : f φ y = 0
    · rw [v,mul_zero,sub_zero] at h
      exact g.support_bar φ y h
    exact g.band_support φ y v
  simpa using price_volumeZ ((g.lifts_bar φ).sub ((LiftsOn.const _).mul (g.lift φ)))
    (g.price_bar φ) s

def chord (p : Reel) (φ : K) := (1/2:K) * ∫ᶻ z in -1..1, test p (KS2.longitude φ z)

theorem chord_eq (φ) : chord p φ = ∫ᶻ y, bar p φ y := by
  have l : Lifts (fun z => test p (KS2.longitude φ z)) :=
    ((LiftsOn.const _).longitude .id).post (lifts_test g.reach)
  have i := integrableZ_volumeZ.mpr ⟨l,_,g.far φ⟩
  have u : (-1:K) ≤ 1 := by norm_num
  rw [chord, ← volumeZ_eq_boxZ (a := -1) (b := 1) l (fun _ => u) (fun z h => by
      rw [boxZ_set_k,Set.uIcc_of_le u]
      exact abs_le.mp (((g.far φ z h).mono g.reach.r_lo).tinyu zero_lt_one |>.less 1).le)]
  rw [← volumeZ_scale i g.reach.ell_pos.ne']
  have card : Nat.card (Cart.Index K) = 1 := show Nat.card Unit = 1 by simp
  simp [card, abs_of_pos g.reach.ell_pos, bar, ray, integralZ_const_mul]; ring

theorem lifts_chord {S : Set K} : LiftsOn (chord p) S :=
  (LiftsOn.const _).mul (liftsOn_boxZ (.const _) (.const _)
    ((LiftsOn.id.fst.longitude LiftsOn.id.snd).post (lifts_test g.reach)))

theorem field_eq : field p = integralZ circleZ (chord p) := by
  rw [field, kProb_integral (lifts_test g.reach),kArea2_mass,
    kArea2_longitude (lifts_test g.reach), integralZ_swap_finite]
  · rw [circleZ_eq_boxZ]
    unfold chord
    rw [integralZ_const_mul]
    simp only [smul_eq_mul]; ring
  · exact (LiftsOn.id.snd.longitude LiftsOn.id.fst).post (lifts_test g.reach)

theorem field_price :
    Price (500*flare) (field p - p.c * pluck p * p.σ) := by
  rw [g.field_eq, pluck, ← integralZ_const_mul, ← integralZ_mul_const]
  have e (a b : K) : p.c * (a * (b/p.σ)) * p.σ = p.c * a * b := by
    rw [← mul_assoc,mul_assoc (p.c * a),div_mul_cancel₀ _ (mass_pos g.reach).ne']
  simp only [e]
  rw [← integralZ_sub]
  exact price_circleZ
    (g.lifts_chord.sub (((LiftsOn.const _).mul (Tine.lifts_test g.reach)).mul (lifts_mat g.reach)))
    (fun φ _ => by rw [g.chord_eq]; exact g.price_int φ)

theorem roll_price :
    Price (500*flare) (roll p - p.σ^2 * (p.w * p.j * p.s)) := by
  have a : Price (1-40*flare) (Equator.spin p 2 - p.σ*p.j) := by
    simpa only [Pi.sub_apply,Pi.single_eq_same] using g.spin.apply 2
  have b : Price (1-40*flare) (Equator.spin p 0) := by simpa using g.spin.apply 0
  have i := ((mass_same g.reach).priceu.price.mul g.reach.right).mul
    (((price_s g.reach).mul a).sub ((price_c g.reach).mul b))
  rw [mul_sub p.s, sub_right_comm, mul_sub,
    show p.σ * p.w * (p.s * (p.σ*p.j)) = p.σ^2 * (p.w * p.j * p.s) by ring] at i
  exact i.mono (by unfold flare; price [])

theorem model :
    Price (500*flare) (p.knob 0/p.σ^2 - (p.w * p.j * p.s + p.c * pluck p / p.σ)) := by
  have v := (g.roll_price.add g.field_price).div ((mass_same g.reach).powu 2).priceu.low
  have j := (mass_pos g.reach).ne'
  rw [sub_zero, sub_add_sub_comm, sub_div, add_div (p.σ^2 * _),
    mul_div_cancel_left₀ _ (pow_ne_zero 2 j), sq, mul_div_mul_right _ _ j] at v
  rw [knob g.reach,sq]; exact v

end Leaf

theorem knob_after {p} (a : Reel.Sweep 3 p) (l : ∀ t ∈ delta, ∃ f, Leaf (p t) f)
    (b : After (fun t => spin (p t))) (c : ∀ n, After (fun t => sky (p t) n)) :
    After (fun t => (p t).knob 0) := by
  have v i : After (fun t => spin (p t) i) := b.arc.apply i
  have r : After (fun t => roll (p t)) :=
    (After.of_arc (a.σ.arc.mul a.w.arc)).mul
      (((After.of_arc a.s.arc).mul (v 2)).sub ((After.of_arc a.c.arc).mul (v 0)))
  have i (n : KS2) : After (fun t => test (p t) n) := by
    by_cases d : Price 1 (n.1 2)
    · exact (After.of_arc (arc_target a n d)).mul (c n)
    · refine (After.const 0).congr (fun t ht => ?_)
      have ⟨_,g⟩ := l t (patch_subset ht)
      exact (g.far_zero d).symm
  have s : After (fun t => field (p t)) :=
    arc_integralZ_finite (μ := kProb2) (fun n _ => (i n).arc)
      (fun t ht => (lifts_test (a.reach _ (Delay.mem (by unfold flare; price []) ht))).mono
        (Set.subset_univ _))
  exact (r.add s).congr (fun _ ht => (knob (a.reach _ (patch_subset ht))).symm)

end Equator

variable [Image] [Dens.Theory]
open Equator

theorem frm_eq (p : Reel) : (p.stem 0).can.frm = p.frm := by
  change KS3.az 0 * p.frm = _
  rw [KS3.az_zero,one_mul]

theorem spin_eq (p : Reel) : (p.stem 0).bodyΩ = spin p := by
  rw [Stem.bodyΩ,frm_eq]; rfl

theorem sky_eq (p : Reel) : (p.stem 0).bodyρ = sky p := by
  rw [Stem.bodyρ,Stem.bodyRead,frm_eq]; rfl

theorem leaf {p : Reel} (h : p.Reach) : Equator.Leaf p (fun φ y => (p.front 0).paint 0 0 y φ) :=
  let s := Deck.station h 0
  let g := s.portrait
  let v := Dens.Theory.paint h 0
  { reach := h
    support n a := g.support n (.inl (by rwa [sky_eq]))
    lift φ := (LiftsOn.id.pair (.const φ)).post v.lifts
    band_support _ _ := v.support
    marginal := v.marginal
    value φ y := v.value y φ
    near φ y := by
      have i := (g.bandQ.val.apply y).apply φ
      rw [Pi.sub_apply,Pi.sub_apply,Stem.bandQ,sky_eq] at i
      refine i.mono ?_
      change 500 * p.meter.H ≤ _
      linarith only [s.head.good.ledger]
    spin := by
      have i := g.Ω
      rw [spin_eq,Seat.massAxis,s.balance] at i
      exact i.mono (sub_le_sub_right h.r_lo _) }

theorem wheel : Wheel where
  model h := (leaf h).model
  arc a := knob_after a (fun t ht => ⟨_,leaf (a.reach t ht)⟩)
    (by simpa only [After,spin_eq] using (a.film 0).Ω)
    (fun n => by simpa only [After,sky_eq] using (a.film 0).ρ.apply n)

variable [Stress] [FitTheory] [HighCellarTheory] [CellarTheory]

@[instance_reducible, expose] def makePalette : Palette :=
  Pressed.palette work

theorem ok : @PaletteOK _ _ _ _ _ _ _ makePalette :=
  Pressed.ok (works wheel)

theorem developed : @Developed _ _ _ _ _ _ _ _ _ _ makePalette :=
  Pressed.developed (works wheel)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Mem.Tone.Motion.Gear.makePalette
  SmoothBranching.ADS.Wave.Mem.Tone.Motion.Gear.ok
  SmoothBranching.ADS.Wave.Mem.Tone.Motion.Gear.developed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion.Gear
