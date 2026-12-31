module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band.DroneDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearMatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Scope
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# The tilt calculation

ADS qscreen. On band discs around an inner time T, fix the lapse;
also the tilt parameter, modulo rotation to the current time.
This frozen model is exactly a screw pullback, hence vacuum for Λ=0.

Differentiating in the angle variable, compare with
the frozen model. The potentially large common term is a variation
through frozen solutions. What's left is governed by angular velocity:
an eddy, centered at the current time. Thus for the equation we get
the corresponding tilt term.

For actual corrections we need secants; we use the differential
calculation all along a path.

Here are also some basic operator bounds on the discs. As in
`EE.ZoomDiff`, we charge two widths.

Finally we treat the cut-off profiles in the lab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
section
open scoped RealArith
open ZoomCalc AxK Ext Wave Wave.Lab Echo Hear Kin
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory] [Kin.BridgeTheory]
variable [SS.ToolsTheory] [Tip.TiltTheory]
variable {q : Pilot} {R : Range} {j D : ℝ} {b : Baton}
variable {x y : KV 4} {a c : KV 2} {α β : K → KV 2}
variable {v : ℝ}

variable [Cal.ZoomTheory] [BellTheory]

variable {g : LabTen} {G H : Inn} {T : K}

open Filter

/-- A metric on a pad. We only ask symmetry and low determinant-price
at the center. -/
structure Tune (R : Range) (x : KV 4) (G : Inn) : Prop where
  reg : Hol G (pad R x)
  symm : (G x).IsSymm
  det : ExactPrice 0 (G x).det
  cost (y : KV 4) : y ∈ pad R x → Price 0 (G y)

abbrev Bill (R : Range) (x : KV 4) (v : ℝ) (H : Inn) :=
  ∀ y ∈ pad R x, Price v (H y)

def AdS : K := -3*ftn^2

def density (Λ : K) (G : Inn) : Inn :=
  EE.Spot.density Λ (EE.Spot.vol G) G

def strain (Λ : K) (G : Inn) (H : Inn) : Inn :=
  EE.Spot.linDensity Λ (EE.Spot.vol G) G H

lemma Bill.mono {v'} (h : Bill R x v H) (le : v' ≤ v) : Bill R x v' H :=
  fun y hy => (h y hy).mono le

lemma Bill.trans {H'} (h : Bill R x v (G-H)) (k : Bill R x v (H-H')) :
    Bill R x v (G-H') :=
  fun y hy => Price.sub_trans (h y hy) (k y hy)

namespace Tune
variable (t : Tune R x G)
include t

lemma metric : EE.IsMetric (G x) :=
  ⟨t.symm,isUnit_iff_ne_zero.mpr t.det.ne_zero⟩

lemma patch (reg : Hol H (pad R x)) (sym : (H x).IsSymm)
    (hv : 0 < v) (gap : Bill R x v (H-G)) : Tune R x H := by
  have d := Bridge.det_gap hv (t.cost _ pad_mem) (gap _ pad_mem)
  refine ⟨reg,sym,by zprice [d,hv,t.det],fun y hy => ?_⟩
  have e : Price v (H y - G y) := gap y hy
  zprice [hv,e,t.cost y hy]

lemma pair (u : Tune R x H) (gap : Bill R x v (G-H)) :
    EE.MatchDisc R.w x v 0 G H :=
  ⟨t.reg,u.reg,fun y hy => ⟨t.cost y hy,u.cost y hy,by rw [zero_add]; exact gap y hy⟩⟩

lemma lip (u : Tune R x H) (gap : Bill R x v (G-H))
    {Λ C} (k : EE.MatchPrice v (-2*R.w) Λ C) :
    Price (v-2*R.w) (density Λ G x - density C H x) :=
  ((t.pair u gap).density_at pad_mem t.det.low u.det.low k).diff.mono (by rarith)

lemma lin_lip (u : Tune R x H) (gap : Bill R x v (G-H))
    {Λ C} (k : EE.MatchPrice v (-2*R.w) Λ C)
    {p F} (reg : Hol F (pad R x)) (cost : Bill R x p F) :
    Price (p+v-2*R.w) (strain Λ G F x - strain C H F x) :=
  ((t.pair u gap).linDensity_at pad_mem t.det.low u.det.low k (.refl reg cost)).diff.mono
    (by rarith)

lemma lin {Λ} (k : Price (-2*R.w) Λ)
    (reg : Hol H (pad R x)) (cost : Bill R x v H) :
    Price (v-2*R.w) (strain Λ G H x) :=
  ((EE.MatchDisc.refl (w := 0) t.reg t.cost).linDensity_at pad_mem t.det.low t.det.low (.refl k)
    (.refl reg cost)).left

end Tune

namespace Setup
variable (S : Setup q R j D b)
include S

lemma lambda : Price (-2*R.w) AdS := by unfold AdS; zprice [S.width0]

lemma lambda_gap (h : v ≤ 2*life) : EE.MatchPrice v (-2*R.w) AdS 0 :=
  ⟨S.lambda,.zero,by unfold AdS; zprice [S.width0,h]⟩

end Setup

namespace Deck
variable (S : Deck q R j D b x)
include S

lemma foundation : Tune R x q.g := by
  refine ⟨S.base,S.base_symm pad_mem,?_,fun _ => S.base_price⟩
  obtain ⟨v,hv,_,hc⟩ := schwarz_size S.worthy
  have d := Bridge.det_gap hv (S.base_price pad_mem) (hc x S.center.1).sub_symm
  rw [Radial.schwarz_det S.center.1] at d
  zprice [d,hv]

lemma z_ne : kZ (toLab ftn R.Q x) ≠ 0 := (S.world.z_exact S.center).ne_zero

lemma localize (reg : Hol H (pad R x)) (ip : LocalIP D (x 0) v H) :
    Bill R x v H :=
  S.test reg (fun _ hy ib => ip _ ib (S.short hy))

variable (h : WellTempered q R j D b g α)
include h

lemma near_base : Bill R x (lumen/4) (fromLab R g - q.g) := fun _ => S.close h

lemma tuned : Tune R x (fromLab R g) :=
  S.foundation.patch (S.lab h.full) (S.lab_symm h.full h.symm pad_mem)
    (by price []) (S.near_base h)

lemma det_ne : (g 0 (toLab ftn R.Q x)).det ≠ 0 := by
  intro hd
  apply (S.tuned h).det.ne_zero
  rw [fromLab, S.world.ship.det_inner, hd, mul_zero, zero_div]

lemma sound_eq (ν) :
    sound R ν g x = density AdS (fromLab R g) x :=
  S.world.ship.res_eq (S.calm h.full h.symm ν) S.z_ne (S.det_ne h)

lemma lip {g'} (h' : WellTempered q R j D b g' β)
    (gap : IP D v (fromLab R g' - fromLab R g)) (ν) :
    Price (v - fee D) (sound R ν g' x - sound R ν g x) := by
  have ip := S.test ((S.lab h'.full).sub (S.lab h.full)) (fun _ _ => gap _)
  rw [S.sound_eq h', S.sound_eq h]
  exact ((S.tuned h').lip (S.tuned h) ip (.refl S.lambda)).mono (by
    unfold fee; price [S.world.pos,S.world.wd])

lemma div {ν u f} (full : R.Full j u f)
    (symm : ∀ θ y, y ∈ fieldSet ftn → (f θ y).IsSymm)
    (compat : ∀ θ y, y ∈ fieldSet ftn → divB ν g f θ y = 0)
    (notes : Notes R H) (cost : LocalIP D (x 0) v H)
    (gap : LocalIP D (x 0) (v + lumen/4) (H - fromLoad R f)) :
    Price (v + lumen/4 - fee D) (EE.Spot.divDen q.g H x) := by
  have reg := S.reg notes.reg
  have load := S.load full
  have diff := S.localize (reg.sub load) gap
  have pair : EE.MatchDisc R.w x (lumen/4) v (fromLoad R f) H := by
    refine ⟨load, reg, fun y hy => ?_⟩
    have d : Price _ (fromLoad R f y - H y) := (diff y hy).sub_symm
    have c := S.localize reg cost y hy
    exact ⟨by zprice [c,d],c,d⟩
  have t := S.tuned h
  have d := ((t.pair S.foundation (S.near_base h)).divDen_at pad_mem t.det.low
    S.foundation.det.low pair).diff.sub_symm
  rw [fromLab, fromLoad, S.world.ship.div_eq (S.calm h.full h.symm ν)
    (S.calm full symm ν) S.z_ne (S.det_ne h) 0,
    compat _ _ (S.world.into S.center), Matrix.mulVec_zero, smul_zero, sub_zero] at d
  exact d.mono (by unfold fee; price [S.world.pos,S.world.wd])

end Deck

/-! ## Transverse rotation -/

def quarter : KV 2 →ₗ[K] KV 2 where
  toFun a := ![-a 1,a 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp

def wheel2 (z : K) : KV 2 →ₗ[K] KV 2 :=
  z.cos • LinearMap.id + z.sin • quarter

lemma wheel2_eq (z a) : wheel2 z a = Tip.rot2 z a := by
  ext i
  fin_cases i <;> simp [wheel2,quarter,Tip.rot2] <;> ring

lemma wheel2_price (z) (ha : Price v a) : Price v (wheel2 z a) := by
  rw [wheel2_eq,Tip.rot2]; zprice [Price.cos z,Price.sin z,ha]

lemma wheel2_high (z) (ha : High v a) : High v (wheel2 z a) := by
  rw [wheel2_eq,Tip.rot2]; zprice [Price.cos z,Price.sin z,ha]

lemma wheel2_hol {X : Type} [Arcs X] {a : X → KV 2} {z : X → K} {U}
    (hz : Hol z U) (ha : Hol a U) (h : ∀ x ∈ U, Price 0 (z x)) :
    Hol (fun x => wheel2 (z x) (a x)) U := by
  intro f p m
  have i (t) (ht : t ∈ delta) : Price 0 (z (f t) - z (f 0)) :=
    (h _ (m ht)).sub (h _ (m zero_mem_delta))
  exact (((hz p m).cos i).smul (ha p m)).add
    (((hz p m).sin i).smul ((ha p m).linear quarter))

lemma wheel2_zero (a) : wheel2 0 a = a := by simp [wheel2]

lemma wheel2_gap {z} (hz : Price life z) (ha : Price v a) :
    Price (v + life) (wheel2 z a - a) := by
  have reg : Hol (fun u => wheel2 u a) (disc 0 0) :=
    wheel2_hol .id (.const _) (fun _ hu => by rw [mem_disc,sub_zero] at hu; exact hu.price)
  have h : Price life (z-0) := by rwa [sub_zero]
  have p := reg.price_sub_disc (fun _ _ => wheel2_price _ ha) (h.high (by price [])) mem_disc_self h
  simpa [wheel2_zero,add_comm] using p

/-! ## Frozen model -/

def pitchZ (b : Baton) (T u : K) : K := (ftn*b.omega)*(u-T)

def wheelAt (b : Baton) (T u : K) := wheel2 (-(pitchZ b T u))

def rack (b : Baton) (T : K) := spokes (b.lapse (ftn*T)) (ftn*b.omega)

/-- Frozen lapse at T. Frozen angle (at T in the rotating frame). -/
def ice (q : Pilot) (b : Baton) (T : K) (a : KV 2) : Inn := fun y =>
  wrap (rack b T y) (Tip.sigma q (wheelAt b T (y 0) a) y)

namespace Setup
variable (S : Setup q R j D b)
include S

lemma ice_zero (y) : ice q b T 0 y = wrap (rack b T y) (q.g y) := by
  rw [ice,map_zero,S.gimbal.zero]

lemma pitch_price {u} (h : Price 0 (u-T)) : Price life (pitchZ b T u) := by
  unfold pitchZ; zprice [S.omega,h]

lemma bracket {v} (lap : ∀ t u, Price v (b.lapse t - b.lapse u))
    (hy : Price 0 (y 0-T)) :
    Price (v+life-D) (b.coframe y - rack b T y) := by
  rw [spoke_coframe,rack,spokes_lapse]
  apply price_tick
  zprice [S.time_price S.lapse lap hy,price_dt]

end Setup

/-- Comparison price of the frozen and moving metrics. -/
abbrev frost := 7/4*life

namespace Deck
variable (S : Deck q R j D b x)
include S

lemma steel (T) (hy : y ∈ pad R x) : Price 0 (rack b T y) := by
  unfold rack; zprice [S.spoke (ftn*T) hy]

lemma steel_gap (hy : y ∈ pad R x) :
    Price frost (b.coframe y - rack b (x 0) y) :=
  (S.bracket S.vary (S.short hy)).mono (by unfold frost; price [S.budget.high])

lemma wheel (a) : Hol (fun y => wheelAt b (x 0) (y 0) a) (pad R x) :=
  wheel2_hol (((Hol.const _).mul ((Hol.id.apply 0).sub (.const _))).neg) (.const _)
    (fun _ hy => ((S.pitch_price (S.short hy)).mono (by price [])).neg)

lemma ice_reg (ha : High 0 a) :
    Hol (ice q b (x 0) a) (pad R x) :=
  wrap_hol (spokes_hol (.const _) _ .id)
    (S.sigma (S.wheel a) .id (fun _ _ => wheel2_high _ ha) (fun _ => id))

lemma iced (ha : Price (4/5*life) a) : Tune R x (ice q b (x 0) a) := by
  have h (y : KV 4) := wheel2_price (-(pitchZ b (x 0) (y 0))) ha
  have high (y : KV 4) : High 0 (wheelAt b (x 0) (y 0) a) := (h y).high (by price [])
  refine S.foundation.patch (S.ice_reg (ha.high (by price [])))
    (wrap_symm _ (S.sigma_symm pad_mem (high x).price)) (show 0 < lumen/4 by price []) ?_
  intro y hy
  rw [Pi.sub_apply, ice]
  conv => rhs; rhs; rw [← Bridge.dye_one (q.g y)]
  exact Bridge.dye_err (by price []) .one (S.base_price hy) (S.spoke _ hy)
    ((S.shift hy (by price []) (h y)).mono (by price []))

lemma lock_gap (h : Loose R α) (hy : y ∈ pad R x) :
    Price frost (α (ftn*y 0) - wheelAt b (x 0) (y 0) (α (ftn*x 0))) :=
  Price.sub_trans
    ((S.time_price h.bell (fun _ _ => (h.size _).sub (h.size _)) (S.short hy)).mono
      (by unfold frost; price [S.budget.high]))
    ((wheel2_gap (S.pitch_price (S.short hy)).neg (h.size _)).sub_symm.mono
      (by unfold frost; price []))

lemma ice_gap (h : Loose R α) :
    Bill R x frost (model q b α - ice q b (x 0) (α (ftn*x 0))) := by
  intro y hy
  have a := (h.high (ftn*y 0)).price
  have k : Price 0 (Tip.sigma q (α (ftn*y 0)) y) := by
    zprice [S.shift hy le_rfl a,S.base_price hy]
  rw [Pi.sub_apply, model_wrap, ice]
  apply Price.sub_symm
  exact Bridge.dye_err (by unfold frost; price []) (S.bounded hy) k (S.steel_gap hy).sub_symm
    (sigma_lip S.worthy (S.front hy) (wheel2_price _ (h.high _).price) a
      (S.lock_gap h hy).sub_symm)

lemma ice_sharp (lap : ∀ t u, Price life (b.lapse t - b.lapse u))
    (hy : y ∈ pad R x) (near : Price 0 (y 0-T)) :
    Price (2*life-D) (model q b 0 y - ice q b T 0 y) := by
  rw [S.model_zero, S.ice_zero]
  exact Bridge.dye_err (by price [S.budget.high]) (S.steel _ hy) (S.base_price hy)
    ((S.bracket lap near).mono (by rarith)) (by rw [sub_self]; exact Price.zero)

end Deck

/-! ## Exact equation -/

variable [Kin.CovTheory] [EE.Theory]
open Ext.EE.Spot

def spindle (b : Baton) (T u : K) : Kin.Screw :=
  ⟨u,u,false,0,b.lapse (ftn*T),ftn*b.omega⟩

lemma density_zero (h : ricci G x = 0) : density 0 G x = 0 := by
  unfold ricci at h
  simp [density,EE.Spot.density,EE.density,EE.einstein,EE.scalar,h,EE.pair,EE.raise]

lemma sigma_stationary (hq : q.Worthy) (ha : Price 0 a) (hy : y ∈ extAF q.width) :
    StationaryAt (Tip.sigma q a) y := by
  intro t
  have e := ((Tip.gimbal hq.toGood).base ha).sta y (extAF_mono hq.width hy) t
  rwa [Pi.sub_apply, Pi.sub_apply, (hq.toric y hy).time, sub_left_inj] at e

lemma spindle_matrix (b T u y) :
    moveM (spindle b T u).b ((spindle b T u).angle y) =
      rotM (pitchZ b u (y 0)) := by
  simp [moveM,spindle,Screw.angle,pitchZ]

lemma spindle_map (b T u y) :
    (spindle b T u).map y =
      ktx (u + b.lapse (ftn*T)*(y 0-u)) (ksp (rot (pitchZ b u (y 0)) y)) := by
  rw [Screw.map,spindle_matrix,rotM_mulVec]; rfl

lemma spindle_center (b T x) : (spindle b T (x 0)).map x = x := by
  simp [spindle_map,pitchZ,rot_zero]

lemma spindle_jac (b T u y) :
    Cal.Jac (spindle b T u).map y =
      rotM (pitchZ b u (y 0)) * rack b T y := by
  rw [regularity.screw_jac, Screw.jac, spindle_matrix]; rfl

lemma ice_pull (hq : q.Worthy) (ha : Price 0 a) (hy : y ∈ extAF q.width) :
    EE.Spot.pull (spindle b T T).map (Tip.sigma q a) y = ice q b T a y := by
  let z := pitchZ b T (y 0)
  have hz : rot z y ∈ extAF q.width := by
    simpa only [extAF, Set.mem_ofPred_eq, srad_rot]
  have e : Tip.sigma q a ((spindle b T T).map y) = Tip.sigma q a (rot z y) := by
    rw [spindle_map]
    simpa only [shiftT,add_sub_cancel] using
      sigma_stationary hq ha hz ((T + b.lapse (ftn*T)*(y 0-T)) - rot z y 0)
  rw [EE.Spot.pull,jac_self,spindle_jac,e,EE.pull,← wrap_apply,← wrap_wrap,ice,wheelAt,
    wheel2_eq, ← (Tip.gimbal hq.toGood).turn _ ha hy]
  rfl

namespace Deck
variable (S : Deck q R j D b x)
include S

lemma spindle_hol (T) : Hol (spindle b T (x 0)).map (pad R x) := by
  rw [show (spindle _ _ _).map = _ from funext (spindle_map b T (x 0))]
  intro f a m
  have d := (a.apply 0).sub (.const (x 0))
  have r := hol_rot 0
    ((show Arc (fun t => pitchZ b (x 0) (f t 0)) from (Arc.const _).mul d).pair a)
    (fun _ ht => ⟨by
      rw [mem_disc,sub_zero]; exact (S.pitch_price (S.short (m ht))).high (by price [])
      ,trivial⟩)
  exact ((Arc.const _).add ((Arc.const _).mul d)).ktx r.ksp

lemma chart (T) : IsChartAt (spindle b T (x 0)).map x := by
  refine ⟨Cal.niceV_zoom.mpr ((S.spindle_hol T).at_disc pad_mem),?_⟩
  rw [spindle_jac,pitchZ,sub_self,mul_zero,rotM_zero,one_mul]
  have h : Price (lumen/4) (rack b T x - 1) := S.spoke _ pad_mem
  have d := Bridge.det_gap (by price []) .one h
  rw [Matrix.det_one] at d
  zprice [d]

lemma vacuum (ha : Price 0 a) : density 0 (ice q b (x 0) a) x = 0 := by
  apply density_zero
  have e : ice q b (x 0) a =ᶠ[nhdsZ x] EE.Spot.pull (spindle b (x 0) (x 0)).map (Tip.sigma q a) :=
    mem_nhdsZ.mpr ⟨R.w,fun _ hy => (ice_pull S.worthy ha (S.pilot hy)).symm⟩
  rw [Bridge.ricci_eq e, (S.chart _).ricci_pull (by
      rw [spindle_center]; exact S.gimbal.metric ha _ (S.pilot pad_mem)),
    EE.Spot.pull, spindle_center, S.gimbal.vacuum ha (S.pilot pad_mem),
    EE.pull, Pi.zero_apply, mul_zero, zero_mul]

/-- Improved accuracy during startup. -/
lemma start (lap : ∀ t u, Price life (b.lapse t - b.lapse u))
    (hv : v ≤ 2*life) (h : WellTempered q R j D b g 0)
    (p : IP D v (fromLab R g - model q b 0)) (ν) :
    Price (v - fee D) (sound R ν g x) := by
  have k := S.test ((S.lab h.full).sub (S.model_hol Loose.zero)) (fun _ _ => p _)
  have gap : Bill R x (v-D) (fromLab R g - ice q b (x 0) 0) := by
    refine Bill.trans ((show Bill _ _ _ (_ - _) from k).mono (by rarith [S.world.pos]))
      (fun _ hy => ?_)
    exact (S.ice_sharp lap hy (S.short hy)).mono (by rarith [hv])
  have d := (S.tuned h).lip (S.iced .zero) gap
    (S.lambda_gap (by rarith [hv,S.world.pos]))
  rw [S.vacuum Price.zero, sub_zero] at d
  rw [S.sound_eq h]
  exact d.mono (by unfold fee; price [S.world.pos,S.world.wd])

end Deck

/-! ## Rest configuration on the cabin

With zero tilt the frozen model is stationary, giving also a global
reference satisfying the screen laws.
-/

lemma rack_shift (b T y t) : rack b T (shiftT t y) = rack b T y := by
  simp only [rack,spokes,axis_eq,shiftT,ksp_ktx]

lemma rack_lifts (b T) {U} : LiftsOn (rack b T) U := by
  have k : LiftsOn ksp U := LiftsOn.pi (fun i => LiftsOn.id.apply i.succ)
  unfold rack spokes
  simp only [axis_eq]
  exact (LiftsOn.const _).add (((LiftsOn.const _).add
    ((LiftsOn.const _).smul (k.linear hand))).linear _)

def buoy (q : Pilot) (b : Baton) (T : K) : Pair :=
  (ice q b T 0, fun _ => b.setting T)

namespace Setup
variable (S : Setup q R j D b)
include S

lemma floats [BraceTheory] (T P) : Reliable q P (buoy q b T) := by
  have reg : RegAF q.width q.g := S.width ▸ S.facts.reg
  refine ⟨BraceTheory.wide_station P S.worthy.width ?_ ?_ ?_ (.const _),
    ⟨fun y hy => ?_,fun p => ?_⟩,fun y hy => ?_⟩
  · rw [show ice q b _ 0 = _ from funext (S.ice_zero (T := T))]
    exact ⟨Bridge.dye_lifts (rack_lifts _ _) reg.lifts,fun _ hy =>
      wrap_hol (spokes_hol (.const _) _ .id) (reg.hol _ hy)⟩
  · intro y hy t
    rw [S.ice_zero,S.ice_zero,rack_shift,(S.worthy.toric y hy).time]
  · intro y hy
    rw [S.ice_zero]; exact wrap_symm _ (S.worthy.symm y hy)
  · have d := S.deck (S.world.cabin_test hy)
    simp only [buoy,S.ice_zero]
    exact wrap_price (d.steel _ pad_mem) (d.base_price pad_mem)
  · exact ⟨Price.zero,S.lapse.price _,show Price 0 (ftn*b.omega) by zprice [S.omega]⟩
  · have d := S.deck (S.world.cabin_test hy)
    simp only [buoy,S.ice_zero]
    exact (wrap_near (by price []) (d.spoke _ pad_mem) (d.base_price pad_mem)).high (by price [])

lemma yoke (T u) :
    SameJet u (ice q b T 0) ((spindle b T u).pull q.g) := by
  have e (y) (hy : y ∈ site u) :
      ice q b T 0 =ᶠ[nhdsZ y] (spindle b T u).pull q.g := by
    have c : y ∈ cabin := by
      obtain ⟨n,rfl⟩ := hy
      change srad _ ∈ Set.Icc 3 4
      rw [Bridge.srad_krad,face,ksp_ktx,krad_smul,krad_def,n.2]
      norm_num [K.sqrt_one]
    have d := S.deck (S.world.cabin_test c)
    refine mem_nhdsZ.mpr ⟨R.w,fun z hz => ?_⟩
    change ice _ _ _ _ _ = _
    rw [S.ice_zero,(atPilot S.worthy.toShape).screw_self _ _ (d.pilot hz)]
    rfl
  exact ⟨fun _ h => Bridge.spot (e _ h),fun _ h => Bridge.dm_eq (e _ h)⟩

omit S in
lemma boat (b : Baton) (T u) : b.setting T = (spindle b T u).knob stand := by
  simp [Baton.setting,spindle,Screw.knob,stand]

lemma moored_gap (T u n) : gap q (ice q b T 0) (b.setting T) u n = 0 := by
  let s := spindle b T u
  have L := atPilot S.worthy.toShape
  rw [gap,boat b T u,(S.yoke T u).1 ⟨n,rfl⟩]
  obtain ⟨a,h,_⟩ := L.screw_cuts s stand stand n
  have e := sub_eq_zero.mp (L.gap_self s.t (s.turn n))
  change cut n (s.pull _ (face s.T n)) - pin q (s.knob _) n = 0
  rw [a,h,e,sub_self]

lemma moored_msg (T u) : msg q (ice q b T 0) (b.setting T) u = 0 := by
  let s := spindle b T u
  have L := atPilot S.worthy.toShape
  have p : 0 < s.lapse := by
    have h : High 0 (s.lapse - 1) := (S.lap _).high (by price [])
    have i := (abs_lt.mp (h.abs_lt ExactPrice.one.low)).1
    rwa [abs_one,lt_sub_iff_add_lt,neg_add_cancel] at i
  rw [boat b T u,L.msg_congr (S.yoke T u)]
  change msg q (s.pull _) (s.knob _) s.T = 0
  rw [L.screw_msg s p (L.skin _) regularity.stand_nice,L.msg_self]
  simp [Screw.dual]
  rfl

lemma rest [BraceTheory] (lap : ∀ t u, Price life (b.lapse t - b.lapse u))
    (T P : K) :
    ∃ c, Reliable q P c ∧ brace q c = 0 ∧
      Short T (2*life-fee D) ((model q b 0,b.setting)-c) := by
  refine ⟨_,S.floats T P,Prod.ext (funext fun y => ?_) (funext (S.moored_msg T)),
    fun _ hy near => ?_,fun u h n => ?_⟩
  · simp [brace,wing,buoy,S.moored_gap]
  · exact ((S.deck (S.world.cabin_test hy)).ice_sharp lap pad_mem near).mono
      (by unfold fee; rarith [S.world.pos])
  · refine ⟨?_,(S.time_price S.lapse lap h).mono (by unfold fee; rarith [S.world.pos]),?_⟩
    · change Price _ ((0:K)-0)
      rw [sub_self]; exact Price.zero
    · change Price _ (ftn*b.omega - ftn*b.omega)
      rw [sub_self]; exact Price.zero

end Setup

/-! ## Differentiating vacuum families

We differentiate the vacuum identity in the angle parameter. This makes
both a static sway field (at the pilot itself) and the analogous sway in
the frozen frame (at a frozen metric) into exact null modes.
-/

variable {I : Inn}

lemma pad_nice (h : Hol H (pad R x)) : Cal.niceM H x :=
  Cal.niceM_zoom.mpr (h.at_disc pad_mem)

lemma strain_add (Λ G) (h : Hol H (pad R x)) (i : Hol I (pad R x)) :
    strain Λ G (H + I) x = strain Λ G H x + strain Λ G I x :=
  (linDensity_linear ..).add (pad_nice h) (pad_nice i)

lemma strain_sub (Λ G) (h : Hol H (pad R x)) (i : Hol I (pad R x)) :
    strain Λ G (H - I) x = strain Λ G H x - strain Λ G I x :=
  (linDensity_linear ..).sub (pad_nice h) (pad_nice i)

lemma strain_smul (Λ G) (h : Hol H (pad R x)) (k : K) :
    strain Λ G (k • H) x = k • strain Λ G H x :=
  (linDensity_linear ..).smul k (pad_nice h)

lemma strain_eq (Λ G) (e : Set.EqOn H I (pad R x)) :
    strain Λ G H x = strain Λ G I x := by
  have h : H =ᶠ[nhdsZ x] I := mem_nhdsZ.mpr ⟨R.w,e⟩
  rw [strain, strain, linDensity, linDensity, Bridge.spot h, Bridge.dm_eq h, Bridge.ddm_eq h]

section
variable {F : K → Inn} {U : Set K}
  (space : ∀ z ∈ U, Hol (F z) (pad R x))
  (parameter : ∀ y ∈ pad R x, Hol (fun z => F z y) U)
include space parameter

lemma vary_hol (Λ) (det : ∀ z ∈ U, ExactPrice 0 (F z x).det) :
    Hol (fun z => density Λ (F z) x) U := by
  intro f a m
  have h : ArcFamily (fun t => F (f t)) (pad R x) :=
    ⟨fun _ ht => space _ (m ht),fun _ hy => parameter _ hy a m⟩
  exact (h.at_point (.disc ..)).density (fun _ ht => det _ (m ht)) (.const _)

lemma variation {z} (hz : NearZ z U)
    (metric : EE.IsMetric (F z x))
    (deriv : ∀ y ∈ pad R x, HasDifZ (fun s => F s y) z 1 (H y)) (Λ) :
    difZ (fun s => density Λ (F s) x) z 1 = strain Λ (F z) H x := by
  have j : Cal.niceJointM F z x :=
    Cal.niceJointM_zoom.mpr ((hol_prod space parameter).atZ (hz.prod (.disc ..)))
  exact (difZ_density j metric Λ).trans
    (strain_eq _ _ (R := R) (fun y hy => (deriv y hy).difZ))

lemma null_mode (hz : NearZ 0 U) (base : F 0 = G)
    (metric : EE.IsMetric (G x)) (vac : ∀ z ∈ U, density 0 (F z) x = 0)
    (deriv : ∀ y ∈ pad R x, HasDifZ (fun s => F s y) 0 1 (H y)) :
    strain 0 G H x = 0 := by
  subst G
  have e : (fun z => density 0 (F z) x) =ᶠ[nhdsZ 0] (fun _ => 0) :=
    (show ∀ᶠ z in nhdsZ 0, z ∈ U from mem_nhdsZ.mpr hz).mono vac
  rw [← variation space parameter hz metric deriv,difZ_congr e,difZ_const]

end

/-! ### The angular derivative -/

/-- Derivative of the oriented pilot in the angle parameter. -/
def flutter (q : Pilot) (a c : KV 2) (y : KV 4) : Ten :=
  difZ (fun z => Tip.sigma q z y) a c

abbrev wingDisk := disc 0 (0 : KV 2)

lemma mem_wingDisk : a ∈ wingDisk ↔ High 0 a := by rw [wingDisk,mem_disc,sub_zero]

lemma dir_line (a c : KV 2) (z) :
    HasDifZ (fun s : K => a + s • c) z 1 c := by
  simpa using (HasDifZ.const a).add
    ((HasDifZ.id (x := z) (v := 1)).smul (.const c))

lemma wingDisk_line (ha : High 0 a) (c : KV 2) :
    NearZ 0 {z : K | High 0 (a + z • c)} := by
  obtain ⟨p,hp⟩ := exists_price c
  refine ⟨-p,fun z hz => ?_⟩
  rw [mem_disc,sub_zero] at hz
  change High 0 _
  zprice [ha,hz,hp]

namespace Deck
variable (S : Deck q R j D b x)
include S

lemma plane (hy : y ∈ pad R x) :
    Hol (fun z => Tip.sigma q z y) wingDisk :=
  S.sigma .id (.const _) (fun _ => mem_wingDisk.mp) (fun _ _ => hy)

lemma wing (hy : y ∈ pad R x) (ha : High 0 a) :
    HolAt (fun z => Tip.sigma q z y) a :=
  (S.plane hy).at_disc (mem_wingDisk.mpr ha)

lemma chain {f : K → KV 2} {z} (h : HasDifZ f z 1 c)
    (hz : High 0 (f z)) (hy : y ∈ pad R x) :
    HasDifZ (fun s => Tip.sigma q (f s) y) z 1 (flutter q (f z) c y) :=
  h.comp (S.wing hy hz)

lemma flutter_zero (hy : y ∈ pad R x) (c) :
    flutter q 0 c y = Tip.sway q c y := S.gimbal.deriv y (S.pilot hy) c

lemma flutter_lin (hy : y ∈ pad R x) (ha : High 0 a) :
    IsLinearMap K (fun c => flutter q a c y) :=
  ⟨(S.wing hy ha).difZ_dir_add,(S.wing hy ha).difZ_dir_smul⟩

lemma flutter_price (hy : y ∈ pad R x) (ha : High 0 a) (p : Price v c) :
    Price v (flutter q a c y) := by
  have cost (z) (hz : z ∈ wingDisk) : Price 0 (Tip.sigma q z y) := by
    zprice [S.base_price hy,S.shift hy le_rfl (mem_wingDisk.mp hz).price]
  exact ((S.plane hy).price_difZ_disc cost (mem_wingDisk.mpr ha) p).mono (by rarith)

lemma flutter_lip {a' r} (hy : y ∈ pad R x) (ha : High 0 a) (ha' : High 0 a')
    (gap : Price r (a-a')) (p : Price v c) :
    Price (v+r) (flutter q a c y - flutter q a' c y) :=
  (((S.plane hy).hol_difZ_const (.disc ..) c).price_sub_disc
    (fun _ hz => S.flutter_price hy (mem_wingDisk.mp hz) p)
    (mem_wingDisk.mpr ha) (mem_wingDisk.mpr ha') gap).mono (by rarith)

omit S in
lemma flap_partial {f : KV 2 → Inn}
    (h : Hol (Function.uncurry f) (wingDisk ×ˢ pad R x))
    {a c : KV 4 → KV 2}
    (ha : Hol a (pad R x)) (hc : Hol c (pad R x))
    (high : ∀ y ∈ pad R x, High 0 (a y)) :
    Hol (fun y => difZ (fun z => f z y) (a y) (c y)) (pad R x) := by
  have w : WideZ (wingDisk ×ˢ pad R x) := .prod (.disc ..) (.disc ..)
  have m : Set.MapsTo (fun y => (a y,y)) (pad R x) (wingDisk ×ˢ pad R x) :=
    fun _ hy => ⟨mem_wingDisk.mpr (high _ hy),hy⟩
  refine ((h.hol_difZ w).comp ((ha.pair Hol.id).pair (hc.pair (.const 0)))
    (fun _ hy => ⟨m hy,trivial⟩)).congr ?_
  intro y hy
  exact (((HasDifZ.id (x := a y) (v := c y)).pair (.const y)).comp
    (h.atZ (w.near (m hy)))).difZ.symm

lemma flap {a c : KV 4 → KV 2}
    (ha : Hol a (pad R x)) (hc : Hol c (pad R x))
    (high : ∀ y ∈ pad R x, High 0 (a y)) :
    Hol (fun y => flutter q (a y) (c y) y) (pad R x) :=
  flap_partial (f := Tip.sigma q) ((S.gimbal.hol Price.zero x (S.pilot pad_mem)).mono
    (fun _ h => ⟨h.1,by rw [← S.width]; exact S.pad_af h.2⟩)) ha hc high

lemma sway (c) : Hol (Tip.sway q c) (pad R x) :=
  (S.flap (.const 0) (.const c) (fun _ _ => .zero)).congr
    (fun _ hy => S.flutter_zero hy c)

lemma sway_null (c) : strain 0 q.g (Tip.sway q c) x = 0 := by
  refine null_mode (R := R) (F := fun z => Tip.sigma q (0 + z • c))
    ?_ ?_ (wingDisk_line High.zero c) ?_ S.foundation.metric ?_ ?_
  · exact fun _ hz => S.sigma (.const _) .id (fun _ _ => hz) (fun _ => id)
  · exact fun _ hy => (S.plane hy).comp ((Hol.const _).add (Hol.id.smul (.const _)))
      (fun _ hz => mem_wingDisk.mpr hz)
  · rw [zero_smul,zero_add,S.gimbal.zero]
  · intro z hz
    exact density_zero (S.gimbal.vacuum (High.price hz) (S.pilot pad_mem))
  · intro y hy
    simpa only [zero_smul,zero_add,S.flutter_zero hy] using
      S.chain (dir_line 0 c 0) (by rw [zero_smul,zero_add]; exact High.zero) hy

end Deck

/-- A centered slow rotation. -/
def eddy (q : Pilot) (T : K) (c : KV 2) : Inn :=
  fun y => (y 0 - T) • Tip.sway q c y

def iceFlutter (q : Pilot) (b : Baton) (T : K) (a c : KV 2) : Inn :=
  fun y => wrap (rack b T y)
    (flutter q (wheelAt b T (y 0) a) (wheelAt b T (y 0) c) y)

/-- Angle variation of the model; W is a function of inner time. -/
def tremolo (q : Pilot) (b : Baton) (α W : K → KV 2) : Inn :=
  fun y => wrap (b.coframe y) (flutter q (α (ftn*y 0)) (W (y 0)) y)

namespace Deck
variable (S : Deck q R j D b x)
include S

lemma eddy_reg (T c) : Hol (eddy q T c) (pad R x) :=
  ((Hol.id.apply 0).sub (.const T)).smul (S.sway c)

lemma eddy_price (p : Price v c) : Bill R x v (eddy q (x 0) c) := by
  intro y hy
  rw [eddy,← S.flutter_zero hy]
  zprice [S.short hy,S.flutter_price hy High.zero p]

lemma eddy_eq (T c) : strain 0 q.g (eddy q T c) x = Tip.tilt q c x := by
  have s : Hol (Tip.slow q c) (pad R x) := (Hol.id.apply 0).smul (S.sway c)
  have e : eddy q T c = Tip.slow q c - T • Tip.sway q c :=
    funext fun _ => sub_smul ..
  rw [e, strain_sub (I := T • Tip.sway q c) _ _ s ((Hol.const _).smul (S.sway c)),
    strain_smul _ _ (S.sway c), S.sway_null, smul_zero, sub_zero]; rfl

lemma iceFlutter_reg (ha : High 0 a) (c) :
    Hol (iceFlutter q b (x 0) a c) (pad R x) :=
  wrap_hol (spokes_hol (.const _) _ .id)
    (S.flap (S.wheel a) (S.wheel c) (fun _ _ => wheel2_high _ ha))

lemma iceFlutter_price (ha : High 0 a) (p : Price v c) :
    Bill R x v (iceFlutter q b (x 0) a c) :=
  fun _ hy => wrap_price (S.steel _ hy)
    (S.flutter_price hy (wheel2_high _ ha) (wheel2_price _ p))

lemma iceFlutter_null (ha : Price (4/5*life) a) (c) :
    strain 0 (ice q b (x 0) a) (iceFlutter q b (x 0) a c) x = 0 := by
  have high := ha.high (q := 0) (by price [])
  refine null_mode (R := R) (F := fun z => ice q b (x 0) (a + z • c))
    (fun z hz => S.ice_reg hz) ?_ (wingDisk_line high c) (by rw [zero_smul,add_zero])
    (S.iced ha).metric (fun z hz => S.vacuum (High.price hz)) ?_
  · exact fun y hy => wrap_hol (.const _) ((S.plane hy).comp
      (((Hol.const _).add (Hol.id.smul (.const _))).linear _)
      (fun _ hz => mem_wingDisk.mpr (wheel2_high _ hz)))
  · intro y hy
    simpa only [ice,iceFlutter,zero_smul,add_zero] using
      (S.chain ((dir_line a c 0).linear (wheelAt b (x 0) (y 0)))
        (wheel2_high _ (by rwa [zero_smul,add_zero])) hy).linear (wrap (rack b (x 0) y))

lemma tremolo_reg (h : Loose R α) {W} (reg : Hol W (disc 0 (x 0))) :
    Hol (tremolo q b α W) (pad R x) :=
  wrap_hol S.coframe
    (S.flap (S.time h.bell) (reg.comp (Hol.id.apply 0) (fun _ => S.tick))
      (fun _ _ => h.high _))

end Deck

variable {gain : ℝ} {u : K} {W w δ : K → KV 2}

/-! ## Integrating the angular velocity -/

lemma quarter_twice (a) : quarter (quarter a) = -a := by
  ext i; fin_cases i <;> rfl

lemma wheel2_apply (z a) :
    wheel2 z a = z.cos • a + z.sin • quarter a := rfl

lemma wheel2_round (z a) :
    wheel2 (-z) (wheel2 z a) = a := by
  rw [wheel2_apply,wheel2_apply,map_add,map_smul,map_smul,quarter_twice,K.cos_neg,K.sin_neg]
  conv => rhs; rw [← one_smul K a,← K.sin_sq_add_cos_sq z]
  module

lemma wheel2_dir {θ : K → K} {d e} (k : HasDifZ θ u 1 d) (h : HasDifZ W u 1 e) :
    HasDifZ (fun s => wheel2 (θ s) (W s)) u 1 (wheel2 (θ u) (e + d • quarter (W u))) := by
  convert! (k.cos.smul h).add (k.sin.smul (h.linear quarter)) using 1
  rw [wheel2_apply,map_add,map_smul,quarter_twice]
  module

lemma integrate {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} {r} {a : A}
    (reg : Hol f (disc r T))
    (p : ∀ s ∈ disc r T, Price v (difZ f s 1 - a))
    (hu : u ∈ disc r T) (cost : Price 0 (u-T)) :
    Price v (f u - f T - (u-T) • a) := by
  have k := reg.sub (Hol.id.smul (.const a))
  rw [sub_smul,sub_sub_sub_comm,← add_zero v]
  refine k.price_sub_of_difZ ?_ hu mem_disc_self cost
  intro s hs z hz
  rw [show z = z • (1:K) by simp,(k.at_disc hs).difZ_dir_smul,
    (((reg.at_disc hs).hasDifZ 1).sub (HasDifZ.id.smul (.const a))).difZ]
  simpa using hz.smul (p s hs)

namespace Setup
variable (S : Setup q R j D b) (gain_le : gain ≤ lumen/4) (th : Throttle b v gain W w)
include S gain_le th

/-- On a short disc, stiffness in W is precisely a rotation, up to
the velocity scale. -/
lemma rotate (hu : High 0 (u-T)) :
    Price (v+gain) (wheel2 (pitchZ b T u) (W u) - W T - (u-T) • w T) := by
  have reg : Hol (fun s => wheel2 (pitchZ b T s) (W s)) (disc 0 T) :=
    wheel2_hol ((Hol.const _).mul (Hol.id.sub (.const _))) (th.wide _)
      (fun _ hs => (S.pitch_price (mem_disc.mp hs).price).mono (by price []))
  conv => rhs; lhs; rhs; rw [← wheel2_zero (W T),show 0 = pitchZ b T T by simp [pitchZ]]
  refine integrate reg ?_ hu hu.price
  intro s hs
  have dir : HasDifZ (pitchZ b T) s 1 (ftn*b.omega) := by
    unfold pitchZ
    simpa using (HasDifZ.const (ftn*b.omega)).mul
      ((HasDifZ.id (x := s) (v := 1)).sub (.const T))
  rw [(wheel2_dir dir (((th.wide T).at_disc hs).hasDifZ 1)).difZ]
  have h := (mem_disc.mp hs).price
  apply Price.sub_trans (b := wheel2 (pitchZ b T s) (w T))
  · rw [← map_sub]; exact wheel2_price _ (th.drift _ _ h)
  · exact (wheel2_gap (S.pitch_price h) (th.drive T)).mono (by price [gain_le])

lemma rotating (hu : High 0 (u-T)) :
    Price (v+gain) (W u - wheelAt b T u (W T) - (u-T) • w T) := by
  have k := wheel2_price (-(pitchZ b T u)) (S.rotate gain_le th hu)
  rw [map_sub,map_sub,wheel2_round] at k
  have dw : Price v ((u-T) • w T) := by zprice [hu,th.drive T]
  exact k.sub_trans
    ((wheel2_gap (S.pitch_price hu.price).neg dw).mono (by price [gain_le]))

end Setup

/-! ## The differential sweep -/

lemma wrap_diff {A B g : Ten} {p} (a : Price 0 A) (b : Price 0 B)
    (gap : Price v (A-B)) (cost : Price p g) :
    Price (p+v) (wrap A g - wrap B g) := by
  apply Price.sub_trans (b := Bᵀ * g * A)
  · rw [wrap_apply,← sub_mul,← sub_mul,← Matrix.transpose_sub]
    zprice [gap,cost,a]
  · rw [wrap_apply,← mul_sub]; zprice [gap,cost,b]

namespace Deck
variable (S : Deck q R j D b x)
include S

lemma quiver {a' A B p} (hy : y ∈ pad R x) (ha : High 0 a) (ha' : High 0 a')
    (size : Price p c) (lock : Price v (a-a'))
    (cheap : Price 0 A) (cheap' : Price 0 B) (gap : Price v (A-B)) :
    Price (p+v) (wrap A (flutter q a c y) - wrap B (flutter q a' c y)) := by
  refine Price.sub_trans ?_ (wrap_diff cheap cheap' gap (S.flutter_price hy ha' size))
  rw [← map_sub]
  exact wrap_price cheap (S.flutter_lip hy ha ha' lock size)

variable (h : Loose R α) (gain_le : gain ≤ lumen/4) (th : Throttle b v gain W w)
include h gain_le th

lemma unfreeze (hy : y ∈ pad R x) : Price (v+gain)
    (iceFlutter q b (x 0) (α (ftn*x 0)) (W (x 0)) y -
      wrap (b.coframe y) (flutter q (α (ftn*y 0)) (wheelAt b (x 0) (y 0) (W (x 0))) y)) :=
  ((S.quiver hy (h.high _) (wheel2_high _ (h.high _)) (wheel2_price _ (th.cost _))
    (S.lock_gap h hy) (S.bounded hy) (S.steel _ hy) (S.steel_gap hy)).mono
      (by unfold frost; price [gain_le])).sub_symm

lemma swirl (hy : y ∈ pad R x) : Price (v+gain)
    (wrap (b.coframe y) (flutter q (α (ftn*y 0)) ((y 0-x 0) • w (x 0)) y) -
      eddy q (x 0) (w (x 0)) y) := by
  rw [eddy,← S.flutter_zero hy, ← (S.flutter_lin hy High.zero).map_smul]
  conv => rhs; rhs; rw [← wrap_id (flutter _ _ _ _)]
  have c : Price v ((y 0-x 0) • w (x 0)) := by zprice [S.short hy,th.drive (x 0)]
  exact (S.quiver hy (h.high _) High.zero c
    (by rw [sub_zero]; exact (h.size _).mono (by price []))
    (S.bounded hy) .one (S.frame hy)).mono (by rarith [gain_le])

/-- Resolve angle variation into a null mode and an eddy, modulo
a smaller field, on the whole pad. -/
lemma resolve : Bill R x (v+gain)
    (tremolo q b α W - iceFlutter q b (x 0) (α (ftn*x 0)) (W (x 0)) -
      eddy q (x 0) (w (x 0))) := by
  intro y hy
  simp only [Pi.sub_apply,tremolo]
  refine Price.sub_trans ?_ (S.swirl h gain_le th hy)
  rw [sub_right_comm]
  refine Price.sub_trans ?_ (S.unfreeze h gain_le th hy).sub_symm
  have m := h.high (ftn*y 0)
  rw [sub_right_comm,← map_sub,← map_sub,← (S.flutter_lin hy m).map_sub,
    ← (S.flutter_lin hy m).map_sub]
  exact wrap_price (S.bounded hy) (S.flutter_price hy m (S.rotating gain_le th (S.tick hy)))

end Deck

/-- Metric comparison setup, allowing analytic variations. -/
structure Vibrato (q : Pilot) (R : Range) (j D : ℝ) (b : Baton) (x : KV 4)
    (G : Inn) (α : K → KV 2) : Prop extends Deck q R j D b x where
  loose : Loose R α
  reg : Hol G (pad R x)
  symm : (G x).IsSymm
  gap : Bill R x frost (G - model q b α)

lemma Deck.vibrato (S : Deck q R j D b x) (h : WellTempered q R j D b g α) :
    Vibrato q R j D b x (fromLab R g) α :=
  ⟨S,h.angle.loose,S.lab h.full,S.lab_symm h.full h.symm pad_mem,
    Bill.mono (S.cover h) (by unfold frost; price [])⟩

namespace Vibrato
variable (S : Vibrato q R j D b x G α)
include S

lemma cool : Bill R x (lumen/4) (G - q.g) :=
  (S.gap.mono (by unfold frost; price [])).trans (fun _ => S.model_close S.loose)

lemma tune : Tune R x G := S.foundation.patch S.reg S.symm (by price []) S.cool

lemma chop (reg : Hol H (pad R x)) (cost : Bill R x v H) :
    Price (v+lumen/4-2*R.w) (strain AdS G H x - strain 0 q.g H x) :=
  S.tune.lin_lip S.foundation S.cool (S.lambda_gap (by price [])) reg cost

lemma mute (hc : Price v c) : Price (v+frost-2*R.w)
    (strain AdS G (iceFlutter q b (x 0) (α (ftn*x 0)) c) x) := by
  have a := S.loose.high (ftn*x 0)
  have e := S.loose.size (ftn*x 0)
  have k := S.tune.lin_lip (S.iced e) (S.gap.trans (S.ice_gap S.loose))
    (S.lambda_gap (by unfold frost; price [])) (S.iceFlutter_reg a c)
    (S.iceFlutter_price a hc)
  rwa [S.iceFlutter_null e c,sub_zero] at k

omit S in
lemma hol_sub {U} (t : Hol G U) (e : Hol H U) : Hol (G-H) U := t.sub e

lemma sweep (gain_le : gain ≤ lumen/4) (th : Throttle b v gain W w) :
    Price (v+gain-2*R.w) (strain AdS G (tremolo q b α W) x - Tip.tilt q (w (x 0)) x) := by
  rw [← S.eddy_eq (x 0)]
  have t := S.tremolo_reg S.loose (th.wide _)
  have i := S.iceFlutter_reg (S.loose.high (ftn*x 0)) (W (x 0))
  have e := S.eddy_reg (x 0) (w (x 0))
  refine Price.sub_trans ?_ ((S.chop e (S.eddy_price (th.drive _))).mono (by rarith [gain_le]))
  have p := S.tune.lin S.lambda (hol_sub (hol_sub t i) e) (S.resolve S.loose gain_le th)
  rw [strain_sub _ _ (hol_sub t i) e,strain_sub _ _ t i,sub_right_comm] at p
  have m := S.mute (th.cost (x 0))
  simpa only [sub_add_cancel] using p.add (m.mono (by unfold frost; price [gain_le]))

end Vibrato

/-! ## Chord corrections -/

abbrev innerClock (δ : K → KV 2) (u : K) := δ (ftn*u)

lemma Setup.pulse (S : Setup q R j D b) (f : Flick R b v δ w) (t) :
    b.rate (innerClock δ) t = innerClock w t := by
  have k : HolAt δ (ftn*t) :=
    ((f.bell.regularZ S.valid.plan).hol _ (Set.mem_univ _)).at_disc mem_disc_self
  have dir : HasDifZ (fun u => ftn*u) t 1 (ftn • (1:K)) := by
    simpa using (HasDifZ.const ftn).mul (HasDifZ.id (x := t) (v := 1))
  unfold Baton.rate innerClock
  rw [← f.eqn, (dir.comp k).difZ, k.difZ_dir_smul, leadRate, smul_add, smul_smul]

lemma Setup.throttle (S : Setup q R j D b) (gain_le : gain ≤ lumen/4) (f : Flick R b v δ w) :
    Throttle b v gain (innerClock δ) (innerClock w) where
  lifts := f.bell.lifts.comp (.mul (.const _) .id) (fun _ _ => trivial)
  wide := S.time_hol f.bell
  cost _ := f.size _
  drive _ := f.cost _
  drift _ _ h := by
    rw [S.pulse f]
    exact (S.time_price f.rate (fun _ _ => (f.cost _).sub (f.cost _)) h).mono
      (by price [gain_le,S.budget.high])

variable {z : K}

abbrev sail := disc (-lumen) (0 : K)

lemma sail_cost (hz : z ∈ sail) : Price (-lumen) z := by
  rw [mem_disc,sub_zero] at hz
  exact hz.price

lemma Loose.path (h : Loose R α) (hv : 19/10*life ≤ v)
    (f : Flick R b v δ w) (hz : z ∈ sail) : Loose R (α + z • δ) := by
  have k (t) : Price (4/5*life) (z • δ t) := by zprice [f.size t,sail_cost hz,hv]
  exact ⟨h.bell.add (((Bell.const (sail_cost hz)).smul f.bell).reprice
    (fun t => (k t).mono (by price []))), fun t => (h.size t).add (k t)⟩

/-- Interpolate the residual along a path following the nonlinear
change of model. -/
def chord (q : Pilot) (b : Baton) (G H : Inn) (α δ : K → KV 2) (z : K) : Inn :=
  G - model q b α + z • H + model q b (α + z • δ)

structure Pluck (q : Pilot) (R : Range) (j D : ℝ) (b : Baton) (x : KV 4)
    (G H : Inn) (α : K → KV 2) (v gain : ℝ) (δ w : K → KV 2) : Prop
    extends Vibrato q R j D b x G α where
  flick : Flick R b v δ w
  gain_le : gain ≤ lumen/4
  hv : 19/10*life ≤ v
  field : Hol H (pad R x)
  field_sym : (H x).IsSymm
  cost : Bill R x v H

namespace Pluck
variable (S : Pluck q R j D b x G H α v gain δ w)
include S

lemma vibrato (hz : z ∈ sail) : Vibrato q R j D b x (chord q b G H α δ z) (α + z • δ) := by
  have l := S.loose.path S.hv S.flick hz
  refine ⟨S.toDeck,l, ((S.reg.sub (S.model_hol S.loose)).add
    ((Hol.const z).smul S.field)).add (S.model_hol l),
    ((S.symm.sub (S.model_symm S.loose pad_mem)).add (S.field_sym.smul z)).add
      (S.model_symm l pad_mem),?_⟩
  rw [chord, add_sub_cancel_right]
  intro y hy
  have cost : Price frost (z • H y) := by unfold frost; zprice [sail_cost hz,S.cost y hy,S.hv]
  exact (S.gap y hy).add cost

lemma parameter (y) (hy : y ∈ pad R x) : Hol (fun z => chord q b G H α δ z y) sail :=
  ((Hol.const _).add (Hol.id.smul (.const _))).add
    (wrap_hol (.const _) (S.sigma ((Hol.const _).add (Hol.id.smul (.const _))) (.const _)
      (fun _ hz => (S.vibrato hz).loose.high _) (fun _ _ => hy)))

lemma space (z) (hz : z ∈ sail) : Hol (chord q b G H α δ z) (pad R x) :=
  (S.vibrato hz).reg

lemma dir (hz : z ∈ sail) (y) (hy : y ∈ pad R x) :
    HasDifZ (fun s => chord q b G H α δ s y) z 1
      ((H + tremolo q b (α + z • δ) (innerClock δ)) y) :=
  (dir_line_ten (G y - model q b α y) (H y) z).add
    ((S.chain (dir_line (α (ftn*y 0)) (δ (ftn*y 0)) z)
      ((S.vibrato hz).loose.high _) hy).linear (wrap (b.coframe y)))
where
  dir_line_ten (a c : Ten) (z) : HasDifZ (fun s : K => a + s • c) z 1 c := by
    simpa using (HasDifZ.const a).add ((HasDifZ.id (x := z) (v := 1)).smul (.const c))

lemma tangent (hz : z ∈ sail) : Price (v+gain-2*R.w)
    (difZ (fun s => density AdS (chord q b G H α δ s) x) z 1 -
     (strain 0 q.g H x + Tip.tilt q (innerClock w (x 0)) x)) := by
  have V := S.vibrato hz
  have th := S.throttle S.gain_le S.flick
  rw [variation S.space S.parameter ((WideZ.disc ..).near hz) V.tune.metric (S.dir hz),
    strain_add _ _ S.field (S.tremolo_reg V.loose (th.wide _)), add_sub_add_comm]
  exact ((V.chop S.field S.cost).mono (by rarith [S.gain_le])).add (V.sweep S.gain_le th)

omit S in
lemma endpoint : (1:K) ∈ sail := by rw [mem_disc]; zprice []

lemma secant : Price (v+gain-2*R.w)
    (density AdS (chord q b G H α δ 1) x - density AdS G x -
      (strain 0 q.g H x + Tip.tilt q (innerClock w (x 0)) x)) := by
  have reg := vary_hol S.space S.parameter AdS (fun _ hz => (S.vibrato hz).tune.det)
  have p := integrate reg (fun _ => S.tangent) endpoint (by zprice [])
  have e : chord q b G H α δ 0 = G := by simp [chord]
  rwa [e,sub_zero,one_smul] at p

lemma step {G'} (t : Tune R x G')
    (gap : LocalIP D (x 0) (v+gain) (G' - G - (model q b (α + δ) - model q b α) - H)) :
    Price (v+gain-2*R.w) (density AdS G' x - density AdS G x -
      (strain 0 q.g H x + Tip.tilt q (innerClock w (x 0)) x)) := by
  have i := (S.vibrato endpoint).tune
  have k : Bill R x (v+gain) (G' - chord q b G H α δ 1) := by
    refine S.localize (t.reg.sub i.reg) ?_
    rw [chord, one_smul, one_smul]
    convert! gap using 1
    abel
  apply Price.sub_trans _ S.secant
  rw [sub_sub_sub_cancel_right]
  exact t.lip i k (.refl S.lambda)

end Pluck

lemma Setup.tone (S : Setup q R j D b) (h : WellTempered q R j D b g α) :
    Wavelet q R j D b g α where
  pilot _ hx := (S.deck hx).close h pad_mem
  timelike := S.timelike h
  lip h' _ gap ν _ hx := (S.deck hx).lip h h' gap ν
  div f sym compat n p gap _ hx e := by
    cases e
    exact (S.deck hx).div h f sym compat n p gap
  step {v gain g' δ w H x} hv _ hi hx f h' n p gap ν := by
    have d := S.deck hx
    have reg := d.reg n.reg
    have k : Pluck q R j D b x (fromLab R g) H α v gain δ w :=
      ⟨d.vibrato h, f, hi, hv, reg, n.symm x d.inside, d.localize reg p⟩
    rw [d.sound_eq h', d.sound_eq h]
    exact (k.step (d.tuned h') gap).mono (by unfold fee; price [S.world.pos,S.world.wd])

lemma Setup.tones [BraceTheory] [HearTheory] (S : Setup q R j D b) :
    Tones q R j D b where
  tone := S.tone
  start lap hv h p ν _ hx := (S.deck hx).start lap hv h p ν
  rest lap T P _ := S.rest lap T P
  model_zero x _ := S.model_zero x
  model_lip := S.model_lip
  model_cabin := S.model_cabin
  wall α β θ x hx _ := S.wall α β θ x hx
  inner := S.here
  outer := S.outer

end

/-!
## Matched tilt

ADS qscreen. The tilt term is also a matched field. We return it to
the lab, cut off. Differentiation in tilt gives the profiles needed
to sweep Jacobi fields.
-/

open ZoomCalc AxK Ext Wave Wave.Lab Echo Hear Kin
open scoped Matrix

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory] [Kin.BridgeTheory]
variable [SS.ToolsTheory] [Tip.TiltTheory]
variable {q : Pilot} {R : Range} {j D : ℝ} {b : Baton}
variable {x y : KV 4} {a c : KV 2} {α β : K → KV 2}
variable {v : ℝ}

variable [Cal.ZoomTheory] [BellTheory]
variable [Kin.CovTheory] [EE.Theory]

variable [Tip.EarTheory] [HearTheory] [HearMatchTheory]

section Family
variable {X RX : Type} [Reps X RX] {S : Scope X} {A B : X → K → KV 2}

/-- Angle jump. -/
def gyre (q : Pilot) (a c : KV 2) : Inn :=
  Tip.sigma q c - Tip.sigma q a

lemma gyre_pipe (hq : q.Worthy) (ha : Price 0 a) (hc : Price 0 c) :
    Tip.Pipe 0 0 1 (-2) (gyre q a c) := by
  have g := Tip.gimbal hq.toGood
  rw [gyre, ← sub_sub_sub_cancel_right _ _ q.g]
  have A := g.base ha
  have B := g.base hc
  refine ⟨B.toEar.sub A.toEar,fun x hx => (B.symm x hx).sub (A.symm x hx),?_⟩
  intro x hx
  rw [even_iff, Pi.sub_apply, even_iff.mp (B.even x hx),
    even_iff.mp (A.even x hx), ← map_sub]
  rfl

lemma arc_combine {f : KV 2 → Inn} {U} {a : K → KV 2}
    (h : Hol (Function.uncurry f) U) (ha : Arc a)
    (m : ∀ z ∈ delta, (a z, y) ∈ U) : Arc (fun z => f (a z) y) :=
  h (ha.pair (.const y)) m

lemma sigma_arc (hq : q.Worthy) (hy : y ∈ extAF q.width) {a : K → KV 2}
    (ha : Arc a) (hp : ∀ z ∈ delta, Price 0 (a z)) :
    Arc (fun z => Tip.sigma q (a z) y) :=
  arc_combine ((Tip.gimbal hq.toGood).hol (hp 0 zero_mem_delta) y hy) ha
    (fun _ hz => ⟨ha.high_sub hp hz zero_mem_delta,
      show High _ (_ • (y-y)) by rw [sub_self, smul_zero]; exact High.zero⟩)

lemma lifts_combine {f : KV 2 → Inn} {U V} {a : X → KV 2} {y : X → KV 4}
    (h : LiftsOn (Function.uncurry f) U) (ha : LiftsOn a V) (hy : LiftsOn y V)
    (m : ∀ z ∈ V, (a z, y z) ∈ U) : LiftsOn (fun z => f (a z) (y z)) V :=
  h.comp (ha.pair hy) m

-- As in the turbo solver, yaw is cheap for wide fields.

lemma cheap_yaw {f : Inn} {p : ℝ} (hp : 0 ≤ p) (hf : Hol f (discAF 0 x)) :
    Hol (fun z => f (rot z x)) (disc p 0) := by
  have h (y) : Hol (fun z => rot z y) (disc 0 0) :=
    (hol_rot _).comp (.pair .id (.const y)) (fun _ hz => ⟨hz,trivial⟩)
  refine Hol.mono (hf.comp (h x) ?_) (fun z hz => High.mono hz hp)
  intro z hz
  have H := (h (dr x)).high_sub_disc (fun t _ => price_rot t (price_dr _)) hz
    mem_disc_self (mem_disc.mp hz)
  have e : (srad x)⁻¹ • (rot z x - x) = dr (rot z x) - dr x := by
    rw [dr, dr, srad_rot, smul_sub]
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change (srad x)⁻¹ * x 0 - (srad x)⁻¹ * x 0 = 0 - 0
    rw [sub_self, sub_self]
  rw [rot_zero, ← dr_rot, ← e, zero_add, sub_zero] at H
  exact H

lemma gyre_lifts (hq : q.Worthy) {U} {a c : X → KV 2} {y : X → KV 4}
    (ha : LiftsOn a U) (hc : LiftsOn c U) (hy : LiftsOn y U)
    (pa : ∀ z ∈ U, Price 0 (a z)) (pc : ∀ z ∈ U, Price 0 (c z))
    (m : ∀ z ∈ U, y z ∈ extAF q.width) :
    LiftsOn (fun z => gyre q (a z) (c z) (y z)) U := by
  simp only [gyre, Pi.sub_apply]
  have l := (Tip.gimbal hq.toGood).lifts
  exact (lifts_combine l hc hy (fun z hz => ⟨pc z hz,m z hz⟩)).sub
    (lifts_combine l ha hy (fun z hz => ⟨pa z hz,m z hz⟩))

lemma gyre_arc (hq : q.Worthy) (hy : y ∈ extAF q.width) {a c : K → KV 2}
    (ha : Arc a) (hc : Arc c)
    (pa : ∀ z ∈ delta, Price 0 (a z)) (pc : ∀ z ∈ delta, Price 0 (c z)) :
    Arc (fun z => gyre q (a z) (c z) y) := by
  simp only [gyre, Pi.sub_apply]
  exact (sigma_arc hq hy hc pc).sub (sigma_arc hq hy ha pa)

lemma range_tuned (h : R.Valid j) : Tuned R.w R.P.p R.T :=
  ⟨le_trans (by norm_num) h.plan.tier.1, h.plan.tier.2.trans ((show (1.1:ℝ) ≤ 2 by norm_num).trans
    (by price [h.width_lo])),h.buffer⟩

lemma gyre_bell (hq : q.Worthy) (hy : y ∈ extAF q.width) {P}
    (ha : Bell P 0 α) (hb : Bell P 0 β) (h : ∀ t, Price v (β t - α t)) :
    Bell P v (fun t => gyre q (α t) (β t) y) where
  price t := by
    rw [gyre, Pi.sub_apply]
    exact sigma_lip hq (extAF_mono hq.toShape.width hy) (hb.price t) (ha.price t) (h t)
  lifts := gyre_lifts hq ha.lifts hb.lifts (.const y)
    (fun t _ => ha.price t) (fun t _ => hb.price t) (fun _ _ => hy)
  hol t _ a m := gyre_arc hq hy (ha.hol t a m) (hb.hol t a m)
    (fun _ _ => ha.price _) (fun _ _ => hb.price _)
  period t z hz := by rw [ha.period _ _ hz, hb.period _ _ hz]

lemma gyre_root (hq : q.Worthy) (hs : S.Valid j) (w : S.w = q.width)
    (ha : S.Bell 0 A) (hb : S.Bell 0 B) (h : ∀ z ∈ S.F.dom, ∀ t, Price v (B z t - A z t)) :
    S.Root v (fun z t => gyre q (A z t) (B z t)) := by
  have ht (z) (hz : z ∈ S.F.dom) : Tuned S.w (S.F.plan z).p S.T :=
    range_tuned (hs.range z hz)
  have a := ha.rings.price
  have b := hb.rings.price
  have g z hz t := gyre_pipe hq (a z hz t) (b z hz t)
  refine
    { ear := fun z hz t => ((g z hz t).restrict_pipe (ht z hz)).toEar.up (ht z hz) (by decide)
      yaw := fun z hz t y hy => cheap_yaw (ht z hz).nonneg ((g z hz t).reg.hol y
        (extAF_mono (w.symm ▸ hq.toShape.width) hy))
      bell := fun y hy => ?_
      joint := ?_ }
  · rw [w] at hy
    exact
      { rings :=
        { bell := fun z hz => gyre_bell hq hy (ha.rings.bell z hz) (hb.rings.bell z hz) (h z hz)
          lifts := by
            exact gyre_lifts hq ha.rings.lifts hb.rings.lifts (.const y)
              (fun _ hz => a _ hz.1 _) (fun _ hz => b _ hz.1 _) (fun _ _ => hy)
          arc := fun hp t => gyre_arc hq hy (ha.rings.arc hp t) (hb.rings.arc hp t)
            (fun _ hz => a _ (hs.family.mapsTo hp hz) _)
            (fun _ hz => b _ (hs.family.mapsTo hp hz) _) }
        agree := fun h => by rw [ha.agree h, hb.agree h] }
  · rw [w]
    refine gyre_lifts hq ?_ ?_ (.snd (.snd .id))
      (fun _ hz => a _ hz.1 _) (fun _ hz => b _ hz.1 _) (fun _ hz => hz.2.2)
    · exact ha.rings.lifts.comp (.pair (.fst .id) (.fst (.snd .id))) (fun _ hz => ⟨hz.1,trivial⟩)
    · exact hb.rings.lifts.comp (.pair (.fst .id) (.fst (.snd .id))) (fun _ hz => ⟨hz.1,trivial⟩)

lemma lyric_change (hs : S.Valid j) {f g : X → LabTen}
    (hf : S.Lyric ftn j 0 v f) (e : Set.EqOn f g S.F.dom) :
    S.Lyric ftn j 0 v g where
  field := by
    have t := hf.field
    rw [pitch_zero] at t ⊢
    exact t.congr hs full (fun z hz θ x _ => by rw [e hz])
  symm z hz := by rw [← e hz]; exact hf.symm z hz
  invt z hz := by rw [← e hz]; exact hf.invt z hz

lemma turn_eq (w : World R j D) (axes : R.Q = b.Q) (q s α β) :
    lower s j R.Q (fun θ x => wrap (b.coframe (toCabin ftn R.Q x))
      (inlay R.Q (fun t => gyre q (α t) (β t)) θ x)) = turn q s j b α β := by
  funext θ x
  have e := (w.time_lab (toCabin ftn R.Q x)).symm
  rw [w.ship.lab_cabin] at e
  simp only [lower, turn, model_wrap, ← axes, e, ← map_sub, inlay, gyre, Pi.sub_apply]
  rw [wrap_apply]

lemma lyric_turn (hq : q.Worthy) (hs : S.Valid j) {b : X → Baton}
    (axes : ∀ z ∈ S.F.dom, S.Q z = (b z).Q) (wd : S.w = q.width)
    (ho : S.Item 0 (fun z => (b z).omega)) (hl : S.Bell 0 (fun z => (b z).lapse))
    (ha : S.Bell 0 A) (hb : S.Bell 0 B) (h : ∀ z ∈ S.F.dom, ∀ t, Price v (B z t - A z t)) :
    S.Lyric ftn j 0 v (fun z => turn q (S.F.strip z) j (b z) (A z) (B z)) := by
  have m := mantle_wrap hs (coframe_mantle hs hl ho)
    ((gyre_root hq hs wd ha hb h).introduce hs)
  have g z hz t := gyre_pipe hq (ha.rings.price z hz t) (hb.rings.price z hz t)
  have w z hz := (max_hall (hs.range z hz)).toWorld
  have af z (hz : z ∈ S.F.dom) x (hx : x ∈ fieldSet ftn) :
      toCabin ftn (S.Q z) x ∈ extAF 0 := .inl ((w z hz).back_screen hx.2.1)
  refine lyric_change hs (lower_lyric hs m ?_ ?_)
    (fun z hz => turn_eq (w z hz) (axes z hz) ..)
  · exact fun z hz _ x hx => wrap_symm _ ((g z hz _).symm _ (af z hz x hx))
  · intro z hz θ x hx
    have e : toCabin ftn (S.Q z) (parity x) = parity (toCabin ftn (S.Q z) x) :=
      (w z hz).cabin_parity x
    rw [inlay, inlay, e, time_parity,
      even_iff.mp ((g z hz _).even _ (af z hz x hx)), wrap_coframe_parity]

end Family

theorem makeBandTheory [BraceTheory] : BandTheory where
  tones := Setup.tones
  det := det
  turn_lyric hq hs ax := lyric_turn hq hs ax

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Band.makeBandTheory

/-! ## The sweeping profiles -/

structure Needle (q : Pilot) (R : Range) (j D : ℝ) (b : Baton) (α : K → KV 2) : Prop
    extends Setup q R j D b where
  loose : Loose R α

namespace Needle

abbrev std (i : Fin 2) : KV 2 := Pi.single i 1

abbrev single (R : Range) := R.single ⟨0,0,0⟩

lemma single_bell {A T : Type} [Prices A] [Arcs A] [Reps A T] {f : K → A}
    (h : Bell R.P v f) : (single R).Bell v (fun _ => f) :=
  ⟨rings_singleton.mpr h,fun _ => rfl⟩

variable (N : Needle q R j D b α)

def jog (_ : Needle q R j D b α) (i : Fin 2) (z : K) : K → KV 2 :=
  fun t => α t + z • std i

/-- Line in angle space. -/
def wind (i : Fin 2) (z : K) : LabTen :=
  turn q R.P.s j b α (N.jog i z)

/-- Its derivative as a lab field. -/
def gust (i : Fin 2) : LabTen :=
  fun θ x => difZ (fun z => N.wind i z θ x) 0 1

/-- The regular profile we shall return is the weighted field. This
only uses the range/discs, not the particular budget D. -/
def vane (i : Fin 2) : LabTen :=
  fun θ x => (rhoDisk x / ftn)^2 • N.gust i θ x

include N

lemma holds : (single R).Valid j :=
  N.valid.valid_single ⟨Price.zero,Price.zero,Price.zero⟩

lemma step (i) {z} (hz : z ∈ delta) : Bell R.P 0 (N.jog i z) := by
  apply N.loose.bell.add
  apply Bell.const
  have e : Price 0 (std i) := by intro k; simp [std,Pi.single_apply]; split <;> zprice []
  zprice [(show High 0 z from hz),e]

lemma diff (i) {z} (hz : z ∈ delta) (t) : Price 0 (N.jog i z t - α t) :=
  ((N.step i hz).price t).sub (N.loose.bell.price _)

lemma wind_lyric (i) {z} (hz : z ∈ delta) :
    (single R).Lyric ftn j 0 0 (fun _ => N.wind i z) :=
  lyric_turn N.worthy N.holds (b := fun _ => b) (fun _ _ => N.axes) N.width
    ⟨⟨fun _ _ => N.omega,.const _,fun _ => .const _⟩,fun _ => rfl⟩
    (single_bell N.lapse) (single_bell N.loose.bell) (single_bell (N.step i hz))
    (fun _ _ => N.diff i hz)

lemma wind_arc (i θ) (hx : x ∈ fieldSet ftn) : Arc (fun z => N.wind i z θ x) := by
  let y := toCabin ftn b.Q x
  have hy : y ∈ extAF q.width := .inl (by
    unfold y
    rw [← N.axes]; exact N.world.back_screen hx.2.1)
  have a (t) : Arc (fun z => N.jog i z t) :=
    (.add (.const _) (.smul .id (.const _)))
  have s := sigma_arc N.worthy hy (a (ftn*y 0)) (fun _ hz => (N.step i hz).price _)
  have m : Arc (fun z => model q b (N.jog i z) y) := by
    simp only [model_wrap]; exact s.linear _
  exact Arc.smul (.const ((1 - mask R.P.s j x) * kZ x ^ 2))
    ((m.sub (.const (model q b α y))).linear (wrap (cabinMat b.Q)⁻¹))

lemma gust_full (i) : (single R).Full j 0 (fun _ => N.gust i) := by
  refine Scope.FieldOK.difZ (u := fun z _ => N.wind i z) N.holds full ?_
    (fun _ _ θ _ => N.wind_arc i θ)
  intro z hz
  simpa only [pitch_zero] using (N.wind_lyric i hz).field

lemma price (i θ) (hx : x ∈ fieldSet ftn) : Price 0 (N.vane i θ x) := by
  obtain ⟨d,_,e⟩ := radius_price N.world hx
  have w : ∀ z ∈ delta, Price (0+2*d) (N.wind i z θ x) := fun _ hz =>
    turn_price N.worthy N.world N.axes N.lapse N.omega N.loose.bell (N.step i hz)
      (N.diff i hz) θ hx e
  have g : Price (0+2*d+0) (N.gust i θ x) :=
    (N.wind_arc i θ hx).price_difZ w zero_mem_delta .one
  unfold vane
  zprice [e,g]

lemma complete (i) : R.Full j 0 (N.vane i) := by
  have m : Price (-life) ftn⁻¹ := by zprice []
  have r := (Scope.FieldOK.rho N.holds full).smul (.const N.holds full m) N.holds full
  have k := r.smul (r.smul (N.gust_full i) N.holds full) N.holds full
  have h : (single R).Full j (-life + -life) (fun _ => N.vane i) := by
    unfold vane
    simpa only [zero_add,add_zero, sq, mul_smul, div_eq_mul_inv, smul_eq_mul] using k
  exact (h.eval N.holds full () trivial).reprice N.valid full (fun θ _ => N.price i θ)

lemma gust_diff (i θ) (hx : x ∈ fieldSet ftn) :
    HasDifZ (fun z => N.wind i z θ x) 0 1 (N.gust i θ x) :=
  (N.wind_arc i θ hx).hasDifZ zero_mem_delta 1

lemma gust_eq (i θ) {f a} (d : HasDifZ f (0:K) 1 a)
    (e : ∀ z ∈ delta, N.wind i z θ x = f z) :
    N.gust i θ x = a :=
  (d.congr ⟨0,fun z hz => (e z (by rw [mem_disc, sub_zero] at hz; exact hz)).symm⟩).difZ

lemma symm (i θ) (hx : x ∈ fieldSet ftn) : (N.vane i θ x).IsSymm := by
  apply Matrix.IsSymm.smul
  exact (N.gust_eq i θ ((N.gust_diff i θ hx).linear
    (Matrix.transposeLinearEquiv _ _ K K).toLinearMap)
    (fun _ hz => ((N.wind_lyric i hz).symm () trivial θ x hx).eq.symm)).symm

lemma invt (i) : InvtT (N.vane i) (fieldSet ftn) := by
  apply invt_iff.mpr
  intro θ x hx
  have e : N.gust i θ (parity x) = mirror (N.gust i θ x) :=
    N.gust_eq i θ ((N.gust_diff i θ hx).linear mirror)
      (fun _ hz => invt_iff.mp ((N.wind_lyric i hz).invt () trivial) θ x hx)
  rw [vane,vane,e,rho_parity,map_smul]

lemma near (i θ) (hx : x ∈ fieldSet ftn) (r : rhoDisk x ≤ 7*ftn) : N.vane i θ x = 0 := by
  have h : srad (toCabin ftn R.Q x) ≤ 7 := by
    rw [N.world.srad_cabin]; exact (div_le_iff₀ pm).mpr r
  have g : N.gust i θ x = 0 := by
    apply N.gust_eq i θ (.const 0)
    intro z hz
    simp only [wind, turn, ← N.axes, N.model_near (N.step i hz) N.loose.bell
      (.inl (N.world.back_screen hx.2.1)) h, sub_self, mul_zero, zero_mul, smul_zero]
  rw [vane,g,smul_zero]

/-- On the closed band the derivative in inner coordinates is the
tremolo of the basis vector. -/
lemma listen (i) (hx : x ∈ innerBand D) :
    fromLab R (N.gust i) x = tremolo q b α (fun _ => std i) x := by
  have d : HasDifZ (fun z => fromLab R (N.wind i z) x) 0 1 (fromLab R (N.gust i) x) := by
    simp only [fromLab_apply]
    exact ((N.gust_diff i 0 (N.world.into hx)).linear _).const_smul _
  rw [← d.difZ]
  simp only [wind, N.here _ _ _ hx, model_wrap, jog]
  apply HasDifZ.difZ
  rw [← sub_zero (tremolo _ _ _ _ _)]
  apply HasDifZ.sub _ (.const _)
  let a := α (ftn * x 0)
  have l := (N.deck hx).chain (dir_line a (std i) 0)
    (by rw [zero_smul,add_zero]; exact N.loose.high _) pad_mem
  rw [zero_smul,add_zero] at l
  exact l.linear _

lemma through (i) (hx : x ∈ innerBand D) :
    Set.EqOn (fromLab R (N.gust i)) (tremolo q b α (fun _ => std i)) (pad R x) := by
  have h := N.deck hx
  have p : R.Full j 0 (N.gust i) := (N.gust_full i).eval N.holds full () trivial
  intro y hy
  refine eq_of_price (fun _ => h.test ((h.lab p).sub (h.tremolo_reg N.loose (.const (std i))))
    ?_ y hy)
  intro z _ hz
  rw [N.listen i hz, sub_self]
  exact Price.zero

lemma strip_weight (W) (h : rhoDisk x ≠ 0) (θ) :
    sweep N.vane W θ x = ∑ i, W (x 0 / ftn) i • N.gust i θ x := by
  rw [sweep, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have t : (rhoDisk x / ftn)^2 ≠ 0 := pow_ne_zero _ (div_ne_zero h pm.ne')
  rw [smul_comm, vane, ← inv_div (rhoDisk x), inv_pow, inv_smul_smul₀ t]

lemma swept (W) (hx : x ∈ innerBand D) :
    Set.EqOn (fromLab R (sweep N.vane W)) (tremolo q b α W) (pad R x) := by
  intro y hy
  obtain ⟨_,_,r⟩ := (N.deck hx).roof hy
  have n : rhoDisk (toLab ftn R.Q y) ≠ 0 := by
    rw [N.world.rho_lab]
    exact mul_ne_zero pm.ne' r.rad.ne_zero
  trans ∑ i, W (y 0) i • fromLab R (N.gust i) y
  · rw [fromLab_apply, N.strip_weight W n, N.world.time_lab, mul_div_cancel_left₀ _ pm.ne',
      map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_comm, fromLab_apply])
  · have f := (N.deck hx).flutter_lin hy (N.loose.high (ftn*y 0))
    have e (u : KV 2) : u 0 • std 0 + u 1 • std 1 = u := by
      funext i; fin_cases i <;> simp [std]
    simp only [Fin.sum_univ_two,N.through _ hx hy,tremolo]
    rw [← map_smul, ← map_smul, ← map_add, ← f.map_smul, ← f.map_smul, ← f.map_add, e]

lemma load {g : LabTen} (h : WellTempered q R j D b g α) {W w G}
    (gain : G ≤ lumen/4) (th : Throttle b v G W w) (hx : x ∈ innerBand D) :
    Price (v + G - margin D)
      (strain AdS (fromLab R g) (fromLab R (sweep N.vane W)) x - Tip.tilt q (w (x 0)) x) := by
  rw [strain_eq _ _ (N.swept W hx)]
  exact (((N.deck hx).vibrato h).sweep gain th).mono
    (by unfold margin; price [N.world.pos,N.world.wd])

end Needle

theorem makeSweepTheory : SweepTheory where
  vane {q R j g₀ b a} hq h hl ho := by
    have n {D} (B : Budget R.k D) : Needle q R j D b a.alpha :=
      ⟨picture_setup hq h hl ho B,(picture_well h B).angle.loose⟩
    have N := n (max_budget h.valid.ceiling)
    refine ⟨N.vane,N.complete,?_,?_,?_,?_⟩
    · rw [← fieldSet_ftn]
      exact fun i θ _ => N.near i θ
    · rw [← fieldSet_ftn]
      exact fun i θ _ => N.symm i θ
    · rw [← fieldSet_ftn]
      exact N.invt
    · intro v G W w D _ gain th B x hx
      rw [← h.axes, show N.vane = (n B).vane from rfl]
      exact (n B).load (picture_well h B) gain th hx

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Band.makeSweepTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band
