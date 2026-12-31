module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIXbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APICast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase.Stamp

/-!
# Pressing the symbol

We relate the raw piece of the scalar potential to an entry integral.
After applying the packet correspondence for a potential symbol,
this is an identity: both sides sample the same surface on the
same label with the same band multiplier, and the time cutoffs
are one.

Also:
* the analogous estimate for the reflected piece;
* locality to all orders (by temporal tails rather than the correspondence).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action Front WGeo Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Years.TimePrice RM.BudgetPrice

/-! ## Packet identity -/

section
variable [Period] [StagePt] [RakePt] [TimeAPI] [BaseAPI]
  {e : Event} {z : ℝ × ℝ} {g : Ray.Metric} {M : ℝ}
  (hp : Page e z.1 z.2 g M)
  {K : Surface} (hk : Zone e K) (hlen : 2 ≤ Period.len)
  {x y : Wave}

local notation "r" => roll e z.fst
local notation "v" => stamp e z false K
local notation "R" => e.tile.R
local notation "tc" => e.center.fst

include hp hk hlen

theorem pulse_pair (hy : Fits 1 y) {t : ℝ} (ht : |t - tc| ≤ 0.002 * R) :
    pulse e z.1 z.2 x y K t =
      inner ℂ ((r).coeff (cbar y) t) ((v).rate r t • (r).coeff x t) := by
  rw [PiLp.inner_apply,pulse_eq,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hp.coeff_cbar hy,RCLike.inner_apply,starRingEnd_self_apply]

  let a := (r).coeff x t l
  let b := (r).coeff y t (turn r l)
  let u := K (t,(labelPath r l t).1) (labelPath r l t).2
  let w := rideWeight z.1 z.2 ((r).side l) (pathOf r l) t
  change _ • w • (a * b * u) = ((v).rate r t l * a) * b
  have he : (v).rate r t l = w • u := stamp_val hp.pos hp.radius.1 false K _ _ _ _
  rw [he,smul_mul_assoc,smul_mul_assoc]
  by_cases hu : u = 0
  · simp only [hu,mul_zero,zero_mul,smul_zero]
  have hs : arc t tc ≤ 0.000001 * R := (le_max_left ..).trans (hk.pin _ _ hu)
  rw [arc,fold_self (by linarith only [ht,hlen,hp.radius.2])] at hs
  have hcut : (patch e).cutoff t = 1 :=
    LocalScale.cutoff_one _ hp.radius.1
      (hs.trans (mul_le_mul_of_nonneg_right (by norm_num) hp.radius.1.le))
  rw [hcut,one_pow,one_smul,mul_assoc u,mul_comm (a*b) u]

theorem entry_pair [Ray.FlowTheory] (hx : Fits (full 1) x) (hy : Fits (full 1) y) :
    (entry e z.1 z.2 x y).integral K =
      ∫ t in tc - 0.002 * R..tc + 0.002 * R,
        inner ℂ ((r).coeff (cbar y) t) ((v).rate r t • (r).coeff x t) := by
  have hr := hp.radius.1
  rw [entry_pulse,hintegral_eq _ (hp.pulse_regular (hx.wmono (temp_le_full zero_le_one))
      (hy.wmono (temp_le_full zero_le_one)) hk.continuous).2,
    intervalIntegral.integral_of_le (by linarith only [hr])]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm.trans
    (setIntegral_congr_fun measurableSet_Ioc ?_)
  · intro t ht
    by_contra hn
    have hs : |t-tc| ≤ 0.001 * R := pulse_support _ _ _ hr x y K hn
    obtain ⟨a,b⟩ := abs_le.mp hs
    apply ht; constructor <;> linarith only [a,b,hr]
  · rintro t ⟨a,b⟩
    exact pulse_pair hp hk hlen (hy.wmono (full.one_le zero_le_one))
      (abs_le.mpr ⟨by linarith only [a], by linarith only [b]⟩)

end

section
variable [Press] [UIdx] [StagePt]

/-- Open a pair on a single piece. -/
def imprint (e : Event) (z : ℝ × ℝ) (i : Bool) (K : Surface) (x y : Wave) :=
  cbra y ((stamp e z i K).op x)

def stroke (e : Event) (z : ℝ × ℝ) (i : Bool) : Surface →ₗ[ℂ] COp WaveIx WaveIx :=
  (Press.op z.1 e.tile.R).comp (write e z i)

theorem imprint_smul (e z i) (c : ℝ) (K x y) :
    imprint e z i (c • K) x y = c • imprint e z i K x y := by
  change cbra y (stroke e z i (c • K) x) = _

  rw [← Complex.coe_smul c K,map_smul,MatOp.smul_ap,cbra_smul_right]
  rfl

variable [Request] [Design] [Scene] [MirrorOK]
  {e : Event} {z : ℝ × ℝ} {K : Surface}

local notation "w" => reflectWave Reflection.wall

theorem imprint_mirror (h : Press.Rules)
    (hv : MMaps 1 1 (stamp e z false K).op)
    {x y : Wave} (hx : Fits 1 x) (hy : Fits 1 y) :
    imprint e z true K x y = imprint e z false K (w x) (w y) := by
  have hw := MirrorOK.wave
  have he : (stamp e z true K).op x = w ((stamp e z false K).op (w x)) := by
    rw [← (hw.rowFin _).mul_ap,h.mirror_op,stamp_mirror,(h.local_piece _).rowFin.mul_ap,hw.inv]
  have hm := (hw.mbd .wall).maps
  rw [imprint,imprint,he,cbra,cbra,hw.cbar_ap,hm.law (hy.cbar .one)
      (by rw [inv_one]; exact hv.ap (hm.ap hx)),hw.dag]

end

/-! ## Temporal locality -/

section

theorem bar_slice [TimeAPI] [Period] {x y : Wave}
    (hx : Fits 1 x) (hy : Fits 1 y) {t} (h : atTime x t = atTime y t) :
    atTime (cbar x) t = atTime (cbar y) t := by
  funext k
  have he z : atTime (cbar z) t k = atTime (barOp z) t (k.1,Swap.rev k.2) := by
    simp only [atTime_apply,fiber_apply,cbar_apply]
  rw [he,he, atTime_barOp (sliceable_of_one hx),atTime_barOp (sliceable_of_one hy),h]

theorem neighbors_slice [GalaxyAPI] [TimeAPI] [Period] {x : Wave}
    (hx : Fits 1 x) {e : Event} {t} (ht : arc t e.center.1 ≤ 3) :
    atTime (quilt (neighbors e) x) t = atTime x t := by
  have hs := quilt_shutter (neighbors e)
  rw [quilt,atTime_scalarOp_time (a := fun t => quiltFn (neighbors e) t) _ _
      (sliceable_of_one hx),neighbors_one ht,Complex.ofReal_one,one_smul]
  · exact fun _ => congrArg _ (hs.periodic _)
  · exact (Complex.ofRealCLM.contDiff.comp hs.smooth).differentiable (by simp)

variable [Request] [Design] [Scene]

theorem through_time_tiny (f : Hy (ℝ → ℂ)) (h : ∀ t : Hy ℝ, ‖f t‖ ≺[coarse] 1) :
    ‖∫ t, f t ∂timeVol‖ ≺[coarse] 1 := by
  refine Coin.tiny_mul (b := Yperiod) (by price [Yperiod_bounds]) fun d hd => ?_
  obtain ⟨b,_,hb,hs⟩ := collect_unit (f := fun t => ‖f t‖) fun t => hd.of_tiny (h t)
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (hb.mul .rfl)
  filter_upwards [hs] with _ hs
  unfold timeVol
  simpa only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal Yperiod_pos.le] using!
    norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc 0 Yperiod)) (.of_forall hs)

variable [Kit] [Press]
section
variable [BaseAPI] [TimeAPI] [KitBasic] [JointAPI] [GraphAPI]
variable [EnergyAPI] {x y : Hy Wave}

/-- A potential pairing through time is tiny when one state
vanishes to all orders in the relevant galaxy. -/
theorem near_tiny [PressAPI] [GalaxyAPI] [PaneAPI] [RoughAPI]
    {e : Hy Event} {v : Hy PartVeil} (hv : PartVeil.Basic v)
    (hr : Coin v.R) (hc : Ev (v.tc = e.center.1))
    (hx : paper x) (hy : paper y) (ha : Agree x 0 (lord e) ∨ Agree y 0 (lord e)) :
    ‖cbra y (v.op x)‖ ≺[coarse] 1 := by
  let f : Hy (ℝ → ℂ) := fun t => pair (atTime (cbar y) t) (v.space t (atTime x t))
  have he : Ev (‖cbra y (v.op x)‖ = ‖∫ t, f t ∂timeVol‖) := by
    filter_upwards [PressAPI.rules,PressAPI.bound hv,hx.ball.fits,hy.ball.fits] with _ h hv hx hy
    rw [cbra,pair_eq_atTime_one (hy.cbar .one) (hv.maps.ap hx)]
    simp only [(h.local_piece _).exact_slice (sliceable_of_one hx),f]
  suffices ∀ t : Hy ℝ, ‖f t‖ ≺[coarse] 1 by price [he,through_time_tiny f this]
  intro t
  have pay {x' y' : Hy Wave} (hx' : paper x') (hy' : paper y')
      (he : Ev (atTime x' t = atTime x t ∧ atTime y' t = atTime y t))
      {a : Hy ℝ} (hv : Ev (MBd 1 1 (v.space t) a)) :
      Ev (0 ≤ ‖f t‖ ∧ ‖f t‖ ≤ 2 * X opPath y' * (a * (2 * X opPath x'))) := by
    filter_upwards [he,hv,hx'.one.fits,hy'.one.fits,hy'.ball.fits,hy.ball.fits,
      EnergyAPI.energy,Xr_cbar] with _ he hv hx hy hy' hy₁ g hb
    have gy := g _ (hy.cbar (.full _)) t
    have hz : X opPath (cbar y') = X opPath y' := hb _ _ hy
    rw [hz,bar_slice hy' hy₁ he.2] at gy
    have gx := g _ hx t
    rw [he.1] at gx
    exact ⟨norm_nonneg _,gy.pair_le_one (hv.ap gx)⟩
  by_cases ht : Ev (arc t e.center.1 ≤ 3)
  · have hx' := hx.quilted (neighbors e)
    have hy' := hy.quilted (neighbors e)
    have hp := pay hx' hy'
      (by filter_upwards [hx.ball.fits,hy.ball.fits,ht] with _ hx hy ht
          exact ⟨neighbors_slice hx ht, neighbors_slice hy ht⟩)
      ((PressAPI.bound_space hv).mono fun h => h t)
    rcases ha with ha | ha
    · price [hp,hr.poly,X_le_full hy'.one,
        X_small hx'.one (strict_of_little_one (neighbors_moot hx.ball.fits ha).norm)]
    · price [hp,hr.poly,X_le_full hx'.one,
        X_small hy'.one (strict_of_little_one (neighbors_moot hy.ball.fits ha).norm)]
  have hf : Ev (2 * v.R ≤ arc t v.tc) := by
    filter_upwards [hc,hv.R_le,ev_not.mpr ht] with _ hc hr ht
    rw [hc]; linarith only [hr,not_le.mp ht]
  obtain ⟨a,hb,ha⟩ := PressAPI.far hv hf
  price [pay hx hy (.of_forall ⟨rfl,rfl⟩) hb,strict_of_little_one ha,
    X_le_full hx.one,X_le_full hy.one]

end

/-! ## Estimate on a page -/

variable [Stage] [Mosaic] [RakeData]

structure PressLaw (e : Hy Event) (z : Hy (ℝ × ℝ)) (K : Hy Surface)
    (a : Hy ℝ) (x y : Hy Wave) : Prop where
  error :
    ‖imprint e z false K x y - (entry e z.1 z.2 x y).integral K‖ ≲[faint]
      z.1 * a * N ^ (-0.0005 : ℝ) * X opPath x * X opPath y
  mirror :
    Ev (imprint e z true K x y =
      imprint e z false K (reflectWave .wall x) (reflectWave .wall y))
  tiny (h : Agree x 0 (lord e) ∨ Agree y 0 (lord e)) (i : Hy Bool) :
    ‖imprint e z i K x y‖ ≺[coarse] 1

class Printing : Prop where
  law {e : Hy Event} (he : Scheduled e) {z : Hy (ℝ × ℝ)} (hz : Ticket e z)
    {a : Hy ℝ} (ha : Coin a) {K : Hy Surface} (hk : Fine e K a)
    {x y : Hy Wave} (hx : paper x) (hy : paper y) :
      PressLaw e z K a x y

variable [Pace] [SiteAPI] [Yard]
variable {e : Hy Event} {z : Hy (ℝ × ℝ)} {a : Hy ℝ} {K : Hy Surface}
local notation "p" => z.fst

section
variable [BaseAPI] [TimeAPI] [KitBasic] [JointAPI] [GraphAPI]
variable [VeilPathAPI] [Pages] [Ray.FlowTheory]

theorem error_small (he : Scheduled e) (hz : Ticket e z)
    (hk : Ev (Zone e K)) (hv : PartVeil.Basic (stamp e z false K))
    {x y : Hy Wave} (hx : paper x) (hy : paper y) :
    ‖imprint e z false K x y - (entry e p z.2 x y).integral K‖ ≲[faint]
      N ^ (-0.0005 : ℝ) * X opPath x * X opPath y := by
  have ht : Ev (stamp e z false K).TightTime := by
    filter_upwards [hk,he.radiusCoin.pos] with _ hk hr
    intro _ _ _ _ h
    exact ((le_max_left ..).trans (recorded_pin hk.pin h)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hr.le)
  obtain ⟨M,hM⟩ := Pages.law (he.shape hz)
  have hlen : Ev (2 ≤ Yperiod) := by price [Yperiod_bounds]
  refine (Budget.Bound.of_ev_eq ?_).trans ((VeilPathAPI.part_pair hv ht hx.one.fits
    (hy.one.fits.mono fun hy => hy.cbar (.full _))).trans (.mul .rfl (.of_ev_eq ?_)))
  · filter_upwards [hM,hk,hlen,hx.one.fits,hy.one.fits] with _ hp hk hl hx hy
    rw [entry_pair hp hk hl hx hy]; rfl
  · filter_upwards [Xr_cbar,hy.one.fits] with _ h hy using h _ _ hy

theorem printing [CovSizeAPI] [CutAPI] [MirrorOK] [PressAPI]
    [EnergyAPI] [PaneAPI] [GalaxyAPI] [RoughAPI] : Printing where
  law {u} he {zz} hz {a} ha {K} hk {x y} hx hy := by
    let c : Hy ℝ := zz.1 * a
    let L : Hy Surface := c⁻¹ • K
    have hc : Coin c := (he.pCoin hz).mul ha
    have hk' : Fine u L (c⁻¹ * a) := hk.smul _
    have hz' := hk'.zone he.radiusCoin.pos
    have hv := he.stamp_basic hz hk' (by dsimp only [c]; price [])
    have heq : Ev (K = c • L) := hc.pos.mono fun h => (smul_inv_smul₀ h.ne' _).symm
    constructor
    · refine (Budget.Bound.of_ev_eq ?_).trans
        (((Budget.Bound.refl (b := faint) c).mul
          (error_small he hz hz' (hv false) hx hy)).trans (by dsimp only [c]; price []))
      filter_upwards [heq,hc.pos] with _ he hc
      rw [he,imprint_smul,net_smul,← smul_sub,norm_smul_of_nonneg hc.le]
    · filter_upwards [heq,PressAPI.rules,PressAPI.bound (hv false),hx.ball.fits,hy.ball.fits]
        with _ he h hv hx hy
      rw [he,imprint_smul,imprint_smul _ _ false,imprint_mirror h hv.maps hx hy]
    · intro h i
      have ht : ‖imprint u zz i L x y‖ ≺[coarse] 1 :=
        near_tiny (hv i) he.radiusCoin (.of_forall rfl) hx hy h
      have hg : Ev (‖imprint u zz i K x y‖ = c * ‖imprint u zz i L x y‖) := by
        filter_upwards [heq,hc.pos] with _ he hc
        rw [he,imprint_smul,norm_smul_of_nonneg hc.le]
      price [hg,hc.poly,ht]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.printing

end

end

/-! ## The list of pieces

There is a piece for both orientations at every page at every
event in the spine with nonzero factor. The length has at most
subpower cost.

We also give formulas as sums over the whole spine -- useful
when varying the horizon.
-/

abbrev Plates := Event → Surface

section
variable [Request] [Design] [UIdx]

variable [Scene] [Mosaic]

def stops (h : ℝ) : Finset Event := spine.filter fun u => u.tile.factor h ≠ 0

theorem mem_stops (h u) : u ∈ stops h ↔ u ∈ spine ∧ u.tile.factor h ≠ 0 :=
  Finset.mem_filter

variable [Stage] (h : ℝ) (K : Plates)

def imprinting : Veil :=
  (stops h).toList.flatMap fun e => (pairs e).toList.flatMap fun z =>
    [stamp e z false (K e), stamp e z true (K e)]

theorem imprinting_mem {v : PartVeil} (hv : v ∈ imprinting h K) :
    ∃ e ∈ stops h, ∃ z ∈ pairs e, ∃ i, v = stamp e z i (K e) := by
  simp only [imprinting,List.mem_flatMap,Finset.mem_toList,List.mem_cons,
    List.not_mem_nil,or_false] at hv
  obtain ⟨e,he,z,hz,g⟩ := hv
  exact ⟨e,he,z,hz,g.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem imprinting_sum {A : Type} [AddCommMonoid A] (f : PartVeil → A) :
    ((imprinting h K).map f).sum =
      ∑ e ∈ stops h, ∑ z ∈ pairs e,
        (f (stamp e z false (K e)) + f (stamp e z true (K e))) := by
  simp only [imprinting,List.map_flatMap,List.map_cons,List.map_nil]
  simp only [List.flatMap_def,List.sum_flatten,List.map_map,Finset.sum_map_toList,
    Function.comp_apply,List.sum_cons,List.sum_nil,add_zero]

variable [Press]

def tandem (e : Event) (z : ℝ × ℝ) : Surface →ₗ[ℂ] COp WaveIx WaveIx :=
  stroke e z false + stroke e z true

theorem imprinting_op :
    (imprinting h K).op = ∑ e ∈ stops h, ∑ z ∈ pairs e, tandem e z (K e) :=
  imprinting_sum h K PartVeil.op

theorem imprinting_congr {L : Plates} (he : ∀ e ∈ stops h, K e = L e) :
    (imprinting h K).op = (imprinting h L).op := by
  rw [imprinting_op,imprinting_op]
  exact Finset.sum_congr rfl fun e g => by rw [he e g]

theorem imprinting_add (L : Plates) :
    (imprinting h (K+L)).op = (imprinting h K).op + (imprinting h L).op := by
  simp only [imprinting_op,Pi.add_apply,map_add,Finset.sum_add_distrib]

theorem imprinting_smul (c : ℂ) :
    (imprinting h (c • K)).op = c • (imprinting h K).op := by
  simp only [imprinting_op,Pi.smul_apply,map_smul,Finset.smul_sum]

/-- A reading with both orientations open. -/
def duo (e : Event) (z : ℝ × ℝ) (L : Surface) (x y : RunField) :=
  imprint e z false L (wavePart x) (wavePart y) + imprint e z true L (wavePart x) (wavePart y)

def dip (x y : RunField) :=
  cbra (wavePart y) ((imprinting h K).op (wavePart x))

theorem dip_sum (x y) :
    dip h K x y = ∑ e ∈ stops h, ∑ z ∈ pairs e, duo e z (K e) x y := by
  simp only [dip,imprinting_op,tandem,LinearMap.add_apply,MatOp.sum_ap,MatOp.add_ap,
    cbra_sum_right,cbra_add_right]
  rfl

local notation "w" => reflectWave Reflection.wall

omit [Mosaic] in
theorem tandem_mirror [MirrorOK] (hr : Press.Rules) (e z L) :
    w ⊚ tandem e z L = tandem e z L ⊚ w := by
  let v := stamp e z false L
  let v' := stamp e z true L
  change w ⊚ (v.op + v'.op) = (v.op + v'.op) ⊚ w
  have h : w ⊚ v.op = v'.op ⊚ w := hr.mirror_op v
  have hrw := MirrorOK.wave.rowFin .wall
  have hi := MirrorOK.wave.sq .wall
  have h' : w ⊚ v'.op = v.op ⊚ w := by
    calc
      _ = w ⊚ ((v'.op ⊚ w) ⊚ w) := by
        rw [(hr.local_piece v').rowFin.mul_assoc,hi,MatOp.mul_one]
      _ = _ := by rw [← h,hrw.mul_assoc,← hrw.mul_assoc w,hi,MatOp.one_mul]
  rw [MatOp.mul_add,MatOp.add_mul,h,h',add_comm]

theorem imprinting_mirror [MirrorOK] (hr : Press.Rules) :
    w ⊚ (imprinting h K).op = (imprinting h K).op ⊚ w := by
  simp only [imprinting_op,MatOp.mul_sum,MatOp.sum_mul,tandem_mirror hr]

def shot (e : Event) (z : ℝ × ℝ) (i : Bool) : Surface →ₗ[ℂ] ℝ → SOp WaveIx WaveIx :=
  (Press.space z.1 e.tile.R).comp (write e z i)

def Silent : Prop :=
  ∀ e ∈ spine, e.tile.factor h = 0 → K e = 0

theorem imprinting_space (hs : Silent h K) :
    (imprinting h K).space =
      ∑ e ∈ spine, ∑ z ∈ pairs e, (shot e z false (K e) + shot e z true (K e)) := by
  calc
    _ = ∑ e ∈ stops h, ∑ z ∈ pairs e, (shot e z false (K e) + shot e z true (K e)) :=
      imprinting_sum h K PartVeil.space
    _ = _ := Finset.sum_subset (Finset.filter_subset ..) (by
      intro e he hn
      have hf : e.tile.factor h = 0 := by
        by_contra hc
        exact hn ((mem_stops ..).mpr ⟨he,hc⟩)
      simp only [hs e he hf,map_zero,add_zero,Finset.sum_const_zero])

theorem imprinting_continuous (hr : Press.Rules) {E : Type} [TopologicalSpace E]
    {t : E → ℝ} {L : E → Plates} (hs : ∀ y, Silent (t y) (L y))
    (hc : ∀ e ∈ spine, Continuous (fun y => L y e)) (j k) :
    Continuous (fun a : E × ℝ => ((imprinting (t a.1) (L a.1)).space a.2).get j k) := by
  simp only [imprinting_space _ _ (hs _),Finset.sum_apply,Pi.add_apply,
    MatOp.sum_get,MatOp.add_get]
  refine continuous_finsetSum _ fun e he => continuous_finsetSum _ fun z _ => ?_
  have hv (i : Bool) : Continuous (fun a : E × ℝ => (shot e z i (L a.1 e) a.2).get j k) :=
    (hr.continuous ..).comp ((((write_continuous e z i).comp (hc e he)).comp continuous_fst
      ).prodMk continuous_snd)
  exact (hv false).add (hv true)

end

/-! ## List-wide bounds -/

variable [Request] [Design] [Scene]

section
variable {v w : Hy PartVeil}

theorem light_congr {g : Hy VFlow} {c} (h : PartVeil.LightOn v g c) (he : Ev (v = w)) :
    PartVeil.LightOn w g c := by
  intro s t q hq f hf hs
  refine (Budget.Bound.of_ev_eq ?_).trans (h s t q hq f hf hs)
  filter_upwards [he] with _ he
  rw [he]

theorem placed_congr [Pace] [Span] (h : PartVeil.Placed v) (he : Ev (v = w)) :
    PartVeil.Placed w := by
  constructor
  · filter_upwards [he,h.p_low] with _ e h using by rwa [← e]
  · filter_upwards [he,h.p_high] with _ e h using by rwa [← e]
  · refine h.R_low.trans (.of_ev_eq ?_)
    filter_upwards [he] with _ e using by rw [e]
  · intro s t x ξ hs
    refine (h.mark s t x ξ ?_).trans (.of_ev_eq (he.mono fun h => congrArg _ h))
    filter_upwards [he,hs] with _ e h using by rwa [e]

theorem basic_congr (h : PartVeil.Basic v) (he : Ev (v = w)) :
    PartVeil.Basic w := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · filter_upwards [he,h.p_pos] with _ e h using by rwa [← e]
  · filter_upwards [he,h.R_pos] with _ e h using by rwa [← e]
  · filter_upwards [he,h.R_le] with _ e h using by rwa [← e]
  · filter_upwards [he,h.high] with _ e h using by rwa [← e]
  · exact (Budget.Bound.of_ev_eq (he.mono fun h => congrArg _ h.symm)).trans h.p_poly
  · filter_upwards [he,h.periodic] with _ e h using by rwa [← e]
  · filter_upwards [he,h.time] with _ e h using by rwa [← e]
  · filter_upwards [he,h.band] with _ e h using by rwa [← e]
  · filter_upwards [he,h.bound] with _ e h using by rwa [← e]
  · filter_upwards [he,h.lip] with _ e h using by rwa [← e]

end

section
variable [Mosaic] [Stage] [Pace] [SiteAPI] [Span]
variable {e : Hy Event} {z : Hy (ℝ × ℝ)} {K : Hy Plates}
local notation "iv" => imprinting tT K

omit [Pace] [Stage] [SiteAPI] in
theorem station_of_mem (h : Ev (e ∈ stops tT)) : Station e :=
  let he := h.mono fun g => (mem_stops ..).mp g
  ⟨⟨he.mono And.left⟩,he.mono And.right⟩

omit [Pace] [Stage] [SiteAPI] in
theorem Station.stop (he : Station e) : Ev (e ∈ stops tT) := by
  filter_upwards [he.mem,he.factor] with _ hm hf using (mem_stops ..).mpr ⟨hm,hf⟩

omit [Pace] [SiteAPI] in
theorem imprinting_piece {v : Hy PartVeil} (h : Ev (v ∈ iv)) :
    ∃ (e : Hy Event) (z : Hy (ℝ × ℝ)) (i : Hy Bool),
      Station e ∧ Ticket e z ∧ Ev (stamp e z i (K e) = v) := by
  obtain ⟨e,he⟩ := ev_exists.mp (h.mono (imprinting_mem tT K))
  obtain ⟨z,hz⟩ := ev_exists.mp (he.mono And.right)
  obtain ⟨i,hi⟩ := ev_exists.mp (hz.mono And.right)
  exact ⟨e,z,i,station_of_mem (he.mono And.left),hz.mono And.left,hi.mono Eq.symm⟩

omit [Stage] in
theorem few_stops : Few (stops tT) :=
  few_spine.subset (.of_forall (fun h => ((mem_stops ..).mp h).1))

theorem imprinting_length [DyadAPI] :
    (iv).length ≲[faint] 1 := by
  have h (l : Veil) : (l.length : ℝ) = (l.map (fun _ => (1:ℝ))).sum := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.length_cons,Nat.cast_add,Nat.cast_one,ih,List.map_cons,List.sum_cons,
        add_comm]
  simp only [h,imprinting_sum]
  exact few_stops.sum fun e _ => (few_pairs e).sum fun _ _ => .const _

omit [Pace] [SiteAPI] in
theorem imprinting_scalar (h : ∀ u : Hy Event, Station u →
      Ev (∀ y b, conj (K u y b) = K u y b)) :
    Veil.Scalar iv := by
  intro v hv
  obtain ⟨e,z,i,he,_,eq⟩ := imprinting_piece hv
  unfold PartVeil.Scalar
  filter_upwards [h e he,eq] with _ h eq
  rw [← eq]; exact stamp_symmetric _ _ _ h

theorem imprinting_basic [GoodSpan] [CovSizeAPI] [CutAPI] [DyadAPI]
    [MosaicOK] [Leak.Rays.Stripe] {a : Hy ℝ} (ha : a ≲[faint] N ^ (0.00001 : ℝ))
    (h : ∀ u : Hy Event, Station u → Fine u (K u) (a / u.tile.G)) :
    Veil.Basic iv ∧ Veil.Placed iv := by
  refine ⟨⟨imprinting_length,?_⟩,?_⟩
  · intro v hv
    obtain ⟨e,z,i,he,hz,eq⟩ := imprinting_piece hv
    exact basic_congr (he.stamp_basic hz (h e he) (by price [ha,he.size hz]) i) eq
  · intro v hv
    obtain ⟨e,z,i,he,hz,eq⟩ := imprinting_piece hv
    exact placed_congr (he.stamp_placed hz (h e he).pin i) eq

variable [Yard] [RakeData]

theorem imprinting_light [Climate] [Ray.FlowTheory] [Ray.GaugeTheory] [Pages]
    {a : Hy ℝ} (h : ∀ u : Hy Event, Station u →
      Ev (Zone u (K u)) ∧ Gauss u (K u) (a / u.tile.G)) :
    Veil.LightOn iv (Ray.flow Yard.dome) a := by
  intro v hv
  obtain ⟨e,z,i,he,hz,eq⟩ := imprinting_piece hv
  exact light_congr ((h e he).2.light he.toScheduled hz (h e he).1
    (by price [he.size hz]) i) eq

end

/-! ## Reading the list -/

theorem tiny_add {f g : Hy ℂ} (hf : ‖f‖ ≺[coarse] 1) (hg : ‖g‖ ≺[coarse] 1) :
    ‖f+g‖ ≺[coarse] 1 :=
  Coin.tiny fun _ hd => nadd (hd.of_tiny hf) (hd.of_tiny hg)

variable [Pace]

theorem Coin.pace [Timing] [Span] [GoodSpan] (t : Hy ℝ) : Coin (P t) where
  pos := by price [Timing.P_lower t]
  poly := by price [Timing.P_lower t,Timing.P_upper t]

omit [Pace] in
theorem Coin.saving : Coin (N ^ (-0.0005 : ℝ)) where
  pos := by price []
  poly := by price []

variable [Yard]

def Printed (e : Hy Event) (L : Hy Surface) :=
  ∃ a : Hy ℝ, Coin a ∧ Glow e L a

def Dark (e : Hy Event) (L : Hy Surface) :=
  ∀ a : Hy ℝ, Coin a → Glow e L a

variable [Mosaic] [Stage] [RakeData]

def reading [UIdx] (h : ℝ) (K : Plates) (x y : RunField) :=
  ∑ e ∈ stops h, (book e (wavePart x) (wavePart y)).integral (K e)

variable {e : Hy Event} {x y : Hy RunField} {i : HPane} {K : Hy Plates} {a : Hy ℝ}

structure Grade [Span] (i' : HPane) (L : Hy Plates) (d : Hy ℝ) : Prop where
  coin : Coin d
  coarse (u : Hy Event) (hu : Station u) : Printed u (L u)
  near (u : Hy Event) (hu : Station u) (hi : Halo i' (lord u)) : Glow u (L u) d

variable [Kit] [Press]

local notation "saving" => (N ^ (-0.0005 : ℝ))

/-- The list estimates used for principal terms. -/
class Receipt : Prop where
  readout [Span] [GoodSpan] {i : HPane} {K : Hy Plates} {a : Hy ℝ}
    (h : Grade i K a) {x y : Hy RunField} (hx : Player i x) (hy : Player i y) :
    (‖reading tT K x y‖ ≲[faint] P (mark i) * a) ∧
    (‖dip tT K x y‖ ≲[faint] P (mark i) * a) ∧
    (Reflected x → Reflected y →
      ‖dip tT K x y - 2 * reading tT K x y‖ ≲[faint] P (mark i) * a * saving)
  localize [Span] {K : Hy Plates} {x y : Hy RunField}
    (hx : Acceptable x) (hy : Acceptable y)
    (h : ∀ u : Hy Event, Station u →
      Printed u (K u) ∧ (Dark u (K u) ∨ Agree x 0 (lord u) ∨ Agree y 0 (lord u))) :
    (‖reading tT K x y‖ ≺[coarse] 1) ∧ (‖dip tT K x y‖ ≺[coarse] 1)

variable [Pages] [Dues] [Printing] [Ray.FlowTheory] [SiteAPI]
variable {z : Hy (ℝ × ℝ)}
local notation "wx" => wavePart x
local notation "wy" => wavePart y
local notation "closed" => Net.integral (entry e z.fst z.snd wx wy) (K e)
local notation "raw" => imprint e z false (K e) wx wy
local notation "opened" => duo e z (K e) x y

private theorem one_way (he : Scheduled e) (hz : Ticket e z) (ha : Coin a)
    (hk : Glow e (K e) a) (hx : Acceptable x) (hy : Acceptable y) :
    (‖closed‖ ≲[faint] a * (z.1 * (X opPath wx * X opPath wy))) ∧
    (‖raw‖ ≲[faint] a * (z.1 * (X opPath wx * X opPath wy))) := by
  have px := Dues.paper_in hx
  have py := Dues.paper_in hy
  have hd := (he.shape hz).pay px py
  have hb := hk.toGauss.testPaid ⟨hd.1,hd.2⟩
  refine ⟨hb,?_⟩
  refine (Budget.Bound.of_ev_eq ?_).trans (nadd
    ((Printing.law he hz ha hk.toFine px py).error.trans (by price [])) hb)
  exact .of_forall (by intro; rw [sub_add_cancel])

private theorem dark_raw (he : Scheduled e) (hz : Ticket e z)
    (hk : Dark e (K e)) (hx : Acceptable x) (hy : Acceptable y) :
    (‖closed‖ ≺[coarse] 1) ∧ (‖raw‖ ≺[coarse] 1) :=
  have hb := (he.pCoin hz).poly.1.mul
    ((Dues.crude (Dues.paper_in hx)).mul (Dues.crude (Dues.paper_in hy)))
  ⟨Coin.tiny_mul (hb.trans (by price [])) (fun _ ha => (one_way he hz ha (hk _ ha) hx hy).1),
    Coin.tiny_mul (hb.trans (by price [])) (fun _ ha => (one_way he hz ha (hk _ ha) hx hy).2)⟩

variable [AlignedAPI]
local notation "reflex" => imprint e z true (K e) wx wy
local notation "wall" => reflectRun Reflection.wall

omit [Pace] [Pages] [Ray.FlowTheory] [SiteAPI] in
private theorem turn_way (he : Scheduled e) (hz : Ticket e z)
    (hk : Printed e (K e)) (hx : Acceptable x) (hy : Acceptable y) :
    Ev (reflex = imprint e z false (K e) (wavePart (wall x)) (wavePart (wall y))) := by
  obtain ⟨c,hc,hk⟩ := hk
  have hm := (Printing.law he hz hc hk.toFine (Dues.paper_in hx) (Dues.paper_in hy)).mirror
  have hh (w : RunField) : wavePart (wall w) = reflectWave .wall (wavePart w) := by
    rw [reflectRun_ap]; exact sumLeft_sumPair ..
  simp only [hh]; exact hm

variable [CastAPI] [SplitDeepAPI] [GalaxyAPI] [BrightSky]

private theorem per_tiny (he : Scheduled e) (hz : Ticket e z)
    (hk : Printed e (K e)) (hx : Acceptable x) (hy : Acceptable y)
    (ha : Dark e (K e) ∨ Agree x 0 (lord e) ∨ Agree y 0 (lord e)) :
    (‖closed‖ ≺[coarse] 1) ∧ (‖opened‖ ≺[coarse] 1) := by
  rcases ha with hd | ha
  · have hg := dark_raw he hz hd hx hy
    exact ⟨hg.1,tiny_add hg.2 (Coin.tiny fun _ hc =>
      (Budget.Bound.of_ev_eq ((turn_way he hz hk hx hy).mono (congrArg _))).trans
        (hc.of_tiny (dark_raw he hz hd hx.reflect hy.reflect).2))⟩
  obtain ⟨c,hc,g⟩ := hk
  have px := Dues.paper_in hx
  have py := Dues.paper_in hy
  have hw := ha.imp (agree_wave hx.motif.ball) (agree_wave hy.motif.ball)
  have ht := (Printing.law he hz hc g.toFine px py).tiny hw
  refine ⟨?_,tiny_add (ht false) (ht true)⟩
  price [(g.toGauss.test ((he.shape hz).pay px py).1).mono (Budget.subpow_le_poly ..),
    (he.shape hz).tiny px py (hw.imp Or.inl Or.inl),hc.poly]

variable [Timing] [PaneAPI]

private theorem per_grade [Span] [GoodSpan]
    (he : Station e) (hz : Ticket e z) (h : Grade i K a) (hx : Player i x) (hy : Player i y) :
    (‖closed‖ ≲[faint] P (mark i) * a) ∧
    (‖opened‖ ≲[faint] P (mark i) * a) ∧
    (Reflected x → Reflected y →
      ‖opened - 2 * closed‖ ≲[faint] P (mark i) * a * saving) := by
  by_cases hi : Halo i (lord e)
  case neg =>
    obtain ⟨hc,ho⟩ := per_tiny he.toScheduled hz (h.coarse _ he) hx.toAcceptable
      hy.toAcceptable (.inr (.inl (hx.around.away hi)))
    have hp := (Coin.pace (mark i)).mul h.coin
    have hb := hp.mul Coin.saving
    refine ⟨hp.of_tiny hc,hp.of_tiny ho,fun _ _ => ?_⟩
    simp only [sub_eq_add_neg,two_mul]
    exact nadd (hb.of_tiny ho)
      ((Budget.Bound.of_ev_eq (.of_forall (norm_neg _))).trans
        (nadd (hb.of_tiny hc) (hb.of_tiny hc)))
  have hk := h.near _ he hi
  have hc := one_way he.toScheduled hz h.coin hk hx.toAcceptable hy.toAcceptable
  have hb : ∀ x y : Hy RunField, Player i x → Player i y →
      a * (z.1 * (X opPath (wavePart x) * X opPath (wavePart y))) ≲[faint] P (mark i) * a := by
    intro x y hx hy
    price [he.size hz,he.same hi,playing_cost hx,playing_cost hy]
  have ht := turn_way he.toScheduled hz (h.coarse _ he) hx.toAcceptable hy.toAcceptable

  refine ⟨hc.1.trans (hb _ _ hx hy), nadd (hc.2.trans (hb _ _ hx hy)) ?_,?_⟩
  · refine (Budget.Bound.of_ev_eq (ht.mono (congrArg _))).trans ?_
    exact (one_way he.toScheduled hz h.coin hk hx.reflect.toAcceptable hy.reflect.toAcceptable).2.trans
      (hb _ _ hx.reflect hy.reflect)
  · intro rx ry
    have hd : ‖raw - closed‖ ≲[faint] P (mark i) * a * saving :=
      (Printing.law he.toScheduled hz h.coin hk.toFine (Dues.paper_in hx.toAcceptable)
        (Dues.paper_in hy.toAcceptable)).error.trans (by price [hb _ _ hx hy])
    refine (Budget.Bound.of_ev_eq ?_).trans (nadd hd hd)
    unfold Reflected at rx ry
    filter_upwards [rx,ry,ht] with _ rx ry ht
    rw [duo,ht,rx,ry,two_mul,add_sub_add_comm]

theorem receipt [DyadAPI] : Receipt where
  readout h _ _ hx hy := by
    simp only [reading,book_integral,dip_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine ⟨?_,?_,fun rx ry => ?_⟩
    all_goals refine few_stops.norm_sum fun e he => (few_pairs e).norm_sum fun z hz => ?_
    · exact (per_grade (station_of_mem he) hz h hx hy).1
    · exact (per_grade (station_of_mem he) hz h hx hy).2.1
    · exact (per_grade (station_of_mem he) hz h hx hy).2.2 rx ry
  localize hx hy h := by
    simp only [reading,book_integral,dip_sum]
    constructor
    all_goals
      refine strict_of_little_one (few_stops.norm_sum_tiny fun e he =>
        (few_pairs e).norm_sum_tiny fun z hz => ?_)
      have hs := station_of_mem he
      have g := per_tiny hs.toScheduled hz (h e hs).1 hx hy (h e hs).2
    · exact g.1.little
    · exact g.2.little

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.Phase.receipt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase
