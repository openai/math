module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Voice.GeoVoiceOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora.GeoAuroraOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Ann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Calibrating the body gauge

In the AdS construction we use two choices of body coordinates.
On the initialization block we aim to go from the `Voice` (first
coordinates and wave metric) to the `Aria` (final calibrated
coordinates and tide). Here is the change of coordinates out to
large compact radii, and a key estimate on its effect in the metric.

* We apply the stationary gauge response at each time (the
  `Voice.fog` is a static-field input at each macro time).
* Estimate first in annular probes after a radial taper.
  The flight calculus here keeps analyticity through challenging
  variable paths — time and angle can range on much larger scales
  than a bare annulus would afford.
* Finally compare metrics across the chart (see `Here.calibration`).
  Especially accurate in compact annuli.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

/-!
# Calibrating the body gauge: setup, moving in compact annuli

Part of the transition `Voice` to `Aria`. Still macro coordinates throughout.
-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open scoped Matrix

variable [Request] [Design] [Block]

abbrev E : ℝ := s 800
abbrev W : ℝ := Aurora.width
/-- Relative outer radius of the calibration region is about d^(-R).
(The gauge shift will be entirely localized here.) -/
abbrev R : ℝ := (s 400 : ℝ) * c 180

lemma size_ex : ExactPrice E size := .mon _
lemma size_pos : 0 < size := mon_pos _

lemma W_time : (c 190 : ℝ) ≤ W := by eprice []
lemma W_pos : 0 < W := by eprice []
lemma E_pos : 0 < E := by eprice []
lemma R_pos : 0 < R := by eprice []
lemma rc_ex : ExactPrice (-R) rc := .mon _
lemma rc_pos : 0 < rc := mon_pos _

lemma srad_mul [AxK.Theory] {a : K} (ha : 0 ≤ a) (x : KV 4) :
    srad (a • x) = a * srad x := by
  apply (sq_eq_sq₀ (srad_nonneg _) (mul_nonneg ha (srad_nonneg _))).mp
  rw [srad_sq, mul_pow, srad_sq]
  simp only [Pi.smul_apply, smul_eq_mul]
  karith

lemma srad_inner [AxK.Theory] (x : KV 4) : srad (inner x) = r x := by
  rw [Weave.inner, srad_mul (inv_nonneg.mpr size_pos.le), r, div_eq_inv_mul]

variable {ρ : ℝ} {x y : KV 4}

/-- Price annulus of radius d^ρ, within calibration range even allowing
the necessary radial moves. -/
structure Here (ρ : ℝ) (x : KV 4) : Prop where
  ex : ExactPrice ρ (srad x)
  range (r' : K) : High (ρ+W) (size * r' - srad x) →
    r' ∈ Set.Icc (3 + 6 * Aurora.gap) (2 * rc)

lemma size_mul_r (x : KV 4) : size * r x = srad x :=
  mul_div_cancel₀ _ size_pos.ne'

lemma Here.r_range (h : Here ρ x) :
    r x ∈ Set.Icc (3 + 6 * Aurora.gap) (2 * rc) :=
  h.range _ (by rw [size_mul_r, sub_self]; exact .zero)

lemma gap_pos : 0 < Aurora.gap := mon_pos _

lemma Here.three_le (h : Here ρ x) : 3 ≤ r x :=
  (le_add_of_nonneg_right (mul_nonneg (by karith) gap_pos.le)).trans h.r_range.1

lemma Here.r_ex (h : Here ρ x) : ExactPrice (ρ-E) (r x) :=
  h.ex.div size_ex

lemma Here.bounds (h : Here ρ x) : E-R ≤ ρ ∧ ρ ≤ E := by
  kgrow [h.r_ex, h.three_le, h.r_range.2, rc_ex]

lemma Here.lower (h : Here ρ x) : 0 < ρ := (by eprice [] : 0 < E-R).trans_le h.bounds.1

lemma Here.change (h : Here ρ x) (d : High (ρ+W) (srad y - srad x)) :
    Here ρ y where
  ex := by
    have e := h.ex.add (d.mono (le_add_of_nonneg_right W_pos.le))
    rwa [add_sub_cancel] at e
  range r' g := h.range r' (by
    have e := g.add d
    rwa [sub_add_sub_cancel] at e)

/-- Entering the calibration region. -/
lemma here_of_bounds (h : ExactPrice ρ (srad x))
    (hl : 3 + 6.01 * Aurora.gap ≤ r x) (hu : r x ≤ 1.5 * rc) :
    Here ρ x := by
  refine ⟨h, fun t ht => ?_⟩
  have he : ExactPrice (ρ-E) (r x) := h.div size_ex
  have he' : High ((ρ-E)+W) (t - r x) := by
    have d := size_ex.low.inv.mul_high ht
    rwa [mul_sub, inv_mul_cancel_left₀ size_ex.ne_zero, ← div_eq_inv_mul,
      ← add_assoc, neg_add_eq_sub] at d
  have hg : ExactPrice W Aurora.gap := .mon _
  have rx : 0 < r x := lt_of_lt_of_le (by karith [gap_pos]) hl
  have gg : Aurora.gap < 0.1 := by kgrow [hg]
  have e : |t - r x| < r x * (Aurora.gap * 0.001) := by
    have hg' : ExactPrice W (Aurora.gap * 0.001) := by zprice [hg]
    simpa only [abs_of_pos (mul_pos rx (mul_pos gap_pos (by karith : (0:K) < 0.001)))] using
      he'.abs_lt (he.mul hg').low
  obtain ⟨ea, eb⟩ := abs_lt.mp e
  constructor
  · have e := mul_le_mul_of_nonneg_right hl
      (show 0 ≤ 1 - Aurora.gap * 0.001 from by karith [gg])
    karith [ea, e, mul_lt_mul_of_pos_left gg gap_pos, gap_pos]
  · karith [hu, rx, eb, mul_lt_mul_of_pos_left gg rx]

lemma Here.body [Beacon] [Aurora] [Aurora.OK] (h : Here ρ x) :
    x ∈ body6 := by
  constructor
  · rw [lo, Aurora.OK.gap, ← size_mul_r x]
    exact mul_le_mul_of_nonneg_left h.r_range.1 size_pos.le
  · kgrow [h.ex, h.lower]

lemma Here.extAF [Beacon] [AxK.Theory] (h : Here ρ x) :
    Weave.inner x ∈ extAF Beacon.pilot.width := by
  left
  rw [srad_inner]
  exact h.three_le

/-! ## Motions in these annuli -/

/-- Allow a wider axial angle, and wide time.
`θ` means rotating through `θ`, up to annulus-small movement. -/
structure Move (ρ : ℝ) (x : KV 4) (θ : K) (y : KV 4) : Prop where
  theta : High (s 260) θ
  time : High (c 190) (y 0 - x 0)
  space : High (ρ+W) (ksp (rot (-θ) y) - ksp x)

section Motion
variable [AxK.Theory] {θ : K}

lemma Move.self : Move ρ x 0 x :=
  ⟨.zero, by rw [sub_self]; exact .zero, by rw [neg_zero, rot_zero, sub_self]; exact .zero⟩

lemma rot_sub (z : K) (x y : KV 4) :
    rot z (x-y) = rot z x - rot z y := by
  simp only [← rotM_mulVec, Matrix.mulVec_sub]

lemma Move.near (h : Move ρ x θ y) (hp : 0 < ρ)
    {z : KV 4} (hz : z ∈ disc (ρ+W) y) :
    Move ρ x θ z where
  theta := h.theta
  time := by
    have d := (mem_disc.mp hz).apply 0
    rw [Pi.sub_apply] at d
    rw [← sub_add_sub_cancel _ (y 0)]
    exact (d.mono (W_time.trans (le_add_of_nonneg_left hp.le))).add h.time
  space := by
    obtain ⟨_, hp', hz⟩ := mem_disc.mp hz
    have d := ((price_rot (-θ) hz).ksp.high hp').add h.space
    rwa [rot_sub, ksp_sub, sub_add_sub_cancel] at d

lemma Move.radial (h : Move ρ x θ y) : High (ρ+W) (srad y - srad x) := by
  obtain ⟨_, dp, d⟩ := h.space
  have m := Price.ktx (t := x 0 - x 0) (by rw [sub_self]; exact .zero) d
  rw [ktx_sub, ktx_ksp] at m
  have e := price_srad_sub m
  have eq : srad (ktx (x 0) (ksp (rot (-θ) y))) = srad (rot (-θ) y) := by
    rw [srad, ksp_ktx]
    rfl
  rw [eq, srad_rot] at e
  exact e.high dp

lemma Here.move (hx : Here ρ x) (h : Move ρ x θ y) : Here ρ y :=
  hx.change h.radial

lemma Here.near (hx : Here ρ x) (h : y ∈ disc (ρ+W) x) : Here ρ y :=
  hx.move (Move.self.near hx.lower h)

end Motion

structure Flight (ρ : ℝ) (x : KV 4) (θ : K → K) (y : K → KV 4) : Prop where
  theta : Arc θ
  path : Arc y
  move : ∀ t ∈ delta, Move ρ x (θ t) (y t)

def Fly (ρ : ℝ) (x : KV 4) {A : Type} [Arcs A] (f : KV 4 → A) : Prop :=
  ∀ ⦃θ y⦄, Flight ρ x θ y → Arc (fun t => f (y t))

section Flight
variable [AxK.Theory] {A : Type} [Arcs A] {f : KV 4 → A}

lemma Fly.along (h : Fly ρ x f) (hp : 0 < ρ) {θ} (m : Move ρ x θ y) :
    Hol f (disc (ρ+W) y) :=
  fun _ hz d => h ⟨.const θ, hz, fun _ ht => m.near hp (d ht)⟩

lemma Fly.disc (h : Fly ρ x f) (hp : 0 < ρ) :
    Hol f (disc (ρ+W) x) := h.along hp .self

lemma Fly.difZ [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A]
    (h : Fly ρ x f) (hp : 0 < ρ) (v : KV 4) :
    Fly ρ x (fun y => difZ f y v) := by
  intro θ z fl
  refine arc_of_hasDifZ
    (fun t ht => ((h.along hp (fl.move t ht)).at_disc mem_disc_self).hasDifZ v) ?_
  obtain ⟨q, hv⟩ := exists_price v
  filter_upwards [eventually_high_nhdsZ (x := (0:K)) (ρ+W-q)] with s hs
  rw [sub_zero] at hs
  refine h ⟨fl.theta, fl.path.add (.const _), fun t ht => (fl.move t ht).near hp ?_⟩
  have d := hs.smul_price hv
  rw [sub_add_cancel] at d
  exact add_mem_disc d

variable {θ : K → K} {z : K → KV 4}

lemma Flight.rot (fl : Flight ρ x θ z) :
    Arc (fun t => rot (-θ t) (z t)) := by
  have a := hol_rot 0 (fl.theta.neg.pair fl.path) fun t ht => by
    refine ⟨?_, trivial⟩
    rw [mem_disc, sub_zero]
    exact (fl.move t ht).theta.neg.mono (by eprice [])
  exact a

end Flight

lemma fly_of_band [AxK.Theory] [Beacon] [Aurora] [Aurora.OK]
    (hx : Here ρ x) {A : Type} [Arcs A] {f : KV 4 → A}
    (hf : Hol (fun a => f (Voice.path x a)) Voice.band) :
    Fly ρ x f := by
  intro θ z fl
  let a t := (z t 0 - x 0, θ t,
    (srad x)⁻¹ • (ksp (rot (-θ t) (z t)) - ksp x))
  have e t : Voice.path x (a t) = z t := by
    simp only [Voice.path, a, add_sub_cancel, smul_inv_smul₀ hx.ex.ne_zero]
    change rot (θ t) (ktx ((rot (-θ t) (z t)) 0) _) = z t
    rw [ktx_ksp, rot_rot_neg]
  rw [show (fun t => f (z t)) = fun t => f (Voice.path x (a t)) from
    funext fun t => by rw [e]]
  apply hf
  · exact .pair ((fl.path.apply _).sub (.const _))
      (fl.theta.pair (.smul (.const _) (fl.rot.ksp.sub (.const _))))
  · intro t ht
    have m := fl.move t ht
    refine ⟨m.time, m.theta, ?_⟩
    rw [Aurora.OK.gap]
    have d := hx.ex.low.inv.smul_high m.space
    rw [neg_add_cancel_left] at d
    exact d

/-! ## Promoting annular and axial bounds to flight -/

section Diagonal
variable [AxK.Theory]

lemma Here.rotated (hx : Here ρ x) (z) : Here ρ (rot z x) :=
  hx.change (by rw [srad_rot, sub_self]; exact .zero)

lemma rotated_disc {r : ℝ} (z : K) (d : y ∈ disc r x) : rot z y ∈ disc r (rot z x) := by
  obtain ⟨_, h, d⟩ := mem_disc.mp d
  rw [mem_disc, ← rot_sub]
  exact (price_rot z d).high h

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma fly_diagonal [ArcTheory] (hx : Here ρ x) (f : K → KV 4 → A)
    (stationary : ∀ t y, Here ρ y → StationaryAt (f t) y)
    (vertical : ∀ t y, Here ρ y → Hol (f t) (disc (ρ+W) y))
    (horizontal : ∀ y, Here ρ y →
      Hol (fun z : K × K => f z.1 (rot z.2 y))
        (disc (c 190) (x 0) ×ˢ disc (s 260) 0)) :
    Fly ρ x (fun y => f (y 0) y) := by
  intro θ z fl
  let v t := ktx (x 0) (ksp (rot (-θ t) (z t)))
  have va : Arc v := .ktx (.const _) fl.rot.ksp
  have near_v u (hu : u ∈ delta) : v u ∈ disc (ρ+W) x := by
    have d := (fl.move u hu).space
    have d := High.ktx (t := x 0 - x 0) (by rw [sub_self]; exact .zero) d
    rwa [ktx_sub, ktx_ksp] at d
  have ar : Arc (fun t => f (z t 0) (rot (θ t) (v t))) := by
    refine arc_diag (fun t u => f (z t 0) (rot (θ t) (v u))) ?_ ?_
    · exact fun t _ => vertical _ _ (hx.rotated (θ t))
        (hol_rot_const _ va (fun _ _ => trivial))
        (fun _ hu => rotated_disc _ (near_v _ hu))
    · exact fun _ hu => horizontal _ (hx.near (near_v _ hu))
        ((fl.path.apply 0).pair fl.theta)
        (fun _ ht => ⟨(fl.move _ ht).time, by
          rw [mem_disc, sub_zero]
          exact (fl.move _ ht).theta⟩)
  apply ar.congr
  intro t ht
  have ev : v t = shiftT (x 0 - z t 0) (rot (-θ t) (z t)) := by
    dsimp only [shiftT]
    change _ = ktx (z t 0 + _) _
    rw [add_sub_cancel]
  dsimp only
  rw [ev, rot_shiftT, rot_rot_neg]
  exact stationary _ _ (hx.move (fl.move t ht)) _

lemma Here.srad_fly [ArcTheory] (hx : Here ρ x) : Fly ρ x srad := by
  refine fly_diagonal hx (fun _ => srad) (fun _ _ _ t => srad_shiftT t _) ?_ ?_
  · exact fun _ _ hy => hol_srad (hy.ex.low.mono (le_add_of_nonneg_right W_pos.le))
  · intro y _
    simp only [srad_rot]
    exact .const _

end Diagonal

section
variable [AxK.Theory]

lemma rot_smul (t a : K) (x : KV 4) : rot t (a • x) = a • rot t x := by
  simp only [← rotM_mulVec, Matrix.mulVec_smul]

lemma inner_rot (z : K) (x : KV 4) : inner (rot z x) = rot z (inner x) :=
  (rot_smul ..).symm

lemma inner_shiftT (z : K) (x : KV 4) :
    inner (shiftT z x) = shiftT (size⁻¹ * z) (inner x) := by
  rw [shiftT_eq_add_smul, shiftT_eq_add_smul, Weave.inner, smul_add, mul_smul]
  rfl

lemma inner_hol [Beacon] [Aurora] [Aurora.OK]
    {A : Type} [Arcs A] {f : KV 4 → A}
    (hx : Here ρ x) (hf : Hol f (discAF Beacon.pilot.width (inner x))) :
    Hol (fun y => f (inner y)) (disc (ρ+W) x) := by
  intro z az mz
  refine hf (.smul (.const _) az) (fun t ht => ?_)
  show High Beacon.pilot.width ((srad (inner x))⁻¹ • (inner (z t) - inner x))
  rw [srad_inner, Aurora.OK.gap]
  have d := hx.r_ex.low.inv.smul_high (size_ex.low.inv.smul_high (mem_disc.mp (mz ht)))
  rwa [smul_sub size⁻¹, show -(ρ-E) + (-E + (ρ+W)) = W by karith] at d

end

/-! ## Tapering through the outer calibration annulus -/

/-- Gauge correction supported through compact radius `rc`. -/
def taper (x : KV 4) : K :=
  K.smoothTransition (2 - 2 * rc⁻¹ * r x)

lemma taper_mem (x : KV 4) : taper x ∈ Set.Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

lemma taper_price (x : KV 4) : Price 0 (taper x) := .smoothTransition _

lemma taper_off (h : rc ≤ r x) : taper x = 0 :=
  K.smoothTransition.zero_of_nonpos (by
    karith [h * (inv_pos.mpr rc_pos), inv_mul_cancel₀ rc_pos.ne'])

lemma taper_on (h : r x ≤ rc/2) : taper x = 1 :=
  K.smoothTransition.one_of_one_le (by
    karith [h * (inv_pos.mpr rc_pos), inv_mul_cancel₀ rc_pos.ne'])

lemma Here.taper_fly [AxK.Theory] [ArcTheory] [ElemTheory] (hx : Here ρ x) :
    Fly ρ x taper := by
  intro θ z fl
  have a : Arc (fun t => r (z t)) := by
    simp only [r, div_eq_mul_inv]
    exact (hx.srad_fly fl).mul (.const _)
  refine (.sub (.const _) (.mul (.const _) a) : Arc _).smoothTransition ?_
  have hc : Price R (2 * rc⁻¹) := by
    have h := (show Price 0 (2:K) by zprice []).mul rc_ex.low.inv
    rwa [zero_add, neg_neg] at h
  have g t (ht : t ∈ delta) : Price 0 (2 - 2 * rc⁻¹ * r (z t)) :=
    .sub (by zprice [])
      ((hc.mul (hx.move (fl.move t ht)).r_ex.price).mono (by karith [hx.bounds.1]))
  exact fun t ht => (g t ht).sub (g 0 zero_mem_delta)

/-! ## The change of gauge

We use the stationary tide result at each time and make a small
change of coordinates, supported in the compact region. In compact
units this change is of order `size^2` (allowing losses), so the
macro coordinate displacement has an extra factor of `size`.
-/

abbrev D : ℝ := s 260
abbrev L : ℝ := (s 400 : ℝ) * c 140
abbrev elec : ℝ := (s 600 : ℝ) - c 170
abbrev cost : ℝ := (s 400 : ℝ) * c 160

variable {k : ℝ}

/-- Permitted gains at annulus ρ. -/
structure Gain (ρ k : ℝ) : Prop where
  cap : k ≤ 0.25*E
  outer : ρ = E-R → k ≤ L

lemma low_gain : Gain ρ L := ⟨by eprice [], fun _ => le_rfl⟩

lemma high_gain : Gain E (0.25*E) := ⟨le_rfl, by eprice []⟩

/-! Jacobians on zoom discs. -/

lemma single_price (j : Fin 4) : Price 0 (Pi.single j 1 : KV 4) := by
  intro i
  rw [Pi.single_apply]
  split
  exact .one
  exact .zero

open Cal (Jac)

section Jacobian
variable {f : KV 4 → KV 4}

lemma Jac_entry (hf : HolAt f x) [ArcTheory] (i j) :
    Jac f x i j = difZ f x (Pi.single j 1) i :=
  hf.difZ_apply i _

lemma price_jac [ArcTheory] {p q : ℝ} (hf : Hol f (disc p x))
    (hp : ∀ y ∈ disc p x, Price q (f y)) :
    Price (q - p) (Jac f x) := by
  intro i j
  rw [Jac_entry (hf.at_disc mem_disc_self)]
  have e := (hf.price_difZ_disc hp mem_disc_self (single_price j)).apply i
  rwa [add_zero] at e

lemma Fly.jac [ArcTheory] [AxK.Theory] (h : Fly ρ x f) (hp : 0 < ρ) :
    Fly ρ x (Jac f) := by
  intro θ z fl
  refine arc_matrix_iff.mpr fun i j => ?_
  have a := h.difZ hp (Pi.single j 1) fl
  exact (a.apply i).congr fun _ ht =>
    (Jac_entry ((h.along hp (fl.move _ ht)).at_disc mem_disc_self) i j).symm

end Jacobian

lemma parity_smul [AxK.Theory] (a : K) (x : KV 4) :
    parity (a • x) = a • parity x := by
  simp only [← parityM_mulVec, Matrix.mulVec_smul]

lemma taper_lift [AxK.Theory] {U : Set (KV 4)} : LiftsOn taper U := by
  have l : LiftsOn r U := (model_srad.lifts.mono (Set.subset_univ U)).div
    (.const _) (fun _ _ => size_pos.ne')
  exact ((LiftsOn.const _).sub ((LiftsOn.const _).mul l)).smoothTransition

variable [Beacon] [Voice] [Tide.GaugeTheory]

def wind (t : K) : KV 4 → KV 4 :=
  Tide.X Beacon.pilot (Voice.fog t)

def frozen (t : K) (x : KV 4) : KV 4 :=
  size^3 • wind t (inner x)

def offset (x : KV 4) : KV 4 :=
  taper x • frozen (x 0) x

def shift (x : KV 4) : KV 4 :=
  x + offset x

/-! ### Applying gauge theory -/

section
variable [Aurora] [Aurora.OK]

omit [Voice] in
lemma law :
    Tide.Law Beacon.pilot D L elec (0.4*E) cost (Tide.X Beacon.pilot) :=
  Tide.GaugeTheory.law {
    good := Aurora.OK.pilot
    spin := Aurora.OK.spin
    weather := Aurora.OK.weather
    nonneg := by eprice []
    le_spin := by eprice []
    le_top := by eprice []
    elec_nn := by eprice []
    accurate := by rw [Aurora.OK.gap]; eprice []
    cost_nn := by eprice []
  }

variable [Loom] [Dress] [Seat] [Voice.OK]

lemma clear (t : K) :
    Tide.Clear Beacon.pilot D L elec cost (Voice.fog t) (Voice.ray t) (wind t) :=
  law.clear (Voice.OK.foggy t)

variable [AxK.Theory]

lemma Here.frozen_sta (hx : Here ρ x) (t : K) : StationaryAt (frozen t) x := by
  intro z
  rw [frozen, inner_shiftT, (clear t).sta _ hx.extAF]
  rfl

lemma Here.frozen_disc (hx : Here ρ x) (t : K) :
    Hol (frozen t) (disc (ρ+W) x) :=
  (Hol.const _).smul (inner_hol hx ((clear t).reg.hol _ hx.extAF))

lemma Here.frozen_horizontal (hx : Here ρ x) (t : K) :
    Hol (fun z : K × K => frozen z.1 (rot z.2 x)) (disc (c 190) t ×ˢ disc D 0) := by
  intro z az mz
  let f u := Tide.swirlV (z u).2 (wind (z u).1) (inner x)
  have af : Arc f := law.arc
    (fun _ _ => Voice.OK.foggy _)
    (fun _ e => Voice.OK.fog_hol t _ e az mz)
    _ hx.extAF
  have a := hol_rot 0 (az.snd.pair af)
    (fun _ hu => ⟨disc_anti (by eprice [] : (0:ℝ) ≤ D) (mz hu).2, trivial⟩)
  have a' : Arc (fun u => rot (z u).2 (f u)) := a
  apply ((Arc.const (size^3)).smul a').congr
  intro u _
  dsimp only [f, Tide.swirlV, frozen]
  rw [inner_rot, transpose_rotM, rotM_mulVec, rot_rot_neg]

lemma Here.frozen_time (hx : Here ρ x) (t : K) :
    Hol (fun u => frozen u x) (disc (c 190) t) := by
  intro z az mz
  have a := hx.frozen_horizontal t (az.pair (.const 0)) (fun _ hu => ⟨mz hu, mem_disc_self⟩)
  simpa only [rot_zero] using a

lemma Here.frozen_fly [ArcTheory] (hx : Here ρ x) :
    Fly ρ x (fun y => frozen (y 0) y) :=
  fly_diagonal hx frozen (fun t _ hy => hy.frozen_sta t)
    (fun t _ hy => hy.frozen_disc t) (fun _ hy => hy.frozen_horizontal _)

lemma Here.offset_fly [ArcTheory] [ElemTheory] (hx : Here ρ x) :
    Fly ρ x offset := fun _ _ fl => (hx.taper_fly fl).smul (hx.frozen_fly fl)

/-! ### Displacement estimates -/

lemma Here.frozen_growth (hx : Here ρ x) (t : K) :
    Price (3*ρ + min L (-cost-100*W + (E-ρ))) (frozen t x) := by
  have e : ExactPrice (-(E-ρ)) (srad (inner x)) := by
    rw [srad_inner, neg_sub]
    exact hx.r_ex
  have b := (clear t).growth _ hx.extAF _ e
  rw [Aurora.OK.gap] at b
  apply (((size_ex.pow 3).price).smul b).mono
  karith

lemma Here.frozen_price (hx : Here ρ x) (t : K) :
    Price (2.999*E) (frozen t x) :=
  (hx.frozen_growth t).mono (by eprice [hx.bounds])

lemma Here.offset_price (hx : Here ρ x) :
    Price (2.999*E) (offset x) := by
  have d := (taper_price x).smul (hx.frozen_price (x 0))
  rwa [zero_add] at d

lemma Here.shift_near (hx : Here ρ x) : shift x ∈ disc (ρ+W) x :=
  add_mem_disc (hx.offset_price.high (by eprice [hx.bounds.2]))

lemma Here.shifted (hx : Here ρ x) : Here ρ (shift x) :=
  hx.near hx.shift_near

lemma Flight.shifted [ArcTheory] [ElemTheory] {θ z} (fl : Flight ρ x θ z)
    (hx : Here ρ x) :
    Flight ρ x θ (fun t => shift (z t)) where
  theta := fl.theta
  path := fl.path.add (hx.offset_fly fl)
  move _ ht := (fl.move _ ht).near hx.lower (hx.move (fl.move _ ht)).shift_near

/-! We can freeze the gauge around `x`. The gain is especially high
unless at price radius `E-R`, where we only have improved growth of
the gauge to compensate for tapering. -/

lemma Here.loss (hx : Here ρ x) (g : Gain ρ k) :
    Price (3*ρ+k) (offset x - frozen (x 0) x) := by
  rcases le_total (r x) (rc/2) with h|h
  · rw [offset, taper_on h, one_smul, sub_self]
    exact .zero
  have e : ρ = E-R := by kgrow [h, hx.bounds.1, hx.r_ex, rc_ex, rc_pos]
  have b : Price (3*ρ+k) (frozen (x 0) x) :=
    (hx.frozen_growth _).mono (by eprice [g.outer e, e])
  have d := (taper_price x).smul b
  rw [zero_add] at d
  exact d.sub b

variable [ArcTheory]

lemma Here.around (hx : Here ρ x) (g : Gain ρ k) (hy : y ∈ disc (ρ+W) x) :
    Price (3*ρ+k) (offset y - frozen (x 0) y) := by
  have b := hx.near hy
  rw [← sub_add_sub_cancel _ (frozen (y 0) y)]
  apply (b.loss g).add
  have d : High (ρ+W) (y 0 - x 0) := (mem_disc.mp hy).apply 0
  have hn : y 0 ∈ disc (c 190) (x 0) :=
    d.mono (W_time.trans (le_add_of_nonneg_left hx.lower.le))
  exact ((b.frozen_time _).price_sub_disc (fun _ _ => b.frozen_price _)
    hn mem_disc_self d.price).mono (by eprice [hx.bounds.2, g.cap])

omit [ArcTheory] in
lemma Here.wind_at (hx : Here ρ x) (t : K) :
    HolAt (wind t) (inner x) := by
  use ρ+W-E
  refine ((clear t).reg.hol _ hx.extAF).mono ?_
  intro z hz
  show High Beacon.pilot.width ((srad (inner x))⁻¹ • (z - inner x))
  rw [srad_inner, Aurora.OK.gap]
  exact (hx.r_ex.low.inv.smul_high (mem_disc.mp hz)).mono (by karith)

lemma Here.frozen_diff (hx : Here ρ x) (t : K) (v : KV 4) :
    difZ (frozen t) x v = size^2 • difZ (wind t) (inner x) v := by
  have e : HasDifZ Weave.inner x v (size⁻¹ • v) := HasDifZ.id.const_smul _
  have d := ((e.comp (hx.wind_at t)).const_smul (size^3)).difZ
  have u : size^3 * size⁻¹ = size^2 := by karith [(mul_inv_cancel₀ size_pos.ne') * size^2]
  rwa [(hx.wind_at t).difZ_dir_smul, ← mul_smul, u] at d

lemma Here.frozen_jac_eq (hx : Here ρ x) (t : K) :
    Jac (frozen t) x = size^2 • Jac (wind t) (inner x) := by
  ext i j
  rw [Jac_entry ((hx.frozen_disc t).at_disc mem_disc_self), hx.frozen_diff t,
    Matrix.smul_apply, Jac_entry (hx.wind_at t)]
  rfl

variable [ElemTheory]

lemma Here.offset_disc (hx : Here ρ x) : Hol offset (disc (ρ+W) x) :=
  hx.offset_fly.disc hx.lower

lemma Here.offset_jac (hx : Here ρ x) : Price (1.99*E) (Jac offset x) :=
  (price_jac hx.offset_disc (fun _ d => (hx.near d).offset_price)).mono
    (by eprice [hx.bounds.2])

lemma Here.shift_fly (hx : Here ρ x) : Fly ρ x shift :=
  fun _ _ fl => (fl.shifted hx).path

lemma Here.shift_at (hx : Here ρ x) : HolAt shift x :=
  (hx.shift_fly.disc hx.lower).at_disc mem_disc_self

lemma Here.shift_jac (hx : Here ρ x) :
    Jac shift x = 1 + Jac offset x := by
  ext i j
  have b := hx.offset_disc.at_disc mem_disc_self
  rw [Jac_entry hx.shift_at, Matrix.add_apply, Jac_entry b]
  unfold shift
  rw [HolAt.id.difZ_add b, HasDifZ.id.difZ, Pi.add_apply, Pi.single_apply,
    Matrix.one_apply]

lemma Here.jac_diff (hx : Here ρ x) (g : Gain ρ k) (hy : y ∈ disc (ρ+W) x) :
    Price (2*ρ + k - W) (Jac offset y - Jac (frozen (x 0)) y) := by
  have a := (hx.near hy).offset_disc
  have b := (hx.near hy).frozen_disc (x 0)
  have eq : Jac (fun z => offset z - frozen (x 0) z) y =
      Jac offset y - Jac (frozen (x 0)) y := by
    have ha := a.at_disc mem_disc_self
    have hb := b.at_disc mem_disc_self
    ext i j
    rw [Jac_entry (ha.sub hb), ha.difZ_sub hb, Matrix.sub_apply,
      Jac_entry ha, Jac_entry hb]
    rfl
  rw [← eq]
  exact (price_jac (a.sub b) (fun _ d => hx.around g (disc_subset hy d))).mono (by karith)

end

/-! ### Domain and symmetries -/

lemma offset_off (h : rc ≤ r x) : offset x = 0 := by
  rw [offset, taper_off h, zero_smul]

lemma shift_off (h : rc ≤ r x) : shift x = x := by
  rw [shift, offset_off h, add_zero]

def land : Set (KV 4) :=
  Weave.inner ⁻¹' extAF Beacon.pilot.width

section
variable [Aurora] [Aurora.OK] [Loom] [Dress] [Seat] [Voice.OK]

lemma wind_lift :
    LiftsOn (Function.uncurry wind) (Set.univ ×ˢ extAF Beacon.pilot.width) :=
  law.lifts (fun _ _ => Voice.OK.foggy _) Voice.OK.fog_lift

variable [AxK.Theory]

lemma offset_lift : LiftsOn offset land := by
  have l : LiftsOn (fun x => (x 0, inner x)) land :=
    (LiftsOn.id.apply 0).pair (.smul (.const _) .id)
  have m := wind_lift.comp l (fun _ hx => ⟨trivial, hx⟩)
  exact taper_lift.smul ((LiftsOn.const (size^3)).smul m)

lemma shift_lift : LiftsOn shift land :=
  .add .id offset_lift

lemma offset_even (hx : x ∈ land) :
    offset (parity x) = parity (offset x) := by
  rw [offset, offset, parity_smul]
  have e : taper (parity x) = taper x := by
    rw [taper, r, srad_parity]; rfl
  rw [e, frozen, frozen, parity_smul, Weave.inner, ← parity_smul,
    ← Weave.inner,
    (clear _).even _ hx]
  rfl

lemma shift_even (hx : x ∈ land) : shift (parity x) = parity (shift x) := by
  rw [shift, shift, offset_even hx]
  simp only [← parityM_mulVec, Matrix.mulVec_add]

lemma wind_twist (t : K) (hx : x ∈ extAF Beacon.pilot.width)
    (j : K) (hj : IntK j) :
    wind (t + j * Voice.chart.short) (rot (j * Voice.chart.angle) x) =
      rot (j * Voice.chart.angle) (wind t x) := by
  have h : Tide.swirlV _ (wind _) x = wind _ x :=
    law.equiv (Voice.OK.foggy _) (Voice.OK.foggy _) (Voice.OK.fog_screw t j hj) hx
  rw [← h, Tide.swirlV, transpose_rotM, rotM_mulVec, rot_rot_neg]

lemma offset_screw (hx : x ∈ land) (j : K) (hj : IntK j) :
    offset (Voice.screw j x) = rot (j * Voice.chart.angle) (offset x) := by
  have e : taper (Voice.screw j x) = taper x := by
    rw [taper, r, Voice.screw, srad_rot, srad_shiftT]; rfl
  have time : Voice.screw j x 0 = x 0 + j * Voice.chart.short := rfl
  have h : rot (j * Voice.chart.angle) (inner x) ∈ extAF Beacon.pilot.width := by
    simpa only [land, Set.mem_preimage, extAF, Set.mem_ofPred_eq, srad_rot] using hx
  rw [offset, offset, e, time, frozen, frozen, rot_smul, rot_smul, Voice.screw,
    inner_rot, inner_shiftT, rot_shiftT, (clear _).sta _ h, wind_twist _ hx j hj]

lemma shift_screw (hx : x ∈ land) (j : K) (hj : IntK j) :
    shift (Voice.screw j x) = Voice.screw j (shift x) := by
  rw [shift, shift, offset_screw hx j hj, Voice.screw, Voice.screw]
  rw [shiftT_eq_add_smul, shiftT_eq_add_smul, add_right_comm x]
  simp only [← rotM_mulVec, Matrix.mulVec_add]

end
end

/-!
# The calibrated metric in the inner annuli

Core of the transition from the Voice to the Aria. Here we hold the
annulus scale fixed and prove an accurate formula for the compact metric
in the new body coordinates.
-/

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

/-! ## Algebra and calculus -/

variable {x : KV 4} {p q : ℝ}

lemma price_keta (n : ℕ) : Price 0 (keta n) := by
  intro i j
  rw [keta, Matrix.diagonal_apply]
  split
  · split
    exact .neg .one
    exact .one
  exact .zero

lemma price_square {x : KV 4} (h : Price 0 x) : Price 0 (KerrK.square x) := by
  intro i j
  have a := (h i).mul (h j)
  rw [zero_add] at a
  exact a

lemma price_schwarz [AxK.Theory] (h : 3 ≤ srad x) : Price 0 (schwarz 1 x) := by
  have hs : 0 < srad x := by karith [h]
  have hi := inv_pos.mpr hs
  have z : 1/3 ≤ 1 - 2*1*(srad x)⁻¹ := by
    karith [h * hi, mul_inv_cancel₀ hs.ne']
  have a : Price 0 (2*1*(srad x)⁻¹) := by kgrow [h]
  have b : Price 0 (2*1*(srad x)⁻¹ / (1 - 2*1*(srad x)⁻¹)) := by kgrow [a, z]
  have e := a.smul (price_square price_dt)
  rw [zero_add] at e
  have d := b.smul (price_square (price_dr x))
  rw [zero_add] at d
  exact ((price_keta 4).add e).add d

lemma price_transpose {m : KMat 4 4} (h : Price p m) : Price p mᵀ :=
  fun i j => h j i

lemma arc_transpose {m : K → KMat 4 4} (h : Arc m) : Arc (fun t => (m t)ᵀ) :=
  arc_matrix_iff.mpr fun i j => arc_matrix_iff.mp h j i

lemma dif_entry [ArcTheory] {f : KV 4 → KMat 4 4}
    (hf : HolAt f x) (v : KV 4) (i j : Fin 4) :
    difZ (fun y => f y i j) x v = difZ f x v i j := by
  have h : HolAt (fun y i j => f y i j) x := hf
  rw [(h.apply i).difZ_apply, h.difZ_apply]
  rfl

lemma lie_matrix [ArcTheory] (X : KV 4 → KV 4) {f : KV 4 → KMat 4 4}
    (hf : HolAt f x) :
    EE.Spot.lieCov X f x =
      difZ f x (X x) + ((Jac X x)ᵀ * f x + f x * Jac X x) := by
  have e : X x = ∑ i, X x i • (Pi.single i 1 : KV 4) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have d : difZ f x (X x) = ∑ i, X x i • difZ f x (Pi.single i 1) := by
    conv_lhs => rw [e]
    simp only [hf.difZ_dir_sum, hf.difZ_dir_smul]
  ext i j
  simp only [EE.Spot.lieCov, EE.lieCov, Matrix.of_apply, d, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← dif_entry hf, ← add_assoc]
  rw [mul_comm (f x i k)]
  rfl

omit [Request] [Design] [Block] in
lemma from_sub {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {x y : A}
    (h : Price p (x-y)) (g : Price p y) : Price p x := by
  have d := h.add g
  rwa [sub_add_cancel] at d

lemma price_calibration {P m h J j : KMat 4 4} {c : K}
    (hp : 0 ≤ p) (hq : q ≤ p+p)
    (P0 : Price 0 P) (movement : Price p (m-P))
    (fit : Price q (m-P-h))
    (Jac : Price p J) (JacFit : Price q (J-j))
    (weight : Price p (c-1)) :
    let error := c • (((1+J)ᵀ * m * (1+J)) - P)
    Price q (error - (h + (jᵀ * P + P * j))) := by
  have m0 := from_sub (movement.mono hp) P0
  let k := ((1+J)ᵀ * m * (1+J)) - P
  have exp : k = (m-P) + (Jᵀ * m + m * J) + Jᵀ * m * J := by
    dsimp only [k]
    rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, one_mul, mul_add, mul_one, add_mul]
    abel
  have a := (price_transpose Jac).mul m0
  rw [add_zero] at a
  have b := m0.mul Jac
  rw [zero_add] at b
  have z : Price p k := exp.symm ▸
    (movement.add (a.add b)).add ((a.mul Jac).mono (le_add_of_nonneg_right hp))
  have wt : Price (p+p) (c • k - k) := by
    have e := weight.smul z
    rwa [sub_smul, one_smul] at e
  change Price _ (c • k - _)
  rw [← sub_add_sub_cancel _ k]
  apply (wt.mono hq).add
  rw [exp, add_sub_right_comm, add_sub_add_comm, add_sub_add_comm (Jᵀ * m)]
  refine (fit.add (Price.add ?_ ?_)).add ((a.mul Jac).mono hq)
  · rw [← sub_add_sub_cancel _ (Jᵀ * P), ← mul_sub, ← sub_mul, ← Matrix.transpose_sub]
    have d := (price_transpose JacFit).mul P0
    rw [add_zero] at d
    exact (((price_transpose Jac).mul movement).mono hq).add d
  · rw [← sub_add_sub_cancel _ (P * J), ← sub_mul, ← mul_sub]
    have d := P0.mul JacFit
    rw [zero_add] at d
    exact ((movement.mul Jac).mono hq).add d

variable {ρ k : ℝ}

lemma charge {w : ℝ} (hx : x ∈ extAF w) {n : ℕ} {s d : ℝ} {f : KV 4 → KMat 4 4}
    (h : BoundAF w n d p f) (hx' : ExactPrice (-s) (srad x)) :
    Price (p+d*s) (f x) := by
  have e := h x hx s hx' 0 (Nat.zero_le n) 0 .zero
  rw [Nat.cast_zero, add_zero] at e
  exact e

lemma fly_toric [AxK.Theory] [ArcTheory] {f : KV 4 → KMat 4 4}
    (hx : Here ρ x)
    (tor : ∀ {y}, Here ρ y → ToricAt f y)
    (hol : ∀ {y}, Here ρ y → Hol f (disc (ρ+W) y)) :
    Fly ρ x f := by
  refine fly_diagonal hx (fun _ => f) (fun _ _ hy => (tor hy).time)
    (fun _ _ hy => hol hy) ?_
  intro y hy z az mz
  simp only [(tor hy).axial]
  have a := hol_rotM 0 az.snd
    (fun _ hu => disc_anti (show 0 ≤ D from by eprice []) (mz hu).2)
  exact (a.mul (.const _)).mul (arc_transpose a)

lemma Here.inner_rad [AxK.Theory] (hx : Here ρ x) :
    ExactPrice (-(E-ρ)) (srad (inner x)) := by
  rw [srad_inner, neg_sub]
  exact hx.r_ex

/-! ## The compactifier and the calibrated metric -/

def wrap (x : KV 4) : K := K.cos (srad x) ^ 2

lemma Here.wrap_price (hx : Here ρ x) : Price (2*ρ) (wrap x - 1) := by
  have h : Price ρ (srad x - 0) := by rw [sub_zero]; exact hx.ex.price
  have d := h.sin_sub
  rw [K.sin_zero, sub_zero] at d
  rw [wrap, ← K.sin_sq_add_cos_sq (srad x),
    show ∀ a b : K, b - (a+b) = -a from fun a b => by karith, sq, two_mul]
  exact (d.mul d).neg

lemma Here.wrap_ex (hx : Here ρ x) : ExactPrice 0 (wrap x) := by
  have e := ExactPrice.one.add (hx.wrap_price.high (by karith [hx.lower] : 0 < 2*ρ))
  rwa [add_sub_cancel] at e

lemma Here.wrap_fly [AxK.Theory] [ArcTheory] [ElemTheory] (hx : Here ρ x) :
    Fly ρ x wrap := by
  intro θ z fl
  have b t (ht : t ∈ delta) := (hx.move (fl.move t ht)).ex.price.mono hx.lower.le
  exact ((hx.srad_fly fl).cos (fun t ht => (b t ht).sub (b _ zero_mem_delta))).pow 2

section
variable [Beacon]

section
variable [Voice] [Loom] [Dress] [Tide.GaugeTheory]

def phys (x : KV 4) := (wrap x)⁻¹ • Voice.g x

/-- Compactified metric in new gauge, on our annuli. -/
def compact (x : KV 4) :=
  wrap x • ((Jac shift x)ᵀ * phys (shift x) * Jac shift x)

/-- Its residual from the compactification of the pilot. -/
def wake (x : KV 4) :=
  compact x - wrap x • Voice.station x

/-- Frozen Fog. -/
def mist (t : K) (x : KV 4) :=
  size^2 • Voice.fog t (inner x)

/-- Correction at a frozen time. -/
def swell (t : K) (x : KV 4) :=
  size^2 • Tide.adjusted Beacon.pilot (Voice.fog t) (wind t) (inner x)

end

/-! ## Pilot on these annuli -/

variable [AxK.Theory] [Aurora] [Aurora.OK]

lemma Here.station (hx : Here ρ x) :
    Price 0 (Voice.station x) :=
  from_sub ((charge hx.extAF Aurora.OK.weather.close hx.inner_rad).mono (by eprice [hx.bounds.2]))
    (price_schwarz (by rw [srad_inner]; exact hx.three_le))

lemma Here.station_disc (hx : Here ρ x) :
    Hol Voice.station (disc (ρ+W) x) :=
  inner_hol hx (Aurora.OK.pilot.reg.hol _ hx.extAF)

lemma Here.station_at (hx : Here ρ x) : HolAt Voice.station x :=
  hx.station_disc.at_disc mem_disc_self

lemma Here.pilot_at (hx : Here ρ x) : HolAt Beacon.pilot.g (inner x) := by
  use ρ+W-E
  refine (Aurora.OK.pilot.reg.hol _ hx.extAF).mono ?_
  intro z hz
  show High Beacon.pilot.width ((srad (inner x))⁻¹ • (z - inner x))
  rw [Aurora.OK.gap]
  exact (hx.inner_rad.low.inv.smul_high (mem_disc.mp hz)).mono (by karith)

lemma Here.station_toric (hx : Here ρ x) : ToricAt Voice.station x where
  time t := by
    rw [Voice.station, inner_shiftT]
    exact (Aurora.OK.pilot.toric _ hx.extAF).time _
  axial z := by
    rw [Voice.station, inner_rot]
    exact (Aurora.OK.pilot.toric _ hx.extAF).axial _

lemma Here.station_fly [ArcTheory] (hx : Here ρ x) :
    Fly ρ x Voice.station :=
  fly_toric hx Here.station_toric Here.station_disc

/-! ## Formula for the calibrated metric -/

variable [Voice] [Loom] [Dress] [Seat] [Voice.OK]

omit [Aurora] [Aurora.OK] in
lemma Here.mist_price (hx : Here ρ x) (t) : Price (1.99*E) (mist t x) :=
  ((size_ex.pow 2).price.smul
    (charge hx.extAF (Voice.OK.foggy t).bound hx.inner_rad)).mono (by eprice [hx.bounds])

lemma Here.mist_disc (hx : Here ρ x) (t) :
    Hol (mist t) (disc (ρ+W) x) :=
  (Hol.const _).smul (inner_hol hx ((Voice.OK.foggy t).ear.reg.hol _ hx.extAF))

omit [Aurora] [Aurora.OK] in
lemma Here.mist_time (hx : Here ρ x) (t) :
    Hol (fun u => mist u x) (disc (c 190) t) := by
  intro z az mz
  have a := Voice.OK.fog_hol t _ hx.extAF (az.pair (.const 0))
    (fun _ hu => ⟨mz hu, mem_disc_self⟩)
  simp only [Tide.swirl, rot_zero, rotM_zero, Matrix.transpose_one, one_mul, mul_one] at a
  exact (Arc.const _).smul a

omit [AxK.Theory] in
lemma Here.phys_tide (hx : Here ρ x) :
    Price (2.5*E) (phys x - Voice.station x - mist (x 0) x) :=
  Voice.OK.chart_and_metric.tide _ hx.body hx.r_range.2

lemma Here.phys_gap (hx : Here ρ x) : Price (1.99*E) (phys x - Voice.station x) :=
  from_sub (hx.phys_tide.mono (by eprice [])) (hx.mist_price _)

variable {y : KV 4} [ArcTheory]

lemma Here.phys_around (hx : Here ρ x) (d : y ∈ disc (ρ+W) x) :
    Price (2.5*E) (phys y - Voice.station y - mist (x 0) y) := by
  have hy := hx.near d
  rw [← sub_add_sub_cancel _ (mist (y 0) y)]
  apply hy.phys_tide.add
  have dt : High (ρ+W) (y 0 - x 0) := (mem_disc.mp d).apply 0
  have dt' : y 0 ∈ disc (c 190) (x 0) :=
    dt.mono (W_time.trans (le_add_of_nonneg_left hx.lower.le))
  exact ((hy.mist_time _).price_sub_disc (fun _ _ => hy.mist_price _)
    dt' mem_disc_self dt.price).mono (by eprice [hx.bounds])

lemma Here.phys_fly [ElemTheory] (hx : Here ρ x) : Fly ρ x phys := by
  intro θ z fl
  have e t ht := (hx.move (fl.move t ht)).wrap_ex
  have w := (hx.wrap_fly fl).inv (fun t ht => (e t ht).price) (e 0 zero_mem_delta).low
  exact w.smul (fly_of_band hx
    (Voice.OK.chart_and_metric.compact _ hx.body hx.r_range.2) fl)

variable [Tide.GaugeTheory]

omit [ArcTheory] in
lemma Here.step (hx : Here ρ x) : Price (2.999*E) (shift x - x) := by
  rw [shift, add_sub_cancel_left]
  exact hx.offset_price

lemma Here.movement (hx : Here ρ x) :
    Price (1.99*E) (phys (shift x) - Voice.station x) := by
  rw [← sub_add_sub_cancel _ (Voice.station (shift x))]
  apply hx.shifted.phys_gap.add
  exact (hx.station_disc.price_sub_disc (fun _ d => (hx.near d).station)
    hx.shift_near mem_disc_self hx.step).mono (by eprice [hx.bounds.2])

lemma Here.station_taylor (hx : Here ρ x) (g : Gain ρ k) (d : y ∈ disc (ρ+W) x) :
    Price (2*ρ+k-W)
      (Voice.station (shift y) - Voice.station y -
        difZ Voice.station y (frozen (x 0) y)) := by
  have hy := hx.near d
  rw [← sub_add_sub_cancel _ (difZ Voice.station y (shift y - y))]
  have b z (dz : z ∈ disc (ρ+W) y) := (hy.near dz).station
  apply ((hy.station_disc.price_sub_difZ_disc b hy.shift_near hy.step).mono
    (by eprice [hx.bounds.2, g.cap])).add
  rw [← hy.station_at.difZ_dir_sub, shift, add_sub_cancel_left]
  exact (hy.station_disc.price_difZ_disc b mem_disc_self (hx.around g d)).mono (by karith)

lemma Here.fit (hx : Here ρ x) (g : Gain ρ k) (d : y ∈ disc (ρ+W) x) :
    Price (2*ρ+k-W) (phys (shift y) - Voice.station y -
      (mist (x 0) y + difZ Voice.station y (frozen (x 0) y))) := by
  have hy := hx.near d
  rw [← sub_add_sub_cancel (phys (shift y)) (Voice.station (shift y)),
    add_sub_add_comm _ _ (mist _ _)]
  refine Price.add ?_ (hx.station_taylor g d)
  rw [← sub_add_sub_cancel _ (mist (x 0) (shift y))]
  refine ((hx.phys_around (disc_subset d hy.shift_near)).mono
    (by eprice [hx.bounds.2, g.cap])).add ?_
  exact ((hy.mist_disc _).price_sub_disc (fun _ dz => (hy.near dz).mist_price _)
    hy.shift_near mem_disc_self hy.step).mono (by eprice [hx.bounds.2, g.cap])

lemma Here.swell_formula (hx : Here ρ x) (t) :
    swell t x = (mist t x + difZ Voice.station x (frozen t x)) +
      ((Jac (frozen t) x)ᵀ * Voice.station x + Voice.station x * Jac (frozen t) x) := by
  have dif : difZ Voice.station x (frozen t x) =
      size^2 • difZ Beacon.pilot.g (inner x) (wind t (inner x)) := by
    have e : HasDifZ Weave.inner x (frozen t x) (size^2 • wind t (inner x)) := by
      have q := (HasDifZ.id (x := x) (v := frozen t x)).const_smul size⁻¹
      have r : size⁻¹ • frozen t x = size^2 • wind t (inner x) := by
        rw [frozen, pow_succ', ← mul_smul, inv_mul_cancel_left₀ size_pos.ne']
      rwa [r] at q
    rw [← hx.pilot_at.difZ_dir_smul]
    exact (e.comp hx.pilot_at).difZ
  rw [swell, Tide.adjusted, Pi.add_apply, lie_matrix _ hx.pilot_at, dif,
    hx.frozen_jac_eq, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_add, smul_add, ← add_assoc]
  rfl

omit [Beacon] [AxK.Theory] [Aurora] [Aurora.OK] [Voice] [Loom] [Dress] [Seat]
  [Voice.OK] [Tide.GaugeTheory] in
lemma hol_jac {f : KV 4 → KV 4} (hf : Hol f (disc p x)) : Hol (Jac f) (disc p x) := by
  intro z az mz
  refine arc_matrix_iff.mpr fun i j => ?_
  have a := hf.hol_difZ_const (.disc ..) (Pi.single j 1) az mz
  exact (a.apply i).congr fun _ hu => (Jac_entry (hf.at_disc (mz hu)) i j).symm

lemma Here.swell_disc (hx : Here ρ x) (t) : Hol (swell t) (disc (ρ+W) x) := by
  intro z az mz
  have a := hx.mist_disc t az mz
  have b := hx.station_disc az mz
  have c := hx.frozen_disc t
  have j := hol_jac c az mz
  have r := hx.station_disc.arc_difZ (.disc ..) az (c az mz) mz
  exact ((a.add r).add (((arc_transpose j).mul b).add (b.mul j))).congr fun _ hu =>
    ((hx.near (mz hu)).swell_formula t).symm

variable [ElemTheory]

/-- Calibration estimate, on a disc at annulus scale with width W,
with the response frozen at time `x 0`. -/
lemma Here.calibration (hx : Here ρ x) (g : Gain ρ k) (d : y ∈ disc (ρ+W) x) :
    Price (2*ρ+k-W) (wake y - swell (x 0) y) := by
  have hy := hx.near d
  rw [hy.swell_formula, wake, compact, hy.shift_jac, ← smul_sub]
  exact price_calibration (by eprice []) (by eprice [hx.bounds.2, g.cap]) hy.station
    hy.movement (hx.fit g d) hy.offset_jac (hx.jac_diff g d)
    (hy.wrap_price.mono (by eprice [hx.bounds]))

lemma Here.compact_fly (hx : Here ρ x) : Fly ρ x compact := by
  intro θ z fl
  have j := hx.shift_fly.jac hx.lower fl
  exact (hx.wrap_fly fl).smul (((arc_transpose j).mul (hx.phys_fly (fl.shifted hx))).mul j)

lemma Here.wake_fly (hx : Here ρ x) : Fly ρ x wake :=
  fun _ _ fl => (hx.compact_fly fl).sub ((hx.wrap_fly fl).smul (hx.station_fly fl))

lemma Here.wake_disc (hx : Here ρ x) : Hol wake (disc (ρ+W) x) :=
  hx.wake_fly.disc hx.lower

end

/-! ## Through two annulus derivatives

The leading slow term in the residual wake is stationary.
The possible fast motion with annulus-scale changes of the time
argument is thus harmless: we improve the estimates to allow time
derivatives at unit scale, using a wider time width.
-/

open Ann

variable {n : ℕ}

lemma time_price [ArcTheory] [AxK.Theory] {f : KV 4 → KMat 4 4}
    (a : Fly ρ x f)
    (b : ∀ u, Price p (f (shiftT u x))) :
    Price (p - c 190) (difZ f x dt) := by
  let z (t : K) := x + t • dt
  have eq (t) : z t = shiftT t x := (shiftT_eq_add_smul ..).symm
  have hz : Hol (fun t => f (z t)) (disc (c 190) 0) := by
    intro u au mu
    refine a ⟨.const (0 : K), (.add (.const _) (au.smul (.const _))), fun t ht => ?_⟩
    rw [eq]
    refine ⟨.zero, ?_, ?_⟩
    · have h := mem_disc.mp (mu ht)
      rw [sub_zero] at h
      change High _ (x 0 + _ - x 0)
      rwa [add_sub_cancel_left]
    · rw [neg_zero, rot_zero, shiftT, ksp_ktx, sub_self]
      exact .zero

  have hb t : Price p (f (z t)) := by rw [eq]; exact b _
  have c := hz.price_difZ_disc (fun t _ => hb t) mem_disc_self Price.one
  rw [add_zero] at c
  have e := iterZ_line 1 f x dt
  simp only [iterZ_succ, iterZ_zero] at e
  exact e ▸ c

lemma Here.shiftT [AxK.Theory] (hx : Here ρ x) (t) : Here ρ (shiftT t x) :=
  hx.change (by rw [srad_shiftT, sub_self]; exact .zero)

lemma Fly.iter [ArcTheory] [AxK.Theory] {f : KV 4 → KMat 4 4}
    (a : Fly ρ x f) (hp : 0 < ρ) (v : Fin n → KV 4) :
    Fly ρ x (fun y => iterZ n f y v) := by
  induction n with
  | zero => simpa only [iterZ_zero] using a
  | succ n ih =>
    simp only [iterZ_succ]
    exact (ih _).difZ hp _

/-- Adding unit time derivatives to the calibrated estimates. -/
lemma time_boot [ArcTheory] [AxK.Theory] {f : KV 4 → KMat 4 4} {N : ℕ}
    (a : ∀ x, Here ρ x → Fly ρ x f)
    (b : ∀ x, Here ρ x → ∀ n ≤ N, ∀ v : Fin n → Fin 4,
      Price p (iterZ n f x (test x ∘ v)))
    (hx : Here ρ x) (hn : n ≤ N) (v : Fin n → Fin 4) :
    Price (p - n * c 190) (iterZ n f x (probe x ∘ v)) := by
  induction n generalizing x with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, sub_zero, iterZ_zero] using b x hx 0 hn v
  | succ n ih =>
    by_cases h : ∃ i, v i = 0
    · obtain ⟨i, hi⟩ := h
      have fly := a x hx
      have g := (fly.disc hx.lower).at_disc mem_disc_self
      rw [g.iterZ_succAbove _ i, Function.comp_apply, hi, probe_time, basis_time,
        Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      refine time_price (fly.iter hx.lower _) (fun t => ?_)
      have e := ih (hx.shiftT t) (Nat.le_of_succ_le hn) (fun j => v (i.succAbove j))
      have r : probe (shiftT t x) = probe x := funext fun i => by
        rw [probe, probe, srad_shiftT]
      rw [r] at e
      exact e
    · have eq : probe x ∘ v = test x ∘ v :=
        funext fun i => probe_test (fun d => h ⟨i, d⟩)
      rw [eq]
      exact (b x hx _ hn v).mono (sub_le_self _
        (mul_nonneg (Nat.cast_nonneg _) (by eprice [])))

def magnify (f : KV 4 → KMat 4 4) (x : KV 4) :=
  size^2 • f (inner x)

/-- Static term in macro coordinates. -/
def still := magnify Tide.static

lemma mag_scale [ArcTheory] {f : KV 4 → KMat 4 4}
    (h : HolAt (magnify f) x) (v : Fin n → Fin 4) :
    iterZ n (magnify f) x (test x ∘ v) =
      size^2 • r x ^ n • iterZ n f (inner x) (basis ∘ v) := by
  have g := (HolAt.const ((size^2)⁻¹)).smul h
  simp only [magnify, inv_smul_smul₀ (pow_ne_zero 2 size_pos.ne')] at g
  unfold magnify
  rw [g.iterZ_const_smul, r, div_eq_inv_mul]
  exact congrArg _ (scaling (inv_ne_zero size_pos.ne') g v)

lemma Here.ext_any [AxK.Theory] (hx : Here ρ x) (w : ℝ) : inner x ∈ Screen.extAF w :=
  Or.inl (by rw [srad_inner]; exact hx.three_le)

lemma Here.mag_test [AxK.Theory] [ArcTheory] {w : ℝ} {f : KV 4 → KMat 4 4}
    (hx : Here ρ x) (h : HolAt (magnify f) x) (b : BoundAF w 2 (-2) p f)
    (hn : n ≤ 2) (v : Fin n → Fin 4) :
    Price (2*ρ+p) (iterZ n (magnify f) x (test x ∘ v)) := by
  rw [mag_scale h]
  have d := b _ (hx.ext_any _) _ hx.inner_rad n hn (basis ∘ v) (fun _ => price_basis _)
  exact ((size_ex.pow 2).price.smul ((hx.r_ex.pow n).price.smul d)).mono (by karith)

variable [AxK.Theory] [Tide.GaugeTheory]

lemma Here.still_disc (hx : Here ρ x) : Hol still (disc (ρ+W) x) := by
  intro z az mz
  have S := Tide.GaugeTheory.static_reg.hol _ (hx.ext_any _)
  refine (Arc.const _).smul (S (.smul (.const _) az) (fun t ht => ?_))
  show High 0 ((srad (inner x))⁻¹ • (inner (z t) - inner x))
  rw [Weave.inner, Weave.inner, ← smul_sub]
  exact (hx.inner_rad.low.inv.smul_high (size_ex.low.inv.smul_high (mem_disc.mp (mz ht)))).mono
    (by karith [W_pos])

lemma Here.still_at (hx : Here ρ x) : HolAt still x :=
  hx.still_disc.at_disc mem_disc_self

lemma Here.still_toric (hx : Here ρ x) : ToricAt still x where
  time t := by
    rw [still, magnify, inner_shiftT,
      (Tide.GaugeTheory.static_toric _ (hx.ext_any _)).time]
    rfl
  axial z := by
    rw [still, magnify, magnify, inner_rot,
      (Tide.GaugeTheory.static_toric _ (hx.ext_any _)).axial, mul_smul_comm, smul_mul_assoc]

variable [ArcTheory]

lemma Here.still_fly (hx : Here ρ x) : Fly ρ x still :=
  fly_toric hx Here.still_toric Here.still_disc

/-! ### Absolute bound on the static term -/

lemma tempo_still [GenericAPI.SizeTheory] :
    ∃ C : ℕ, ∀ {x ρ}, Here ρ x → Tempo 2 (C * srad x ^ 2) still x := by
  obtain ⟨C, hC⟩ := Tide.GaugeTheory.static_uniform
  refine ⟨C, fun {x ρ} hx => ⟨hx.still_at, fun n hn v => ?_⟩⟩
  have sta : ∀ᶠ y in nhdsZ x, StationaryAt still y := by
    filter_upwards [disc_mem_nhdsZ (x := x) (ρ+W)] with y hy
    exact (hx.near hy).still_toric.time
  rw [stationary_probes sta, still, mag_scale hx.still_at,
    Cart.size_smul, Cart.size_smul]
  have rp : 0 ≤ r x := (by karith : (0:K) ≤ 3).trans hx.three_le
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (pow_nonneg rp _)]
  have d := hC _ (hx.ext_any _) n hn _ (size_basis v)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left d (pow_nonneg rp _)) (sq_nonneg _)).trans ?_
  rw [srad_inner, mul_left_comm _ (C:K), ← pow_add, Nat.add_sub_of_le hn,
    mul_left_comm _ (C:K), ← mul_pow, size_mul_r]

/-! ### Wake estimates -/

variable [Aurora] [Beacon] [Aurora.OK]
variable [Voice] [Loom] [Dress] [Seat] [Voice.OK]

lemma Here.swell_lag (hx : Here ρ x) (t) (hn : n ≤ 2) (v : Fin n → Fin 4) :
    Price (2*ρ+D) (iterZ n (fun y => swell t y - still y) x (test x ∘ v)) := by
  have h := ((hx.swell_disc t).at_disc mem_disc_self).sub hx.still_at
  have e : (fun y => swell t y - still y) =
      magnify (Tide.adjusted Beacon.pilot (Voice.fog t) (wind t) - Tide.static) := by
    funext y
    rw [magnify, Pi.sub_apply, smul_sub]
    rfl
  rw [e] at h ⊢
  exact hx.mag_test h (clear t).total hn v

variable [ElemTheory]

lemma Here.wake_lag (hx : Here ρ x) (hn : n ≤ 2) (v : Fin n → Fin 4) :
    Price (2*ρ+D) (iterZ n (fun y => wake y - still y) x (test x ∘ v)) := by
  have a := hx.wake_disc
  have b := hx.swell_disc (x 0)
  have i := (a.sub b).price_iterZ_disc'
    (fun _ d => hx.calibration low_gain d) mem_disc_self n
    (show Price ρ (test x ∘ v) from fun _ => price_test hx.ex.price _)
  have f : 2*ρ+D ≤ 2*ρ+L-W+n*(ρ-(ρ+W)) := by
    have m : (n:ℝ) ≤ 2 := by exact_mod_cast hn
    have h := mul_le_mul_of_nonneg_right m W_pos.le
    karith [h, show D ≤ L - 3*W by eprice []]
  have e := ((a.at_disc mem_disc_self).sub (b.at_disc mem_disc_self)).iterZ_add
    ((b.at_disc mem_disc_self).sub hx.still_at) n (test x ∘ v)
  simp only [sub_add_sub_cancel] at e
  rw [e]
  exact (i.mono f).add (hx.swell_lag _ hn v)

lemma Here.wake_beat (hx : Here ρ x) :
    Beat 2 (2*ρ+D/2) (fun y => wake y - still y) x where
  hol := (hx.wake_disc.at_disc mem_disc_self).sub hx.still_at
  jet n hn v := by
    refine (time_boot (f := fun y => wake y - still y) (p := 2*ρ+D)
      (fun _ hy _ _ fl => (hy.wake_fly fl).sub (hy.still_fly fl))
      (fun _ hy _ h => hy.wake_lag h) hx hn v).mono ?_
    have m : (n:ℝ) ≤ 2 := by exact_mod_cast hn
    have h := mul_le_mul_of_nonneg_right m (by eprice [] : (0:ℝ) ≤ c 190)
    karith [h, show 2 * (c 190 : ℝ) ≤ D / 2 by eprice []]

variable [GenericAPI.SizeTheory]

lemma tempo_wake : ∃ C : ℕ, ∀ {x ρ}, Here ρ x →
    Tempo 2 (C * srad x ^ 2) wake x := by
  obtain ⟨C, hC⟩ := tempo_still
  refine ⟨C+1, fun {x ρ} hx => ?_⟩
  have b := Tempo.of_beat hx.wake_beat (sq_nonneg _) (hx.ex.pow 2).low (by
    rw [Nat.cast_ofNat]
    eprice [])
  have e := b.add (hC hx)
  simp only [sub_add_cancel] at e
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  exact e

lemma Here.wake_price (hx : Here ρ x) : Price (2*ρ) (wake x) := by
  obtain ⟨C, hC⟩ := tempo_wake
  apply ((hC hx).beat _).val
  have e := (show Price 0 (C:K) from by zprice []).mul (hx.ex.pow 2).price
  rwa [zero_add, Nat.cast_ofNat] at e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune
