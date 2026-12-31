module

import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune.Bosun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aria
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fold

/-!
# Tides in the photon band

AdS construction, continuation of calibration. We need a polar
metric in the photon band even through radii below the screen.
The time-dependent tide derived in the calibration ultimately
gives a signal even when sampled below the screen.

* `stripe`: tide in the original (uncontinued) zone
* the split, slopes, electric signal on photon tangents
* two-point continuation (see “Below the screen”)
* symmetries under chart maps (see “Transformations”)
* `bandSky`: the resulting metric in the band
* clocks; meeting the `Aria.Sound` interface
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

/-!
# Latitude split

Continuing the calibration. We identify the symmetry-breaking part
of the metric and its normal derivative on the photon band above
the seat.
-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

variable {p q : ℝ} {x y v : KV 4}

/-- Through one derivative. -/
structure First (p : ℝ) (f : KV 4 → KMat 4 4) (x : KV 4) : Prop where
  hol : HolAt f x
  price : Price p (f x)
  deriv (v : KV 4) (hv : Price 0 v) : Price p (difZ f x v)

namespace First
variable {f g : KV 4 → KMat 4 4}

lemma mono (h : First p f x) (r : q ≤ p) : First q f x :=
  ⟨h.hol, h.price.mono r, fun v hv => (h.deriv v hv).mono r⟩

variable [ArcTheory]

lemma cauchy (a : Hol f (disc p x)) (b : ∀ y ∈ disc p x, Price q (f y))
    (hp : 0 ≤ p) : First (q-p) f x :=
  ⟨a.at_disc mem_disc_self, (b _ mem_disc_self).mono (sub_le_self _ hp), fun v hv =>
    (a.price_difZ_disc b mem_disc_self hv).mono (by karith)⟩

lemma cauchy0 (a : Hol f (disc 0 x)) (b : ∀ y ∈ disc 0 x, Price q (f y)) :
    First q f x := (cauchy a b le_rfl).mono (by rw [sub_zero])

lemma add (h : First p f x) (k : First p g x) : First p (fun y => f y + g y) x :=
  ⟨h.hol.add k.hol, h.price.add k.price, fun v hv => by
    rw [h.hol.difZ_add k.hol]
    exact (h.deriv v hv).add (k.deriv v hv)⟩

lemma mul (h : First p f x) (k : First q g x) :
    First (p+q) (fun y => f y * g y) x :=
  ⟨h.hol.mul k.hol, h.price.mul k.price, fun v hv => by
    rw [h.hol.difZ_mul k.hol]
    exact ((h.deriv v hv).mul k.price).add (h.price.mul (k.deriv v hv))⟩

end First

/-! ## Polar pull -/

def polarize (f : KV 4 → KMat 4 4) (x : KV 4) : KMat 4 4 :=
  (polarJac x)ᵀ * f (polar x) * polarJac x

lemma price_second_near (hx : Price 0 (x 2)) (d : y ∈ disc 0 x) :
    Price 0 (y 2) :=
  from_sub ((mem_disc.mp d).price.apply 2) hx

lemma price_unit_vector {n : KV 3} (h : n ⬝ᵥ n = 1) : Price 0 n := by
  intro i
  have b := Finset.single_le_sum (f := fun j => n j * n j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  change n i * n i ≤ n ⬝ᵥ n at b
  rw [h] at b
  kgrow [b]

section Polar
variable [AxK.Theory]

lemma polar_sub_rough (hx : Price 0 (x 2)) (d : y ∈ disc 0 x) :
    Price 0 (polar y - polar x) := by
  have h (z : KV 4) (a : Price 0 (z 2)) :
      Price 0 (z 2 • unit (z 1) (z 3)) := by
    have e := a.smul (price_unit_vector (dot_unit (z 1) (z 3)))
    rwa [zero_add] at e
  rw [polar, polar, ← ktx_sub]
  exact .ktx ((mem_disc.mp d).price.apply 0) ((h _ (price_second_near hx d)).sub (h _ hx))

lemma polar_at (x : KV 4) : HolAt polar x :=
  (hol_polar x).at_disc mem_disc_self

variable [ArcTheory]

lemma polar_disc (hx : Price 0 (x 2)) (hp : 0 ≤ p) (d : y ∈ disc p x) :
    polar y ∈ disc p (polar x) := by
  obtain ⟨r, h, a⟩ := mem_disc.mp d
  have e := ((hol_polar x).sub (.const (polar x))).price_sub_disc
    (fun _ => polar_sub_rough hx) (disc_anti hp d) mem_disc_self a
  rw [sub_self, sub_zero, sub_zero, zero_add] at e
  exact e.high h

lemma price_polarJac (hx : Price 0 (x 2)) : Price 0 (polarJac x) := by
  rw [← jac_polar]
  intro i j
  rw [Jac_entry (polar_at x)]
  have e := ((hol_polar x).sub (.const (polar x))).price_difZ_disc
    (fun _ => polar_sub_rough hx) mem_disc_self (Ann.price_basis j)
  rw [(polar_at x).difZ_sub (.const _), difZ_const, sub_zero, sub_zero, zero_add] at e
  exact e.apply i

lemma First.polarize (hx : Price 0 (x 2)) {f} (h : First p f (polar x)) :
    First p (polarize f) x := by
  have pj y (d : y ∈ disc 0 x) := price_polarJac (price_second_near hx d)
  have j := First.cauchy0 (hol_polarJac x) pj
  have t := First.cauchy0 (hol_polarJac x).transposeZ (fun _ d => price_transpose (pj _ d))
  have z : First p (fun y => f (polar y)) x :=
    ⟨h.hol.comp (polar_at _), h.price, fun v hv => by
      rw [h.hol.difZ_comp (polar_at _), difZ_polar]
      exact h.deriv _ ((j.price.mulVec hv).mono (by rw [zero_add]))⟩
  exact ((t.mul z).mul j).mono (by karith)

end Polar

/-! ## From calibration to electric response -/

/-- Macro point at a compact point. -/
def macroAt (x : KV 4) : KV 4 := size • x

def SeatAbove (x : KV 4) : Prop :=
  Here E (macroAt x)

lemma macro_disc (d : y ∈ disc W x) : macroAt y ∈ disc (E+W) (macroAt x) := by
  rw [macroAt, macroAt, mem_disc, ← smul_sub]
  exact size_ex.price.smul_high d

section
variable [AxK.Theory]

omit [AxK.Theory] in
lemma inner_macro (x : KV 4) : inner (macroAt x) = x :=
  inv_smul_smul₀ size_pos.ne' _

lemma SeatAbove.radius (hx : SeatAbove x) : ExactPrice 0 (srad x) := by
  have h := Here.inner_rad hx
  rwa [sub_self, neg_zero, inner_macro] at h

lemma SeatAbove.ext (hx : SeatAbove x) (w : ℝ) : x ∈ extAF w := by
  have h := Here.ext_any hx w
  rwa [inner_macro] at h

lemma SeatAbove.near (hx : SeatAbove x) (d : y ∈ disc W x) : SeatAbove y :=
  Here.near hx (macro_disc d)

lemma SeatAbove.rotated (hx : SeatAbove x) (z : K) : SeatAbove (rot z x) := by
  rw [SeatAbove, macroAt, ← rot_smul]
  exact Here.rotated hx z

variable [Beacon] [Voice] [Loom] [Dress] [Tide.GaugeTheory]

/-- Compact tide in Cartesian coordinates. -/
def current (x : KV 4) :=
  (size^2)⁻¹ • (compact (macroAt x) - Voice.station (macroAt x))

def aft (x : KV 4) :=
  (size^2)⁻¹ • wake (macroAt x)

def swellAt (t : K) :=
  Tide.adjusted Beacon.pilot (Voice.fog t) (wind t)

omit [AxK.Theory] [Loom] [Dress] in
lemma swellAt_eq (t : K) (x : KV 4) :
    swellAt t x = (size^2)⁻¹ • swell t (macroAt x) := by
  rw [swell, inner_macro, inv_smul_smul₀ (pow_ne_zero _ size_pos.ne')]
  rfl

variable [Aurora] [Aurora.OK]

lemma SeatAbove.current_eq (hx : SeatAbove x) :
    Tide.minus current x = Tide.minus aft x := by
  dsimp only [Tide.minus, Pi.smul_apply, Pi.sub_apply, Tide.swirl,
    current, aft, wake]
  have r := rotM_add (-K.pi) K.pi
  rw [neg_add_cancel, rotM_zero, ← transpose_rotM] at r
  have st := Here.station_toric hx
  have wr z : wrap (rot K.pi z) = wrap z := by rw [wrap, srad_rot]; rfl
  rw [show macroAt (rot K.pi x) = rot K.pi (macroAt x) from (rot_smul ..).symm,
    wr, st.axial]
  have eq (a : K) (R g h S : KMat 4 4) (hr : 1 = Rᵀ * R) :
      a • (g-S) - (Rᵀ * (a • (h - R*S*Rᵀ)) * R) = a • (g - Rᵀ * h * R) := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_sub, sub_mul,
      ← mul_assoc Rᵀ (R * S), ← mul_assoc Rᵀ R, ← hr, one_mul,
      mul_assoc S, ← hr, mul_one, sub_sub_sub_cancel_right]
  rw [eq _ _ _ _ _ r, ← smul_mul_assoc, ← mul_smul_comm, eq _ _ _ _ _ r]

variable [Seat] [Voice.OK] [ArcTheory] [ElemTheory]

lemma SeatAbove.aft_lag (hx : SeatAbove x) (d : y ∈ disc W x) :
    Price (0.25*E-W) (aft y - swellAt (size * x 0) y) := by
  rw [aft, swellAt_eq, ← smul_sub]
  exact ((size_ex.pow 2).low.inv.smul (Here.calibration hx high_gain
    (macro_disc d))).mono (by karith)

lemma SeatAbove.minus_lag (hx : SeatAbove x) (d : y ∈ disc W x) :
    Price (0.25*E-W) (Tide.minus current y - Tide.minus (swellAt (size * x 0)) y) := by
  rw [(hx.near d).current_eq]
  dsimp only [Tide.minus, Pi.smul_apply, Pi.sub_apply, Tide.swirl]
  rw [← smul_sub, sub_sub_sub_comm, ← sub_mul, ← mul_sub]
  have r := price_rotM K.pi
  have b := ((price_transpose r).mul
    ((hx.rotated K.pi).aft_lag (rotated_disc _ d))).mul r
  rw [zero_add, add_zero] at b
  have e := (show Price 0 (2:K)⁻¹ from by zprice []).smul ((hx.aft_lag d).sub b)
  rwa [zero_add] at e

omit [ElemTheory] in
lemma SeatAbove.swellAt_disc (hx : SeatAbove x) (t) :
    Hol (swellAt t) (disc W x) := by
  intro z az mz
  simp only [swellAt_eq]
  exact (Arc.const _).smul (Here.swell_disc hx t (.smul (.const _) az)
    (fun _ h => macro_disc (mz h)))

lemma SeatAbove.current_disc (hx : SeatAbove x) : Hol current (disc W x) := by
  intro z az mz
  have f : Flight E (macroAt x) (fun _ => 0) (fun t => macroAt (z t)) :=
    ⟨.const _, .smul (.const _) az, fun _ h => Move.self.near E_pos (macro_disc (mz h))⟩
  exact (Arc.const _).smul ((Here.compact_fly hx f).sub (Here.station_fly hx f))

end

lemma hol_minus [AxK.Theory] {f : KV 4 → KMat 4 4} (a : Hol f (disc p x))
    (b : Hol f (disc p (rot K.pi x))) :
    Hol (Tide.minus f) (disc p x) := by
  intro z az mz
  have r := b (hol_rot_const K.pi az (fun _ _ => trivial))
    (fun _ h => rotated_disc _ (mz h))
  exact (Arc.const _).smul ((a az mz).sub (((Arc.const _).mul r).mul (.const _)))

lemma first_of_AF {f : KV 4 → KMat 4 4} {w} (a : HolAt f x)
    (b : BoundAF w 2 (-2) p f) (hx : x ∈ extAF w) (r : ExactPrice 0 (srad x)) :
    First p f x := by
  rw [← neg_zero] at r
  refine ⟨a, (charge hx b r).mono (by karith), fun v hv => ?_⟩
  have d := b x hx 0 r 1 (by decide) (fun _ => v) (fun _ => hv)
  rw [mul_zero, add_zero, iterZ_succ] at d
  exact d

abbrev front (A : KV 3) := polarize (Tide.elect A)

section
variable [AxK.Theory] [Tide.GaugeTheory]

omit [AxK.Theory] in
lemma elect_disc (hx : x ∈ extAF 0) (r : ExactPrice 0 (srad x)) (A) :
    Hol (Tide.elect A) (disc 0 x) :=
  ((Tide.GaugeTheory.elect_reg A).hol x hx).mono fun _ d =>
    (r.low.inv.smul_high (mem_disc.mp d)).mono (by karith)

variable [ArcTheory]

section
variable [Beacon] [Voice] [Loom] [Dress] [Seat]
variable [Aurora] [Aurora.OK] [Voice.OK] [ElemTheory]

/-- Extracting the electric response in a compact chart. -/
lemma SeatAbove.extract (hx : SeatAbove x) :
    First Aria.quiet
      (fun y => Tide.minus current y - Tide.elect (Voice.ray (size * x 0)) y) x := by
  have c := hol_minus hx.current_disc (hx.rotated K.pi).current_disc
  have s := hol_minus (hx.swellAt_disc (size * x 0)) ((hx.rotated K.pi).swellAt_disc _)
  have e := elect_disc (hx.ext _) hx.radius (Voice.ray (size * x 0))
  have a := First.cauchy (c.sub s) (fun _ d => hx.minus_lag d) W_pos.le
  have b := first_of_AF ((s.at_disc mem_disc_self).sub (e.at_disc mem_disc_self))
    (clear (size * x 0)).split (hx.ext _) hx.radius
  have u := (a.mono (show Aria.quiet ≤ _ from by unfold Aria.quiet; eprice [])).add
    (b.mono (by unfold Aria.quiet; eprice []))
  simpa only [sub_add_sub_cancel] using u

/-- Angular split in directly surveyed range. -/
def relief := polarize (Tide.minus current)

def toneAt (x : KV 4) := Voice.ray (size * x 0)

lemma relief_lag (hx : Price 0 (x 2)) (h : SeatAbove (polar x)) :
    First Aria.quiet (fun y => relief y - front (toneAt x) y) x := by
  have e := h.extract.polarize hx
  unfold polarize at e
  simp only [mul_sub, sub_mul] at e
  exact e

end

end

/-! ## Tracing at the face -/

def radial : KV 4 := vec4 0 0 1 0

def face (x : KV 4) : KV 4 :=
  vec4 (x 0) (x 1) 3 (x 3)

lemma radial_apply : radial 2 = 1 := rfl
lemma face_rad (x) : face x 2 = 3 := rfl

lemma price_radial : Price 0 radial := by
  intro i
  fin_cases i
  exact .zero
  exact .zero
  exact .one
  exact .zero

lemma face_eq (h : x 2 = 3) : face x = x := by
  ext i
  fin_cases i
  rfl
  rfl
  exact h.symm
  rfl

lemma sub_face (x : KV 4) : x - face x = (x 2 - 3) • radial := by
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · exact (sub_self _).trans (mul_zero _).symm
  · exact (sub_self _).trans (mul_zero _).symm
  · exact (mul_one _).symm
  · exact (sub_self _).trans (mul_zero _).symm

lemma three_ex : ExactPrice 0 (3:K) := by zprice []

lemma price_state (h : High 0 (x 2 - 3)) : ExactPrice 0 (x 2) := by
  have e := three_ex.add h
  rwa [add_sub_cancel] at e

lemma pos_state (h : High 0 (x 2 - 3)) : 0 < x 2 := by
  have d := (abs_lt.mp (h.abs_lt three_ex.low)).1
  rw [abs_of_pos (by karith : (0:K) < 3)] at d
  karith [d]

lemma high_face (h : x 2 = 3) : High 0 (x 2 - 3) := by
  rw [h, sub_self]; exact .zero

lemma high_face_disc (h : x 2 = 3) (d : y ∈ disc 0 x) : High 0 (y 2 - 3) := by
  rw [← h]
  exact (mem_disc.mp d).apply 2

section Face
variable [AxK.Theory]

lemma srad_pol (h : 0 ≤ x 2) : srad (polar x) = x 2 := by
  rw [srad, polar, ksp_ktx, smul_dotProduct, dotProduct_smul, dot_unit,
    smul_eq_mul, smul_eq_mul, mul_one, ← sq, K.sqrt_sq h]

lemma srad_face (h : x 2 = 3) : srad (polar x) = 3 :=
  (srad_pol (pos_state (high_face h)).le).trans h

lemma sdir_face (h : x 2 = 3) : sdir (polar x) = unit (x 1) (x 3) := by
  rw [sdir, srad_face h, polar, ksp_ktx, h, inv_smul_smul₀ three_ex.ne_zero]

variable [ArcTheory]

open Filter

lemma radial_face (h : x 2 = 3) (v) :
    dr (polar x) ⬝ᵥ (polarJac x *ᵥ v) = v 2 := by
  have r := srad_face h
  have l : Low 0 (srad (polar x)) := r.symm ▸ three_ex.low
  have e : (fun y => srad (polar y)) =ᶠ[nhdsZ x] (fun y => y 2) := by
    filter_upwards [disc_mem_nhdsZ (x := x) 0] with y d
    exact srad_pol (pos_state (high_face_disc h d)).le
  have d := difZ_congr e v
  rw [((hol_srad l).at_disc mem_disc_self).difZ_comp (polar_at x),
    difZ_srad (by karith [r]), difZ_polar] at d
  exact d.trans ((HasDifZ.id (x := x) (v := v)).apply 2).difZ

variable [Tide.GaugeTheory] {A : KV 3}

omit [ArcTheory] in
lemma face_elect_disc (h : x 2 = 3) (A) :
    Hol (Tide.elect A) (disc 0 (polar x)) :=
  elect_disc (Or.inl (srad_face h).ge) ((srad_face h).symm ▸ three_ex) _

lemma front_disc (h : x 2 = 3) (A) :
    Hol (front A) (disc 0 x) :=
  ((hol_polarJac x).transposeZ.mul ((face_elect_disc h A).comp
    (hol_polar x) (fun _ => polar_disc ((price_state (high_face h)).price) le_rfl))).mul
    (hol_polarJac x)

lemma front_first (h : High 0 (x 2 - 3)) (a : Price p A) : First p (front A) x := by
  have r := srad_pol (pos_state h).le
  have e : polar x ∈ extAF 0 := Or.inr (by rwa [r])
  have t : ExactPrice 0 (srad (polar x)) := r.symm ▸ price_state h
  exact (first_of_AF ((elect_disc e t A).at_disc mem_disc_self)
    (Tide.GaugeTheory.elect_bound a) e t).polarize (price_state h).price

open Tide.GaugeTheory

omit [ArcTheory] in
lemma front_zero (h : x 2 = 3) (A) : front A x = 0 := by
  rw [front, polarize, elect_face _ _ (srad_face h), mul_zero, zero_mul]

lemma front_deriv (h : x 2 = 3) (A) (v) :
    difZ (front A) x v =
    (polarJac x)ᵀ * difZ (Tide.elect A) (polar x) (polarJac x *ᵥ v) * polarJac x := by
  have a := (face_elect_disc h A).at_disc mem_disc_self
  have b := a.comp (polar_at x)
  have j := (hol_polarJac x).at_disc mem_disc_self
  have k := (hol_polarJac x).transposeZ.at_disc mem_disc_self
  unfold front polarize
  rw [(k.mul b).difZ_mul j, k.difZ_mul b, a.difZ_comp (polar_at x),
    difZ_polar, elect_face _ _ (srad_face h), mul_zero, mul_zero, zero_mul,
    zero_add, add_zero]

lemma front_slope (h : x 2 = 3) (A) (v) :
    difZ (front A) x v = v 2 • difZ (front A) x radial := by
  simp only [front_deriv h, elect_diff _ _ _ (srad_face h), radial_face h, radial_apply,
    one_smul, mul_smul_comm, smul_mul_assoc]

lemma front_null {n u : KV 3} (g : Aria.Photon x v n u) (A) :
    v ⬝ᵥ (difZ (front A) (face x) radial *ᵥ v) =
      9 * Tide.ν * (7 * Tide.signal A n + 2 * Tide.signal A u) := by
  have h := face_rad x
  have c : sdir (polar (face x)) = n := (sdir_face h).trans g.1.symm
  have l : polarJac (face x) *ᵥ v = ktx (K.sqrt 27) ((3:K) • u) := g.2.2.2
  rw [front_deriv h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, l,
    elect_null _ _ _ _ _ (srad_face h) (by rw [c]; exact g.2.1) g.2.2.1
      (K.sq_sqrt (by karith)), c, radial_face h, radial_apply, one_mul]

end Face

/-! ## The quiet jet and slope -/

def Rim (x : KV 4) : Prop := Price T.sVal (x 2 - 3)

lemma shell_pos : 0 < T.sVal := by eprice []

lemma Rim.high (hx : Rim x) : High 0 (x 2 - 3) := Price.high hx shell_pos

lemma Rim.price (hx : Rim x) : Price 0 (x 2) :=
  (price_state hx.high).price

lemma Rim.pos (hx : Rim x) : 0 < x 2 := pos_state hx.high

structure Slant (k : KMat 4 4) (f : KV 4 → KMat 4 4) (x : KV 4) : Prop where
  hol : HolAt f x
  price : Price Aria.quiet (f x)
  angle (v : KV 4) (hv : Price 0 v) :
    Price Aria.quiet (difZ f x v - v 2 • k)

section
variable [ArcTheory] {f g : KV 4 → KMat 4 4} {k : KMat 4 4}

lemma Slant.change (a : Slant k g x) (b : First Aria.quiet (fun y => f y - g y) x) :
    Slant k f x := by
  have h := b.hol.add a.hol
  simp only [sub_add_cancel] at h
  refine ⟨h, from_sub b.price a.price, fun v hv => ?_⟩
  rw [← sub_add_sub_cancel _ (difZ g x v), ← h.difZ_sub a.hol]
  exact (b.deriv v hv).add (a.angle v hv)

variable [AxK.Theory] [Tide.GaugeTheory] [Voice] [Beacon] [Loom] [Dress] [Seat] [Voice.OK]

def slope (x : KV 4) := difZ (front (toneAt x)) (face x) radial

omit [ArcTheory] [AxK.Theory] [Tide.GaugeTheory] in
lemma toneAt_price (x) : Price Aria.note (toneAt x) := (Voice.OK.foggy _).price

lemma slope_price (x) : Price Aria.note (slope x) :=
  (front_first (high_face (face_rad x)) (toneAt_price x)).deriv _ price_radial

lemma front_slant (hx : Rim x) : Slant (slope x) (front (toneAt x)) x := by
  have h := face_rad x
  have d : Price T.sVal (x - face x) := by
    rw [sub_face]
    exact (Price.smul hx price_radial).mono (by rw [add_zero])
  have d' : x ∈ disc 0 (face x) := d.high shell_pos
  have a := front_disc h (toneAt x)
  have b z (e : z ∈ disc 0 (face x)) :=
    front_first (high_face_disc h e) (toneAt_price x)
  refine ⟨a.at_disc d', ?_, fun v hv => ?_⟩
  · have p := a.price_sub_disc (fun _ e => (b _ e).price) d' mem_disc_self d
    rw [front_zero h, sub_zero, sub_zero] at p
    exact p.mono (by unfold Aria.quiet Aria.note; eprice [])
  · rw [slope, ← front_slope h]
    exact ((a.hol_difZ_const (.disc ..) v).price_sub_disc
      (fun _ e => (b _ e).deriv v hv) d' mem_disc_self d).mono (by
        unfold Aria.quiet Aria.note; eprice [])

lemma relief_slant [Aurora] [Aurora.OK] [ElemTheory]
    (hx : Rim x) (h : SeatAbove (polar x)) :
    Slant (slope x) relief x :=
  (front_slant hx).change (relief_lag hx.price h)

end

/-! ## Price of a photon vector -/

lemma cos_low {y : K} (h : |y| ≤ 1.55) : Low 0 (K.cos y) := by
  have u : (39/25:ℝ) < Real.pi / 2 := by karith [Real.pi_gt_d2]
  have a := Real.cos_pos_of_mem_Ioo (x := 39/25) ⟨by karith [u], u⟩
  apply (ExactPrice.real a.ne').low.of_abs_le
  have r := Reads.rep y
  have e := r.abs.ev_lt (Reads.real (39/25)) (by
    rw [map_div₀, map_ofNat, map_ofNat]
    karith [h])
  apply (Reads.real _).abs.le r.cos.abs
  refine e.mono fun g => ?_
  have c := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by karith [u]) g.le
  rw [Real.cos_abs] at c
  rw [abs_of_pos a]
  exact c.trans (le_abs_self _)

lemma photon_price [AxK.Theory] [ArcTheory] {n u : KV 3}
    (h : |x 3| ≤ 1.55) (g : Aria.Photon x v n u) :
    Price 0 v := by
  have det : Low 0 (polarJac (face x)).det := by
    rw [det_polarJac, face_rad]
    change Low 0 (-((3:K)^2 * K.cos (x 3)))
    zprice [cos_low h]
  have im : Price 0 (polarJac (face x) *ᵥ v) := by
    rw [show polarJac (face x) *ᵥ v = _ from g.2.2.2]
    exact .ktx ((show Price 0 (27:K) from by zprice []).sqrt.mono (by karith))
      ((three_ex.price.smul (price_unit_vector g.2.2.1)).mono (by rw [zero_add]))
  have j := price_polarJac (x := face x) three_ex.price
  have e := (j.matrix_invZ det).mulVec im
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det.ne_zero),
    Matrix.one_mulVec, neg_zero, mul_zero, add_zero, add_zero] at e

end

/-!
# Below the screen

For optical computations we use the calibrated metric through
points below the seat. We need an extension of this metric tide
(no field equation), still with accurate slope of the symmetry-breaking
part. We do this in polar variables.

Instead of a hard cutoff or a small-scale splice, sample the tide
at two radial displacements, extrapolating linearly down to
the original point. Both samples always clear the seat, but
above a threshold the displacements vanish, so we treat the
joint as an ordinary part of the band. The recovery of slope is
an algebraic cancellation; no derivative loss from the width of
the transition region.

-/

section

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

/-! ## The raise -/

def mark : K := 3 + 7.5 * Aurora.gap

def bump (a : K) :=
  K.smoothTransition (Aurora.gap⁻¹ * a) * a

def raise (i : K) (x : KV 4) : KV 4 :=
  vec4 (x 0) (x 1) (x 2 + i * bump (mark - x 2)) (x 3)

lemma gap_ex : ExactPrice W Aurora.gap := .mon _

variable {a i : K} {x y : KV 4}

lemma raise_add (i) (x) :
    raise i x = x + (i * bump (mark - x 2)) • radial := by
  ext j
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases j
  · exact (add_zero _).symm.trans (congrArg _ (mul_zero _).symm)
  · exact (add_zero _).symm.trans (congrArg _ (mul_zero _).symm)
  · exact congrArg (x 2 + ·) (mul_one (i * bump (mark - x 2))).symm
  · exact (add_zero _).symm.trans (congrArg _ (mul_zero _).symm)

lemma bump_off (h : a ≤ 0) : bump a = 0 := by
  rw [bump, K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr gap_pos.le) h), zero_mul]

lemma bump_on (h : Aurora.gap ≤ a) : bump a = a := by
  have l := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr gap_pos.le)
  rw [inv_mul_cancel₀ gap_pos.ne'] at l
  rw [bump, K.smoothTransition.one_of_one_le l, one_mul]

lemma bump_nonneg : 0 ≤ bump a := by
  rcases le_total a 0 with h|h
  · rw [bump_off h]
  exact mul_nonneg (K.smoothTransition.nonneg _) h

lemma bump_hard (a) : |bump a - max 0 a| ≤ Aurora.gap := by
  rcases le_total a 0 with h|h
  · rw [bump_off h, max_eq_left h, sub_self, abs_zero]
    exact gap_pos.le
  rw [max_eq_right h]
  rcases le_total Aurora.gap a with g|g
  · rw [bump_on g, sub_self, abs_zero]
    exact gap_pos.le
  have e : bump a ≤ a := mul_le_of_le_one_left h (K.smoothTransition.le_one _)
  exact abs_le.mpr ⟨by karith [g, @bump_nonneg _ _ _ a], by karith [e, gap_pos]⟩

lemma raise_above (h : 1 ≤ i) (x : KV 4) :
    3 + 6.5 * Aurora.gap ≤ raise i x 2 := by
  change _ ≤ x 2 + i * _
  have u := (abs_le.mp (bump_hard (mark - x 2))).1
  have v := le_max_right 0 (mark - x 2)
  have w := mul_le_mul_of_nonneg_right h (bump_nonneg (a := mark - x 2))
  unfold mark at *
  karith [u, v, w]

lemma raise_off (h : mark ≤ x 2) (i) : raise i x = x := by
  rw [raise_add, bump_off (sub_nonpos.mpr h), mul_zero, zero_smul, add_zero]

lemma lift_bump : Lifts bump :=
  ((LiftsOn.const _).mul .id).smoothTransition.mul .id

lemma lift_raise (i) : Lifts (raise i) := by
  rw [show raise i = _ from funext (raise_add i)]
  exact LiftsOn.id.add (((LiftsOn.const i).mul
    (((LiftsOn.const _).sub (LiftsOn.id.apply _)).post lift_bump)).smul (.const _))

lemma price_bump_sub {b} (d : Price W (b - a)) : Price W (bump b - bump a) := by
  have e c : Price W (bump c - max 0 c) := gap_ex.price.of_abs_le
    ((bump_hard c).trans (le_abs_self _))
  have g := d.of_abs_le (abs_max_sub_max_le_abs b a 0)
  rw [max_comm b, max_comm a] at g
  rw [← sub_add_sub_cancel _ (max 0 b), ← sub_add_sub_cancel (max 0 b) (max 0 a),
    ← neg_sub (bump a)]
  exact (e b).add (g.add (e a).neg)

/-- Opening for raise: just the radial restriction is needed. -/
def hatch (x : KV 4) : Set (KV 4) := {y | High W (y 2 - x 2)}

lemma mark_sub (d : y ∈ hatch x) :
    mark - y 2 ∈ disc W (mark - x 2) := by
  rw [mem_disc, sub_sub_sub_cancel_left, ← neg_sub (y 2)]
  exact High.neg d

lemma disc_hatch (x : KV 4) : disc W x ⊆ hatch x :=
  fun _ d => (mem_disc.mp d).apply 2

lemma hol_bump [ElemTheory] (a) : Hol bump (disc W a) := by
  refine Hol.mul ((hol_smoothTransition (Aurora.gap⁻¹ * a)).comp
    ((Hol.const _).mul .id) ?_) .id
  intro b d
  rw [mem_disc, ← mul_sub]
  exact (gap_ex.low.inv.mul_high (mem_disc.mp d)).mono (by karith)

lemma hol_raise [ElemTheory] (i) (x) : Hol (raise i) (hatch x) := by
  rw [show raise i = _ from funext (raise_add i)]
  have b := (hol_bump (mark - x 2)).comp ((Hol.const _).sub (Hol.id.apply _))
    (fun _ => mark_sub (x := x))
  exact Hol.id.add (((Hol.const i).mul b).smul (.const _))

lemma raise_at [ElemTheory] (i) (x) : HolAt (raise i) x :=
  ⟨W, (hol_raise i x).mono (disc_hatch x)⟩

lemma price_raise_sub (hi : Price 0 i) (d : y ∈ disc W x) :
    Price W (raise i y - raise i x) := by
  rw [raise_add, raise_add, add_sub_add_comm, ← sub_smul, ← mul_sub]
  have m := mem_disc.mp (mark_sub (disc_hatch x d))
  exact (mem_disc.mp d).price.add
    (((hi.mul (price_bump_sub m.price)).smul price_radial).mono (by karith))

section
variable [ElemTheory] [ArcTheory]

lemma price_raise_deriv (hi : Price 0 i) {v : KV 4} (hv : Price 0 v) (x) :
    Price 0 (difZ (raise i) x v) := by
  have a := ((hol_raise i x).mono (disc_hatch x)).sub (.const (raise i x))
  have p := a.price_difZ_disc (fun _ => price_raise_sub hi) mem_disc_self hv
  rw [(raise_at i x).difZ_sub (.const _), difZ_const, sub_zero] at p
  exact p.mono (by karith)

lemma bump_disc {b} (d : b ∈ disc W a) : bump b ∈ disc W (bump a) := by
  obtain ⟨p, h, j⟩ := mem_disc.mp d
  have k := ((hol_bump a).sub (.const (bump a))).price_sub_disc
    (fun _ h => price_bump_sub (mem_disc.mp h).price) d mem_disc_self j
  rw [sub_self, sub_zero, add_sub_cancel_left] at k
  exact k.high h

lemma skyDisc_raise (hi : Price 0 i) (d : y ∈ Aria.skyDisc x) :
    raise i y ∈ Aria.skyDisc (raise i x) := by
  refine ⟨d.1, d.2.1, ?_, d.2.2.2⟩
  have h := bump_disc (mark_sub (x := x) (y := y) d.2.2.1)
  change High _ (y 2 + _ - (x 2 + _))
  rw [add_sub_add_comm, ← mul_sub]
  exact d.2.2.1.add ((hi.mul_high (mem_disc.mp h)).mono (by karith))

omit [ArcTheory] in
lemma raise_hol_sky (i x) : Hol (raise i) (Aria.skyDisc x) :=
  (hol_raise i x).mono (fun _ d => d.2.2.1)

end

/-! ## Band and above -/

def Loft (x : KV 4) : Prop :=
  Rim x ∧ SeatAbove (polar x)

lemma gap_shell : Price T.sVal Aurora.gap := gap_ex.price.mono (by eprice [])

lemma Rim.raised (hx : Rim x) (hi : Price 0 i) : Rim (raise i x) := by
  have m : Price T.sVal (mark - x 2) := by
    rw [mark, add_comm, add_sub_assoc, ← neg_sub (x 2)]
    refine Price.add ?_ (Price.neg hx)
    exact ((show Price 0 (7.5:K) from by zprice []).mul gap_shell).mono (by karith)

  change Price _ (x 2 + i * bump _ - 3)
  rw [add_sub_right_comm]
  have b : Price T.sVal (bump (mark - x 2)) :=
    ((Price.smoothTransition _).mul m).mono (by karith)
  exact Price.add hx ((hi.mul b).mono (by karith))

lemma Rim.rad [AxK.Theory] (hx : Rim x) :
    r (macroAt (polar x)) = x 2 := by
  rw [← srad_inner, inner_macro, srad_pol hx.pos.le]

lemma Rim.above [AxK.Theory] (hx : Rim x) (h : 3 + 6.5 * Aurora.gap ≤ x 2) :
    Loft x := by
  refine ⟨hx, here_of_bounds ?_ ?_ ?_⟩
  · rw [← size_mul_r _, hx.rad]
    exact add_zero E ▸ size_ex.mul (price_state hx.high)
  · rw [hx.rad]
    karith [h, gap_pos]
  · rw [hx.rad]
    kgrow [hx.price, rc_ex, rc_pos, R_pos]

lemma Rim.loft1 [AxK.Theory] (hx : Rim x) : Loft (raise 1 x) :=
  (hx.raised .one).above (raise_above le_rfl x)

lemma price_two : Price 0 (2:K) := by zprice []

lemma Rim.loft2 [AxK.Theory] (hx : Rim x) : Loft (raise 2 x) :=
  (hx.raised price_two).above (raise_above (by karith) x)

/-! ## Extending a field on the loft -/

variable {f : KV 4 → KMat 4 4}

def extend (f : KV 4 → KMat 4 4) (x : KV 4) :=
  f (raise 1 x) + f (raise 1 x) - f (raise 2 x)

lemma extend_off (h : mark ≤ x 2) : extend f x = f x := by
  rw [extend, raise_off h, raise_off h, add_sub_cancel_right]

section Slant
variable [ElemTheory] [ArcTheory]

lemma dif_raise (x v : KV 4) :
    difZ (raise 1) x v + difZ (raise 1) x v - difZ (raise 2) x v = v := by
  have a := raise_at 1 x
  have e : (fun y => raise 1 y + raise 1 y - raise 2 y) = fun y => y := by
    funext y
    rw [raise_add, raise_add, two_mul, add_smul, one_mul]
    abel
  rw [← a.difZ_add a, ← (a.add a).difZ_sub (raise_at 2 x), e, difZ_id]

lemma extend_slant {k} (s : Slant k f (raise 1 x)) (t : Slant k f (raise 2 x)) :
    Slant k (extend f) x := by
  have a := s.hol.comp (raise_at 1 x)
  have b := t.hol.comp (raise_at 2 x)
  refine ⟨(a.add a).sub b, (s.price.add s.price).sub t.price, fun v hv => ?_⟩
  have p := s.angle _ (price_raise_deriv .one hv x)
  have q := t.angle _ (price_raise_deriv price_two hv x)
  have c := (p.add p).sub q
  rw [← add_sub_add_comm, sub_sub_sub_comm, ← add_smul, ← sub_smul,
    ← Pi.add_apply (difZ (raise 1) x v), ← Pi.sub_apply, dif_raise] at c
  unfold extend
  rw [(a.add a).difZ_sub b, a.difZ_add a,
    s.hol.difZ_comp (raise_at 1 x), t.hol.difZ_comp (raise_at 2 x)]
  exact c

end Slant

/-! ## Pinning time and longitude -/

def setTF (t φ : K) (x : KV 4) : KV 4 :=
  vec4 t φ (x 2) (x 3)

lemma setTF_self (x : KV 4) : setTF (x 0) (x 1) x = x := by
  ext j
  fin_cases j <;> rfl

lemma setTF_shift (t φ) (x) :
    setTF t φ x = shiftT (t - x 0) (shiftZ (φ - x 1) x) := by
  ext j
  fin_cases j
  · exact (add_sub_cancel (x 0) t).symm
  · exact (add_sub_cancel (x 1) φ).symm
  · rfl
  · rfl

lemma arc_setTF {z : K → KV 4} {t φ : K → K} (hz : Arc z) (ht : Arc t) (hf : Arc φ) :
    Arc (fun u => setTF (t u) (φ u) (z u)) := by
  apply arc_pi_iff.mpr
  intro j
  fin_cases j
  · exact ht
  · exact hf
  · exact hz.apply 2
  · exact hz.apply 3

lemma mem_disc_vec {p : ℝ}
    (a : High p (y 0 - x 0)) (b : High p (y 1 - x 1))
    (c : High p (y 2 - x 2)) (d : High p (y 3 - x 3)) : y ∈ disc p x := by
  refine mem_disc.mpr (high_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

lemma high_zero_sub_self (p : ℝ) (x : K) : High p (x-x) := by
  rw [sub_self]; exact .zero

lemma reset_disc (d : y ∈ Aria.skyDisc x) :
    setTF (x 0) (x 1) y ∈ disc W x :=
  mem_disc_vec (high_zero_sub_self ..) (high_zero_sub_self ..) d.2.2.1 d.2.2.2

lemma reset_time_disc (d : y ∈ Aria.skyDisc x) :
    setTF (x 0) (y 1) y ∈ disc 0 x :=
  mem_disc_vec (high_zero_sub_self ..) (d.2.1.mono (by eprice []))
    (d.2.2.1.mono W_pos.le) (d.2.2.2.mono W_pos.le)

variable [AxK.Theory]

lemma hol_polarJac_sky (x : KV 4) : Hol polarJac (Aria.skyDisc x) := by
  intro z az mz
  have e := hol_polarJac x (arc_setTF az (.const (x 0)) (az.apply 1))
    (fun _ h => reset_time_disc (mz h))
  exact e

lemma hol_polar_sky (x : KV 4) : Hol polar (Aria.skyDisc x) := by
  intro z az mz
  have b := hol_polar x (arc_setTF az (.const (x 0)) (az.apply 1))
    (fun _ h => reset_time_disc (mz h))
  have s := b.ksp
  simp only [polar, ksp_ktx] at s
  exact (az.apply 0).ktx s

variable [ArcTheory]

lemma Rim.move (hx : Rim x) (d : y ∈ Aria.skyDisc x) :
    Move E (macroAt (polar x)) (y 1 - x 1) (macroAt (polar y)) := by
  refine ⟨d.2.1, ?_, ?_⟩
  · change High _ (size * y 0 - size * x 0)
    rw [← mul_sub]
    exact d.1
  · have s := (mem_disc.mp (polar_disc hx.price W_pos.le (reset_disc d))).ksp
    rw [setTF_shift, polar_shiftT, polar_shiftZ, ksp_sub, ksp_shiftT] at s
    rw [macroAt, macroAt, neg_sub, rot_smul, ksp_smul, ksp_smul, ← smul_sub]
    exact size_ex.price.smul_high s

lemma Rim.flight (hx : Rim x) {z : K → KV 4} (az : Arc z)
    (mz : Set.MapsTo z delta (Aria.skyDisc x)) :
    Flight E (macroAt (polar x)) (fun t => z t 1 - x 1) (fun t => macroAt (polar (z t))) :=
  ⟨(az.apply _).sub (.const _), .smul (.const _) (hol_polar_sky x az mz),
    fun _ h => hx.move (mz h)⟩

/-! ## Extended tide -/

variable [Voice] [Beacon] [Loom] [Dress] [Tide.GaugeTheory]

/-- Tide on the loft, in polar coordinates. -/
def stripe := polarize current

/-- Continued tide. -/
def foil := extend stripe

variable [Seat] [Voice.OK] [Aurora] [Aurora.OK] [ElemTheory]

lemma stripe_hol (hx : Loft x) : Hol stripe (Aria.skyDisc x) := by
  intro z az mz
  have j := hol_polarJac_sky x az mz
  have fl := hx.1.flight az mz
  have c := Here.compact_fly hx.2 fl
  have g := Here.station_fly hx.2 fl
  exact ((arc_transpose j).mul (.smul (.const _) (c.sub g))).mul j

lemma foil_hol (hx : Rim x) : Hol foil (Aria.skyDisc x) := by
  have a := (stripe_hol hx.loft1).comp (raise_hol_sky _ _) (fun _ => skyDisc_raise .one)
  have b := (stripe_hol hx.loft2).comp (raise_hol_sky _ _) (fun _ => skyDisc_raise price_two)
  exact (a.add a).sub b

lemma slant_split (hx : Rim x) : Slant (slope x) (extend relief) x :=
  extend_slant (relief_slant hx.loft1.1 hx.loft1.2) (relief_slant hx.loft2.1 hx.loft2.2)

variable [GenericAPI.SizeTheory]

lemma Here.compact_lag {ρ} (hx : Here ρ x) :
    Price (2*ρ) (compact x - Voice.station x) := by
  rw [← sub_add_sub_cancel _ (wrap x • Voice.station x)]
  have g := hx.wrap_price.smul hx.station
  rw [sub_smul, one_smul, add_zero] at g
  exact hx.wake_price.add g

lemma stripe_price (hx : Loft x) : Price 0 (stripe x) := by
  have g := (size_ex.pow 2).low.inv.smul (Here.compact_lag hx.2)
  have j := price_polarJac hx.1.price
  exact (((price_transpose j).mul g).mul j).mono (by karith)

lemma foil_price (hx : Rim x) : Price 0 (foil x) :=
  ((stripe_price hx.loft1).add (stripe_price hx.loft1)).sub (stripe_price hx.loft2)

end

/-!
# Transformations of the tide

Conjugating metrics under chart, polar and symmetry maps.
For inversion we use symmetry from the launching shell.

-/

section

open ZoomCalc hiding shiftZ
open AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

open Filter Launch

variable {x : KV 4} {f g : KV 4 → KV 4}

/-! ## Covariance -/

def frame (J h : KMat 4 4) := Jᵀ * h * J

section
variable (A B h k : KMat 4 4)

lemma frame_smul (c : K) : frame A (c • h) = c • frame A h := by
  rw [frame, mul_smul_comm, smul_mul_assoc]
  rfl

lemma frame_add : frame A (h+k) = frame A h + frame A k := by
  rw [frame, mul_add, add_mul]; rfl

lemma frame_sub : frame A (h-k) = frame A h - frame A k := by
  rw [frame, mul_sub, sub_mul]; rfl

lemma frame_one : frame 1 h = h := by
  rw [frame, Matrix.transpose_one, one_mul, mul_one]

lemma frame_frame : frame A (frame B h) = frame (B * A) h := by
  simp only [frame, Matrix.transpose_mul, mul_assoc]

lemma frame_transfer {A B J L : KMat 4 4} (e : J * A = B * L) :
    frame A (frame J h) = frame L (frame B h) := by
  rw [frame_frame, e, ← frame_frame]

lemma frame_symm {h : KMat 4 4} (g : h.IsSymm) : (frame A h).IsSymm := by
  rw [frame, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, g, mul_assoc]

end

lemma jac_congr (e : f =ᶠ[nhdsZ x] g) : Jac f x = Jac g x := by
  ext i j
  have d : (fun y => f y i) =ᶠ[nhdsZ x] (fun y => g y i) :=
    e.mono (fun _ h => congrFun h i)
  exact difZ_congr d _

section Chain
variable [ArcTheory]

lemma jac_mulVec (a : HolAt f x) (v : KV 4) : Jac f x *ᵥ v = difZ f x v := by
  have e : v = ∑ i, v i • (Pi.single i 1 : KV 4) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e]
  ext i
  simp only [a.difZ_dir_sum, a.difZ_dir_smul, Matrix.mulVec, dotProduct, Jac_entry a,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma jac_comp (a : HolAt f x) (b : HolAt g (f x)) :
    Jac (fun y => g (f y)) x = Jac g (f x) * Jac f x := by
  ext i j
  rw [Jac_entry (b.comp a), b.difZ_comp a, ← jac_mulVec b, Matrix.mul_apply,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by rw [Jac_entry a]

lemma jac_id (x : KV 4) : Jac (fun y => y) x = 1 := by
  ext i j
  rw [Jac_entry HolAt.id, difZ_id, Pi.single_apply, Matrix.one_apply]

end Chain

/-! ## Shifts and rotations -/

section
variable [AxK.Theory]

lemma shiftT_at (t x) : HolAt (shiftT t) x :=
  ⟨0, fun _ a _ => by
    have h := hol_shiftT ((Arc.const t).pair a) (fun _ _ => trivial)
    exact h⟩

lemma shiftZ_at (z x) : HolAt (shiftZ z) x :=
  ⟨0, fun _ a _ => by
    have h := hol_shiftZ ((Arc.const z).pair a) (fun _ _ => trivial)
    exact h⟩

lemma rot_at (z x) : HolAt (rot z) x :=
  ⟨0, (hol_rot_const _).mono (Set.subset_univ _)⟩

lemma parity_at (x) : HolAt parity x :=
  ⟨0, hol_parity.mono (Set.subset_univ _)⟩

lemma parity_frame {h} (e : EvenAt h x) : frame parityM (h (parity x)) = h x := by
  rw [frame, transpose_parityM, e, ← mul_assoc, ← mul_assoc, parityM_mul_self,
    one_mul, mul_assoc, parityM_mul_self, mul_one]

lemma rot_frame (z h) : frame (rotM z) (rotM z * h * (rotM z)ᵀ) = h := by
  have e : (rotM z)ᵀ * rotM z = 1 := by
    rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]
  rw [frame, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]

variable [ArcTheory]

lemma jac_parity_comm (a : HolAt f x) (b : HolAt f (parity x))
    (e : (fun y => f (parity y)) =ᶠ[nhdsZ x] (fun y => parity (f y))) :
    Jac f (parity x) * parityM = parityM * Jac f x := by
  have d := jac_congr e
  rwa [jac_comp (parity_at _) b, jac_comp a (parity_at _), jac_parity, jac_parity] at d

lemma polarJac_shiftZ (z x) :
    polarJac (shiftZ z x) = rotM z * polarJac x := by
  have e := jac_comp (shiftZ_at z x) (polar_at _)
  simp only [jac_polar, jac_shiftZ, mul_one, polar_shiftZ] at e
  rw [← e, jac_comp (polar_at _) (rot_at _ _), jac_rot, jac_polar]

lemma polarize_period {j} (hj : IntK j) (f) (x) :
    polarize f (shiftZ (j * (2 * K.pi)) x) = polarize f x := by
  have e := jac_comp (shiftZ_at (j * (2 * K.pi)) x) (polar_at _)
  simp only [jac_polar, jac_shiftZ, mul_one, fun y => polar_shiftZ_period y hj] at e
  rw [polarize, polarize, polar_shiftZ_period _ hj, ← e]

lemma polarize_shiftZ (f) (z x) :
    polarize f (shiftZ z x) =
      frame (polarJac x) (frame (rotM z) (f (rot z (polar x)))) := by
  rw [frame_frame, polarize, polarJac_shiftZ, polar_shiftZ]; rfl

end

/-! ## Reflection -/

open Aurora (revY)

def flipY (x : KV 4) : KV 4 := vec4 (x 0) (x 1) (x 2) (-x 3)

def anti (x : KV 4) := shiftZ K.pi (flipY x)

lemma flipY_eq (x) : flipY x = revY *ᵥ x := by
  ext i
  rw [revY, Matrix.mulVec_diagonal]
  fin_cases i
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm

lemma revY_transpose : revYᵀ = revY :=
  Matrix.diagonal_transpose _

lemma revY_self : revY * revY = 1 := by
  rw [revY, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i
  · exact one_mul _
  · exact one_mul _
  · exact one_mul _
  · exact (neg_mul_neg _ _).trans (one_mul _)

lemma anti_of_frame {g h} (e : frame revY g = h) :
    g = revY * h * revY := by
  have z := congrArg (frame revY) e
  rwa [frame_frame, revY_self, frame_one, frame, revY_transpose] at z

lemma unit_anti (z y) : unit (z + K.pi) (-y) = -unit z y := by
  simp only [unit, K.cos_add, K.sin_add, K.cos_neg, K.sin_neg, K.cos_pi, K.sin_pi,
    mul_zero, mul_one, sub_zero, add_zero, mul_neg]
  ext i
  fin_cases i <;> rfl

lemma polar_anti (x) : polar (anti x) = parity (polar x) := by
  rw [parity, polar, polar, ksp_ktx]
  change ktx _ (_ • unit (x 1 + K.pi) (-x 3)) = _
  rw [unit_anti, smul_neg]
  rfl

lemma flipY_at (x) : HolAt flipY x := by
  rw [show flipY = _ from funext flipY_eq]
  exact (HolAt.const _).mulVecZ .id

lemma jac_flipY [ArcTheory] (x) : Jac flipY x = revY := by
  ext i j
  rw [Jac_entry (flipY_at x), show flipY = _ from funext flipY_eq]
  rw [((HasDifZ.const revY).mulVecZ (HasDifZ.id (x := x))).difZ]
  simp

section
variable [AxK.Theory]

lemma anti_at [ArcTheory] (x) : HolAt anti x :=
  (shiftZ_at _ _).comp (flipY_at _)

lemma jac_anti [ArcTheory] (x) : Jac anti x = revY := by
  unfold anti
  rw [jac_comp (flipY_at _) (shiftZ_at _ _), jac_shiftZ, jac_flipY, one_mul]

lemma polarize_anti [ArcTheory] (f : KV 4 → KMat 4 4)
    (a : frame parityM (f (parity (polar x))) = f (polar x)) :
    frame revY (polarize f (anti x)) = polarize f x := by
  have e := (jac_comp (anti_at x) (polar_at _)).symm
  simp only [jac_polar, jac_anti, polar_anti] at e
  rw [jac_comp (polar_at _) (parity_at _), jac_polar, jac_parity] at e
  change frame _ (frame _ _) = _
  rw [frame_transfer _ e, polar_anti, a]
  rfl

/-! ## Inversion on a compact shell -/

omit [AxK.Theory] in
lemma kZ_parity (x) : kZ (parity x) = kZ x := by
  have h : space (parity x) = -space x := ksp_ktx ..
  rw [kZ, kZ, h, KSph.factor, neg_dotProduct, dotProduct_neg, neg_neg]
  rfl

omit [AxK.Theory] in
lemma parityM_mirDisk : parityM = Lab.mirDisk := by
  rw [parityM, keta, Lab.mirDisk, Matrix.diagonal_neg]
  congr 1
  ext i
  fin_cases i
  · exact neg_neg _
  · rfl
  · rfl
  · rfl

lemma Here.parity {ρ} (hx : Here ρ x) : Here ρ (parity x) :=
  hx.change (by rw [srad_parity, sub_self]; exact .zero)

omit [AxK.Theory] in
lemma shell_iff {R r : K} : x ∈ Lab.shell R r ↔ srad x ∈ Set.Icc R r := by
  have e : srad x = krad (space x) := K.sqrt_eq (krad_nonneg _) (krad_sq _)
  rw [e]; rfl

omit [AxK.Theory] in
lemma to_wide [Beacon] : body6 ⊆ bodyWide :=
  fun _ h => ⟨h.1, h.2.trans (le_add_of_nonneg_right (mon_pos _).le)⟩

/-- Spatial symmetry of a weft. -/
lemma weave_even [ArcTheory] {w : Weave} {g : KV 4 → KMat 4 4}
    (a : HolAt w.pull x) (b : HolAt w.pull (parity x))
    (e : (fun y => w.pull (parity y)) =ᶠ[nhdsZ x] (fun y => parity (w.pull y)))
    (h : EvenAt g (w.pull x)) :
    frame parityM (w.weft g (parity x)) = w.weft g x := by
  have ex : w.pull (parity x) = parity (w.pull x) := mem_of_mem_nhdsZ (S := {y | w.pull (parity y) = parity (w.pull y)}) e
  have f : w.factor (parity x) = w.factor x := by
    rw [factor, ratio, srad_parity, ex, kZ_parity]; rfl
  change frame _ (_ • frame _ _) = _
  rw [f, frame_smul, frame_transfer _ (jac_parity_comm a b e), ex, parity_frame h]
  rfl

variable [Voice] [Beacon] [Loom] [Dress] [Aurora] [Aurora.OK] [Seat] [Voice.OK]

omit [AxK.Theory] in
lemma Here.pull_at {ρ} (hx : Here ρ x) : HolAt Voice.chart.pull x :=
  ⟨_, Voice.OK.chart_and_metric.pull.hol _ (to_wide hx.body)⟩

omit [AxK.Theory] in
lemma Here.to_shell (hx : Here E x) (hr : r x ≤ 5) :
    Voice.chart.pull x ∈ shell6 := by
  have w := to_wide hx.body
  refine shell_iff.mpr ⟨(Voice.OK.chart_and_metric.push_pull x w).1.1, ?_⟩
  have h : srad x ≤ 1 := by kgrow [hx.ex]
  change srad _ ≤ _
  karith [Voice.OK.chart_and_metric.near x w hr, h]

variable [ArcTheory]

omit [ArcTheory] [AxK.Theory] in
lemma phys_symm [Lens] (s : Sure (central Dress.z₀))
    (hx : Here E x) (hr : r x ≤ 5) : (phys x).IsSymm :=
  ((frame_symm _ (s.symm _ (hx.to_shell hr))).smul _).smul _

lemma phys_even [Lens] (s : Sure (central Dress.z₀))
    (hx : Here E x) (hr : r x ≤ 5) :
    frame parityM (phys (parity x)) = phys x := by
  have h (y) (hy : y ∈ shell6) : EvenAt (central Dress.z₀) y := by
    rw [EvenAt, parityM_mirDisk, parity, s.invt _ _ (show ktx (y 0) (ksp y) ∈ shell6 from
      (ktx_ksp y).symm ▸ hy), ktx_ksp]
  rw [phys, wrap, srad_parity, frame_smul, Voice.g,
    weave_even hx.pull_at hx.parity.pull_at _ (h _ (hx.to_shell hr))]
  · rfl
  filter_upwards [disc_mem_nhdsZ (x := x) (E+W)] with y d
  exact Voice.OK.chart_and_metric.antipode y (to_wide (hx.near d).body)

variable [Tide.GaugeTheory] [ElemTheory]

omit [ArcTheory] [ElemTheory] in
lemma Here.shift_r (hx : Here E x) : r (shift x) ≤ r x + 0.01 := by
  have d := (Move.self.near hx.lower hx.shift_near).radial
  have dc := size_ex.low.inv.mul_high d
  rw [mul_sub, ← div_eq_inv_mul, ← div_eq_inv_mul, neg_add_cancel_left] at dc
  change High W (r (shift x) - r x) at dc
  have h := (abs_lt.mp ((dc.mono W_pos.le).abs_lt
    (show Low 0 (0.01:K) from by zprice []))).2
  rw [abs_of_pos (by karith : (0:K) < 0.01)] at h
  karith [h]

omit [ArcTheory] [ElemTheory] in
lemma Loft.shift_r (hx : Loft x) : r (shift (macroAt (polar x))) ≤ 5 := by
  apply (Here.shift_r hx.2).trans
  rw [hx.1.rad]
  have h := (abs_lt.mp (hx.1.high.abs_lt ExactPrice.one.low)).2
  rw [abs_one] at h
  karith [h]

section
variable [Lens] (s : Sure (central Dress.z₀))
include s

lemma compact_even (hx : Here E x) (hr : r (shift x) ≤ 5) :
    frame parityM (compact (parity x)) = compact x := by
  have e := jac_parity_comm hx.shift_at hx.parity.shift_at (by
    filter_upwards [disc_mem_nhdsZ (x := x) (E+W)] with y d
    exact shift_even (hx.near d).extAF)
  change frame _ (_ • frame _ _) = _
  rw [wrap, srad_parity, frame_smul, frame_transfer _ e, shift_even hx.extAF,
    phys_even s hx.shifted hr]
  rfl

lemma stripe_anti (hx : Loft x) :
    frame revY (stripe (anti x)) = stripe x := by
  have a : EvenAt Voice.station (macroAt (polar x)) := by
    rw [EvenAt, Voice.station, Weave.inner, ← parity_smul]
    exact Aurora.OK.pilot.even _ (Here.extAF hx.2)
  refine polarize_anti _ ?_
  have e : macroAt (parity (polar x)) = parity (macroAt (polar x)) :=
    (parity_smul ..).symm
  rw [current, e, frame_smul, frame_sub, compact_even s hx.2 hx.shift_r, parity_frame a]
  rfl

omit [ArcTheory] [ElemTheory] in
lemma stripe_symm (hx : Loft x) : (stripe x).IsSymm := by
  have t := phys_symm s (Here.shifted hx.2) hx.shift_r
  have c : (compact (macroAt (polar x))).IsSymm :=
    (frame_symm _ t).smul _
  exact frame_symm _ ((c.sub (Aurora.OK.pilot.symm _ (Here.extAF hx.2))).smul _)

omit [ArcTheory] [ElemTheory] in
lemma foil_symm (hx : Rim x) : (foil x).IsSymm :=
  ((stripe_symm s hx.loft1).add (stripe_symm s hx.loft1)).sub (stripe_symm s hx.loft2)

lemma foil_anti (hx : Rim x) :
    frame revY (foil (anti x)) = foil x := by
  rw [foil, extend, frame_sub, frame_add]
  have e (i) : raise i (anti x) = anti (raise i x) := rfl
  rw [e, e, stripe_anti s hx.loft1, stripe_anti s hx.loft2]
  rfl

end

/-! ## Screw and split -/

omit [ArcTheory] [Tide.GaugeTheory] [ElemTheory] in
lemma phys_screw (hx : Here E x) (j) (hj : IntK j) :
    frame (rotM (j * Voice.chart.angle)) (phys (Voice.screw j x)) = phys x := by
  rw [phys, frame_smul, Voice.OK.chart_and_metric.screw_eq x hx.body hx.r_range.2 j hj,
    rot_frame, wrap, Voice.screw, srad_rot, srad_shiftT]
  rfl

lemma compact_screw (hx : Here E x) (j) (hj : IntK j) :
    frame (rotM (j * Voice.chart.angle)) (compact (Voice.screw j x)) = compact x := by
  have hx' : Here E (Voice.screw j x) := (hx.shiftT _).rotated _
  have h y : HolAt (Voice.screw j) y := (rot_at ..).comp (shiftT_at ..)
  have r y : Jac (Voice.screw j) y = rotM (j * Voice.chart.angle) := by
    unfold Voice.screw
    rw [jac_comp (shiftT_at ..) (rot_at ..), jac_rot, jac_shiftT, mul_one]
  have e := jac_congr (show (fun y => shift (Voice.screw j y)) =ᶠ[nhdsZ x]
      (fun y => Voice.screw j (shift y)) from by
    filter_upwards [disc_mem_nhdsZ (x := x) (E+W)] with y d
    exact shift_screw (hx.near d).extAF j hj)
  rw [jac_comp (h _) hx'.shift_at, jac_comp hx.shift_at (h _), r, r] at e
  change frame _ (_ • frame _ _) = _
  rw [frame_smul, frame_transfer _ e, shift_screw hx.extAF j hj,
    phys_screw hx.shifted j hj]
  conv_lhs => enter [1]; rw [wrap, Voice.screw, srad_rot, srad_shiftT]
  rfl

def tack (j : K) (x : KV 4) :=
  shiftZ (j * Voice.chart.angle) (shiftT (j * Voice.chart.short / size) x)

lemma stripe_screw (hx : Loft x) (j) (hj : IntK j) :
    stripe (tack j x) = stripe x := by
  have st := Here.station_toric hx.2
  have e : frame (rotM (j * Voice.chart.angle)) (Voice.station (Voice.screw j
      (macroAt (polar x)))) = Voice.station (macroAt (polar x)) := by
    rw [Voice.screw, ((Here.shiftT hx.2 _).station_toric).axial, rot_frame, st.time]
  have m : macroAt (rot (j * Voice.chart.angle)
      (shiftT (j * Voice.chart.short / size) (polar x))) =
      Voice.screw j (macroAt (polar x)) := by
    rw [macroAt, ← rot_smul, Voice.screw, shiftT_eq_add_smul, shiftT_eq_add_smul,
      smul_add, ← mul_smul, mul_div_cancel₀ _ size_pos.ne']
    rfl
  rw [stripe, tack, polarize_shiftZ, polar_shiftT, current, m, frame_smul, frame_sub,
    compact_screw hx.2 j hj, e]
  rfl

lemma foil_screw (hx : Rim x) (j) (hj : IntK j) : foil (tack j x) = foil x := by
  have e (i) : raise i (tack j x) = tack j (raise i x) := rfl
  rw [foil, extend, e, e, stripe_screw hx.loft1 j hj, stripe_screw hx.loft2 j hj]
  rfl

end

lemma raise_shiftZ (i z x) : raise i (shiftZ z x) = shiftZ z (raise i x) := rfl

variable [AxK.Theory] [ArcTheory] [Voice] [Beacon] [Loom] [Dress] [Tide.GaugeTheory]

lemma foil_period (x) (j) (hj : IntK j) : foil (shiftZ (j * (2*K.pi)) x) = foil x := by
  simp only [foil, extend, stripe, raise_shiftZ, polarize_period hj]

lemma relief_eq (x) :
    relief x = (2:K)⁻¹ • (stripe x - stripe (shiftZ K.pi x)) := by
  rw [stripe, polarize_shiftZ]
  change frame _ ((2:K)⁻¹ • (_ - _)) = _
  rw [frame_smul, frame_sub]
  rfl

lemma extend_relief (x) :
    extend relief x = (2:K)⁻¹ • (foil x - foil (shiftZ K.pi x)) := by
  rw [extend, relief_eq, relief_eq, ← smul_add, ← smul_sub, ← add_sub_add_comm,
    sub_sub_sub_comm]
  rfl

end

/-!
# Assembling the band

The stationary and continued portions meet in polar variables.

-/

section

open ZoomCalc hiding shiftZ
open AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

variable {x y : KV 4}

open Aurora (port sky yard revY boost)

/-! ## Continuing stationarity over yard corners

The polar band data are stationary on a closed rectangle. We also
use this on discs around it.
-/

lemma sZ_ex : ExactPrice T.sVal T.sZ := .mon _

lemma sZ_pos : 0 < T.sZ := mon_pos _

lemma yard_iff :
    x ∈ yard ↔
      x 2 ∈ Set.Icc (3 + 0.045 * T.sZ) (3 + 1.08 * T.sZ) ∧
      x 3 ∈ Set.Icc (-1.55) 1.55 := by
  simp only [yard, Set.mem_ofPred_eq, Set.mem_Icc, le_div_iff₀ sZ_pos,
    div_le_iff₀ sZ_pos, abs_le, le_sub_iff_add_le', sub_le_iff_le_add']

/-- A strictly interior subdisc by moving off the endpoints. -/
lemma insert_disc {a b z : K} {p : ℝ}
    (h : z ∈ Set.Icc a b) (w : 2 * mon p ≤ b - a) :
    ∃ u, Price p (u - z) ∧ disc p u ⊆ Set.Icc a b := by
  have m := mon_pos p
  obtain ⟨g, k⟩ := h
  obtain ⟨u, h1, h2, h3⟩ : ∃ u, |u - z| ≤ mon p ∧ a + mon p ≤ u ∧ u ≤ b - mon p := by
    rcases le_total z (a + mon p) with l|l
    · exact ⟨_, abs_le.mpr ⟨by karith [l, m], by karith [g]⟩, le_rfl, by karith [w]⟩
    rcases le_total (b - mon p) z with r|r
    · exact ⟨b-mon p, abs_le.mpr ⟨by karith [k], by karith [m, r]⟩, by karith [w], le_rfl⟩
    · exact ⟨z, by rw [sub_self, abs_zero]; exact m.le, l, r⟩
  refine ⟨u, Price.of_mon h1, fun y d => ?_⟩
  have e := (mem_disc.mp d).abs_lt (ExactPrice.mon p).low
  rw [abs_of_pos m, abs_lt] at e
  exact ⟨by karith [e.1, h2], by karith [e.2, h3]⟩

lemma yard_interior (hx : x ∈ yard) : ∃ z ∈ disc W x, disc E z ⊆ yard := by
  obtain ⟨h, g⟩ := yard_iff.mp hx
  have d : 2 * mon E ≤ T.sZ := by kgrow [sZ_ex, sZ_pos]
  obtain ⟨r, a, b⟩ := insert_disc (p := E) h (by karith [d, sZ_pos])
  obtain ⟨y, c, f⟩ := insert_disc (p := E) g (by kgrow [])
  have p : W < E := by eprice []
  refine ⟨vec4 (x 0) (x 1) r y,
    mem_disc_vec (high_zero_sub_self ..) (high_zero_sub_self ..) (a.high p) (c.high p),
    fun z d => yard_iff.mpr ⟨b ((mem_disc.mp d).apply 2), f ((mem_disc.mp d).apply 3)⟩⟩

lemma setTF_disc {p : ℝ} (d : y ∈ disc p x) (t φ) :
    setTF t φ y ∈ disc p (setTF t φ x) :=
  mem_disc_vec (high_zero_sub_self ..) (high_zero_sub_self ..)
    ((mem_disc.mp d).apply 2) ((mem_disc.mp d).apply 3)

lemma setTF_hol (t φ) (U) : Hol (setTF t φ) U :=
  fun _ a _ => arc_setTF a (.const _) (.const _)

lemma yard_reset (hx : x ∈ yard) (t φ) : setTF t φ x ∈ yard := hx

lemma yard_stationary [Aurora] [Aurora.Sound] [ArcTheory]
    (hx : x ∈ yard) (d : y ∈ disc W x) (t φ) :
    sky (setTF t φ y) = sky y := by
  obtain ⟨z, hz, h⟩ := yard_interior hx
  have g := h mem_disc_self
  have a : Hol sky (disc W z) := Aurora.Sound.reg.hol _ g
  have b := (Aurora.Sound.reg.hol _ (yard_reset g t φ)).comp (setTF_hol t φ (disc W z))
    (fun _ e => setTF_disc e t φ)
  rw [← disc_eq hz] at d
  refine b.eqOn_disc_of_eventuallyEq a ?_ d
  filter_upwards [disc_mem_nhdsZ (x := z) E] with u du
  exact Aurora.Sound.stationary _ (h du) _ _

/-! ## The port and round sky -/

lemma mark_unit [AxK.Theory] (y : K) : unit 0 y ∈ heightDom := by
  show High _ _
  rw [dot_unit, sub_self]
  exact .zero

section
variable [Aurora] [Aurora.Sound]

omit [Aurora.Sound] in
lemma port_eq (x) : port x = x + boost (x 3) • radial := by
  ext i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · exact (add_zero _).symm.trans (congrArg _ (mul_zero _).symm)
  · exact (add_zero _).symm.trans (congrArg _ (mul_zero _).symm)
  · exact congrArg (x 2 + ·) (mul_one (boost (x 3))).symm
  · exact (add_zero _).symm.trans (congrArg _ (mul_zero _).symm)

lemma port_flip (x) : port (flipY x) = flipY (port x) := by
  change vec4 _ _ (_ + boost (-x 3)) _ = _
  rw [Aurora.Sound.boost_even]
  rfl

variable [AxK.Theory]

lemma boost_lift : Lifts boost :=
  Aurora.Sound.height_ok.lifts.comp
    ((LiftsOn.pair (.const 0) .id).post model_unit.lifts)
    (fun _ _ => mark_unit _)

lemma port_lift : Lifts port := by
  rw [show port = _ from funext port_eq]
  exact .add .id (.smul ((LiftsOn.id.apply 3).post boost_lift) (.const _))

variable [ArcTheory]

lemma boost_hol (y : K) : Hol boost (disc W y) := by
  have a : Hol (unit 0) (disc 0 y) := by
    intro z az mz
    have u := hol_unit 0 y ((Arc.const 0).pair az) (fun _ h => by
      rw [disc_prod]; exact ⟨mem_disc_self, mz h⟩)
    exact u

  refine (Aurora.Sound.height_ok.hol _ (mark_unit y)).comp
    (a.mono (disc_anti W_pos.le)) ?_
  intro z d
  obtain ⟨p, h, g⟩ := mem_disc.mp d
  exact (a.price_sub_disc (fun _ _ => price_unit_vector (dot_unit ..))
    (disc_anti W_pos.le d) mem_disc_self g).high (by karith [h])

lemma boost_regular : RegularZ W boost Set.univ :=
  ⟨LiftsOn.restrict boost_lift _, fun _ _ => boost_hol _⟩

lemma boost_disc {y z : K} (d : z ∈ disc W y) : boost z ∈ disc W (boost y) := by
  have b z v (hv : Price 0 v) : Price (s 360) (difZ boost z v) :=
    Aurora.Sound.boost_bound z 1 (by decide) (fun _ => v) (fun _ => hv)
  exact ((boost_hol y).high_sub_of_difZ (fun _ _ => b _) d mem_disc_self
    (mem_disc.mp d)).mono (by eprice [])

lemma port_hol (x) : Hol port (disc W x) := by
  rw [show port = _ from funext port_eq]
  exact .add .id (.smul ((boost_hol (x 3)).comp (Hol.id.apply 3)
    (fun _ d => (mem_disc.mp d).apply 3)) (.const _))

lemma port_at (x) : HolAt port x := (port_hol x).at_disc mem_disc_self

lemma port_disc (d : y ∈ disc W x) : port y ∈ disc W (port x) := by
  have h := mem_disc.mp d
  have b := boost_disc (y := x 3) (z := y 3) (h.apply 3)
  rw [port_eq, port_eq, mem_disc, add_sub_add_comm, ← sub_smul]
  exact h.add (((mem_disc.mp b).smul_price price_radial).mono (by karith))

lemma jac_port_time (t x) : Jac port (shiftT t x) = Jac port x := by
  have e := jac_comp (shiftT_at t x) (port_at _)
  have c y : port (shiftT t y) = shiftT t (port y) := by
    ext i; fin_cases i <;> rfl
  simp only [c] at e
  rw [jac_comp (port_at _) (shiftT_at _ _), jac_shiftT, jac_shiftT, mul_one,
    one_mul] at e
  exact e.symm

lemma jac_port_set (t φ x) : Jac port (setTF t φ x) = Jac port x := by
  rw [setTF_shift, jac_port_time]
  have e := jac_comp (shiftZ_at (φ - x 1) x) (port_at _)
  change Jac (fun y => shiftZ (φ - x 1) (port y)) x = _ at e
  rw [jac_comp (port_at _) (shiftZ_at _ _), jac_shiftZ, jac_shiftZ, mul_one,
    one_mul] at e
  exact e.symm

lemma round_hol (hx : x ∈ Aria.zone) : Hol Aurora.round (disc W x) := by
  have j := hol_jac (port_hol x)
  have a := (Aurora.Sound.reg.hol _ hx).comp (port_hol x) (fun _ => port_disc)
  exact (j.transposeZ.mul a).mul j

lemma round_set (hx : x ∈ Aria.zone) (d : y ∈ disc W x) (t φ) :
    Aurora.round (setTF t φ y) = Aurora.round y := by
  change frame (Jac port _) (sky (setTF t φ (port y))) = _
  rw [jac_port_set, yard_stationary hx (port_disc d)]
  rfl

lemma round_sky (hx : x ∈ Aria.zone) : Hol Aurora.round (Aria.skyDisc x) := by
  refine ((round_hol hx).comp (setTF_hol (x 0) (x 1) (Aria.skyDisc x))
    (fun _ => reset_disc)).congr ?_
  intro y d
  have e := round_set hx (reset_disc d) (y 0) (y 1)
  change Aurora.round (setTF _ _ y) = _ at e
  rw [setTF_self] at e
  exact e.symm

omit [AxK.Theory] [ArcTheory] in
lemma round_symm (hx : x ∈ Aria.zone) : (Aurora.round x).IsSymm :=
  frame_symm _ (Aurora.Sound.symm _ hx)

omit [AxK.Theory] [ArcTheory] [Aurora.Sound] in
lemma zone_flip_port (hx : port x ∈ yard) : flipY (port x) ∈ yard :=
  ⟨hx.1, (abs_neg _).trans_le hx.2⟩

lemma round_flip (hx : x ∈ Aria.zone) : frame revY (Aurora.round (flipY x)) =
    Aurora.round x := by
  have e := jac_comp (flipY_at x) (port_at _)
  simp only [port_flip, jac_flipY] at e
  rw [jac_comp (port_at x) (flipY_at _), jac_flipY] at e
  change frame _ (frame _ _) = _
  have r : sky (flipY (port x)) = frame revY (sky (port x)) := by
    rw [frame, revY_transpose, flipY_eq, Aurora.Sound.reflect_y _ hx]
  rw [frame_transfer _ e.symm, port_flip, r]
  rw [frame_frame revY, revY_self, frame_one]
  rfl

lemma round_anti (hx : x ∈ Aria.zone) :
    frame revY (Aurora.round (anti x)) = Aurora.round x := by
  have h : flipY x ∈ Aria.zone := by
    change port (flipY x) ∈ yard
    rw [port_flip]
    exact zone_flip_port hx
  change frame _ (Aurora.round (setTF (x 0) (x 1 + K.pi) (flipY x))) = _
  rw [round_set h mem_disc_self, round_flip hx]

end

lemma rim_zone [Aurora] [Aurora.Sound] (hx : x ∈ Aria.zone) : Rim x := by
  have b := Aurora.Sound.boost_mem (x 3)
  have h := (yard_iff.mp hx).1
  change x 2 + boost (x 3) ∈ _ at h
  have p : Price T.sVal (2*T.sZ) := by zprice [sZ_ex]
  apply p.of_abs_le
  refine le_trans (abs_le.mpr ?_) (le_abs_self _)
  exact ⟨by karith [h.1, b.2, sZ_pos], by karith [h.2, b.1, sZ_pos]⟩

/-! ## Lifting -/

lemma lift_frame {a h : KV 4 → KMat 4 4} {U}
    (ha : LiftsOn a U) (hh : LiftsOn h U) :
    LiftsOn (fun x => frame (a x) (h x)) U := by
  have t : LiftsOn (fun x => (a x)ᵀ) U := .matrix fun i j => ha.entry j i
  exact (t.matMul hh).matMul ha

section
variable [TransferTheory] [FilterTheory] [ArcTheory]

lemma lift_jac {f : KV 4 → KV 4} {U} {p : ℝ} (l : LiftsOn f U)
    (d : ∀ x ∈ U, disc p x ⊆ U)
    (h : ∀ x ∈ U, Hol f (disc p x)) :
    LiftsOn (Jac f) U := by
  have t := l.difZ_local (fun x hx => ⟨d x hx, h x hx⟩)
  apply LiftsOn.matrix
  intro i j
  have a := t.comp (LiftsOn.id.pair (.const (Pi.single j 1))) (U := U)
    (fun _ hx => ⟨hx, trivial⟩)
  exact (a.apply i).congr fun _ hx => (Jac_entry ((h _ hx).at_disc mem_disc_self) i j).symm

variable [Aurora] [AxK.Theory]

lemma lift_round [Aurora.Sound] : LiftsOn Aurora.round Aria.zone := by
  have j := lift_jac port_lift (fun _ _ => Set.subset_univ _) (fun _ _ => port_hol _)
  exact lift_frame (j.mono (Set.subset_univ _))
    (Aurora.Sound.reg.liftsOn.comp (.restrict port_lift _) (fun _ h => h))

variable [Voice] [Beacon] [Loom] [Dress] [Seat] [Voice.OK] [Aurora.OK]
variable [ElemTheory] [Tide.GaugeTheory]

lemma lift_compact (ρ) : LiftsOn compact {x | Here ρ x} := by
  let U := {x | Here ρ x}
  have s : LiftsOn shift U := shift_lift.mono (fun _ h => Here.extAF h)
  have j := lift_jac s (fun _ h _ => Here.near h)
    (fun _ h => (Here.shift_fly h).disc (Here.lower h))
  have w : LiftsOn wrap U := (model_srad.lifts.mono (Set.subset_univ U)).cos.pow 2
  have a : LiftsOn phys U :=
    (w.inv (fun _ h => (Here.wrap_ex h).ne_zero)).smul
      (Voice.OK.chart_and_metric.reg.liftsOn.mono (fun _ => Here.body))
  exact w.smul (lift_frame j (a.comp s (fun _ => Here.shifted)))

lemma lift_stripe : LiftsOn stripe {x | Loft x} := by
  have p := model_polar.lifts.mono (Set.subset_univ {x | Loft x})
  have j := model_polarJac.lifts.mono (Set.subset_univ {x | Loft x})
  have s : LiftsOn Voice.station {x | Here E x} :=
    Aurora.OK.pilot.reg.lifts.comp (.smul (.const _) .id) (fun _ => Here.extAF)
  exact lift_frame j (.smul (.const _) (((lift_compact E).sub s).comp
    (.smul (.const _) p) (fun _ h => h.2)))

lemma lift_foil : LiftsOn foil {x | Rim x} := by
  have a := lift_stripe.comp (.restrict (lift_raise 1) {x | Rim x}) (fun _ => Rim.loft1)
  exact (a.add a).sub (lift_stripe.comp (.restrict (lift_raise 2) _) (fun _ => Rim.loft2))

end

/-! ## The assembled sky -/

open Launch

variable [Voice] [Beacon] [Loom] [Dress] [Aurora] [Tide.GaugeTheory]

def bandSky (x : KV 4) : KMat 4 4 :=
  Aurora.round x + size ^ 2 • foil x

lemma unband (x) : (size^2)⁻¹ • (bandSky x - Aurora.round x) = foil x := by
  rw [bandSky, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ size_pos.ne')]

variable [Aurora.Sound] [Aurora.OK]

omit [Aurora.Sound] in
lemma band_agrees [AxK.Theory] (hx : x ∈ Aria.zone) (h : mark ≤ x 2) :
    bandSky x = (polarJac x)ᵀ * compact (macroAt (polar x)) * polarJac x := by
  have m := Aurora.OK.match_round x hx (by unfold mark at h; karith [h, gap_pos])
  rw [bandSky, m, foil, extend_off h]
  change frame _ _ + _ • frame _ _ = _
  rw [current, ← frame_smul, smul_inv_smul₀ (pow_ne_zero _ size_pos.ne'),
    Voice.station, inner_macro, frame_sub, add_sub_cancel]
  rfl

variable [AxK.Theory] [ArcTheory]

omit [Aurora.OK] in
lemma band_period (hx : x ∈ Aria.zone) (j) (hj : IntK j) :
    bandSky (shiftZ (j * 2 * K.pi) x) = bandSky x := by
  rw [mul_assoc, bandSky, bandSky, foil_period _ j hj,
    show shiftZ (j * (2 * K.pi)) x = setTF (x 0) (x 1 + j * (2 * K.pi)) x from rfl,
    round_set hx mem_disc_self]

variable [Seat] [Voice.OK] [ElemTheory]

lemma band_lift [TransferTheory] [FilterTheory] : LiftsOn bandSky Aria.zone :=
  lift_round.add (.smul (.const _) (lift_foil.mono (fun _ => rim_zone)))

lemma band_hol (hx : x ∈ Aria.zone) : Hol bandSky (Aria.skyDisc x) :=
  (round_sky hx).add (.smul (.const _) (foil_hol (rim_zone hx)))

omit [ArcTheory] [ElemTheory] in
lemma band_symm [Lens] (s : Sure (central Dress.z₀)) (hx : x ∈ Aria.zone) :
    (bandSky x).IsSymm :=
  (round_symm hx).add ((foil_symm s (rim_zone hx)).smul _)

lemma band_anti [Lens] (s : Sure (central Dress.z₀)) (hx : x ∈ Aria.zone) :
    bandSky (shiftZ K.pi (revY *ᵥ x)) = revY * bandSky x * revY := by
  apply anti_of_frame
  rw [← flipY_eq]
  change frame _ (bandSky (anti x)) = _
  rw [bandSky, frame_add, round_anti hx, frame_smul, foil_anti s (rim_zone hx)]
  rfl

lemma band_screw (hx : x ∈ Aria.zone) (j) (hj : IntK j) :
    bandSky (tack j x) = bandSky x := by
  rw [bandSky, bandSky, foil_screw (rim_zone hx) j hj,
    show tack j x = setTF (x 0 + j * Voice.chart.short / size)
      (x 1 + j * Voice.chart.angle) x from rfl, round_set hx mem_disc_self]

/-! ## The seam in `Aria` -/

variable [Aria]
variable (sky_eq : Aria.sky = bandSky)
include sky_eq

omit [Aurora.Sound] [Aurora.OK] [AxK.Theory] [ArcTheory] [Seat] [Voice.OK] [ElemTheory] in
lemma tide_eq (x) : Aria.tide x = foil x := by
  rw [Aria.tide, sky_eq, unband]

lemma signed (hx : x ∈ Aria.zone) : Slant (slope x) Aria.minus x := by
  have e : Aria.minus = extend relief := by
    funext y
    rw [Aria.minus, tide_eq sky_eq, tide_eq sky_eq, extend_relief]
  rw [e]
  exact slant_split (rim_zone hx)

lemma signed_radial (hx : x ∈ Aria.zone) :
    Price Aria.quiet (difZ Aria.minus x radial - slope x) := by
  have e := (signed sky_eq hx).angle _ price_radial
  rwa [radial_apply, one_smul] at e

lemma signed_price (hx : x ∈ Aria.zone) :
    Price Aria.note (difZ Aria.minus x radial) :=
  from_sub ((signed_radial sky_eq hx).mono (by unfold Aria.note Aria.quiet; eprice []))
    (slope_price x)

lemma signed_electric (tone : Aria.tone = Voice.ray)
    (hx : x ∈ Aria.zone) {v n u} (h : Aria.Photon x v n u) :
    Price Aria.quiet (Aria.second x v -
      9 * Tide.ν * Aria.forcing (size * x 0) n u) := by
  have p := photon_price hx.2 h
  have e := p.dotZ ((signed_radial sky_eq hx).mulVec p)
  rw [Matrix.sub_mulVec, dotProduct_sub, add_zero, zero_add, slope, front_null h] at e
  rw [Aria.forcing, Aria.signal, Aria.signal, tone]
  exact e

end

/-!
# Setting the clocks

We specify the clock part of the booth, with the parameters used for
the calibrated body. Also its booster for the polar sky.

-/

open ZoomCalc AxK Wave Wave.Pr Screen Weave
open Cal (Jac)
open scoped Matrix

variable [Request] [Design] [Block]

/-! ## Mass at infinity -/

lemma schwarz_tt (m x) :
    schwarz m x 0 0 = keta 4 0 0 + 2*m*(srad x)⁻¹ := by
  change keta 4 0 0 + (2 * m * (srad x)⁻¹) * (1 * 1) +
    (2*m*(srad x)⁻¹ / (1-2*m*(srad x)⁻¹)) * (0 * 0) = _
  rw [one_mul, mul_one, mul_zero, mul_zero, add_zero]

lemma spin_tt (n) : spinTerm n 0 0 = 0 := by
  change (-2:K) * (1 * 0 + 0 * 1) = 0
  karith

lemma mass_price [AxK.Theory] [Aurora] [Beacon] [Aurora.OK] :
    Price D (Beacon.pilot.mass - 1) := by
  obtain ⟨e, _, b, f⟩ := Aurora.OK.pilot.tail
  let x := polar (vec4 0 0 size⁻¹ 0)
  have r : srad x = size⁻¹ := srad_pol (inv_nonneg.mpr size_pos.le)
  have hx : x ∈ extAF Beacon.pilot.width := Or.inl (by rw [r]; kgrow [size_ex, size_pos])
  have n : sdir x = unit 0 0 := by
    rw [sdir, r]
    dsimp only [x, polar]
    rw [ksp_ktx]
    exact inv_smul_smul₀ (inv_ne_zero size_pos.ne') (unit 0 0)
  have hi : High 0 size := size_ex.price.high E_pos
  have d : Price 0 (e (size, sdir x) 0 0) := (b _
    ⟨hi, by change High _ (sdir x ⬝ᵥ sdir x - 1)
            rw [n, dot_unit, sub_self]; exact .zero⟩).2 0 0
  have h := charge hx Aurora.OK.weather.close (r.symm ▸ size_ex.inv) 0 0
  have a := f x hx (by rwa [r, inv_inv])
  dsimp only at a
  rw [Pi.sub_apply, Matrix.sub_apply, a] at h
  simp only [Matrix.add_apply, Matrix.smul_apply, spin_tt, smul_eq_mul, mul_zero,
    add_zero, schwarz_tt, r, inv_inv, one_mul] at h
  have g := h.sub (((size_ex.pow 3).price.mul d).mono (by eprice []))
  rw [sub_right_comm, add_sub_cancel_right, add_sub_add_left_eq_sub,
    ← sub_mul, ← mul_sub, mul_right_comm] at g
  have c : Low (0+E) (2*size) := by zprice [size_ex]
  have p := c.inv.mul g
  rw [inv_mul_cancel_left₀ c.ne_zero] at p
  exact p.mono (by change D ≤ -(0+E) + (D+E); karith)

/-! ## Ticks -/

abbrev pitch : ℝ := E - s 470
abbrev hall : ℝ := s 875
abbrev beatCount : ℝ := E * (s 220 : ℝ)
abbrev toll : ℝ := -(s 885 : ℝ)

lemma toll_np : toll ≤ 0 := by eprice []

abbrev pre : ℝ := 0.436 * s 600
abbrev cushion : K := mon 10

lemma cushion_pow : ExactPrice 100 (cushion ^ 10) := by
  rw [show (100:ℝ) = (10:ℕ) * (10:ℝ) by karith]
  exact (ExactPrice.mon 10).pow 10

lemma abs_small {p} {x y : K} {q} (h : Price p x) (g : ExactPrice q y)
    (v : 0 ≤ y) (s : q < p) :
    |x| ≤ y :=
  le_trans ((h.high s).abs_lt g.low).le (abs_of_nonneg v).le

lemma tiny_abs {p} {x : K} (h : Price p x) (s : 100 < p) :
    |x| ≤ cushion ^ 10 :=
  abs_small h cushion_pow (pow_nonneg (mon_pos _).le _) s

lemma tiny_val {p} {x : K} (h : Price p x) (s : 100 < p) :
    x ≤ cushion ^ 10 :=
  (le_abs_self _).trans (tiny_abs h s)

lemma tiny_rel {p} {x y : K} {q} (h : Price p x) (g : ExactPrice q y) (v : 0 < y)
    (s : q + 100 < p) : x ≤ y * cushion ^ 10 :=
  (le_abs_self _).trans (abs_small h (g.mul cushion_pow)
    (mul_nonneg v.le (pow_nonneg (mon_pos _).le _)) s)

lemma small_const {p} {x : K} (h : Price p x) (s : 0 < p) : x ≤ 0.001 :=
  (le_abs_self _).trans (abs_small h (by zprice []) (by karith) s)

lemma unit_mem {p} {x : K} (h : Price p (x-1)) (s : 0 < p) :
    x ∈ Set.Icc 0.999 1.001 :=
  ⟨by karith [small_const h.neg s], by karith [small_const h s]⟩

lemma unit_ex {p} {x : K} (h : Price p (x-1)) (s : 0 < p) :
    ExactPrice 0 x := by
  have e := ExactPrice.one.add (h.high s)
  rwa [add_sub_cancel] at e

lemma pre_pos : 0 < pre := by eprice []
lemma pre_big : 100 < pre := by eprice []

section Clock
variable [Beacon] [Voice] [Loom] [Dress]

def clocks : Ticks K where
  m := size
  mass := Beacon.pilot.mass
  period := Voice.chart.period
  gap := Aurora.gap
  rate := Voice.chart.rate
  spin := Voice.chart.spin
  halo := mon hall
  pitch := Voice.chart.lam * mon pitch
  beats := Dress.D
  yaw := Voice.chart.yaw
  lam := Voice.chart.lam
  scale := T.sZ
  start := Voice.chart.lam * (K.pi/2)
  slack := cushion

lemma step_eq [DressBasic] : clocks.step = Voice.chart.short := by
  have d := DressBasic.timing.pos
  change Voice.chart.lam * (Dress.D * K.pi) / Dress.D = _
  rw [short, div_eq_iff d.ne']
  karith

variable [Seat] [Voice.OK]

lemma lam_mem : Voice.chart.lam ∈ Set.Icc 0.999 1.001 :=
  unit_mem Voice.OK.chart_and_metric.lam pre_pos
lemma lam_ex : ExactPrice 0 Voice.chart.lam :=
  unit_ex Voice.OK.chart_and_metric.lam pre_pos
lemma lam_pos : 0 < Voice.chart.lam := lt_of_lt_of_le (by karith) lam_mem.1
lemma short_ex : ExactPrice 0 Voice.chart.short :=
  zero_add (0:ℝ) ▸ lam_ex.mul ExactPrice.pi_const
lemma short_pos : 0 < Voice.chart.short := mul_pos lam_pos K.pi_pos

lemma pitch_ex : ExactPrice pitch clocks.pitch :=
  zero_add pitch ▸ lam_ex.mul (ExactPrice.mon pitch)

lemma pitch_pos : 0 < clocks.pitch := mul_pos lam_pos (mon_pos _)

lemma yaw_int : IntK ((clocks.yaw * clocks.period / clocks.lam) / (2*K.pi)) := by
  change IntK ((Voice.chart.yaw * (Voice.chart.lam * (Dress.D * K.pi)) /
    Voice.chart.lam) / (2*K.pi))
  rw [mul_left_comm, mul_div_cancel_left₀ _ lam_pos.ne', ← mul_assoc,
    mul_div_mul_right _ _ K.pi_ne_zero]
  exact Voice.OK.chart_and_metric.closure

lemma spin_int [DressBasic] : IntK (clocks.spin * clocks.period / (2*K.pi)) := by
  change IntK ((-(Dress.speed.Ω 2 + Voice.chart.yaw) / Voice.chart.lam) *
    (Voice.chart.lam * (Dress.D * K.pi)) / (2*K.pi))
  rw [← mul_assoc, div_mul_cancel₀ _ lam_pos.ne', ← mul_assoc,
    mul_div_mul_right _ _ K.pi_ne_zero,
    show -(Dress.speed.Ω 2 + Voice.chart.yaw) * Dress.D / 2 =
      -(Dress.D/2 * Dress.speed.Ω 2 + Voice.chart.yaw * Dress.D / 2) by karith]
  exact (DressBasic.timing.angle.add Voice.OK.chart_and_metric.closure).neg

lemma period_ex [DressBasic] : ExactPrice (-beatCount) clocks.period := by
  have e := lam_ex.mul (DressBasic.timing.price.mul ExactPrice.pi_const)
  rwa [add_zero, zero_add] at e

section
variable [Aurora] [Aurora.OK] [AxK.Theory]

lemma clocks_tiny : clocks.Tiny where
  mass := tiny_abs mass_price (by eprice [])
  pitch := tiny_val pitch_ex.price (by eprice [])
  scale := tiny_val sZ_ex.price (by eprice [])
  m := tiny_rel size_ex.price pitch_ex pitch_pos (by eprice [])
  gap := tiny_rel gap_ex.price sZ_ex sZ_pos (by eprice [])
  halo := tiny_val (Price.mon hall) (by eprice [])
  yaw := tiny_abs Voice.OK.chart_and_metric.yaw pre_big
  spin := tiny_abs Voice.OK.chart_and_metric.spin pre_big
  lam := tiny_abs Voice.OK.chart_and_metric.lam pre_big
  rate := tiny_abs Voice.OK.chart_and_metric.rate pre_big

variable [DressBasic]

lemma clocks_good : clocks.Good where
  m_pos := size_pos
  m_le := small_const size_ex.price E_pos
  gap_pos := gap_pos
  gap_le := small_const gap_ex.price W_pos
  pitch_pos := pitch_pos
  pitch_le := small_const pitch_ex.price (by eprice [])
  halo_pos := mon_pos hall
  halo_le := small_const (Price.mon hall) (by eprice [])
  scale_pos := sZ_pos
  scale_le := small_const sZ_ex.price shell_pos
  slack_pos := mon_pos 10
  slack_le := small_const (Price.mon 10) (by karith)
  mass_mem := unit_mem mass_price (by eprice [])
  rate_mem := unit_mem Voice.OK.chart_and_metric.rate pre_pos
  lam_mem := lam_mem
  beats_ge := by
    change 2 ≤ Dress.D
    kgrow [DressBasic.timing.pos, DressBasic.timing.price]
  beats_int := DressBasic.timing.even
  period_eq := rfl
  yaw_int := yaw_int
  spin_int := spin_int

lemma clocks_frugal : clocks.Frugal toll where
  data i := by
    have cond {b : Bool} {x y : K} (h : Price toll x) (g : Price toll y) :
        Price toll (bif b then x else y) := by
      cases b
      · exact g
      · exact h
    have t : toll ≤ -beatCount := by eprice []
    rw [Ticks.data]
    refine cond (size_ex.price.mono (toll_np.trans E_pos.le)) ?_
    refine cond ((unit_ex mass_price (by eprice [])).price.mono toll_np) ?_
    refine cond (period_ex.price.mono t) ?_
    refine cond (gap_ex.price.mono (toll_np.trans W_pos.le)) ?_
    refine cond ((unit_ex Voice.OK.chart_and_metric.rate pre_pos).price.mono toll_np) ?_
    refine cond (Voice.OK.chart_and_metric.spin.mono (toll_np.trans pre_pos.le)) ?_

    refine cond ((Price.mon hall).mono (by eprice [])) ?_
    refine cond (pitch_ex.price.mono (by eprice [])) ?_
    refine cond (DressBasic.timing.price.price.mono t) ?_
    refine cond (Voice.OK.chart_and_metric.yaw.mono (toll_np.trans pre_pos.le)) ?_
    refine cond (lam_ex.price.mono toll_np) ?_
    refine cond (sZ_ex.price.mono (toll_np.trans shell_pos.le)) ?_
    refine cond ?_ ((Price.mon 10).mono (toll_np.trans (by karith)))
    exact (lam_ex.price.mul (show Price 0 (K.pi / 2) from by zprice [])).mono
      (by rw [zero_add]; exact toll_np)
  m := size_ex.low.inv.mono (by eprice [])
  period := period_ex.low.inv.mono (by eprice [])
  gap := gap_ex.low.inv.mono (by eprice [])
  pitch := pitch_ex.low.inv.mono (by eprice [])
  halo := (ExactPrice.mon hall).low.inv.mono (by eprice [])
  scale := sZ_ex.low.inv.mono (by eprice [])
  slack := (ExactPrice.mon 10).low.inv.mono (by eprice [])

end

end Clock

/-! ## Booster -/

section
variable [Aurora]

def booster (y : K) := Aurora.boost (fold y)

lemma booster_eq {y : K} (hy : |y| ≤ 2) : booster y = Aurora.boost y := by
  rw [booster, fold_small (hy.trans (by karith))]

lemma booster_stored [AxK.Theory] [ArcTheory] [ElemTheory] [Aurora.Sound] :
    Stored 0 W dummy booster where
  price y := (Aurora.Sound.boost_bound (fold y) 0 (by decide) 0 .zero).mono (by eprice [])
  hol y := (boost_hol _).comp (wrap_fold.hol' W_pos.le y) (wrap_fold.mapsTo W_pos.le y)
  tile _ h y := congrArg Aurora.boost (tiles_fold h y)
  lift := wrap_fold.lift.post boost_lift

end

/-! ## Choosing a peak -/

open Ultra

omit [Request] [Design] [Block] in
private lemma pick (g : ℝ → ℝ) (r : ℝ) :
    let f t := min 1 (max 0 (g t))
    ∃ t, |t| ≤ |r| ∧ ∀ u, |u| ≤ |r| → f u ≤ 2 * f t := by
  intro f
  let U := {t : ℝ | |t| ≤ |r|}
  have z : (0:ℝ) ∈ U := (abs_zero.trans_le (abs_nonneg r))
  have b : BddAbove (f '' U) :=
    ⟨1, by rintro _ ⟨t, _, rfl⟩; exact min_le_left ..⟩

  rcases le_or_gt (sSup (f '' U)) 0 with h|h
  · have p : 0 ≤ f 0 := le_min zero_le_one (le_max_left ..)
    exact ⟨0, z, fun u hu => (le_csSup b ⟨u, hu, rfl⟩).trans (by karith [h, p])⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, k⟩ := exists_lt_of_lt_csSup
      (show (f '' U).Nonempty from ⟨_, 0, z, rfl⟩) (half_lt_self h)
    exact ⟨t, ht, fun u hu => (le_csSup b ⟨u, hu, rfl⟩).trans (by karith [k])⟩

lemma peak {f : K → K} (l : Lifts f) (b : ∀ t, f t ∈ Set.Icc 0 1) (r : K) :
    ∃ t, ∀ u, |u| ≤ r → f u ≤ 2 * f t := by
  obtain ⟨g, h⟩ := l
  have a {x : Hy ℝ} {u : K} (hx : Reads u x) : Reads (f u) (min 1 (max 0 (g x))) := by
    have d := Reads.one.min (Reads.zero.max (h (Set.mem_univ u) hx))
    rwa [max_eq_right (b u).1, min_eq_right (b u).2] at d
  obtain ⟨y, hy⟩ := exists_reads (r + 1)
  let x : Hy ℝ := (pick g y).choose
  have hx : Moderate x := hy.moderate.of_bound (.of_abs_le
    (.of_forall (pick g y).choose_spec.1))
  refine ⟨K.of x, fun u v => (a (.rep u)).le ((Reads.ofNat 2).mul (a hx.reads)) ?_⟩
  exact ((Reads.rep u).abs.ev_lt hy (by karith [v])).mono fun d =>
    (pick g y).choose_spec.2 _ (d.le.trans (le_abs_self _))

lemma periodic_peak {f : K → K} (l : Lifts f) (b : ∀ t, f t ∈ Set.Icc 0 1)
    {p : K} (hp : 0 < p) (r : ∀ u j, IntK j → f (u + j*p) = f u) :
    ∃ t, ∀ u, f u ≤ 2 * f t := by
  obtain ⟨t, h⟩ := peak l b p
  refine ⟨t, fun u => ?_⟩
  obtain ⟨j, g, h₁, h₂⟩ := IntK.exists_floor (u/p)
  rw [← r u _ g.neg]
  exact h _ (abs_le.mpr ⟨by karith [(le_div_iff₀ hp).mp h₁, hp],
    by karith [(div_lt_iff₀ hp).mp h₂]⟩)

variable [Beacon] [Voice] [Loom] [Dress] [Seat] [Voice.OK]

lemma ray_peak :
    let f u := K.sqrt (Voice.ray u ⬝ᵥ Voice.ray u)
    ∃ t, ∀ u, f u ≤ 2 * f t := by
  intro f
  refine periodic_peak ?_ ?_ short_pos
    (fun u j h => congrArg K.sqrt (Voice.OK.ray_repeat u j h))
  · have l := Voice.OK.ray_reg.liftsOn
    exact LiftsOn.sqrt (.sum (f := fun i u => Voice.ray u i * Voice.ray u i) (fun i _ => (l.apply i).mul (l.apply i)))
  · intro t
    have p := (Voice.OK.foggy t).price
    exact ⟨K.sqrt_nonneg _, small_const ((p.dotZ p).sqrt) (by eprice []) |>.trans (by karith)⟩

/-! ## The performance independently of choice of chart and wall -/

variable [Aurora] [Tide.GaugeTheory]

abbrev singing (w : Weave) (wall : KV 4 → K) (time : KV 4 → KV 4) : Aria where
  chart := w
  booth := { clocks with wall, T := time, boost := booster, freq := fun _ => 0 }
  sky := bandSky
  tone := Voice.ray

variable [Aurora.OK] [Aurora.Sound] [ArcTheory] [AxK.Theory] [ElemTheory]

open Launch

theorem singing_sound [DressBasic] [Lens] [GenericAPI.SizeTheory]
    [TransferTheory] [FilterTheory] (s : Sure (central Dress.z₀)) (w wall time) :
    letI := singing w wall time
    Aria.Sound := by
  let := singing w wall time
  have e : Aria.sky = bandSky := rfl
  exact {
    ticks := clocks_good
    tiny := clocks_tiny
    m_eq := rfl
    scale_eq := rfl
    gap_eq := rfl
    slack_eq := rfl
    frugal := clocks_frugal
    boost := booster_stored
    boost_eq := fun _ => booster_eq
    lift := band_lift
    hol := fun _ => band_hol
    symm := fun _ => band_symm s
    periodic := fun _ => band_period
    screw := fun x hx j hj => by
      rw [show Aria.booth.step = Voice.chart.short from step_eq, mul_assoc]
      exact band_screw hx j hj
    antipode := fun _ => band_anti s
    bound := fun x hx => by
      rw [tide_eq e]
      exact foil_price (rim_zone hx)
    horizontal := fun t => (Voice.OK.foggy t).horiz
    regular := Voice.OK.ray_reg
    price := fun t => (Voice.OK.foggy t).price

    nonzero := by
      obtain ⟨t, h⟩ := Voice.OK.ray_low
      exact ⟨t, le_trans (by kgrow []) h⟩
    peak := ray_peak
    value := fun _ hx => (signed e hx).price
    radial := fun _ => signed_price e
    tangent := fun x hx v hv d => by
      have p := (signed e hx).angle v hv
      rwa [d, zero_smul, sub_zero] at p
    electric := ⟨9 * Tide.ν, by karith [Tide.GaugeTheory.ν_bounds.1],
      by karith [Tide.GaugeTheory.ν_bounds.2], fun _ hx _ _ _ => signed_electric e rfl hx⟩
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tune
