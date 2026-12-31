module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.LongAndShortItineraries
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcVariation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Books

/-!
# Pricing on the journeys (Paper III, §RO)

* `Ticket`: an arc through one of the two journeys. We'll measure
  variation as well as size along the arc (two `Fare` prices: `TwinFare`).
* `arg`, `cov`: scaling of arguments and covectors. At depth r,
  use label coordinates adapted to the pre-script deformation.
* `Key`: label phase (we use the lattice data whether or not
  this is an actually booked slope). Identify a two-sided price
  on the scaled covector in terms of the slope.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback PolarPhase Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

open Journey Pulse Material
variable [Scale]

/-! ## Arcs -/

namespace Journey.Line
variable (l : Line)

@[simp] theorem centerX : l.X 0 = l.x := by simp [X]
@[simp] theorem centerT : l.T 0 = l.t := by simp [T]

theorem spatial (h : l.w = 0) (z) : l.T z = l.t := by simp [T, h]
theorem temporal (h : l.v = 0) (z) : l.X z = l.x := by simp [X, h]

def freeze (s : 𝓡) : Line := ⟨l.x, s, l.v, 0⟩
@[simp] theorem freeze_X (s z) : (l.freeze s).X z = l.X z := rfl
@[simp] theorem freeze_T (s z) : (l.freeze s).T z = s := by simp [T, freeze]

/-- A temporal line. -/
def day (x : AsymptoticVector3) (t w : 𝓡) : Line := ⟨x, t, 0, w⟩

@[simp] theorem day_X (x t w z) : (day x t w).X z = x := by simp [day, X]
@[simp] theorem day_T (x t w z) : (day x t w).T z = t + z * w := rfl

variable [p : Params]

theorem static {l} (h : Line.w l = 0) : l.discount = (pr 400)⁻¹ := by
  simp [discount, h]

theorem nonneg : 0 ≤ l.discount := (inv_pos.mpr (Real.exp_pos _)).le

variable [Separated p]

theorem floor : (pr 400)⁻¹ ≤ l.discount := by
  unfold discount; split <;> tfast

theorem ceiling : l.discount ≤ (pr 326.3)⁻¹ := by
  unfold discount; split <;> tfast

end Journey.Line

section

variable [p : Params] [Farm]

/-- A good journey for pricing. -/
structure Trip (j : Journey) : Prop where
  ok : j.OK
  cap : j.cap ⊆ ball 406.2
  zero : 0 ∈ j.cap

/-- Material or temporal arc on a journey. Material arcs vary the
label, temporal arcs vary the time. `fast` restricts the time widths;
`r` records the depth. -/
structure Ticket (j : Journey) (fast : Bool) (l : Line) (r : ℝ) : Prop
    extends Trip j, j.ArcAt fast l where
  depth : j.depth l.t = r

variable {j : Journey} {fast : Bool} {l : Line} {r : ℝ}

section
variable [Plan] [Planned]

theorem short_trip : Trip short where
  ok := Planned.short_ok
  cap := Planned.ball_eq.subset
  zero := Planned.ball_eq.symm.subset (by
    show ‖(0 : AsymptoticVector3)‖ < (pr 406.2)⁻¹
    rw [norm_zero]; exact inv_pos.mpr (Real.exp_pos _))

theorem long_trip : Trip long where
  ok := Planned.long_ok
  cap := Planned.lanes_eq.subset.trans inter_subset_left
  zero := Planned.lanes_eq.symm.subset ⟨short_trip.cap short_trip.zero, by
    show ‖(0 : 𝓡)‖ < (pr 422)⁻¹
    rw [norm_zero]; exact inv_pos.mpr (Real.exp_pos _)⟩

end

namespace Trip
variable (h : Trip j)
include h

theorem wide [Separated p] {t} (ht : t ∈ j.U) (k) :
    j.width k t ⊆ j.width false t := by
  cases k
  · exact .rfl
  intro w hw
  have b := h.ok.band false
  exact b.small ht (((h.ok.band true).norm_le ht hw).trans_lt
    ((h.ok.tight _ ht).trans_lt (div_lt_self (b.pos ht) (by tfast))))

theorem day {x t w} (hx : x ∈ Journey.W) (ht : t ∈ j.U) (hw : w ∈ j.width fast t) :
    Ticket j fast (Line.day x t w) (j.depth t) :=
  ⟨h, ⟨hx, ht, .inr ⟨rfl, hw⟩⟩, rfl⟩

theorem center (fast) {x t} (hx : x ∈ Journey.W) (ht : t ∈ j.U) :
    Ticket j fast (Line.day x t 0) (j.depth t) :=
  h.day hx ht ((h.ok.band _).zero ht)

theorem openU : IsOpen j.U := (h.ok.band false).openRep.isOpen

theorem before {t} (ht : t ∈ j.U) : uIcc j.start t ⊆ j.U :=
  h.ok.ord.uIcc_subset h.ok.start ht

theorem short_diff {s t} (hs : s ∈ j.U) (ht : t ∈ j.U) :
    ‖t - s‖ ≤ 1 := by trop [h.ok.small _ ht, h.ok.small _ hs]

end Trip

namespace Ticket
variable (h : Ticket j fast l r)
include h

theorem one : 1 ≤ r :=
  (h.ok.high _ h.time).trans_eq h.depth

theorem width : l.w ∈ j.width fast l.t := by
  rcases h.kind with a | a
  · rw [a.1]; exact (h.ok.band fast).zero h.time
  exact a.2

theorem dir : l.v ∈ j.cap := by
  rcases h.kind with a | a
  · exact a.2
  rw [a.1]; exact h.zero

theorem small : ‖l.v‖ < (pr 406.2)⁻¹ := h.cap h.dir

theorem freeze {s} (hs : s ∈ j.U) : Ticket j fast (l.freeze s) (j.depth s) :=
  ⟨h.toTrip, ⟨h.space, hs, .inl ⟨rfl, h.dir⟩⟩, rfl⟩

variable [Separated p]

theorem widen : Ticket j false l r :=
  ⟨h.toTrip, ⟨h.space, h.time, h.kind.imp_right (fun a =>
    ⟨a.1, h.toTrip.wide h.time fast h.width⟩)⟩, h.depth⟩

theorem same {z} (hz : z ∈ MovingDomain.slit) : (j.band false).same l.t (l.T z) :=
  (h.ok.band false).same_slit h.time h.widen.width hz

theorem in_time {z} (hz : z ∈ MovingDomain.slit) : l.T z ∈ j.U :=
  (h.ok.band false).mem h.time (h.same hz)

theorem base : j.Base l r :=
  h.depth ▸ h.ok.base l h.widen.toArcAt

theorem fee : ‖l.w‖ ≤ (pr 326.5)⁻¹ :=
  ((h.ok.band false).norm_le h.time h.widen.width).trans (h.ok.span _ h.time)

theorem cheap : ‖l.w‖ ≤ 1 := h.fee.trans (by tfast)

theorem discount : ‖l.w‖ ≤ l.discount := by
  by_cases hw : l.w = 0
  · simpa only [hw, norm_zero] using l.nonneg
  rw [Line.discount, ite_eq_left hw]
  exact h.fee.trans (by tfast)

end Ticket

/-! ## Material arcs -/

variable [Separated p] [YardLaws]

theorem ride {x v : AsymptoticVector3} (hx : x ∈ Journey.W)
    (hv : ‖v‖ < (pr 405)⁻¹) {z} (hz : z ∈ MovingDomain.slit) :
    x + z • v ∈ Journey.W :=
  YardLaws.add hx (by trop [MovingDomain.norm_le_of_slit hz, hv])

theorem Ticket.in_space (h : Ticket j fast l r) {z}
    (hz : z ∈ MovingDomain.slit) : l.X z ∈ Journey.W :=
  ride h.space (h.small.trans (by tfast)) hz

theorem land_ball {a} (ha : (pr a)⁻¹ ≤ (pr 405)⁻¹) : (land (ball a)).OK :=
  MovingDomain.plate_ok ((continuous_norm.tendsto 0).eventually
    (gt_mem_nhds (by rw [norm_zero]; exact inv_pos.mpr (Real.exp_pos _))))
    (fun _ hx _ hv _ => ride hx (lt_of_lt_of_le hv ha))

end

section

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [Farm] {j : Journey}

/-- Regularity used to integrate along the journey. -/
abbrev Journey.Joint (j : Journey) (f : AsymptoticVector3 → 𝓡 → Y) :=
  NearlyInternalOn (fun q => f q.1 q.2) (W ×ˢ j.U)

theorem Journey.Joint.along {f : AsymptoticVector3 → 𝓡 → Y}
    (hf : j.Joint f) {x} (hx : x ∈ W) : NearlyInternalOn (f x) j.U :=
  hf.holdLeft hx

variable [p : Params] [Separated p] [YardLaws]
  {fast : Bool} {l : Line} {r A : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]

namespace Ticket

variable (h : Ticket j fast l r)
include h

/-- From the wider spatial arcs to either kind of ticket. -/
theorem borrow {f : AsymptoticVector3 → Y}
    (hf : MovingDomain.LineExtensionBound (land (ball 405)) f A) :
    MovingDomain.TwinFare l.discount (fun z => f (l.X z)) A := by
  let c := unitAt 400
  have hc : c ≠ 0 := norm_pos_iff.mp (by trop)
  have hv : ‖c • l.v‖ < (pr 405)⁻¹ := by trop [h.small]
  have k := hf.fare ((land_ball le_rfl).ray h.space hv)
  exact (TwinFare.shrink (c := c⁻¹) k (by tfast) (by trop [l.floor])).congr
    (fun _ _ => by simp [Line.X, smul_smul, hc])

/-! ## Prices for integrals -/

variable {a : 𝓡} {f : AsymptoticVector3 → 𝓡 → Y}

/-- Endpoint variation in time is inexpensive; spatial
variation has to be priced all along the integration interval. -/
theorem twin_intervalIntegral (ha : a ∈ j.U) {e : ℝ} (he : ‖l.w‖ ≤ e)
    (hn : j.Joint f)
    (here : Fare (fun z => f (l.X z) (l.T z)) A)
    (early : ∀ s ∈ uIcc a l.t, MovingDomain.TwinFare e (fun z => f (l.X z) s) A) :
    MovingDomain.TwinFare e (fun z => intervalIntegral a (l.T z) (f (l.X z))) A := by
  have hd := h.toTrip.short_diff ha h.time
  rcases h.kind with ⟨hw, -⟩ | ⟨hv, -⟩
  · simp only [l.spatial hw]
    have u : NearlyInternalOn (fun q => (l.X q.1, q.2)) (MovingDomain.slit ×ˢ uIcc a l.t) := by
      unfold Line.X; fun_prop
    exact (TwinFare.integrate (f := fun z => f (l.X z))
      (hn.comp u (fun _ hq => ⟨h.in_space hq.1, h.ok.ord.uIcc_subset ha h.time hq.2⟩)) early).mono
      (mul_le_of_le_one_left here.nonneg hd)
  · simp only [l.temporal hv] at *
    exact TwinFare.primitive h.ok.ord ha (hn.along h.space) here (fun _ => h.in_time)
      (fun s hs => (early s hs).center) hd he h.cheap

theorem fare_intervalIntegral (ha : a ∈ j.U)
    (hn : j.Joint f)
    (here : Fare (fun z => f (l.X z) (l.T z)) A)
    (early : ∀ s ∈ uIcc a l.t, Fare (fun z => f (l.X z) s) A) :
    Fare (fun z => intervalIntegral a (l.T z) (f (l.X z))) A :=
  (h.twin_intervalIntegral ha h.cheap hn here fun s hs => .of_fare (early s hs)).fare

end Ticket
end

/-! ## Scaling

Label gauge diag(r, r, r⁻²) at depth r. When the depth
changes the price loss is predictable, in particular carrying
prices from greater depth to lesser. -/

open Geo

section

variable {r s : ℝ}

/-- Argument in this basis. -/
def arg (r : ℝ) (v : AsymptoticVector3) := (scale r)⁻¹ *ᵥ v

/-- Covector in the dual basis. -/
def cov (r : ℝ) (v : AsymptoticVector3) := (scale r)ᵀ *ᵥ v

theorem mul_arg (r : ℝ) (F : AsymptoticMatrix3) (v : AsymptoticVector3) :
    bar r F *ᵥ arg r v = F *ᵥ v := by
  rw [arg, mulVec_mulVec, bar_unscale]

theorem mul_cov (r : ℝ) (F : AsymptoticMatrix3) (v : AsymptoticVector3) :
    (bar r F)⁻¹ᵀ *ᵥ cov r v = F⁻¹ᵀ *ᵥ v := by
  rw [cov, mulVec_mulVec, ← transpose_mul, scale_inv_bar]

theorem cov_arg (r : ℝ) (u v : AsymptoticVector3) :
    cov r u ⬝ᵥ arg r v = u ⬝ᵥ v := by
  rw [cov, arg, dotProduct_comm, dotProduct_transpose_mulVec,
    mulVec_mulVec, mul_nonsing_inv _ (by simp), one_mulVec]

/-- Carry a vector price to a smaller depth. -/
theorem arg_shift (r s : ℝ) (v : AsymptoticVector3) :
    arg r v = ((scale r)⁻¹ * scale s) *ᵥ arg s v := by
  rw [arg, arg, mulVec_mulVec, mul_assoc, mul_nonsing_inv _ (by simp), mul_one]

theorem cov_shift (r s : ℝ) (v : AsymptoticVector3) :
    cov r v = ((scale s)⁻¹ * scale r)ᵀ *ᵥ cov s v := by
  rw [cov, cov, mulVec_mulVec, ← transpose_mul, ← mul_assoc,
    mul_nonsing_inv _ (by simp), one_mul]

private theorem rate (hr : 0 < r) (hs : 0 < s) :
    ‖(scale r)⁻¹ * scale s‖ ≤ max (s / r) ((r / s) ^ 2) := by
  rw [scale_inverse, scale, diagonal_mul_diagonal, norm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  rw [← inv_mul_eq_div, div_pow, div_eq_mul_inv]
  simp [Fin.forall_fin_succ, norm_rod hr, norm_rod hs]

theorem arg_rate (hr : 1 ≤ r) (hs : r ≤ s) :
    ‖(scale r)⁻¹ * scale s‖ ≤ s / r :=
  (rate (by trop [hr]) (by trop [hr, hs])).trans (by trop [hr, hs])

theorem cov_rate (hr : 1 ≤ r) (hs : r ≤ s) :
    ‖((scale s)⁻¹ * scale r)ᵀ‖ ≤ (s / r) ^ 2 := by
  rw [norm_transpose]
  exact (rate (by trop [hr, hs]) (by trop [hr])).trans (by trop [hr, hs])

theorem arg_horizontal {v : AsymptoticVector3} (h : v 2 = 0) (r : ℝ) :
    arg r v = (rod r)⁻¹ • v := by
  funext i
  rw [arg, scale_inverse, mulVec_diagonal]
  fin_cases i <;> simp [h]

theorem norm_arg_Z (hr : 0 < r) : ‖arg r Polar.Z‖ = r ^ 2 := by
  rw [arg, scale_inverse, Polar.Z, asymptoticUnitVec, diagonal_mulVec_single, Pi.norm_single]
  simp [norm_rod hr]

theorem norm_cov_Z (hr : 0 < r) : ‖cov r Polar.Z‖ = (r ^ 2)⁻¹ := by
  rw [cov, scale, diagonal_transpose, Polar.Z,
    asymptoticUnitVec, diagonal_mulVec_single, Pi.norm_single]
  simp [norm_rod hr]

private theorem horizontal_lineExtensionBound {S : MovingDomain.Sheet AsymptoticVector3}
    {f : AsymptoticVector3 → AsymptoticVector3} {A : ℝ}
    (hf : MovingDomain.LineExtensionBound S f A) (hz : ∀ x, f x 2 = 0) (hr : 1 ≤ r) :
    MovingDomain.LineExtensionBound S (fun x => arg r (f x)) (A / r) := by
  simp only [arg_horizontal (hz _)]
  jets
  rw [norm_inv, norm_rod (zero_lt_one.trans_le hr), inv_mul_eq_div]

theorem y_hor (x) : (E.frame x).y 2 = 0 := by
  simp [E.frame, GramTriple.y, Polar.R, Polar.dr]

theorem d_hor (x) : (E.frame x).d 2 = 0 := by
  simp [E.frame, GramTriple.d, Polar.D]

end

/-! ## Phase keys

Slope, tilt, reference wave.
We don't require the slope parameter to lie on the finite mesh.
-/

variable [p : Params]

/-- Slope index and tilt. -/
structure Key where
  j : 𝓡
  c : 𝓡

namespace Key
variable (w : Key)

/-- Phase covector at label x. -/
def k (x) := grid.wave (E.frame x) w.j w.c

def slope := w.j / grid.m

/-- Pairs the phase with y-axis of the E flag.
On booked slopes this is 1 up to a very small lattice twist. -/
def ν := grid.ν w.j

/-- Depth price of the key. -/
def fee (r : ℝ) := max r (‖w.slope‖ / r ^ 2)

theorem fee_one {r} (hr : 1 ≤ r) : 1 ≤ w.fee r := le_max_of_le_left hr

theorem k_eq (x) : w.k x =
    let R := E.frame x
    w.ν • R.ky - w.slope • R.kx + (w.c * grid.α) • R.kd := by
  dsimp only [k, Lattice.wave, ν, Lattice.ν, slope]
  module

structure Good : Prop where
  ν : ‖w.ν‖ = 1
  turn : w.c = 0 ∨ w.c = 1 ∨ w.c = -1

/-- As used for the strong strokes. -/
structure Firm : Prop extends w.Good where
  straight : w.c = 0
  mild : ‖w.slope‖ ≤ 1

theorem Good.ν_ne {w} (hw : Key.Good w) : w.ν ≠ 0 :=
  norm_pos_iff.mp (hw.ν.symm ▸ zero_lt_one)

theorem Firm.fee_eq {w} (hw : Key.Firm w) {r} (hr : 1 ≤ r) : w.fee r = r :=
  max_eq_left (by trop [hr, hw.mild])

theorem Good.tilt_int {w} (hw : Key.Good w) : w.c ∈ cInt := by
  rcases hw.turn with e | e | e <;> simp [e]

theorem Good.tilt_norm {w} (hw : Key.Good w) : ‖w.c‖ ≤ 1 := by
  rcases hw.turn with e | e | e <;> simp [e]

theorem Good.tilt [Separated p] {w} (hw : Key.Good w) : ‖w.c * grid.α‖ ≤ 1 := by
  trop [hw.tilt_norm, grid_good.tilt]

end Key

variable [Farm] [Separated p] [Plan] [Planned] [Kit] {x : AsymptoticVector3} {w : Key}

theorem frame_sign (hx : x ∈ Journey.W) : (E.frame x).Ω = -1 :=
  (Kit.axes.frameE x (Planned.zone hx)).1

theorem frame_valid (hx : x ∈ Journey.W) : (E.frame x).Valid := by
  rw [GramTriple.Valid, frame_sign hx]; simp

theorem kx_eq (hx : x ∈ Journey.W) : (E.frame x).kx = Polar.Z :=
  (Kit.axes.frameE x (Planned.zone hx)).2.1

theorem ky_eq (hx : x ∈ Journey.W) : (E.frame x).ky = -Polar.dr x :=
  (Kit.axes.frameE x (Planned.zone hx)).2.2.1

theorem kd_eq (hx : x ∈ Journey.W) : (E.frame x).kd = Polar.dφ x :=
  (Kit.axes.frameE x (Planned.zone hx)).2.2.2

namespace Key

theorem eval_x (w : Key) (hx : x ∈ Journey.W) :
    w.k x ⬝ᵥ (E.frame x).x = -w.slope :=
  grid.wave_x (frame_valid hx) _ _

theorem eval_y (w : Key) (hx : x ∈ Journey.W) :
    w.k x ⬝ᵥ (E.frame x).y = w.ν :=
  grid.wave_y (frame_valid hx) _ _

theorem eval_d (w : Key) (hx : x ∈ Journey.W) :
    w.k x ⬝ᵥ (E.frame x).d = w.c * grid.α :=
  grid.wave_d (frame_valid hx) _ _

theorem off (hc : w.c = 0) (hx : x ∈ Journey.W) :
    w.k x ⬝ᵥ (E.frame x).d = 0 := by rw [w.eval_d hx, hc, zero_mul]

theorem Good.ne (hw : w.Good) (hx : x ∈ Journey.W) : w.k x ≠ 0 :=
  grid.ne_zero hw.ν_ne (frame_valid hx) _

end Key

/-! ### Material prices of the axes and waves

On the label scale, horizontal vectors cost an extra factor
1/r; vertical covectors cost 1/r². The latter is important
even in judging how much a large slope raises the wave price.
The resulting price is sharp up to small powers: `lower`.
-/

variable {r : ℝ} [YardLaws]

omit [Kit] in
theorem axis_lineExtensionBound {f} (hf : Priced f) :
    MovingDomain.LineExtensionBound (land (ball 405)) f (pr 291) := by
  refine MovingDomain.lineExtensionBound_plate_of_cjet (land_ball le_rfl) ?_ (Real.exp_pos _).le
    (hf.reg.mono Planned.zone) (fun _ hx => hf.jet _ (Planned.zone hx))
  intro v hv
  refine ⟨unitAt 300, by trop, ?_⟩
  rw [elbow, Metric.mem_closedBall, dist_zero_right]
  change ‖_‖ < _ at hv
  trop [hv]

theorem y_lineExtensionBound : MovingDomain.LineExtensionBound
    (land (ball 405)) (fun x => (E.frame x).y) (pr 291) :=
  (axis_lineExtensionBound Kit.axes.R_price).neg

theorem y_arg (hr : 1 ≤ r) :
    MovingDomain.LineExtensionBound (land (ball 405)) (fun x => arg r (E.frame x).y) (pr 291 / r) :=
  horizontal_lineExtensionBound y_lineExtensionBound y_hor hr

theorem d_arg (hr : 1 ≤ r) :
    MovingDomain.LineExtensionBound (land (ball 405)) (fun x => arg r (E.frame x).d) (pr 291 / r) :=
  horizontal_lineExtensionBound (axis_lineExtensionBound Kit.axes.D_price) d_hor hr

theorem Key.Good.wave (hw : w.Good) (hr : 1 ≤ r) :
    MovingDomain.LineExtensionBound (land (ball 405))
      (fun x => cov r (w.k x)) (pr 291 * w.fee r) := by
  apply LineExtensionBound.congr (f := fun x =>
    w.ν • ((scale r)ᵀ *ᵥ -Polar.dr x)
      - w.slope • cov r Polar.Z
      + (w.c * grid.α) • ((scale r)ᵀ *ᵥ Polar.dφ x))
  · jets [axis_lineExtensionBound Kit.axes.dr_price, axis_lineExtensionBound Kit.axes.phi_price]
    rw [norm_transpose, norm_smul, norm_cov_Z (zero_lt_one.trans_le hr)]
    unfold Key.fee
    trop [norm_scale_le hr, hw.ν, hw.tilt, hr]
  · intro x hx
    simp only [Key.k_eq, kx_eq hx, ky_eq hx, kd_eq hx, cov, mulVec_add, mulVec_sub, mulVec_smul]

theorem Key.Good.lower (hw : w.Good) (hx : x ∈ Journey.W) (hr : 1 ≤ r) :
    w.fee r ≤ pr 291 * ‖cov r (w.k x)‖ := by
  have h (v) := norm_dotProduct_le (cov r (w.k x)) (arg r v)
  simp only [cov_arg] at h
  apply max_le
  · have a := h (E.frame x).y
    rw [w.eval_y hx, hw.ν] at a
    trop [a, (y_arg hr).bound hx, hr]
  · have a := h (E.frame x).x
    rw [w.eval_x hx, norm_neg, show (E.frame x).x = Polar.Z from rfl,
      norm_arg_Z (zero_lt_one.trans_le hr)] at a
    trop [a, hr]

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
