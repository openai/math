module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Dock
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.GaugeEstimate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProofsFilm

/-!
# Gauges for spatial and temporal poses

Specialize the frame & clock toolkit (`LeadingFrame.GaugeEstimate`) to the
receipts and prices of `MeterLaw`. Earlier (deep excursion) vs
late active times, scalar vs arc control, and cheaper or more
expensive receipts:

* `envelope`, `ribbon`, `exposure`: on a temporal pose
  (one seat), from pointwise to temporal arc prices;
* `frost`: low-width test; scalar pole stability;
* `Loft`: pose variation on spatial arcs, through all times of
  a launch. Both gallery (Q full aperture) and short-launch
  labels use these prices;
* `here`: clock costs using the short launch.

Combine in Gauge.Step.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame.Stamp.Almanac

open Wire HarmonicTransfer Analysis.AsymptoticField MovingDomain Orr Set Matrix
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## Size budgets and temporal poses -/
section

variable [Params] [FarApart] (a : Almanac)

/-- Small losses on arcs; fit inside the scalar loss. -/
def tax := a.posted ^ 1000000

lemma base :
    1 ≤ a.posted ∧ a.posted ^ 1000000 ≤ a.tax ∧ a.tax ^ 2 < a.loss ∧ a.loss ≤ a.b := by
  unfold tax posted loss b
  cases a.tier <;> refine ⟨?_, le_rfl, ?_, ?_⟩ <;> tfast

lemma slips :
    (0 ≤ a.ink ∧ a.ink ≤ a.loss⁻¹) ∧ (0 ≤ a.contrast ∧ a.contrast ≤ a.loss⁻¹) := by
  unfold contrast ink loss
  cases a.tier <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> tfast

lemma late_cost :
    1 ≤ a.late ∧ a.late ^ 2 ≤ a.b ∧ a.loss * a.late ^ 100 ≤ a.lateFee ∧
    a.lateFee ^ 1000000 ≤ rateH a.d := by
  unfold late lateFee loss b rateH tier
  cases a.d.tier <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> tfast

lemma clock_cost :
    a.tax * a.b ^ 2 ≤ a.cap ∧ (a.contrast * a.tax) * a.cap ≤ a.drift := by
  unfold tax cap posted contrast b drift
  cases a.tier <;> constructor <;> tfast

lemma world : a.b ≤ a.top ∧ a.h ≤ a.b ^ 2 := by
  unfold top h b
  cases a.tier <;> constructor <;> tfast

/-- Launch profile at depth r. -/
abbrev page (r : ℝ) : Chart where
  r := r
  Y := rise a.h r
  c := a.posted
  b := a.b
  k := a.tax

lemma page_ok {r} (hr : 1 ≤ r) : (a.page r).OK where
  base := ⟨hr, a.base.1, le_rfl, by trop [a.base]⟩
  column := ⟨le_max_left .., max_le_max_left _ a.world.2⟩

variable {r : ℝ}

lemma due {ε} (le : ε ≤ a.loss⁻¹ * a.posted) : ε * a.tax < 1 := by
  rcases le_total 0 ε with h | h
  · trop [a.base, le, h]
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by trop [a.base])).trans_lt zero_lt_one

lemma usable : 1 ≤ a.posted ∧ a.posted ≤ a.lateFee ∧
    1 < a.lateFee ∧ a.lateFee ^ 1000000 ≤ rateH a.d := by
  refine ⟨a.base.1, ?_, ?_, a.late_cost.2.2.2⟩ <;> trop [a.base, a.late_cost]

lemma coarse (hr : 1 ≤ r) : 1 ≤ (a.page r).m ∧ (a.page r).m ≤ r ^ 3 := by
  refine ⟨(a.page r).ok_m, ?_⟩
  unfold Chart.m
  trop [hr, a.base]

lemma pace (hr : 1 ≤ r) : (a.page r).pace ≤ a.b ^ 2 := by
  unfold Chart.pace Chart.m
  trop [hr, a.base]

lemma slope (hr : 1 ≤ r) : (a.page r).slope ≤ a.b ^ 3 := by
  trop [(a.page_ok hr).leverage, (a.page_ok hr).column, a.base, hr, (a.page r).ok_m]

lemma late_slope (hr : 1 ≤ r) (le : r ≤ a.late) : (a.page r).slope ≤ a.b ^ 2 := by
  trop [a.world.2, hr, le, a.late_cost, (a.page r).ok_m]

variable {a}

lemma speed {v : GramTriple} (h : Value (a.page r) v) : ‖v.shape.Q‖ ≤ a.tax * a.b ^ 2 :=
  h.Q.1.trans (mul_le_mul_of_nonneg_left (a.pace h.ok.base.1) (by trop [a.base]))

lemma Span.diameter {D : Set 𝓡} {depth : 𝓡 → ℝ} {top} (span : Span depth D top)
    {t u} (ht : t ∈ D) (hu : u ∈ D) : ‖t - u‖ ≤ 1 := by
  trop [Ports.norm_hours (span.hours ht), Ports.norm_hours (span.hours hu)]

lemma clock {D : Set 𝓡} {depth : 𝓡 → ℝ} {top} {s : Seat} (good : s.Good D)
    (span : Span depth D top) (h : ∀ t ∈ D, Value (a.page (depth t)) (s.frame t))
    {t : 𝓡} (ht : t ∈ D) : ‖s.time t‖ ≤ a.tax * a.b ^ 2 :=
  have sub := span.ord.uIcc_subset good.launch ht
  norm_intervalIntegral_le_short (good.shape.fst.fst.ni.mono sub) (span.diameter ht good.launch)
    (fun _ ht => speed (h _ (sub ht)))

variable {T δ : ℝ}

lemma shallow_inverses {v : 𝓡 → GramTriple} (h : Quote (a.page r) δ v)
    (le : a.tax * r ≤ T) :
    Fare (fun z => (v z).shape.D⁻¹) T ∧ Fare (fun z => (v z).q⁻¹) T := by
  have hr := h.center.ok.base.1
  refine ⟨h.iD.fare.mono (le_trans ?_ le), h.iq.fare.mono (le_trans ?_ le)⟩
  · trop [a.base, hr, h.center.d]
  · trop [a.base, hr, h.center.q, (a.page r).ok_m]

/-- Prices as powers of depth, for late and for wide times. -/
structure Sticker (v : 𝓡 → GramTriple) (T : ℝ) : Prop where
  D : Fare (fun z => (v z).shape.D) T
  iD : Fare (fun z => (v z).shape.D⁻¹) T
  iq : Fare (fun z => (v z).q⁻¹) T
  Q : Fare (fun z => (v z).shape.Q) T
  iQ : Fare (fun z => (v z).shape.Q⁻¹) T
  axis : Fare (fun z => (v z).hat.x) T
  flank : Fare (fun z => (v z).hat.y) T

lemma sticker {v : 𝓡 → GramTriple} (h : Quote (a.page r) δ v)
    (le : a.tax * r ^ 100 ≤ T) : Sticker v T := by
  have hr := h.center.ok.base.1
  have l : a.tax * r ≤ T := by trop [le, hr, a.base]
  have p : 1 ≤ T := by trop [l, hr, a.base]
  obtain ⟨iD, iq⟩ := shallow_inverses h l
  refine ⟨h.D.fare.mono ?_, iD, iq, h.Q.fare.mono ?_, h.iQ.fare.mono ?_,
    h.axis.fare.mono p, h.flank.fare.mono p⟩
  · trop [h.center.d, hr, l, a.base]
  · trop [h.center.Q, le, hr, a.coarse hr, a.base]
  · trop [h.center.Q, le, hr, a.coarse hr, a.base]

lemma late_stamp (a : Almanac) (hr : 1 ≤ r) (late : r ≤ a.late) :
    a.tax * r ^ 100 ≤ a.lateFee := by trop [hr, late, a.late_cost, a.base]

/-! ## Scalar and temporal prices -/

variable (time : a.Timed)

include time

namespace Initial

variable {f P} (h : a.Initial f P) {t : 𝓡}
include h

omit [FarApart] in
lemma good : (a.sit f P).Good a.d.U :=
  h.runs.good time.span.op time.span.ord time.launch_mem h.tilt.valid

lemma sits (ht : t ∈ a.d.U) : Sits (a.page (a.deep t)) f (P t).1 :=
  ⟨a.page_ok (time.span.range ht).1, h.tilt, h.runs.det _ ht, (h.price _ ht).toShape⟩

attribute [local trop_rule] norm_mulVec_le norm_dotProduct_le

lemma envelope (ht : t ∈ a.d.U)
    {C K : ℝ} (scale : 1 ≤ C ∧ C ^ 1000000 ≤ K ∧ C ^ 1000000 < a.b)
    (tilt : Tilt f a.b C) (p : Point (a.deep t) (a.Y t) C (P t)) :
    a.Envelope (a.sit f P) K t := by
  let g := { a.page (a.deep t) with c := C, k := K }
  have o := h.sits time ht
  have i : Sits g f (P t).1 :=
    ⟨⟨⟨o.ok.base.1, scale⟩, o.ok.column⟩, tilt, o.det, p.toShape⟩
  have v : Value g ((a.sit f P).frame t) := i.value
  refine ⟨v.Q, v.r, v.η, v.huge, ?_⟩
  have u : ‖(a.sit f P).grad t‖ ≤ C := p.strain
  rw [(eta_deriv (h.good time) ht).deriv, Wire.drift, Seat.shape]
  trop [u, scale, x_norm v.valid, y_norm v.valid]

lemma measured : a.Measured (a.sit f P) :=
  ⟨rfl, h.good time, fun _ ht => h.envelope time ht
    ⟨a.base.1, by trop [a.base], by trop [a.base]⟩ h.tilt (h.price _ ht)⟩

lemma ribbon {w} (ht : t ∈ a.d.U)
    (move : ∀ z ∈ MovingDomain.slit, t + z * w ∈ a.d.U)
    (air : Air (ray P t w) a.posted) (width : ‖w‖ ≤ a.loss⁻¹) :
    Ribbon (a.page (a.deep t)) (‖w‖ * a.posted) (fun _ => f)
      (fun z => (P (t + z * w)).1) := by
  have nn : 0 ≤ ‖w‖ * a.posted := by trop [a.base]
  have tiny := a.due (mul_le_mul_of_nonneg_right width (by trop [a.base]))
  have lo : ‖w‖ * a.posted < 1 := by trop [tiny, a.base]
  have s := h.sits time ht
  have r : MovingDomain.TwinFare (‖w‖ * a.posted) (fun z => rel P t (t + z * w)) 1 := by
    have j := rel_self (h.runs.det _ ht)
    refine (TwinExact.mk ?_ nn lo.le).mono (by simp [j])
    simpa only [zero_mul, add_zero, j, norm_one, mul_one] using rel_fare h.runs move air lo
  have c (i) {C} (h : ‖(P t).1 *ᵥ asymptoticUnitVec i‖ ≤ C) :
      MovingDomain.TwinFare (‖w‖ * a.posted) (fun z => (P (t + z * w)).1 *ᵥ asymptoticUnitVec i) C :=
    ((r.mulVec (TwinFare.const _ _)).mono
      (by simpa using h)).congr (fun _ _ => rel_vec s.det)
  exact ⟨⟨by simpa, Slant.const h.tilt, fun i hi => c i (s.shape.hor i hi),
    c _ s.shape.ver⟩, nn, tiny, fun _ hz => h.runs.det _ (move _ hz), fun _ _ => h.tilt.valid⟩

/-- Wide temporal receipts. -/
lemma exposure (plus : a.Deluxe P)
    {w} (ht : t ∈ a.d.U) (hw : w ∈ a.wide t) :
    Exposure (a.sit f P) a.d.U t w (a.page (a.deep t)) (‖w‖ * a.posted * a.tax) :=
  have air := plus t ht w hw
  have mv := fun z hz => (time.day _ ht _ hw z hz).1
  ⟨h.good time, mv,
    (h.ribbon time ht mv air ((time.ink t ht w hw).trans a.slips.1.2)).quote, air.strain⟩

end Initial

/-! ## Frost -/

omit time

omit [Params] [FarApart] in
private lemma solid {F : AsymptoticMatrix3} (h : ‖F - 1‖ < 1) (v : AsymptoticVector3) :
    ‖F *ᵥ v‖ = ‖v‖ := by
  have p := norm_mulVec_le (F - 1) v
  rw [sub_mulVec, one_mulVec] at p
  trop [p, h]

variable {s : Seat} {t u : 𝓡}

private structure Cold (s : Seat) (t u : 𝓡) : Prop where
  wedge : wedge s u = wedge s t
  gap : ‖(s.shape u).r‖ = ‖(s.shape t).r‖
  speed : ‖(s.shape u).Q‖ = ‖(s.shape t).Q‖

omit [Params] [FarApart] in
private lemma cold (vt : (s.frame t).Valid) (vu : (s.frame u).Valid)
    (d : ‖(s.frame u).d‖ = ‖(s.frame t).d‖)
    (y : ‖(s.frame u).ky‖ = ‖(s.frame t).ky‖) : Cold s t u := by
  have D : ‖(s.shape u).D‖ = ‖(s.shape t).D‖ := by
    simp only [← GramTriple.norm_D] at d
    exact d
  rw [← norm_clen, ← norm_clen (s.frame t).ky, vu.clen_ky, vt.clen_ky] at y
  have q : ‖(s.frame u).q‖ = ‖(s.frame t).q‖ := by
    rw [norm_mul, norm_mul, GramTriple.norm_D, GramTriple.norm_D, d] at y
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr vt.d_ne) y
  have Q : ‖(s.shape u).Q‖ = ‖(s.shape t).Q‖ := by simp [Seat.shape, readQ, q]
  exact ⟨y, by simp [PlaneKinematics.Shape.r, Q, D], Q⟩

open PortEnvironment

omit [Scale] in
private lemma chill : 1 ≤ small 207.9 ∧ small 207.9 ≤ small 207 ∧ Era.low * small 207 < 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> tfast

private lemma freeze (good : s.Good a.d.U)
    (ht : t ∈ a.d.U) (hu : u ∈ a.d.U)
    (short : ‖u - t‖ ≤ Era.low)
    (high : ∀ v ∈ uIcc t u, LeadingFrame.price 519 ≤ a.deep v)
    (h : ∀ v ∈ uIcc t u, Cold s t v)
    (cool : a.Cooled s) : a.Frost s t u := by
  refine ⟨(h u right_mem_uIcc).wedge, fun L d gauge p hp => ?_⟩
  have b := gauge.cheap cool _ ht (high t left_mem_uIcc) p hp
  have sub := good.ord.uIcc_subset ht hu
  let η v := (s.shape v).η
  have n : NearlyInternalOn (s.peak L) (uIcc t u) :=
    (good.shape.fst.snd.ni.add ((NearlyInternalOn.const L).mul good.time.ni)).mono sub
  have d (v) (hv : v ∈ uIcc t u) : HasDerivAt (s.peak L) (deriv η v + L * (s.shape v).Q) v :=
    (eta_deriv good (sub hv)).differentiableAt.hasDerivAt.add
      ((good.time_deriv (sub hv)).const_mul _)
  have c : price 500 ≤ price 519 := by tfast
  have m : ‖(s.peak L u - p) - (s.peak L t - p)‖ ≤ ‖u - t‖ * (small 207 * distance s L p t) := by
    rw [sub_sub_sub_cancel_right]
    refine n.norm_sub_le' (f' := fun v => deriv η v + L * (s.shape v).Q)
      (fun v hv => (d v hv).hasDerivWithinAt) ?_
    intro v hv
    have e := (cool v (sub hv) (c.trans (high v hv))).drift
    unfold distance η
    trop [b, e, (h v hv).gap, (h v hv).speed, chill]
  unfold distance at m ⊢
  trop [m, (h _ right_mem_uIcc).gap, short, chill]

include time

lemma Initial.frost {f P}
    (h : a.Initial f P) (k : a.tier = .K) (cool : a.Cools f P)
    (ht : t ∈ a.d.U) (hu : u ∈ a.d.U)
    (short : ‖u - t‖ ≤ Era.low)
    (high : ∀ v ∈ uIcc t u, LeadingFrame.price 519 ≤ a.deep v) :
    a.Frost (a.sit f P) t u := by
  have g := h.good time
  have p : 1 ≤ small 208 ∧ small 208 ^ 1000000 ≤ small 207.9 ∧
      small 208 ^ 1000000 < a.b := by
    unfold b; rw [k]
    refine ⟨?_, ?_, ?_⟩ <;> tfast
  apply freeze g ht hu short high _
    (fun t ht l => h.envelope time ht p { h.tilt with size := cool.flag } (cool.price t ht l))
  intro v hv
  have sub := g.ord.uIcc_subset ht hu
  have interval : uIcc t v ⊆ uIcc t u := uIcc_subset_uIcc_left hv
  have day := col_step hv
  have w : ‖v - t‖ * small 208 < 1 := by trop [day, short, p, chill]
  have air (x) (hx : x ∈ uIcc t v) : ‖A (P x)‖ ≤ small 208 :=
    (cool.price x (sub (interval hx)) (le_trans (by tfast) (high x (interval hx)))).strain
  have rpt := rel_short_error h.runs (interval.trans sub) air w
  have rpt' := rel_short_dual h.runs (interval.trans sub) air w
  have dt := h.runs.det _ ht
  refine cold (g.valid _ ht) (g.valid _ (sub hv)) ?_ ?_
  · change ‖(P v).1 *ᵥ f.d‖ = ‖(P t).1 *ᵥ f.d‖
    rw [rel_vec dt, solid (rpt.trans_lt w)]
  · change ‖(f.push (P v).1).ky‖ = ‖(f.push (P t).1).ky‖
    rw [h.tilt.valid.push_ky dt, h.tilt.valid.push_ky (h.runs.det _ (sub hv)),
      rel_dual dt, solid (rpt'.trans_lt w)]

end

/-! ## Spatial through all times -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {S : MovingDomain.Sheet X} {x v : X}

section

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z]
  {g : X → Z} {C ε : ℝ}

/-- Bounded values on a petite neighborhood suffice to sharpen each arc
price through the center (used also on differences from center). -/
private lemma ray_bid (s : Petite S)
    (file : MovingDomain.HasLineExtensionBound S g) (r : MovingDomain.Ray S x v)
    (bound : ∀ y ∈ S.dom, y - x ∈ S.dir x → ‖g y‖ ≤ C) :
    Fare (fun z => g (x + z • v)) C := by
  obtain ⟨R, hR, move⟩ := s.strict x r.mem v (r.mem_dir s.ok)
  obtain ⟨c, nz, hc⟩ := MovingDomain.exists_billet (zero_lt_one.trans hR)
  have k := s.ok.ray r.mem (move c hc.le).1
  refine ((file.loan.fare k).fare_small (fun z hz => bound _ (k.stays z hz) ?_)
    MovingDomain.zero_mem_slit (v := c⁻¹)
      (by trop [hc, hR])).congr (fun z _ => by simp [smul_smul, nz])
  rw [add_sub_cancel_left, smul_smul]
  exact (move _ (by trop [MovingDomain.norm_le_of_slit hz, hc])).1

lemma ray_duo (s : Petite S) (file : MovingDomain.HasLineExtensionBound S g)
    (r : MovingDomain.Ray S x v)
    (rate : 0 ≤ ε ∧ ε ≤ 1)
    (base : ‖g x‖ ≤ C)
    (delta : ∀ y ∈ S.dom, y - x ∈ S.dir x → ‖g y - g x‖ ≤ ε * C) :
    MovingDomain.TwinFare ε (fun z => g (x + z • v)) C :=
  TwinFare.of_offset (by simpa)
    (by simpa using ray_bid s (file.loan.sub (.const _ (g x))).filed r delta)
    rate.1 rate.2

end

omit [Model X X₀] in
private lemma dir (s : Petite S) (r : MovingDomain.Ray S x v) {z} (hz : z ∈ MovingDomain.slit) :
    x + z • v - x ∈ S.dir x := by
  obtain ⟨_, h, m⟩ := s.strict x r.mem v (r.mem_dir s.ok)
  rw [add_sub_cancel_left]
  exact (m z ((MovingDomain.norm_le_of_slit hz).trans h.le)).1

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] in
lemma run_track {D : Set 𝓡} {S : Set X} {P : X → Path} {f : X → GramTriple}
    (l : 𝓡) (basis : NearlyInternalOn f S) (flag : ∀ x ∈ S, (f x).Valid)
    (ni : NearlyInternalOn (fun p => P p.2 p.1) (D ×ˢ S))
      (det : ∀ p ∈ D ×ˢ S, (P p.2 p.1).1.det = 1) :
    Track D S (fun x => seat l (f x) (P x)) where
  valid hp := (flag _ hp.2).push (det _ hp)
  frame :=
    let n := ni.fst
    have b : NearlyInternalOn (fun p => f p.2) (D ×ˢ S) := basis.liftRight
    ((n.mulVec b.fst.fst).prod (n.mulVec b.fst.snd)).prod (n.mulVec b.snd)
  grad := ni.snd.matMul (ni.fst.matInv (fun _ hp => by rw [det _ hp]; exact one_ne_zero))

variable [Params]

/-- Spatial receipts on one launch interval. -/
structure Loft (a : Almanac) (S : MovingDomain.Sheet X) (D : Set 𝓡) (l : 𝓡) (R : 𝓡 → ℝ)
    (top ε : ℝ) (f : X → GramTriple) (P : X → Path) : Prop
    extends Visit D S R (fun t => rise a.h (R t)) a.posted ε P where
  petite : Petite S
  span : Span R D top
  start : l ∈ D
  rate : 0 ≤ ε ∧ ε ≤ a.loss⁻¹
  actors : a.Actors S ε f

variable {a : Almanac} {t : 𝓡}

namespace Loft

variable {D : Set 𝓡} {l : 𝓡} {R : 𝓡 → ℝ} {top ε : ℝ} {f : X → GramTriple} {P : X → Path}
variable (h : a.Loft S D l R top ε f P)
include h

lemma det (hx : x ∈ S.dom) (ht : t ∈ D) : (P x t).1.det = 1 :=
  (h.runs x hx).det t ht

lemma series : Series D S.dom l (fun x => seat l (f x) (P x)) where
  start := h.start
  launch _ _ := rfl
  scene x hx := (h.runs x hx).good h.span.op h.span.ord h.start (h.actors.tilt x hx).valid
  toTrack := run_track l h.actors.filed.ni (fun x hx => (h.actors.tilt x hx).valid) h.ni
    (fun _ hp => h.det hp.2 hp.1)

lemma hasLineExtensionBound_A (ht : t ∈ D) :
    MovingDomain.HasLineExtensionBound S (fun x => A (P x t)) := by
  have p := (h.filed t ht).loan
  exact (p.snd.matMul (p.fst.inv_unit_det (fun _ hx => h.det hx ht))).filed

variable [FarApart]

lemma sits (hx : x ∈ S.dom) (ht : t ∈ D) : Sits (a.page (R t)) (f x) (P x t).1 :=
  ⟨a.page_ok (h.span.range ht).1, h.actors.tilt x hx, h.det hx ht, (h.price x hx t ht).toShape⟩

lemma lever : 0 ≤ ε ∧ ε ≤ 1 := ⟨h.rate.1, by trop [h.rate, a.base]⟩

lemma slant (r : MovingDomain.Ray S x v) :
    Slant (a.page (R t)) ε (fun z => f (x + z • v)) := by
  have i := ray_duo h.petite h.actors.filed r h.lever (h.actors.tilt x r.mem).size
    (fun _ hy dy => (h.actors.shift x r.mem _ hy dy).1.trans (by trop [h.rate, a.base]))
  have g z hz := h.actors.tilt _ (r.stays z hz)
  refine ⟨⟨i.fare.fst.fst, i.change.fst.fst⟩, ⟨i.fare.snd, i.change.snd⟩, ?_⟩
  intro z hz
  refine ⟨(g z hz).y, (g z hz).d, ?_⟩
  simpa using (h.actors.shift x r.mem _ (r.stays z hz) (dir h.petite r hz)).2

omit [FarApart] in
lemma grad (r : MovingDomain.Ray S x v) (ht : t ∈ D) :
    Fare (fun z => A (P (x + z • v) t)) a.posted :=
  ray_bid h.petite (h.hasLineExtensionBound_A ht) r (fun _ hy _ => (h.price _ hy t ht).strain)

lemma ribbon (r : MovingDomain.Ray S x v) (ht : t ∈ D) :
    Ribbon (a.page (R t)) ε (fun z => f (x + z • v)) (fun z => (P (x + z • v) t).1) := by
  have col i := ((h.filed t ht).loan.fst.mulVec (.const _ (asymptoticUnitVec i))).filed
  have o := h.sits r.mem ht
  have hr := (h.span.range ht).1
  refine ⟨⟨by simpa, h.slant r,
    fun i hi => ray_duo h.petite (col i) r h.lever (o.shape.hor i hi) ?_,
    ray_duo h.petite (col 2) r h.lever o.shape.ver ?_⟩,
    h.rate.1, by trop [h.rate, a.base],
    fun z hz => h.det (r.stays z hz) ht, fun z hz => (h.actors.tilt _ (r.stays z hz)).valid⟩
  · intro y hy dy
    rw [← sub_mulVec]
    refine ((h.shift x r.mem y hy dy t ht).hor i hi).trans ?_
    trop [h.rate, hr, a.base]
  · intro y hy dy
    rw [← sub_mulVec]
    refine (h.shift x r.mem y hy dy t ht).ver.trans ?_
    trop [h.rate, hr, a.base]

lemma sweep [ModelVectorSpace X X₀] (r : MovingDomain.Ray S x v) :
    Sweep D l (fun z => seat l (f (x + z • v)) (P (x + z • v)))
      (fun t => a.page (R t)) (ε * a.tax) :=
  ⟨h.series.line ((NearlyInternalOn.const x).add (NearlyInternalOn.id.smul (.const v))) r.stays,
    fun ht => (h.ribbon r ht).quote⟩

end Loft

variable [FarApart] (time : a.Timed)
include time

lemma Gallery.loft {S f P} (h : a.Gallery S f P) :
    a.Loft S a.d.U a.d.launch a.deep a.top a.ink (fun _ => f) P :=
  ⟨⟨fun x hx => (h.initial x hx).runs, fun x hx => (h.initial x hx).price,
    h.ni, h.filed, fun x hx y hy dy t ht => (h.shift x hx y hy dy t ht).1⟩,
    h.petite, time.span, time.launch_mem, a.slips.1, {
      filed := (LineExtensionBound.const _ f).filed
      shift := fun _ _ _ _ _ => ⟨by simpa using a.slips.1.1, rfl⟩
      tilt := fun x hx => (h.initial x hx).tilt }⟩

variable {k : Run AsymptoticVector3}
  {f : AsymptoticVector3 → GramTriple} {P P' : AsymptoticVector3 → Path}

lemma Players.loft (h : a.Players k f) (vis : a.visits k.land P') :
    a.Loft k.land a.c.U' a.c.a' a.shallow a.short a.contrast f P' :=
  ⟨vis, h.petite, time.part, time.era.mem', a.slips.2, h.toActors⟩

lemma Players.day (h : a.Players k f) (vis : a.visits k.land P') (ht : t ∈ a.c.U') :
    let F x := (f x).push (P' x t).1
    MovingDomain.LineExtensionBound k.land (fun x => (F x).D⁻¹) (a.loss * a.short) ∧
    MovingDomain.LineExtensionBound k.land (fun x => (F x).q⁻¹) (a.loss * a.short) := by
  have g := h.loft time vis
  have range := time.part.range ht
  have le : a.tax * a.shallow t ≤ a.loss * a.short := by trop [range.1, range.2, a.base]
  have pos : 0 ≤ a.loss * a.short := by trop [range.1, range.2, a.base]
  have q {x v} (r : MovingDomain.Ray k.land x v) := shallow_inverses ((g.sweep r).quote ht) le
  have d := g.series.iD.holdLeft ht
  have j := g.series.iq.holdLeft ht
  exact ⟨LineExtensionBound.mk' pos d (fun _ _ r => (q r).1),
    LineExtensionBound.mk' pos j (fun _ _ r => (q r).2)⟩

omit time in
private lemma bill {S : MovingDomain.Sheet AsymptoticVector3} {g h : AsymptoticVector3 → 𝓡}
    (n : NearlyInternalOn g S.dom) (e : EqOn h g S.dom)
    (p : ∀ x v, MovingDomain.Ray S x v → MovingDomain.TwinFare
      (a.contrast * a.tax) (fun z => g (x + z • v)) a.cap) :
    MovingDomain.LineExtensionBound S h a.cap ∧ Shift S h a.drift := by
  have q x v (r : MovingDomain.Ray S x v) : MovingDomain.TwinFare
    (a.contrast * a.tax) (fun z => h (x + z • v)) a.cap :=
    (p x v r).congr (fun z hz => e (r.stays z hz))
  have pos : 0 ≤ a.cap := by trop [a.clock_cost.1, a.base]
  refine ⟨LineExtensionBound.mk' pos (n.congr e)
    (fun x v r => (q x v r).fare), fun x v r => ?_⟩
  have nn : 0 ≤ a.contrast * a.tax := by trop [a.slips.2, a.base]
  simpa using ((q x v r).diff nn).mono a.clock_cost.2

lemma Session.here (h : a.Session k f P P') (sync : a.Sync k.land f P P')
    (ht : t ∈ a.active) : a.Here k.land (fun x => a.sit (f x) (P x)) t := by
  let s x := a.sit (f x) (P x)
  let o x := seat a.c.a' (f x) (P' x)
  have g := h.toPlayers.loft time h.short
  have et := time.era.sub' (time.suffix ht)
  have hr := (time.part.range et).1
  have late : a.shallow t ≤ a.late := (time.same_price ht).symm.trans_le (time.late ht)
  have slope : a.tax * (a.page (a.shallow t)).slope ≤ a.cap := by
    trop [a.clock_cost.1, a.base, a.late_slope hr late, (a.page_ok hr).column.1, (a.page _).ok_m, hr]
  have eq (x) (hx : x ∈ k.land.dom) : (s x).shape t = (o x).shape t := by
    simp [s, o, sit, Seat.shape, seat, h.same x hx ht]
  have nsh : NearlyInternalOn (fun x => (o x).shape t) k.land.dom := g.series.shape.holdLeft et
  have n := g.series.time.holdLeft et
  have q {x v} (r : MovingDomain.Ray k.land x v) := (g.sweep r).quote et
  have b := bill (h := fun x => ((s x).shape t).η) nsh.fst.snd
    (fun x hx => congrArg _ (eq x hx)) (fun _ _ r => (q r).η.mono slope)

  have c := bill (h := fun x => (s x).time t) n (fun x hx => sync x hx ht)
    (fun _ _ r => ((g.sweep r).clock et).mono (le_trans
      (clock ((g.sweep r).scene _ MovingDomain.zero_mem_slit) time.part
        (fun _ hu => ((g.sweep r).quote hu).center) et) a.clock_cost.1))
  have d := bill (h := fun x => ((s x).shape t).D) nsh.snd
    (fun x hx => congrArg _ (eq x hx))
    (fun _ _ r => (q r).D.mono ((q r).center.d.2.trans (by trop [hr, a.base, a.clock_cost.1])))
  have p := bill (h := fun x => ((s x).shape t).Q) nsh.fst.fst
    (fun x hx => congrArg _ (eq x hx))
    (fun _ _ r => (q r).Q.mono ((speed (q r).center).trans a.clock_cost.1))
  exact ⟨b.1, c.1, b.2, c.2, d.2, p.2⟩

end PressureFeedback.LeadingFrame.Stamp.Almanac

end

end OAI.MathematicalPhysics.NavierStokes
