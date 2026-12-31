module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Replay.ReserveReplay
import OAI.Analysis.AsymptoticField.BoundsOnDiscs
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium


open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback PolarPhase Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

open Journey Pulse NonlinearStack Geo Material

namespace Replay

variable [Scale] [p : Params]

/-!
## Issuing the E slots

To enter the heterogeneous chamber parade, we need offers
conditional on walking up to the slot. On the buffered aperture
we apply the pre-slot geometry from the script:

* clearance for the key, hence flat tangential testing;
* sector clearance on spatial and temporal arcs for dual-price tests.
-/

/-! ### Spatial tickets cover label/angle caps -/

abbrev Near (z z' : Venue K) := Ghost.Within z.1 z'.1 z.2 z'.2

namespace Near
variable {z z' : Venue K}

theorem refl (z : Venue K) : Near z z := by
  simp [Near, Ghost.Within, pr, Real.exp_pos]

theorem symm (h : Near z z') : Near z' z := by
  unfold Near Ghost.Within
  rw [← neg_sub z'.1, ← neg_sub z'.2, Pi.neg_apply, norm_neg, norm_neg, mul_neg, norm_neg]
  exact h

variable [HarmonicTransfer.FarApart]

section
wvariable HasStageBounds Calendar

theorem cap (h : Near z z') (d) : ‖(flag d).cap (z' - z)‖ < 1 := by
  have e (v) : banner.dx * v = StressInverse.cap (pr 407) (pr 412) v := by
    rw [HasStageBounds.surface.uses.dx]
    ext j
    unfold StressInverse.cap rod pr
    rw [Real.log_exp, Real.log_exp]
    fin_cases j <;> rfl
  change max ‖banner.dx * (z'.1 - z.1)‖ ‖banner.da * (z'.2 - z.2)‖ < 1
  rw [e, HasStageBounds.surface.uses.da, max_lt_iff, StressInverse.cap_lt (by tfast) (by tfast)]
  exact ⟨⟨h.1, h.2.1.trans (by tfast)⟩, h.2.2⟩

end

section
wvariable Datebook

theorem pet {v t d} (hv : v ∈ (Ledger.pet (pantry d).ledger) t) (z) : Near z (z + v) := by
  rw [Datebook.ledger] at hv
  change max ‖StressInverse.cap (pr 407) (pr 423) v.1‖ ‖EP.plan.da * v.2‖ < 1 at hv
  rw [max_lt_iff, StressInverse.cap_lt (by tfast) (by tfast)] at hv
  unfold Near Ghost.Within
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  exact ⟨hv.1.1, hv.1.2, hv.2⟩

end

wvariable Planned

/-- Even after stretching substantially, the spatial step fits in a lane. -/
theorem ticket (h : Near z z') (hz : z.1 ∈ Journey.W) {t} (ht : t ∈ long.U) :
    ∃ (l : Line) (b : 𝓡), b ∈ MovingDomain.slit ∧ ‖b‖ ≤ (pr 400)⁻¹ ∧
      Ticket long true l (long.depth t) ∧
      l.X 0 = z.1 ∧ l.T 0 = t ∧ l.X b = z'.1 ∧ l.T b = t := by
  let a := unitAt 400
  have ha : a ≠ 0 := norm_pos_iff.mp (by tfast)
  let l : Line := ⟨z.1, t, a • (z'.1 - z.1), 0⟩
  have v : l.v ∈ long.cap := by
    rw [Planned.lanes_eq]
    constructor
    · change ‖a • _‖ < _
      trop [h.1]
    · change ‖a • ((z'.1 - z.1) 2)‖ < _
      trop [h.2.1]
  refine ⟨l, a⁻¹, ?_, by tfast, ⟨long_trip, ⟨hz, ht, .inl ⟨rfl, v⟩⟩, rfl⟩,
    l.centerX, l.centerT, ?_, l.spatial rfl _⟩
  · exact MovingDomain.slit_of_norm_lt (by tfast)
  · simp [l, Line.X, ha]

end Near

/-! ### Ambient prices and passport -/

namespace Play

wvariable Farm Plan HasStageBounds Calendar

theorem tile (r : Play) {i c} (hc : c ∈ r.l.seats i) :
    r.l.SeatOK r.g banner i c :=
  r.cast.paver.tile (b := banner) HasStageBounds.surface.uses i c hc

variable [HarmonicTransfer.FarApart]

theorem pass (r : Play) (d) :
    r.rig.Pass (flag d) terms Layout.cheap (p.B 330) cut where
  valid i _ hi := by
    obtain ⟨i, rfl⟩ := below_cut hi
    rw [rig_booth]
    exact (r.cast.heard d i).valid
  price i _ hi := by
    obtain ⟨i, rfl⟩ := below_cut hi
    rw [rig_booth]
    refine ⟨_, ?_, (r.cast.heard d i).price _⟩
    rw [EP.p_E]
    apply Real.exp_le_exp.mp
    unfold tax Layout.fee
    trop [E.rungs i]
  shore i _ hi z hz active := by
    obtain ⟨i, rfl⟩ := below_cut hi
    obtain ⟨c, hc, h⟩ := (r.cast.heard d i).opens hz (.inr active)
    have tile := r.tile hc
    apply tile.shore z
    rw [tile.nest z 4 5 (by decide) (norm_pos_iff.mp (h.symm ▸ zero_lt_one))]
    exact one_ne_zero
  apart i _ hi z hz active k _ lt weak := by
    obtain ⟨k, rfl⟩ := below_cut ((Fin.succ_le_succ_iff.mpr lt.le).trans hi)
    obtain ⟨i, rfl⟩ := below_cut hi
    obtain ⟨c, a⟩ := (r.cast.heard d i).opens hz (.inr active)
    apply ((r.cast.heard d i).here hz a).apart k lt
    rw [rig_booth] at weak
    change (!latch k) = true at weak
    simpa using weak

wvariable Shape

omit [HasStageBounds] in
theorem credit (r : Play) [Anchored] (d) :
    r.rig.Credit (flag d) (pantry d) 0 Layout.cheap :=
  ⟨Anchored.follows, (Anchored.price d).mono (by tfast), Shape.pref d⟩

wvariable Datebook

omit [HasStageBounds] in
theorem quote (r : Play) (d) :
    r.rig.Quote (flag d) (pantry d) terms Layout.cheap (p.B 330) cut where
  heading := Shape.heading d
  q0 := Datebook.q0 d
  tame _ _ _ _ := Datebook.tame d _
  pos := p.B_pos _
  tax := by tfast
  p i _ _ := (show p.B 330 ≤ p.B 363 by tfast).trans
    (Real.exp_le_exp.mp (EP.step i).1)
  q := by rw [EP.q_eq]; tfast

end Play

/-! ### Offer at a buffer -/

namespace Run
wvariable HasStageBounds HarmonicTransfer.FarApart Plan Calendar

variable {r : Play} {d : Stage} {x : Rack K 16} {n : Node 16} {z : Venue K}
variable (h : Run r d x n z)
include h

/-- The run also encounters the same buffer at any nearby site. -/
theorem shift [YardLaws] {z'} (near : Near z z') {i c} (a : r.Here i c z) :
    Run r d x n z' ∧ r.Here i c z' := by
  have h' : Run r d x n z' :=
    ⟨h.procession, YardLaws.stable h.mem (near.1.le.trans (by tfast))⟩
  exact ⟨h', (h.hears a).stable h'.site (near.cap d)⟩

wvariable Datebook Planned Tracks Anchored
variable [Kit]

variable {i : ES} (hi : pre i ≤ n)
variable {t : 𝓡}

include hi

theorem key {c F P s} (script : Trail r.S c i F P) (l : License (r.S i) c s F)
    (a : r.Here i c z) (ht : t ∈ long.U) :
    (r.booth i).K (r.rig.frame x (pre i)) (t, z) = dual F s.key z.1 t := by
  have k := h.wave a l
  have e := (h.follows_script a hi script).path (Tracks.U.symm ▸ ht)
  change (r.rig.path x (pre i) z t).adjugateᵀ *ᵥ (r.booth i).k z = _
  rw [k, e, dual, inv_of_det_one (l.track.det _ h.mem t ht)]

theorem tangent (ht : t ∈ world.U) {c} (a : r.Here i c z)
    {u v} (hu : (r.booth i).k z ⬝ᵥ u = 0) (hv : (r.booth i).k z ⬝ᵥ v = 0) :
    u ⬝ᵥ ((r.booth i).small z *ᵥ v) =
      u ⬝ᵥ (DifferentialLayer.beta (world.pathF z (r.rig.frame x (pre i)) t) *ᵥ v) := by
  obtain ⟨_, _, _, ts, l, _⟩ := r.cast.script i c a.1
  rw [h.wave a l] at hu hv
  have path := (h.follows_script a hi ts).path
  change u ⬝ᵥ ((0 : AsymptoticMatrix3) *ᵥ v) = u ⬝ᵥ
    (DifferentialLayer.beta (world.pathF z (r.isle.ref x _) t) *ᵥ v)
  rw [zero_mulVec, dotProduct_zero, h.identifies hi path ht]
  exact ((l.clear _ h.mem).flat h.mem l.good (Tracks.U ▸ ht) hu hv).symm

variable [YardLaws] [SectorTheory]

theorem space (ht : t ∈ long.U) {z'} (near : Near z z') {c} (a : r.Here i c z) :
    ‖(r.booth i).K (r.rig.frame x (pre i)) (t, z')‖ ≤
      ‖(r.booth i).K (r.rig.frame x (pre i)) (t, z)‖ := by
  obtain ⟨F, P, s, ts, l, _⟩ := r.cast.script i c a.1
  obtain ⟨h', a'⟩ := h.shift near a
  rw [h.key hi ts l a ht, h'.key hi ts l a' ht]
  obtain ⟨_, _, b, _, ticket, e₁, e₂, e₃, e₄⟩ := near.ticket h.mem ht
  have k := (l.track.clear ticket l.good).fare.bound b
  simpa only [e₁, e₂, e₃, e₄] using k

theorem time (ht : t ∈ long.U) {w} (hw : w ∈ long.width true t)
    {c} (a : r.Here i c z) :
    Shield.RayBound (fun u => (r.booth i).K (r.rig.frame x (pre i)) (t + u * w, z))
      (Real.exp Layout.cheap) := by
  obtain ⟨F, P, s, ts, l, _⟩ := r.cast.script i c a.1
  have ticket := long_trip.day h.mem ht hw
  have clear := l.track.clear ticket l.good
  simp only [Line.day_T, Line.day_X] at clear
  refine ⟨_, _, clear.fare.congr (fun _ hu => h.key hi ts l a (ticket.in_time hu)),
    clear.dot_inv.congr (fun _ hu => ?_), ?_⟩
  · exact congrArg (fun v => (v ⬝ᵥ v)⁻¹) (h.key hi ts l a (ticket.in_time hu))
  · trop

end Run

namespace Play

wvariable YardLaws HarmonicTransfer.FarApart Planned HasStageBounds Anchored Datebook Tracks
variable [Kit] [SectorTheory]

variable (r : Play) (d : Stage)

/-- For Parade: test a hypothetical prefix Walk. Whenever active or on-mask,
we are on a seat buffer; there the Walk already identifies the pre-frame,
so the dual bounds and flat test above apply. -/
theorem offers : r.rig.Offers (flag d) (pantry d) 0 Layout.cheap cut := by
  intro i _ hi walk
  obtain ⟨i, rfl⟩ := below_cut hi
  rw [rig_booth]
  let heard := r.cast.heard d i
  have run {q} (hq : q ∈ world.S) : Run r d 0 (pre i) q.2 :=
    ⟨walk.toProcession, Datebook.W.subset hq.2.1⟩
  have opens {q} (hq : q ∈ world.S) (mask : (r.booth i).mask q.2 ≠ 0) :=
    heard.opens (run hq).site (.inl (heard.valid.onMask (run hq).site mask))
  constructor
  · intro q _ _ hq active
    obtain ⟨c, a⟩ := heard.opens (run hq).site (.inr active)
    exact (run hq).tangent le_rfl hq.1 a
  · intro q hq mask v hv
    obtain ⟨c, a⟩ := opens hq mask
    exact (run hq).space le_rfl (Tracks.U.subset hq.1) (Near.pet hv _) a
  · intro q hq mask w hw
    obtain ⟨c, a⟩ := opens hq mask
    have ht := Tracks.U.subset hq.1
    exact (run hq).time le_rfl ht (Tracks.widths d _ ht hw) a
  · intro χ K _ _ _ _
    rw [Datebook.stars]
    exact fun _ => False.elim

theorem parade [Shape] [Chamber.Theory] :
    r.isle.Ready (flag d) (pantry d) terms (p.B 330) cut ∧
      r.rig.Walk (flag d) (pantry d) 0 0 cut ∧
      ∀ x, r.isle.Legal (flag d) cut x → r.rig.Procession (flag d) (pantry d) 0 x cut :=
  Chamber.Theory.parade (r.quote d) (r.pass d) (r.credit d) (r.offers d)

end Play

/-!
## Quoting adjusted strokes

The last open slot needn't be on a plateau; on each site we
record a scalar adjusting the launch. We give the bounds used to
update the ghost quote:

* compare spatially close sites by spatial-ticket prices;
* latch: use this comparison also on the drift through the stroke,
  with a small additional error because the scalar itself may change;
* weak: the entire drift is small;
* either way, we have exact control of residual tilt by clearance.
-/

open DifferentialLayer (Defo)

section

/-- Comparison of two frames, or two increments, in barred units. -/
structure Twin {Y : Type} [NormedAddCommGroup Y] (x y : Y) : Prop where
  size : ‖x‖ ≤ pr 329
  variation : ‖x - y‖ ≤ (pr 364.1)⁻¹

namespace Twin
variable {Y : Type} [NormedAddCommGroup Y] [IsUltrametricDist Y] {x y x' y' : Y}

omit [Scale] in
theorem add (h : Twin x y) (j : Twin x' y') : Twin (x + x') (y + y') where
  size := by trop [h.size, j.size]
  variation := by rw [add_sub_add_comm]; trop [h.variation, j.variation]

variable [HarmonicTransfer.FarApart]

theorem tiny (hx : ‖x‖ ≤ (pr 364.1)⁻¹) (hy : ‖y‖ ≤ (pr 364.1)⁻¹) : Twin x y :=
  ⟨hx.trans (by tfast), by trop [hx, hy]⟩

variable [NormedSpace 𝓡 Y]

theorem rescale (h : Twin x y) {a b : 𝓡}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (e : ‖a - b‖ ≤ (pr 366)⁻¹) :
    Twin (a • x) (b • y) where
  size := by trop [h.size, ha]
  variation := by
    rw [← sub_add_sub_cancel (a • x) (b • x), ← sub_smul, ← smul_sub]
    trop [h.size, h.variation, hb, e]

variable {Y₀ : ℕ → Type} [Model Y Y₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]

theorem of_fare {f : 𝓡 → Y} (h : Fare f (pr 329)) {b} (cost : ‖b‖ ≤ (pr 400)⁻¹) :
    Twin (f 0) (f b) := by
  refine ⟨h.bound MovingDomain.zero_mem_slit, ?_⟩
  have : CompleteSpace Y := ModelVectorSpace.complete
  refine (h.bdisc.norm_sub_le (by simp) (cost.trans_lt (by tfast))).trans ?_
  rw [zero_sub, norm_neg]
  trop [cost]

wvariable Planned

/-- Compare a field priced on lane tickets. -/
theorem lane {g : ℝ → AsymptoticVector3 → 𝓡 → Y}
    (fare : ∀ {l d}, Ticket long true l d →
      Fare (fun b => g d (l.X b) (l.T b)) (pr 329))
    {t} (ht : t ∈ long.U) {z z'} (hz : z.1 ∈ Journey.W) (near : Near z z') :
    Twin (g (long.depth t) z.1 t) (g (long.depth t) z'.1 t) := by
  obtain ⟨_, _, hb, cost, ticket, e₁, e₂, e₃, e₄⟩ := near.ticket hz ht
  simpa only [e₁, e₂, e₃, e₄] using of_fare (fare ticket) cost

end Twin

/-! ### Drift of a flash -/

variable [Plan]

def state (F : History) (x : AsymptoticVector3) (t : 𝓡) : DifferentialLayer.Defo 𝓡 :=
  (F x t, long.rate F x t)

def delta (F : History) (s : Shear) (d x t) :=
  bar₂ d (state (s.advance long F) x t) - bar₂ d (state F x t)

/-- The shear adjusted to the actual stroke at a site.
Its amplitude is taken constant across labels. -/
def localize (s : Shear) (x : AsymptoticVector3) (a : 𝓡) : Shear :=
  ⟨s.key, fun _ => a * s.a x⟩

wvariable Farm
variable {F : History}
variable {s : Shear} {x : AsymptoticVector3} {t : 𝓡}
variable (h : Track long true F)
include h

/-- At this site both components of the drift are linear in the amplitude. -/
theorem delta_localize (s : Shear) (hx : x ∈ Journey.W) (ht : t ∈ long.U) (d a) :
    delta F (localize s x a) d x t = a • delta F s d x t := by
  let r := localize s x a
  let u := r.stroke F x
  let v := s.stroke F x
  have n : u.n = fun t => a • v.n t := by
    funext t
    rw [show u = light F s.key x (a * s.a x) from rfl, light_n,
      show v = light F s.key x (s.a x) from rfl, light_n, mul_smul]
  have l : u.l long.start t = a • v.l long.start t := by
    unfold Stroke.l
    rw [n]
    exact intervalIntegral_smul ((h.stroke s hx).nreg.ni.mono (h.toTrip.before ht)) _
  change delta F r _ _ _ = _
  unfold delta state
  rw [h.rate_child _ hx ht, h.rate_child _ hx ht]
  change bar₂ d (u.child _ t, u.rate _ _ t) - _ =
    a • (bar₂ d (v.child _ t, v.rate _ _ t) - _)
  unfold Stroke.child Stroke.rate Stroke.H Stroke.N
  rw [l, n, show u.k = s.key.k x from rfl, show v.k = s.key.k x from rfl,
    show u.F = F x from rfl, show v.F = F x from rfl, mulVec_smul]
  simp [bar₂, bar, smul_vecMulVec, Matrix.mul_add, Matrix.add_mul, add_assoc, smul_add]

wvariable YardLaws HarmonicTransfer.FarApart Planned
variable [Kit] [SectorTheory]

theorem delta_fare {A} (lit : Lit s A) {l d} (ticket : Ticket long true l d) :
    Fare (fun b => delta F s d (l.X b) (l.T b)) (roof ^ 26 * A * s.key.fee d / d ^ 2) :=
  ((h.drift ticket lit).fare.prod (h.drift_rate ticket lit)).mono (max_le le_rfl le_rfl)

/-- A weak drift, using just pointwise wages. -/
theorem delta_weak (good : s.key.Good) (hx : x ∈ Journey.W) (ht : t ∈ long.U)
    (weak : ‖s.a x‖ * s.key.fee 1 ≤ (pr 366)⁻¹)
    {a : 𝓡} (ha : ‖a‖ ≤ 1) :
    ‖delta F (localize s x a) (long.depth t) x t‖ ≤ (pr 364.1)⁻¹ := by
  have lit : Lit (localize s x a) ‖a * s.a x‖ := ⟨good, LineExtensionBound.const ..⟩
  have ticket := long_trip.center true hx ht
  have k := (delta_fare h lit ticket).bound MovingDomain.zero_mem_slit
  simp only [Line.day_X, Line.day_T, mul_zero, add_zero,
    show (localize s x a).key = s.key from rfl] at k
  refine k.trans ?_
  have scale (d : ℝ) (hd : 1 ≤ d) : s.key.fee d ≤ d ^ 2 * s.key.fee 1 := by
    unfold Key.fee
    trop [hd]
  trop [scale _ ticket.one, ticket.one, weak, ha,
    s.key.fee_one le_rfl]

theorem delta_strong (strong : Strong s) (ht : t ∈ long.U)
    {z z'} (hz : z.1 ∈ Journey.W) (near : Near z z') :
    Twin (delta F s (long.depth t) z.1 t) (delta F s (long.depth t) z'.1 t) := by
  refine Twin.lane (fun ticket => (delta_fare h strong.lit ticket).mono ?_) ht hz near
  rw [strong.key.fee_eq ticket.one]
  trop [ticket.one]

/-! ### Updating a price-pair -/

omit h

/-- Quoting at a pair of nearby sites. -/
structure Price (t : 𝓡) (x : AsymptoticVector3) (G G' : DifferentialLayer.Defo 𝓡) : Prop where
  compare : Twin (bar₂ (long.depth t) G) (bar₂ (long.depth t) G')
  tilt : ‖Polar.dr x ⬝ᵥ Geo.spin G‖ ≤ Real.exp (-0.9 * p.B 365)

namespace Price

variable (ht : t ∈ long.U) {z z' : Venue K} (hz : z.1 ∈ Journey.W) (near : Near z z')
include ht hz near

omit [YardLaws] [SectorTheory] in
theorem base :
    Price t z.1 (state long.F z.1 t) (state long.F z'.1 t) := by
  constructor
  · refine Twin.lane (g := fun d x t => bar₂ d (state long.F x t)) ?_ ht hz near
    intro l d ticket
    exact (ticket.base.F.prod ticket.base.dot).mono (by tfast)
  · change ‖radial long long.F z.1 t‖ ≤ _
    rw [Bearing.radial_zero (start_bearing hz) hz ht, norm_zero]
    exact (Real.exp_pos _).le

include h in
theorem step (price : Price t z.1 (state F z.1 t) (state F z'.1 t))
    (hz' : z'.1 ∈ Journey.W) (good : s.key.Good) (clear : OpenKey long F z.1 s.key)
    {i} (fees : Fees i s) {a b : 𝓡} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (varies : latch i → ‖a - b‖ ≤ (pr 366)⁻¹) :
    Price t z.1
      (state ((localize s z.1 a).advance long F) z.1 t)
      (state ((localize s z'.1 b).advance long F) z'.1 t) := by
  constructor
  · suffices Twin (delta F (localize s z.1 a) (long.depth t) z.1 t)
        (delta F (localize s z'.1 b) (long.depth t) z'.1 t) by
      simpa only [delta, sub_add_cancel] using this.add price.compare
    by_cases lat : latch i
    · rw [delta_localize h _ hz ht, delta_localize h _ hz' ht]
      exact (delta_strong h (fees.strong lat) ht hz near).rescale ha hb (varies lat)
    · exact Twin.tiny
        (delta_weak h good hz ht (fees.weak lat _ hz) ha)
        (delta_weak h good hz' ht (fees.weak lat _ hz') hb)
  · change ‖radial long ((localize s z.1 a).advance long F) z.1 t‖ ≤ _
    rw [OpenKey.after (s := localize s z.1 a) clear hz h good ht]
    change ‖a * s.a z.1 * (s.key.c * grid.α)‖ ≤ _
    by_cases lat : latch i
    · rw [(fees.strong lat).key.straight, zero_mul, mul_zero, norm_zero]
      exact (Real.exp_pos _).le
    trop [fees.weak lat _ hz, s.key.fee_one le_rfl, ha, good.tilt]

end Price

end

/-! ### Encountering the last shear at a pair of sites -/

wvariable HasStageBounds Calendar Plan

def factor (r : Play) (x : Rack K 16) (i : ES) (c : Seat) (z : Venue K) : 𝓡 :=
  (r.booth i).reed.turn (x (embE i)) z * (r.g.tile i c).slope z

abbrev Play.actual (r : Play) x m z := world.pathF z (r.isle.ref x m)

namespace Run

variable {r : Play} {x : Rack K 16} {z z' : Venue K} {i : ES} {c : Seat}

variable (h : Run r .duo x cut z)
include h

section
wvariable HarmonicTransfer.FarApart

omit h in
theorem changes (a : r.Here i c z) {z'} (near : Near z z')
    (lat : latch i) : ‖factor r x i c z - factor r x i c z'‖ ≤ (pr 366)⁻¹ := by
  obtain ⟨spatial, angle⟩ := max_lt_iff.mp (near.cap .duo)
  simp only [factor, no_turn lat, one_mul]
  exact (r.tile a.1).variation lat z z' spatial angle

end

wvariable Datebook

theorem unit (a : r.Here i c z) : ‖factor r x i c z‖ ≤ 1 := by
  have e := (h.stride (post_le i)).rotation
  rw [r.rig_booth] at e
  rw [factor, norm_mul, e, one_mul]
  have raw := (r.tile a.1).slope z
  simpa only [norm_abs_eq_norm, norm_one] using norm_mono (abs_nonneg _) raw

wvariable Anchored

variable {t : 𝓡}

theorem dark (ht : t ∈ world.U) (none : ¬ ∃ c, r.Here i c z) :
    r.actual x (post i) z t = r.actual x (pre i) z t := by
  have lo := post_le i
  have off : ¬ banner.Active (embE i) z :=
    fun on => none ((r.cast.heard .duo i).opens h.site (.inr on))
  have e := h.idle lo ((h.stride lo).dormant off).1
  have hi : pre i ≤ cut := Fin.castSucc_lt_succ.le.trans lo
  refine congrArg₂ Prod.mk (e ht) ((h.speed lo ht).trans ((cds_congr e ht [1]).trans ?_))
  exact (h.speed hi ht).symm

wvariable HarmonicTransfer.FarApart Planned HasStageBounds Anchored Datebook Tracks
variable [Kit]

variable (ht : t ∈ world.U)
include ht

/-- The step law even when the actuator dials are used. The pre-frame is scripted
(`follows_script`); the post-frame is the shear with amplitude multiplied by
`factor` (dial turn × spatial/angular profile slope). See also `Run.plateau`,
the case where we're on a *later* seat's buffer, forcing a plateau here. -/
theorem light (a : r.Here i c z) {F P s}
    (ts : Trail r.S c i F P) (l : License (r.S i) c s F) :
    r.actual x (pre i) z t = state F z.1 t ∧
    r.actual x (post i) z t = state ((localize s z.1 (factor r x i c z)).advance long F) z.1 t := by
  have hi := post_le i
  have lo : pre i ≤ cut := Fin.castSucc_lt_succ.le.trans hi
  have e := (h.follows_script a lo ts).path
  unfold state
  refine ⟨h.identifies lo e ht,
    h.identifies hi (h.forward hi (s := localize s z.1 (factor r x i c z)) (h.flash hi a l e
      (b := factor r x i c z * s.a z.1) ?_)) ht⟩
  have dv : (r.booth i).dv z = _ := (h.hears a).dv
  rw [dv, l.launch _ h.mem, factor, mul_assoc, mul_comm (s.a _)]

variable [YardLaws] [SectorTheory]
variable (h' : Run r .duo x cut z') (near : Near z z')
include h' near

theorem price_step (before : Price t z.1 (r.actual x (pre i) z t) (r.actual x (pre i) z' t)) :
    Price t z.1 (r.actual x (post i) z t) (r.actual x (post i) z' t) := by
  by_cases none : ¬ ∃ c, r.Here i c z
  · have none' : ¬ ∃ c, r.Here i c z' := by
      rintro ⟨c, a⟩
      exact none ⟨c, (h'.shift near.symm a).2⟩
    rw [h.dark ht none, h'.dark ht none']
    exact before
  obtain ⟨c, a⟩ := not_not.mp none
  have a' := (h.shift near a).2
  obtain ⟨F, P, s, ts, l, fees, _⟩ := r.cast.script i c a.1
  -- Use the *same* shear at both sites.
  have e := h.light ht a ts l
  have e' := h'.light ht a' ts l
  rw [e.1, e'.1] at before
  rw [e.2, e'.2]
  exact Price.step l.track (Tracks.U ▸ ht) h.mem near before h'.mem l.good (l.clear _ h.mem)
    fees (h.unit a) (h'.unit a') (changes a near)

theorem price (m) (lo : m ≤ cut) : Price t z.1 (r.actual x m z t) (r.actual x m z' t) := by
  induction m using Fin.induction with
  | zero =>
    unfold Play.actual
    rw [h.identifies lo h.base ht, h'.identifies lo h'.base ht]
    exact Price.base (Tracks.U ▸ ht) h.mem near
  | succ i ih =>
    obtain ⟨i, rfl⟩ := below_cut lo
    exact h.price_step ht h' near (ih (Fin.castSucc_lt_succ.le.trans lo))

end Run

wvariable YardLaws HarmonicTransfer.FarApart Planned HasStageBounds Anchored Datebook Tracks
variable [Kit] [SectorTheory]

theorem ghost {r : Play} {x}
    (h : r.rig.Procession (flag .duo) (pantry .duo) 0 x cut) :
    Ghost.Quote (fun q => world.pathF q.2 (r.isle.ref x cut) q.1) := by
  have price {z z' : Venue K} {t} (ht : t ∈ (LaunchDepth.Track.screen Cadence.t1) Ghost.station)
      (hz : z.1 ∈ Journey.W) (hz' : z'.1 ∈ Journey.W) (near : Near z z') :=
    Run.price ⟨h, hz⟩ (Datebook.U.symm.subset ht) ⟨h, hz'⟩ near cut le_rfl
  have depth : Cadence.d₁ Ghost.station = long.depth := Tracks.depth
  constructor
  · intro t ht y hy θ
    rw [depth]
    exact (price ht hy hy (Near.refl (y, θ))).compare.size
  · intro t ht y hy y' hy' θ θ' near
    have p := price (z := (y, θ)) (z' := (y', θ')) ht hy hy' near
    rw [depth, Geo.Fees.bar₂_sub]
    exact p.compare.variation
  · intro t ht _ y hy θ
    exact (price ht hy hy (Near.refl (y, θ))).tilt

variable [Shape] [Isle.Theory] [Chamber.Theory]

theorem Play.replay (r : Play) : ∃ u, Show r.l r.g r.S r.T u := by
  obtain ⟨ready, walk, march⟩ := r.parade .duo
  exact ⟨r.isle, ⟨rfl, rfl, rfl, fun s => (r.parade s).1, fun hx => ghost (march _ hx)⟩,
    fun _ => r.weak, Play.bill ready walk⟩

/-- A script system through E (Cast) gives a certified deployment (Show). -/
public theorem replay {l g S T} (cast : Cast l g S T) : ∃ u, Show l g S T u :=
  Play.replay ⟨_, _, _, _, cast⟩

end Replay

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
