module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clearance.Clearance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthRaysInstalledGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Install
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSoundings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Evap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT

/-!
# Working over a tape, in cleared hours

We need optical boxes at sites with ribbon-encounter clearance
(`Clearance`), both in regular cylinder coordinates and in comoving
tails. We prepare estimates on using the ribbon tape coordinates
at active sites; also some ambient tools.

Focus first on time. Work around a cylinder time t, with clearance.
Try tape ticks near the stamp for t. The schedule can be reversed
here, producing a cylinder time near t. Thus we can use, for instance,
the calibration of a ribbon trace around a regular time.
In the tail the stamps are just comoving centered timestamps.

This file works simply in terms of lens and anchor (a `Ticket`).
Under the timing conditions a point on tape really places in the
cylinder as desired. E.g., when a pole change is needed we can
safely make it. See “World events” below: `event` gives this point
in outer coordinates, our goal for the next stage (`Transitions`)
being symbolic transition estimates between tape and outer.

Also here, useful for getting there:

* Price and depth comparisons. Clearance stable under power-small
  time shifts.
* Comparing comoving coordinates. Return passage from cylinder.

For EOpt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Course

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Epoch EvRW Price VDom

open Set Function Filter
open Ep Wedge Cyl Kit Ribbon
open scoped Topology Accelerate

epoch_bundle Season where
  force := realForce
  installed := Fill.installed
  ribbon := calibration.and sound_sheet
  craft := workshop
  kit := Kit.spacing
  good := rates_good
  views := uncutBook
  rim := rims
  hierarchy := ladder

attribute [scoped instance] Season.hierarchy

/-- A lens and an anchor time (for tail tasks). -/
structure Ticket (R : Region) (j : Task) where
  i : Kit.Lens
  a : ℝ

variable [Epoch]

lemma book [Season] : UncutBook tuned :=
  Season.views _ (.all tuned_norm)

variable {R : Region} {j : Task}

namespace Ticket

variable [Cur] (b : Ticket R j)

abbrev rail := R.path b.i
abbrev tape := R.tapes b.i
/-- Ruling of this lens. -/
abbrev ruling := b.i.ruling R
abbrev seed := uSeedOn tuned b.i
abbrev c := b.rail.c
abbrev s := b.c.s
abbrev dial := Clearance.dial R b.i
/-- Site depth parameter. -/
abbrev d := j.d b.a
/-- Ratio of depths, for changing tail anchor. -/
abbrev D := depth rates b.i.t b.a

end Ticket

/-- Registration for an active site (the tail anchor must be within bounded
distance of the lens). -/
structure Checked (b : ℋ (Ticket R j)) : Prop where
  lens : Ev b.i.Ok
  tail : j.tail = true → ordinary.Dom (b.a - b.i.t) 1

/-- Working around cylinder time t, in a regular cylinder or comoving. -/
structure Hour (b : ℋ (Ticket R j)) (t : ℋ ℝ) : Prop where
  ok : Ev b.i.Ok
  regular : j.tail = false → Clearance.WarmTime R b.i t
  deep : j.tail = true → R = .interior ∧ Clearance.TailTime b.i b.a t
  moderate : K.Modt (b.d t)⁻¹

/-- Reading near the corresponding stamp. -/
structure Tick (b : ℋ (Ticket R j)) (t s : ℋ ℝ) : Prop extends Hour b t where
  close : Fleck s (b.dial t)

/-- A point x on tape (label, transverse pair, tick). Its
cylinder time of placement doesn't have to be precisely t. -/
structure Across (b : ℋ (Ticket R j)) (t : ℋ ℝ) (x : ℋ (X 4)) :
    Prop extends Tick b t (x 3) where
  here : On b.rail x

variable {b : ℋ (Ticket R j)} {t : ℋ ℝ}

lemma Hour.tick (h : Hour b t) : Tick b t (b.dial t) :=
  ⟨h, .refl _⟩

lemma Hour.openTime (h : Hour b t) : Clearance.OpenTime R b.i t := by
  cases e : j.tail
  · exact (h.regular e).toOpenTime
  obtain ⟨rfl, u⟩ := h.deep e
  exact u.toOpenTime

lemma Hour.times (h : Hour b t) : Ev (t ∈ b.ruling.times) :=
  h.openTime.times t (.refl _)

lemma Hour.interior (h : Hour b t) (e : j.tail = true) : R = .interior :=
  (h.deep e).1

/-! ## Prices and scale separation -/

namespace Ticket

variable (b)

lemma span (b : Ticket R j) [Cur] : b.s = ribbonSpan (lensPrice b.i.track) :=
  by cases R <;> rfl

lemma shutter_eq (b : Ticket R j) [Cur] : b.s.r = shutter := by rw [span]; rfl

lemma width_eq (b : Ticket R j) [Cur] : b.s.width = R0 ^ (-0.1 : ℝ) := by rw [span]; rfl

lemma narrow : Fleck b.s.width 0 := by
  simp only [width_eq]
  exact Tariff.width

lemma scale :
    Ev (b.s.ℓ = waist 0.8 ∨ b.s.ℓ = waist 0.98) := by
  evt []
  rw [span]
  unfold lensPrice
  split <;> norm_num [ribbonSpan]

lemma depth_eq (b : Ticket R j) [Cur] (s : ℝ) : b.s.d s = depth rates 0 s := by
  rw [span]
  simp only [depth, sub_zero]
  rfl

end Ticket

lemma width_shutter [Ladder] (b : ℋ (Ticket R j)) : Ev (0 < b.s.width ∧ b.s.width ≤ shutter) := by
  evt []
  rw [Ticket.width_eq]
  price +logs only [H.one_lt]

lemma shutter_pos [Cur] : 0 < shutter := Real.rpow_pos_of_pos H.pos _

/-- Aperture radius derived from the derivative cap. -/
def radius [Cur] (R : Region) := (Real.sqrt (light R))⁻¹

lemma light_sep [Ladder] (R : Region) :
    Ev (1 < RI ∧ RI ≤ R.reed.R ∧ R.reed.R ≤ light R) := by
  evt []
  cases R <;> simp only [Region.reed, light, ite_true, reduceCtorEq, ite_false]
  all_goals price +logs only [H.one_lt]

lemma light_moderate (R : Region) : K.Modt (light R) := by
  unfold light
  dominance only

section
variable [Ladder]

lemma light_one (R : Region) : Ev (1 < light R) :=
  (light_sep R).mono fun h => (h.1.trans_le h.2.1).trans_le h.2.2

lemma radius_fleck (R : Region) : Fleck (radius R) 0 := by
  unfold radius
  apply Fleck.zero_iff.mpr
  dominance only [(light_sep R).mono fun h => h.2.1.trans h.2.2, light_one R]

lemma radius_pos (R : Region) : Ev (0 < radius R) :=
  (light_one R).mono fun h => inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans h))

lemma radius_mod (R : Region) : K.Modt (radius R)⁻¹ := by
  unfold radius
  dominance only [light_moderate R, light_one R]

lemma aperture (b : ℋ (Ticket R j)) : ¬ K.g.Dom (b.s.width ^ 2) (radius R) := by
  simp only [Ticket.width_eq]
  unfold radius
  dominance only [(light_sep R).mono fun h => h.2.1.trans h.2.2, light_one R]
end

/-! ## Depth comparisons -/

section
variable {a a' u : ℋ ℝ}

/-- Bounded differences of centered times give comparable depths. -/
lemma depth_equiv (h : ordinary.Dom ((u - a) - (t - a')) 1) :
    ordinary.Dom (depth rates a u) (depth rates a' t) ∧
    ordinary.Dom (depth rates a' t) (depth rates a u) := by
  suffices ∀ (a a' u t : ℋ ℝ), ordinary.Dom ((u - a) - (t - a')) 1 →
      ordinary.Dom (depth rates a u) (depth rates a' t) from
    ⟨this _ _ _ _ h, this _ _ _ _ (by vdom [h])⟩
  intro a₁ a₂ s₁ s₂ hb
  have he : Ev (depth rates a₁ s₁ =
      Real.exp (rates.κ * ((s₁ - a₁) - (s₂ - a₂))) * depth rates a₂ s₂) := by
    evt []
    unfold depth
    rw [← Real.exp_add]
    congr 1
    ring
  have hb' : ordinary.Dom (rates.κ * ((s₁ - a₁) - (s₂ - a₂))) 1 := by
    dominance only [hb]
  obtain ⟨c, hc⟩ := hb'.exists_cv
  dominance only [he, (hc.post Real.continuous_exp.continuousAt).dom]
end

lemma Ticket.regular (e : j.tail = false) (b : Ticket R j) [Cur] :
    b.d = 1 := by simp [d, Task.d, e]

lemma Ticket.deep (e : j.tail = true) (b : Ticket R j) [Cur] :
    b.d = depth rates b.a := by simp [d, Task.d, e]

lemma Ticket.dpos (b : Ticket R j) [Cur] (t : ℝ) : 0 < b.d t := by
  cases e : j.tail
  · simp [b.regular e]
  · rw [b.deep e]; exact depth_pos ..

lemma Checked.ratio (h : Checked b) (e : j.tail = true) :
    ordinary.Dom b.D 1 ∧ ordinary.Dom (1 : ℋ ℝ) b.D := by
  simpa only [Ticket.D, depth_self] using depth_equiv
    (a := b.i.t) (a' := 0) (u := b.a) (t := 0) (by simpa using h.tail e)

namespace Hour
variable (h : Hour b t)
include h

lemma checked : Checked b :=
  ⟨h.ok, fun e => (h.deep e).2.anchor⟩

lemma decay (e : j.tail = true) : Cv (b.d t) 0 := by
  simp only [Ticket.deep e]
  have hd := depth_equiv (a := b.a) (a' := b.i.t) (u := t) (t := t)
    (by vdom [(h.deep e).2.anchor])
  exact hd.1.cv_zero (h.deep e).2.depth

lemma bounded : ordinary.Dom (b.d t) 1 := by
  cases e : j.tail
  · simp only [Ticket.regular e, Pi.one_apply]
    exact .refl
  · exact (h.decay e).dom

lemma stamp (e : j.tail = true) :
    Ev (b.dial t = t - b.i.t) := by
  obtain ⟨rfl, g⟩ := h.deep e
  exact g.stamp t (.refl _)

end Hour

namespace Tick
variable {s : ℋ ℝ} (h : Tick b t s)
include h

lemma regular_depth (e : j.tail = false) : K.Mag 0 (b.s.d s) := by
  have hd := (h.regular e).depth
  simp only [← Region.path_case] at hd
  change K.Mag 0 (b.s.d (b.dial t)) at hd
  simp only [Ticket.depth_eq] at hd ⊢
  have pq := depth_equiv (a := 0) (a' := 0) (u := s) (t := b.dial t)
    (by simpa using h.close.cv.dom)
  dominance only [hd, pq]

lemma deep_depth (e : j.tail = true) :
    ordinary.Dom (b.s.d s) (b.d t) ∧ ordinary.Dom (b.d t) (b.s.d s) := by
  simp only [Ticket.depth_eq, Ticket.deep e]
  exact depth_equiv (by vdom [h.close.cv.dom, h.stamp e, (h.deep e).2.anchor])

lemma compare :
    K.g.Dom (b.s.d s) (b.d t) ∧ K.g.Dom (b.d t) (b.s.d s) := by
  cases e : j.tail
  · simp only [Ticket.regular e, Pi.one_apply]
    constructor <;> dominance only [h.regular_depth e]
  · exact ⟨(h.deep_depth e).1.of_ordinary, (h.deep_depth e).2.of_ordinary⟩

lemma warm_of (m : K.Mag 0 (b.d t)) : ¬ Frost b.rail s := by
  rw [Frost, not_not]
  change K.g.Dom (1 : ℋ ℝ) (b.s.d s)
  dominance only [m, h.compare.2]

lemma warm (e : j.tail = false) : ¬ Frost b.rail s :=
  h.warm_of (by simp only [Ticket.regular e, Pi.one_apply]; dominance only)

lemma compact (e : j.tail = false)
    (k : R = .interior → ordinary.Dom (t - b.i.t) 1) :
    ordinary.Dom s 1 :=
  h.close.bounded ((h.regular e).compact k)

lemma inside :
    Ev (s ∈ Ioo b.s.lo b.c.hi) := by
  have g := h.openTime.tick s h.close
  simp only [← Region.path_case] at g
  exact g

lemma shift {r : ℋ ℝ} (g : Fleck r s) : Tick b t r :=
  ⟨h.toHour, g.trans h.close⟩

lemma strict :
    Ev (s ∈ Ioo b.s.lo (b.c.hi - b.s.width)) := by
  have g : Fleck (s + b.s.width) s := by
    simpa only [add_zero] using (Fleck.refl s).add (Ticket.narrow b)
  evt [h.inside, (h.shift g).inside] with a c
  exact ⟨a.1, lt_sub_iff_add_lt.mpr c.2⟩

variable [Season]

lemma negative (e : j.tail = true) (c : ℝ) : Ev (s < c) := by
  have cv := (h.deep_depth e).1.cv_zero (h.decay e)
  simp only [Ticket.depth_eq, depth, sub_zero] at cv
  evt [cv.eventually (gt_mem_nhds (Real.exp_pos (rates.κ * c)))] with he
  exact lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp he) Season.good.pos.le

lemma tail (e : j.tail = true) :
    Ev (s ≤ b.rail.mast) := by
  obtain rfl := h.interior e
  obtain ⟨c, hc⟩ := (Season.craft.per h.ok).mast
  evt [hc, h.negative e c] with hc hs
  exact le_trans hs.le hc.1

lemma bend (hs : Fleck s 0) : j.tail = false ∧ R = .interior := by
  cases e : j.tail
  · exact ⟨rfl, (h.regular e).bend (h.close.symm.trans hs)⟩
  obtain ⟨_, hc, ht⟩ := ((hs.ev zero_lt_one).and (h.negative e (-1))).exists
  exfalso
  linarith only [ht, (abs_lt.mp hc).1]

end Tick

/-! ## Scalar clock inversion -/

/-- Increasing bi-Lipschitz for the ordinary gauge on all
power-small steps about c. -/
def Clock (f : ℋ (ℝ → ℝ)) (c : ℋ ℝ) : Prop :=
  ∀ ⦃s t : ℋ ℝ⦄, Fleck s c → Fleck t c → Ev (s < t) →
    Ev (f s < f t) ∧ ordinary.Dom (f t - f s) (t - s) ∧ ordinary.Dom (t - s) (f t - f s)

namespace Clock
omit [Epoch]
variable {f : ℋ (ℝ → ℝ)} {c s : ℋ ℝ} (h : Clock f c)
include h

lemma bi (hs : Fleck s c) (ht : Fleck t c) :
    ordinary.Dom (f s - f t) (s - t) ∧ ordinary.Dom (s - t) (f s - f t) := by
  have tri : Ev (s < t ∨ s = t ∨ t < s) := .all (lt_trichotomy ..)
  simp only [Ev.or_iff] at tri
  rcases tri with e | e | e
  · obtain ⟨_, a, b⟩ := h hs ht e
    constructor <;> vdom [a, b]
  · evrw [e]
    simp only [sub_self]
    exact ⟨.refl, .refl⟩
  · exact (h ht hs e).2

lemma fleck (hs : Fleck s c) : Fleck (f s) (f c) :=
  hs.dom (by dominance only [(h.bi hs (.refl _)).1])

lemma continuous (S : ℋ (Set ℝ)) (d : ∀ x : ℋ ℝ, Ev (x ∈ S) → Fleck x c) :
    Ev (ContinuousOn f S) := by
  have lip : Ev (∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ K.val * dist x y) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro x hx y hy
    simp only [Real.dist_eq]
    dominance only [(h.bi (d _ hx) (d _ hy)).1]
  exact lip.mono fun a => (LipschitzOnWith.of_dist_le_mul (K := ⟨_, K.pos.le⟩) a).continuousOn

/-- In particular these clocks cover the whole class of nearby readings.
Use an interval whose ends are further (in powers) than the target
displacement, so that the image straddles. -/
lemma cover {y : ℋ ℝ} (d : Fleck y (f c)) :
    ∃ x : ℋ ℝ, Fleck x c ∧ Ev (f x = y) := by
  let w : ℋ ℝ := Real.sqrt (|y - f c| + K.val⁻¹)
  unfold Fleck at d
  have p : Ev (0 < w) := by dsimp only [w]; dominance only
  have u : Fleck w 0 := Fleck.zero_iff.mpr (by dsimp only [w]; dominance only [d])
  have sub (z : ℋ ℝ) (e : Ev (z ∈ Icc (c-w) (c+w))) : Fleck z c :=
    u.dom (by simp only [← Real.closedBall_eq_Icc] at e; vdom [e])
  have target : Ev (y ∈ Icc (f (c-w)) (f (c+w))) := by
    obtain ⟨m, _, a⟩ := h (u.dom (by vdom)) (.refl _) (p.mono fun p => sub_lt_self c p)
    obtain ⟨n, _, b⟩ := h (.refl _) (u.dom (by vdom)) (p.mono fun p => lt_add_of_pos_right c p)
    simp only [sub_sub_cancel] at a
    simp only [add_sub_cancel_left] at b
    have little : ¬ ordinary.Dom w (y - f c) := by dsimp only [w]; dominance only [d]
    have step (z : ℋ ℝ) (mz : Ev (0 < z)) (b : ordinary.Dom w z) :
        Ev (|y - f c| ≤ z) := by dominance only [mz, b, little]
    have l := step _ (m.mono fun h => sub_pos.mpr h) a
    have r := step _ (n.mono fun h => sub_pos.mpr h) b
    evt [l, r]
    exact ⟨sub_le_sub_iff_right (f c) |>.mp (by simpa only [neg_sub] using (abs_le.mp l).1),
      sub_le_sub_iff_right (f c) |>.mp (abs_le.mp r).2⟩
  have ex : Ev (∃ x ∈ Icc (c-w) (c+w), f x = y) := by
    evt [target, p, h.continuous _ sub] with t p g
    exact intermediate_value_Icc (by price only [p]) g t
  obtain ⟨x, e⟩ := Ev.exists_iff.mp ex
  obtain ⟨mx, ex⟩ := Ev.and_iff.mp e
  exact ⟨x, sub _ mx, ex⟩

end Clock

omit [Epoch] in
lemma clock_of_deriv {f v : ℋ (ℝ → ℝ)} {c : ℋ ℝ}
    (h : ∀ x : ℋ ℝ, Fleck x c →
      Ev (HasDerivAt f (v x) x) ∧ ordinary.Dom (v x) 1 ∧
      Ev (0 < v x) ∧ ordinary.Dom (1 : ℋ ℝ) (v x)) :
    Clock f c := by
  intro s t hs ht lt
  have sub (x : ℋ ℝ) (e : Ev (x ∈ uIcc s t)) : Fleck x c := by
    refine Fleck.trans ((hs.trans ht.symm).seg ?_) hs
    simpa only [segment_eq_uIcc]
  have d : Ev (∀ x ∈ uIcc s t, HasDerivAt f (v x) x) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun e => (h _ (sub x e)).1
  obtain ⟨x, e⟩ := Ev.exists_iff.mp (d.mono fun a => mvt_uIcc a)
  obtain ⟨i, p⟩ := Ev.and_iff.mp e
  obtain ⟨_, a, b, r⟩ := h x (sub x i)
  refine ⟨?_, by dominance only [a, p], by dominance only [r, p]⟩
  evt [b, p, lt]
  exact sub_pos.mp (p.symm ▸ mul_pos b (sub_pos.mpr lt))

/-! ## Schedule -/

section
variable [Season]

lemma Hour.schedule (h : Hour b t) : ∃ C : ℝ, 0 < C ∧ Ev (OnSchedule b.i C) := by
  obtain ⟨C, pos, g⟩ := Season.ribbon.1.schedule
  exact ⟨C, pos, (g.and h.ok).mono fun ⟨a, u⟩ => a _ u⟩

lemma Hour.dial_clock (h : Hour b t) : Clock b.dial t := by
  intro r s hr hs lt
  obtain ⟨C, pos, g⟩ := h.schedule
  have m : Ev (b.dial s - b.dial r ∈ Icc (C⁻¹ * (s-r)) (C * (s-r))) := by
    evt [g, h.openTime.times r hr, h.openTime.times s hs, lt] with g a d lt
    exact g.increasing _ _ _ a d lt.le
  have p := lt.mono fun l => sub_pos.mpr l
  simp only [mem_Icc, Ev.and_iff] at m
  have q : Ev (0 < b.dial s - b.dial r) :=
    (m.1.and p).mono fun a => (mul_pos (inv_pos.mpr pos) a.2).trans_le a.1
  refine ⟨q.mono fun h => sub_pos.mp h, ?_, ?_⟩ <;> dominance only [p, q, pos, m]

lemma Tick.reverse {s : ℋ ℝ} (h : Tick b t s) :
    ∃ u : ℋ ℝ, Ev (u ∈ b.ruling.times ∧ b.dial u = s) := by
  obtain ⟨u, f, e⟩ := h.dial_clock.cover h.close
  exact ⟨u, (h.openTime.times u f).and e⟩

lemma Hour.shift (h : Hour b t) {u : ℋ ℝ} (hu : Fleck u t) : Hour b u := by
  have dial := h.dial_clock.fleck hu
  have op : Clearance.OpenTime R b.i u :=
    ⟨fun v hv => h.openTime.times v (hv.trans hu),
     fun r hr => h.openTime.tick r (hr.trans dial)⟩
  have pq (a : ℋ ℝ) :=
    depth_equiv (a := a) (a' := a) (u := u) (t := t) (by vdom [hu.cv.dom])
  refine ⟨h.ok, fun e => ?_, fun e => ?_, ?_⟩
  · have m := h.regular e
    refine ⟨op, ?_, fun k => ?_, fun near => m.bend (dial.symm.trans near)⟩
    · simp only [← Region.path_case]
      exact (h.tick.shift dial).regular_depth e
    · exact dial.bounded (m.compact (fun r => by vdom [k r, hu.cv.dom]))
  · obtain ⟨rfl, m⟩ := h.deep e
    exact ⟨rfl, op, m.anchor, (pq b.i.t).1.cv_zero m.depth,
      fun v hv => m.stamp v (hv.trans hu)⟩
  · cases e : j.tail
    · simp only [Ticket.regular e, Pi.one_apply]; dominance only
    have hm := h.moderate
    simp only [Ticket.deep e] at hm ⊢
    dominance only [hm, (pq b.a).2, Ev.all (depth_pos rates b.a t)]

end

/-! ## Cap and jet helpers -/

section
omit [Epoch]

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Gauge} {k : ℕ∞} {x : ℋ E} {f : ℋ (E → F)} {c : ℋ ℝ}

lemma sym_of_error {g : ℋ (E → F)} {w : ℋ (ι → ℝ)}
    (h : G.Sym k (fun z => f z - g z) x w c) (hg : G.Sym k g x w c) :
    G.Sym k f x w c :=
  (h.add hg).congr (.all (.of_forall fun _ => (sub_add_cancel _ _).symm))

end

/-! ## Changing comoving coordinates

In tails the *tape* comoving coordinates use the raw pose and the
lens anchor, while the *outer* ones use a smooth pose with a
possibly different anchor. Everywhere we use the change of
comoving coordinates, it is indistinguishable (even to high
order) from an anisotropic dilation. Indeed the raw and smooth
charts differ negligibly, and conversion to comoving coordinates
magnifies at worst by powers of the frequency.

We first describe this in coordinates with absolute timestamps.
-/

namespace Tail

/-- Raw (for deriving the tape) and smooth (for passing the tape). -/
inductive Version
  | raw
  | nice

section
variable [Cur]

def align : Version → X 4 → X 4
  | .raw => chart
  | .nice => chartNiceOn tuned

def away : Version → X 4 → X 4
  | .raw => chartInv
  | .nice => chartInvNiceOn tuned

/-- From comoving to cylinder. -/
def send (v : Version) (a : ℝ) :=
  align v ∘ com focus rates a

def getBack (v : Version) (a : ℝ) :=
  uncom focus rates a ∘ away v

/-- Between two comoving systems. -/
def switch (v w : Version) (a c : ℝ) :=
  getBack w c ∘ send v a

variable (v w : Version) (a c : ℝ) (x : X 4)

lemma away_time : away v x 0 = x 0 := by cases v <;> rfl

lemma send_time : send v a x 0 = x 0 := by cases v <;> rfl

lemma back_time : getBack v a x 0 = x 0 := by cases v <;> rfl

lemma switch_time : switch v w a c x 0 = x 0 :=
  (back_time w c _).trans (send_time ..)

end

def dilate (r : ℝ) (x : X 4) :=
  X.cons (x 0) (dil rates r x.tail)

variable [Season] (v w : Version) {a c : ℋ ℝ} {x : ℋ (X 4)}

lemma maps : ∃ z, MapBook z (align v) (away v) :=
  match v with
  | .raw => ⟨_, book.raw.maps⟩
  | .nice => ⟨_, book.nice.maps⟩

lemma undo : Ev (LeftInverse (getBack v a) (send v a)) :=
  (maps v).choose_spec.left.mono fun h x => by
    simp only [getBack, send, comp_apply, h _, uncom_com]

lemma redo : Ev (LeftInverse (send v a) (getBack v a)) :=
  (maps v).choose_spec.right.mono fun h x => by
    simp only [getBack, send, comp_apply, h _, com_uncom]

lemma host_three : (3 : ℕ∞) ≤ kHost := by
  have : Ladder := inferInstance
  have large : 10 ≤ root := by price only
  exact_mod_cast (show (3 : ℕ) ≤ kHost by unfold kHost; omega)

lemma align_speed : MapSpeed (align v) x :=
  (maps v).choose_spec.speed_chart x

/-- In comoving coordinates with anchor a. -/
structure Point (a : ℋ ℝ) (x : ℋ (X 4)) : Prop where
  depth : ordinary.Dom (depth rates a (x 0)) 1
  space : ordinary.Dom x.tail 1

lemma weights (i : Fin 3) : 0 < wt rates i ∧ wt rates i ≤ 1 := by
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    obtain ⟨lo, hi⟩ := Season.good.α_range i
    simpa [αs_eq] using And.intro lo (hi.le.trans (by norm_num : (2e-6 : ℝ) ≤ 1))

lemma RI_one : K.g.Dom (1 : ℋ ℝ) RI := by
  dominance only [(light_sep .interior).mono fun h => h.1]

namespace Point
variable (p : Point a x)
include p

lemma shrink :
    ordinary.Drift ⊤ (com focus rates a) x 1 1 := by
  refine .pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact Gauge.Drift.id.apply 0
  | succ i =>
    have hx : ordinary.Dom (x i.succ) 1 :=
      p.space.coord i
    have h := sym_com rates a focus i hx
    have h' : ordinary.Sym ⊤ (fun q => com focus rates a q i.succ - focus i) x 1 1 := by
      refine (h.mono ?_).cost (fun _ => .const _)
      dominance only [p.depth, (weights i).1, Ev.all (depth_pos rates a (x 0))]
    exact (sym_of_error h' (.fixed _)).drift

lemma speed : MapSpeed (send v a) x :=
  ⟨(align_speed v).low.comp (p.shrink.lower le_top).fits_one,
    (align_speed v).high.comp (p.shrink.of_ordinary.raise_unit RI_one).fits_inv⟩

end Point

omit [Season] in
lemma switch_spatial [Cur] (a c : ℝ)
    (h : LeftInverse (away v) (align v)) (x : X 4) (i : Fin 3) :
    switch v w a c x i.succ - dilate (depth rates a c) x i.succ =
      depth rates c (x 0) ^ (-wt rates i) *
        (away w (send v a x) i.succ - away v (send v a x) i.succ) := by
  have e : dilate (depth rates a c) x = uncom focus rates c (away v (send v a x)) := by
    rw [send, comp_apply, h, uncom_change]
    rfl
  rw [e, switch, comp_apply, getBack, comp_apply]
  simp only [uncom, X.cons_succ, dil_apply, away_time, send_time, Pi.sub_apply, X.tail_apply]
  have d := (depth_pos rates c (x 0)).le
  rw [Real.inv_rpow d, Real.rpow_neg d]
  ring

lemma away_change {d : ℋ ℝ} (hd : ¬ K.Negl d) :
    K.g.Sym ⊤ (away w - away v) x 1 d := by
  have p := (book.smooth.inv x).sym hd
  cases w <;> cases v
  · simp only [sub_self]; exact .zero
  · exact p.neg.congr (.all (.of_forall fun _ => (neg_sub _ _).symm))
  · exact p
  · simp only [sub_self]; exact .zero

/-- The full change is a dilation plus a negligible error,
including derivative control. -/
lemma switch_evap (p : Point a x)
    (modt : K.Modt (depth rates c (x 0))⁻¹) :
    Evap ⊤ (switch v w a c - dilate (depth rates a c)) x := by
  refine Evap.of_rate (r := RI) (by dominance only) fun d => ?_
  refine .pi fun i => ?_
  cases i using Fin.cases with
  | zero =>
    refine Gauge.Sym.zero.congr (.all (.of_forall fun z => ?_))
    change switch v w a c z 0 - z 0 = 0
    rw [switch_time, sub_self]
  | succ i =>
    let s : ℋ ℝ := depth rates c (x 0) ^ (-wt rates i)
    have cost : ¬ K.Negl (K.val ^ d / s) := by
      dsimp only [s]
      dominance only [modt, (weights i).1, Ev.all (depth_pos rates c (x 0))]
    have h := (away_change v w cost).comp ((p.speed v).high.fits_inv.cost_right (fun _ => RI_one))
    have g : K.g.Sym ⊤ (fun z => depth rates c (z 0) ^ (-wt rates i)) x
        (fun _ => RI) s :=
      (sym_depth_first K.g rates c x _).cost (fun _ => Gauge.Dom.trans (.const _) RI_one)
    refine ((g.mul (h.apply i.succ)).mono (by dominance only)).congr ?_
    evt [(maps v).choose_spec.left] with lv
    exact .of_forall fun z => switch_spatial v w a c lv z i

/-- Thus, for comparable anchors, a bounded-cost drift even
in very deep tails (`modt` for the smooth/raw pose error). -/
lemma switch_drift (p : Point a x)
    (modt : K.Modt (depth rates c (x 0))⁻¹)
    (ratio : ordinary.Dom (depth rates a c) 1) :
    ordinary.Drift ⊤ (switch v w a c) x 1 1 ∧
      ordinary.Dom (X.tail (switch v w a c x)) 1 := by
  suffices ∀ i : Fin 3, ordinary.Sym ⊤ (fun z => switch v w a c z i.succ) x 1 1 by
    refine ⟨.pi (fun i => ?_), .pi (fun i => (this i).val)⟩
    cases i using Fin.cases
    · simp only [switch_time]
      exact Gauge.Drift.id.apply 0
    · exact (this _).drift
  intro i
  have h₁ := ((switch_evap v w p modt).ord (s := 1)
    (by dominance only)).apply i.succ
  have h₂ : ordinary.Sym ⊤ (fun z => dilate (depth rates a c) z i.succ) x 1 1 := by
    simp only [dilate, X.cons_succ, dil_apply, X.tail_apply]
    have hx : ordinary.Sym ⊤ (fun z => z i.succ) x 1 1 :=
      (Gauge.Drift.id.apply i.succ).sym (p.space.coord i)
    have pw : ordinary.Dom (depth rates a c ^ wt rates i) 1 := by
      dominance only [ratio, (weights i).1, Ev.all (depth_pos rates a c)]
    simpa only [mul_one] using (Gauge.Sym.const pw).mul hx
  exact sym_of_error h₁ h₂

/-- Even for straight conversion from cylinder to comoving,
have estimates losing inverse depth. -/
lemma back_drift (hx : ordinary.Dom x.tail 1) (d : ordinary.Dom (depth rates a (x 0)) 1) :
    ordinary.Drift 1 (getBack v a) x 1 (depth rates a (x 0))⁻¹ := by
  have pos := Ev.all (depth_pos rates a (x 0))
  refine .pi fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp only [back_time]
    exact (Gauge.Drift.id.apply 0).mono (by dominance only [d, pos])
  | succ i =>
    have hi : ordinary.Sym 1 (fun y => away v y i.succ) x 1 1 := by
      have s := (((maps v).choose_spec.low_inv x).apply i.succ).lower
        (le_trans (by decide : (1 : ℕ∞) ≤ 3) host_three)
      exact sym_of_error s ((Gauge.Drift.id.apply i.succ).sym (hx.coord i))
    have dep : ordinary.Sym 1 (fun y => depth rates a (y 0) ^ (-wt rates i)) x 1
        (depth rates a (x 0))⁻¹ := by
      refine (((sym_depth_first ordinary rates a x (-wt rates i)).lower le_top).cost
        (fun _ => .const _)).mono ?_
      dominance only [(weights i).2, pos, d]
    simp only [getBack, comp_apply, uncom, X.cons_succ, dil_apply, Pi.sub_apply,
      X.tail_apply, away_time, Real.inv_rpow (depth_pos ..).le, ← Real.rpow_neg (depth_pos ..).le]
    simpa only [mul_one] using (dep.mul (hi.sub (.fixed _))).drift

end Tail

/-! ## Calculus across a little stretch -/

section
omit [Epoch]
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Gauge} {k : ℕ∞} {x y : ℋ E} {f : ℋ (E → F)} {a c : ℋ ℝ}

lemma pd_dom (h : G.Drift k f x 1 a) (hk : 1 ≤ k) (i : ι) :
    G.Dom (pd i f x) a := by
  simpa only [Pi.one_apply, mul_one] using! (h.pd i (l := 0) (by simpa using hk)).val

lemma secant_scaled [Fintype ι] (hk : 1 ≤ k)
    (h : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → G.Drift k f z (fun _ => c) a) :
    G.Dom (f y - f x) (‖y - x‖ * (a * c)) := by
  refine Gauge.dom_segment_coord (fun z hz => ⟨(h z hz).uc.diff hk, fun i => ?_⟩)
  have w : G.Dom (y - x) ‖y - x‖ := by dominance only
  exact (w.clm (Axes.coord i)).smul ((h z hz).pd i (l := 0) (by simpa using hk)).val

lemma secant [Fintype ι] (hk : 1 ≤ k)
    (h : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → G.Drift k f z 1 1) :
    G.Dom (f y - f x) ‖y - x‖ := by
  simpa only [mul_one] using secant_scaled (c := 1) hk h

end

/-! ## Outer and world coordinates -/

open Course.Tail

section
def withdraw [Cur] (j : Task) (a : ℝ) : X 4 → X 4 :=
  if j.tail then getBack .nice a else id

lemma place_regular (e : j.tail = false) (a : ℝ) [Cur] : j.place a = id := by simp [Task.place, e]

lemma place_deep (e : j.tail = true) (a : ℝ) [Cur] : j.place a = send .nice a := by
  rw [Task.place, ite_eq_left e]; rfl

lemma place_time [Cur] (a : ℝ) (q : X 4) : j.place a q 0 = q 0 := by
  cases e : j.tail
  · rw [place_regular e]; rfl
  · rw [place_deep e, send_time]

end

section
variable [Season] {a : ℋ ℝ} {q : ℋ (X 4)}

lemma undo_place :
    Ev (LeftInverse (withdraw j a) (j.place a)) := by
  cases e : j.tail
  · simp only [withdraw, place_regular e, e, reduceCtorEq, ite_false]
    exact .all (fun _ => rfl)
  · simp only [withdraw, place_deep e, e, ite_true]
    exact undo _

lemma redo_place :
    Ev (LeftInverse (j.place a) (withdraw j a)) := by
  cases e : j.tail
  · simp only [withdraw, place_regular e, e, reduceCtorEq, ite_false]
    exact .all (fun _ => rfl)
  · simp only [withdraw, place_deep e, e, ite_true]
    exact redo _

lemma place_diff :
    Ev (DifferentiableAt ℝ (j.place a) q) := by
  cases e : j.tail
  · simp only [place_regular e]
    exact .all differentiableAt_id
  · simp only [place_deep e]
    have s := align_speed (x := com focus rates a q) .nice
    evt [(s.low.lower host_three).uc.diff (by decide)] with m
    exact m.comp q ((com_reg _ _ _ _).differentiableAt (by simp))

lemma place_low (h : ordinary.Dom q.tail 1) (hd : ordinary.Dom (j.d a (q 0)) 1) :
    ordinary.Drift 3 (j.place a) q 1 1 := by
  cases e : j.tail
  · simp only [place_regular e]
    exact .id
  · simp only [place_deep e]
    simp only [Task.d, e, ite_true] at hd
    exact (Point.speed .nice ⟨hd, h⟩).low.lower host_three

/-- Authority to pass back through outer coordinates, from a permit. -/
structure Return (j : Task) (a : ℋ ℝ) (q : ℋ (X 4)) : Prop where
  tube : Ev (j.place a q ∈ tube 1)
  depth : ordinary.Dom (j.d a (q 0)) 1
  moderate : K.Modt (j.d a (q 0))⁻¹

omit [Season] in
lemma returnable (p : Permit R j a q) : Return j a q := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r, _, hr, halo⟩ := p.stencil
    have h := halo q (hr.mono fun h => by simpa using h.le) (j.place a q)
      (by simp only [sub_self]; dominance only)
    exact h.1.mono (fun h => interior_subset h)
  · cases e : j.tail
    · simp only [Task.d, e, reduceCtorEq, ite_false]
      exact .refl
    · simpa only [pow_zero, mul_one] using ((p.deep e).2.1 0).dom
  · have hi : K.Modt j.heavy := by unfold Task.heavy; dominance only
    dominance only [hi, p.depth]

omit [Season] in
lemma d_equiv {u : ℋ ℝ} (h : ordinary.Dom (u - t) 1) :
    ordinary.Dom (j.d a u) (j.d a t) ∧ ordinary.Dom (j.d a t) (j.d a u) := by
  unfold Task.d
  cases j.tail
  · exact ⟨.refl, .refl⟩
  · exact depth_equiv (by vdom [h])

namespace Return
variable (r : Return j a q)
include r

lemma drift {y : ℋ (X 4)} (hy : Fleck y (j.place a q)) :
    ordinary.Drift 1 (withdraw j a) y 1 (j.d a (q 0))⁻¹ := by
  have fy : Fleck (y 0) (q 0) := by simpa only [place_time] using hy.coord 0
  have ratio := d_equiv (j := j) (a := a) fy.cv.dom
  have d := r.depth
  cases e : j.tail
  · simp only [withdraw, Task.d, e, reduceCtorEq, ite_false, Pi.one_apply, inv_one]
    exact .id
  · simp only [withdraw, Task.d, e, ite_true] at d ratio ⊢
    have space : ordinary.Dom y.tail 1 :=
      hy.tail.bounded <| .of_le (r.tube.mono fun h =>
        (norm_le_len _).trans (by rw [abs_one]; exact h))
    exact (back_drift _ space (ratio.1.trans d)).mono
      (by dominance only [ratio, Ev.all (depth_pos rates a (y 0))])

lemma stencil {y : ℋ (X 4)} (hy : K.Negl (y - j.place a q)) :
    K.Negl (withdraw j a y - q) := by
  have f : Fleck y (j.place a q) := .of_not_lo (by dominance only [hy])
  have h := secant_scaled (y := y) le_rfl fun z hz => r.drift (f.symm.seg hz)
  have hx : Ev (withdraw j a (j.place a q) = q) :=
    undo_place.mono fun p => p _
  evrw [hx] at h
  dominance only [hy, h, r.moderate]

lemma det :
    Ev ((jac (j.place a) q).det ≠ 0) ∧ K.Modt (jac (j.place a) q).det⁻¹ := by
  have h := r.drift (.refl _)
  have b := (h.along_jac (l := 0) (by decide)).val.det
  have m : Ev ((jac (withdraw j a) (j.place a q)).det * (jac (j.place a) q).det = 1) := by
    evt [undo_place (j := j) (a := a), place_diff (j := j) (a := a) (q := q),
      h.uc.diff le_rfl] with e f g
    rw [← Mat.det_mm, ← jac_comp g f, show withdraw j a ∘ j.place a = id from funext e,
      jac_id, Mat.det_one]
  exact ⟨m.mono fun p => right_ne_zero_of_mul_eq_one p, by dominance only [m, b, r.moderate]⟩

end Return

end

/-! ## The cylinder change in exterior placements -/

abbrev readMaster (R : Region) := readCylinder R.rulingSide

/-- Bounded apart from both poles in the exterior. -/
def Belt (R : Region) (y : ℋ (X 4)) :=
  R = .exterior → ∃ c : ℝ, 0 < c ∧ Ev (rad y ∈ Icc c (1.5 - c))

namespace Belt
omit [Epoch]
variable {y : ℋ (X 4)} (h : Belt R y)
include h

lemma fleck {z : ℋ (X 4)} (f : Fleck z y) : Belt R z := by
  intro e
  obtain ⟨c, p, g⟩ := h e
  refine ⟨c / 2, by positivity, ?_⟩
  evt [g, f.ev (show 0 < c / 4 by positivity)] with g d
  price +defeq only [g, Fixed.rad_lip z y, d]

lemma overlap (e : R = .exterior) : Ev (rad y ∈ Ioo 0 1.5) := by
  obtain ⟨c, p, g⟩ := h e
  exact g.mono fun g => ⟨p.trans_le g.1, g.2.trans_lt (sub_lt_self _ p)⟩

lemma projects : Ev (R.projects y) := by
  cases R with
  | exterior => exact h.overlap rfl
  | _ => exact .all trivial

lemma cross (s : Side) : Belt R (cross s y) := by
  intro e
  obtain ⟨c, p, g⟩ := h e
  refine ⟨c, p, ?_⟩
  evt [g, h.overlap e] with g m
  rw [rad_cross m]
  price only [g]

lemma master : Belt R (R.master y) := by
  rintro rfl
  exact h.cross .outer rfl

lemma read : Belt R (readMaster R y) := by
  rintro rfl
  exact h.cross .inner rfl

lemma master_drift : ordinary.Drift ⊤ R.master y 1 1 := by
  cases R with
  | exterior =>
    obtain ⟨_, p, g⟩ := h rfl
    exact Fixed.cross_drift .outer p g
  | _ => exact .id

lemma read_drift : ordinary.Drift ⊤ (readMaster R) y 1 1 := by
  cases R with
  | exterior =>
    obtain ⟨_, p, g⟩ := h rfl
    exact Fixed.cross_drift .inner p g
  | _ => exact .id

lemma master_reg : Ev (CAt ⊤ R.master y ∧ (jac R.master y).det ≠ 0) := by
  cases R with
  | exterior => exact (h.overlap rfl).mono fun m => ⟨cross_cAt m.1, cross_det m⟩
  | _ =>
    simp only [Region.master, jac_id, Mat.det_one]
    exact .all ⟨contDiffAt_id, one_ne_zero⟩

lemma overlap_near (e : R = .exterior) :
    Ev (∀ᶠ z in 𝓝 y, rad z ∈ Ioo 0 1.5) :=
  (h.overlap e).mono fun m =>
    continuous_rad.continuousAt (isOpen_Ioo.mem_nhds m)

lemma forget : Ev (∀ᶠ z in 𝓝 y, readMaster R (R.master z) = z) := by
  cases R with
  | exterior =>
    exact (h.overlap_near rfl).mono fun m => m.mono fun _ hm => cross_cross (s := .outer) hm
  | _ => exact .all (.of_forall fun _ => rfl)

lemma recall : Ev (R.master (readMaster R y) = y) := by
  cases R with
  | exterior => exact (h.overlap rfl).mono fun hm => cross_cross (s := .inner) hm
  | _ => exact .all rfl

lemma inverse :
    ordinary.Sym ⊤ (fun z => (jac R.master z).inv) y 1 1 := by
  have g : ordinary.Sym ⊤ (jac (readMaster R)) (R.master y) 1 1 :=
    h.master.read_drift.along_jac le_top
  refine (g.comp h.master_drift.fits_one).congr ?_
  cases R with
  | exterior =>
    exact (h.overlap_near rfl).mono fun m => m.mono fun _ hm => cross_inv (s := .outer) hm
  | _ =>
    exact .all (.of_forall fun _ => by
      simp [Region.master, readMaster, Region.rulingSide, readCylinder])

end Belt

/-! ## World events -/

namespace Ticket
variable [Cur] (b : Ticket R j)

/-- Event in world coordinates (this region's cylinder). -/
def world := traceEmb b.i b.tape R.rulingSide

/-- In the site's outer coordinates. -/
def event := withdraw j b.a ∘ b.world

/-- Read tape coordinates in the outer chart. -/
def read := R.decode b.i ∘ j.place b.a

/-- Event in the master cylinder. -/
def master (x : X 4) := b.tape.emb x + b.c.offset

lemma world_eq : b.world = readMaster R ∘ b.master := by cases R <;> rfl

end Ticket

section
variable {x : ℋ (X 4)}

lemma Across.box (h : Across b t x) : Ev (x ∈ (R.roster b.i).box) := by
  simp only [← Region.path_case]
  have here := h.here
  unfold On at here
  evt [here, h.strict] with g m
  exact ⟨g.1, m.1.le, m.2.le⟩

lemma event_regular (e : j.tail = false) (b : Ticket R j) [Cur] :
    b.event = b.world := by simp [Ticket.event, withdraw, e]

variable [Season]

lemma placed (b : ℋ (Ticket R j)) (x : ℋ (X 4)) :
    Ev (j.place b.a (b.event x) = b.world x) :=
  redo_place.mono fun p => p _

lemma Hour.tape (h : Hour b t) : OnTape R b.i :=
  Season.force R b.i h.ok

lemma Hour.dir_lip (h : Hour b t) (u : ℋ ℝ) :
    ordinary.Dom (b.ruling.pt u - b.ruling.pt t) ‖u - t‖ ∧
    ordinary.Dom (b.ruling.dir u - b.ruling.dir t) ‖u - t‖ := by
  obtain ⟨C, g⟩ := Season.kit.atlas
  have lip :
      Ev (dist (b.ruling.x u, b.ruling.dir u) (b.ruling.x t, b.ruling.dir t) ≤ C * dist u t) := by
    evt [h.ok, g] with hi g
    exact ((g.lens hi).trace _).lip _ _
  simp only [Prod.dist_eq, max_le_iff, Ev.and_iff] at lip
  refine ⟨?_, by vdom [lip.2]⟩
  change ordinary.Dom (X.cons u (b.ruling.x u) - X.cons t (b.ruling.x t)) _
  simp only [← X.cons_sub]
  exact .cons (by vdom) (by vdom [lip.1])

namespace Across
variable (h : Across b t x)
include h

lemma rail_bounds : Ev (rad (b.rail.line (x 3)) ≤ 1.3 ∧
    (R = .exterior → 0.5 ≤ rad (b.rail.line (x 3)))) := by
  obtain ⟨_, _, sch⟩ := h.schedule
  obtain ⟨u, hu⟩ := h.reverse
  evt [sch, hu, h.inside] with sch hu m
  have lo : (album b.i).s.lo ≤ x 3 := by
    cases R <;> exact m.1.le
  rw [← hu.2] at lo ⊢
  have g := sch.trace _ _ hu.1 lo
  have l : b.rail.line = (rail b.i).line := by cases R <;> rfl
  rw [l]
  exact ⟨sch.compact _ ⟨lo, g.1⟩, by rintro rfl; exact g.2.1⟩

lemma footprint : Fleck (b.master x) (b.rail.line (x 3)) :=
  (h.tape.product.footprint h.here).near

lemma belt : Belt R (b.master x) := by
  refine Belt.fleck (fun e => ⟨0.2, by norm_num, ?_⟩) h.footprint
  exact h.rail_bounds.mono fun g => ⟨le_trans (by norm_num) (g.2 e), g.1.trans (by norm_num)⟩

lemma world_belt : Belt R (b.world x) := by
  simp only [Ticket.world_eq]
  exact h.belt.read

lemma spatial : ordinary.Dom (b.world x).tail 1 := by
  have of_rad (y : ℋ (X 4)) (g : Ev (rad y ≤ 1.5)) : ordinary.Dom y.tail 1 := by
    dominance only [g.mono fun a => (norm_le_len _).trans a]
  have m := h.footprint.tail.bounded
    (of_rad _ (h.rail_bounds.mono fun a => a.1.trans (by norm_num)))
  cases R with
  | exterior => exact of_rad _ ((h.world_belt.overlap rfl).mono fun a => a.2.le)
  | _ => exact m

/-- A placement on this very tape. -/
lemma there : TapeAt R (j.place b.a (b.event x)) b.i x := by
  refine ⟨?_, h.tape⟩
  evrw [placed b x]
  evt [h.ok, h.world_belt.projects, h.box, h.belt.recall, (Season.installed R).sound]
      with ok projects box r sound
  refine ⟨projects, ok, ?_, box, sound⟩
  rw [Ticket.world_eq, comp_apply, r]
  simp only [Album.place, ← Region.path_case]
  rfl

lemma read : Ev (b.read (b.event x) = x) := h.there.address

/-- Calibrated motion through all the warmer readings. -/
lemma track (g : ¬ Frost b.rail (x 3)) {u : ℋ ℝ}
    (hu : Ev (u ∈ b.ruling.times ∧ b.dial u = x 3)) :
    let v : ℋ (X 4) := pd 3 b.world x
    (Ev (0 < v 0) ∧ ordinary.Dom (1 : ℋ ℝ) (v 0)) ∧
    K.g.Dom (b.world x - b.ruling.pt u) shutter ∧
    K.g.Dom (v - v 0 • ruleVel b.i R.rulingSide u) shutter := by
  have tr := h.tape.calibration.trace h.here g _ _ hu
  exact ⟨tr.speed.2, tr.track h.tape.sharp⟩

end Across

end

/-! ## Moving across the box -/

lemma Across.seg {x y z : ℋ (X 4)} (h : Across b t x) (hy : Across b t y)
    (hz : Ev (z ∈ segment ℝ x y)) : Across b t z := by
  refine ⟨h.shift ?_, ?_⟩
  · refine (h.close.trans hy.close.symm).seg ?_
    evt [hz]
    obtain ⟨a, c, ha, hc, sum, e⟩ := hz
    rw [← e]
    exact ⟨_, _, ha, hc, sum, rfl⟩
  · have p := h.here
    have q := hy.here
    unfold On at p q ⊢
    evt [p, q, hz]
    exact (Span.box_convex _ _).segment_subset p q hz

/-- Spine of the tape. -/
def spine (z : ℝ × ℝ) := ixt z.1 0 z.2

lemma Tick.spine [Season] {s u : ℋ ℝ} (h : Tick b t s)
    (hu : Ev (|u| ≤ 8 * shutter)) :
    Across b t (Course.spine (u, s)) := by
  refine ⟨h, ?_⟩
  unfold On
  evt [hu, h.inside, width_shutter b] with hu hs p
  refine ⟨⟨?_, ?_⟩, hs.1.le, hs.2.le⟩
  · change |u| ≤ 8 * b.s.r
    rwa [Ticket.shutter_eq]
  · simpa only [Course.spine, xx_ixt, norm_zero] using p.1.le

lemma Across.edge {x : ℋ (X 4)} (h : Across b t x) :
    Ev (|x 0| ≤ 8 * shutter ∧ ‖xx x‖ ≤ b.s.width) := by
  refine Ev.mono h.here fun a => ?_
  rw [← Ticket.shutter_eq b]
  exact a.1

section
omit [Epoch]

lemma spine_eq (u s : ℝ) :
    spine (u, s) = u • axis (X 4) 0 + s • axis (X 4) 3 := by
  ext i
  simp only [spine, Pi.add_apply, Pi.smul_apply, axis_apply, smul_eq_mul]
  cases i using tx_cases <;>
    simp [ixt_zero, ixt_last, ixt_tx, tx_ne_zero, tx_ne_last]

lemma spine_vert (u s : ℝ) :
    HasDerivAt (fun θ => spine (u, θ)) (axis (X 4) 3) s := by
  simp only [spine_eq]
  simpa using (((hasDerivAt_id' s).smul_const (axis (X 4) 3)).const_add (u • axis (X 4) 0))

lemma spine_drift {z : ℋ (ℝ × ℝ)} :
    ordinary.Drift ⊤ spine z 1 1 := by
  refine .pi (fun i => ?_)
  cases i using tx_cases
  · exact Gauge.Drift.id.fst
  · simp only [spine, ixt_tx]; exact .const _
  · exact Gauge.Drift.id.snd

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Course
