module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysCruise
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysRendering
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorRoom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed

/-!
# Actual rays and the scanner

Regularize a fine path in a starting domain slightly smaller than the chamber.
The resulting classical approximate ray satisfies `Cruise`. Thus we have the
scanner for fine paths. We can also use different metrics (very close in C¹),
in particular the low approximation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Dominance Epoch EvRW Price VDom

open Ep Cyl Set Atmosphere
open ER (tensor)

epoch_bundle Day where
  atlas := AtlasDay.usually
  rooms := zoneX_room
  markers := markersX
  climate := Fill.climate
  worlds := world
  nominal := Fill.nominal
  book := lowBook
attribute [scoped instance] Day.atlas Day.book

variable [Epoch]

/-- Metric used to travel, accurate at this point. -/
structure Medium (A : ℋ Atmosphere) (R : Region) (g : ℋ GField) (p : ℋ (X 4)) : Prop where
  good : Atmosphere.Good A p R
  temp : Ev (TemporalAt 2 g p)
  same : H.Bd (-200) (g p - R.sun p)
  first : H.Bd (-200) (𝒟 g p - 𝒟 R.sun p)

variable {A : ℋ Atmosphere} {R : Region} {g : ℋ GField} {D : ℋ (Set (X 4))}
  {p : ℋ (X 4)} {x y : ℋ Node} {a b t ε : ℋ ℝ}

namespace Medium

lemma exact_sun (h : Atmosphere.Good A p R) : Medium A R R.sun p :=
  ⟨h, h.sun.mono fun q => q.of_le le_top, by simp only [sub_self]; exact Scale.Bd.zero,
   by simp only [sub_self]; exact Scale.Bd.zero⟩

lemma of_tape (h : Atmosphere.Good A p R) (temp : Ev (TemporalAt 2 g p))
    {n : ℕ} (hn : 1 ≤ n)
    (near : H.Bd (-200) (tape n g p - tape n R.sun p)) :
    Medium A R g p := by
  refine ⟨h, temp, ?_, ?_⟩
  · exact near.coord ⟨[], by simp⟩
  · exact .of_dom (.of_columns fun i => near.dom.coord ⟨[i], hn⟩)

lemma low [Ladder] [LowBook] (h : Atmosphere.Good A p .interior) :
    Medium A .interior (tensor g0) p := by
  have temp : Ev (TemporalAt 2 (tensor g0) p) := by
    evt [LowBook.smooth, LowBook.temporal] with s t
    refine ⟨?_, Filter.Eventually.of_forall t⟩
    exact ER.unpackCLM.contDiff.contDiffAt.comp p ((s p trivial).lower le_top)
  let r := Region.interior
  let G : ℋ GField := r.sun
  let g : ℋ GField := tensor g0
  have d : K.g.Sym 1 (G - g) p (fun _ => 1) (1 * K.val ^ (-(0.7 * s * z))) :=
    ((LowBook.gap p trivial).clm ER.unpackCLM).lower (by norm_cast; price only)
  refine ⟨h, temp, ?_, ?_⟩
  · have u := d.val
    simp only [Pi.sub_apply] at u
    change H.Bd _ (g p - G p)
    vdom [u]
  · have e : Ev (𝒟 (G - g) p = 𝒟 G p - 𝒟 g p) := by
      evt [h.sun, temp] with b c
      exact fderiv_sub (b.smooth.diff le_top) (c.smooth.diff (by norm_num))
    have f := d.drift.d1 le_rfl
    evrw [e] at f
    change H.Bd _ (𝒟 g p - 𝒟 G p)
    vdom [f]

lemma lit (m : Medium A R g x.pt) (tr : Trim x) : Lit g x := by
  obtain ⟨a, h, t⟩ := m.good.compact
  have near : Cv (g x.pt - R.sun x.pt) 0 := cv_zero_iff.mpr (by dominance only [m.same])
  exact ⟨m.temp, ⟨a, by simpa using! near.add h, t⟩, tr⟩

lemma seed_near (m : Medium A R g x.pt) : H.Bd (-200) (seed g x - seed R.sun x) := by
  vdom [m.same, seeds g x R.sun x]

variable [Stage]

lemma vec_near (m : Medium A R g x.pt) (tr : Trim x) :
    H.Bd (-199) (vec g x - vec R.sun x) := by
  dominance +defeq only [(m.lit tr).vec_lip (Good_lit m.good tr),
    m.first, m.seed_near, m.good.slope]

end Medium

/-! ## Chamber margins -/

def Margin (R : Region) (D : ℋ (Set (X 4))) : Prop :=
  ∀ {p q : ℋ (X 4)}, Ev (p ∈ D) → ¬ K.Lo 0 (q - p) → Ev (q ∈ R.chamber)

lemma Margin.here (m : Margin R D) (hp : Ev (p ∈ D)) : Ev (p ∈ R.chamber) :=
  m hp (by vdom [])

lemma rim_le [Stage] {p q : ℋ (X 4)} (d : ¬ K.Lo 0 (q - p)) {k C : ℝ} (ab : 0 < k) (pos : 0 < C) :
    Ev (‖q - p‖ ≤ k * rimDelta / C) := by
  dominance only [Stage.rim.deltaMag, Stage.rim.deltaPos, d, ab, pos]

lemma Margin.inner [Stage] {a : ℝ} (ha : a ∈ levels) (hs : a < 60) :
    Margin .interior (work a) := by
  intro p q hp d
  obtain ⟨C, r⟩ := Stage.rim.point
  have pos : 0 < C := r.exists.elim fun _ r => lt_of_lt_of_le zero_lt_one r.one_le
  have le := rim_le d (sub_pos.mpr hs) pos
  evt [le, hp, r]
  exact interior_subset ((r.work a ha).margin 60 ⟨by norm_num, by norm_num⟩ hs p hp
    (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])))

lemma Margin.star [Stage] : Margin .interior (work 58) :=
  inner ⟨by norm_num, by norm_num⟩ (by norm_num)

lemma Margin.low [Stage] : Margin .interior (work 55) :=
  inner ⟨by norm_num, by norm_num⟩ (by norm_num)

lemma Margin.outer [Day] (s : Side) : Margin s.region s.region.safe := by
  intro p q hp d
  have zs : Ev (p ∈ zoneX s 0.8 macroX) := by cases s <;> exact hp
  obtain ⟨C, hC, mc⟩ := Day.markers.point
  have e : Ev (2 * ‖q - p‖ ≤ 0.001 ∧ (C / rimDelta) * ‖q - p‖ ≤ 0.1) := by
    rw [Ev.and_iff]
    constructor
    · vdom [d]
    · have h := rim_le d (k := 0.1) (by norm_num) (zero_lt_one.trans_le hC)
      evt [h, Stage.rim.deltaPos] with h pos
      price only [h, pos, hC]
  evt [zs, Day.rooms macroX Day.climate.aperture.1, mc, e] with zs room mc e
  have rd := (room s p zs).1
  have t : rad q ≤ 1 := by price only [Fixed.rad_lip q p, rd, e.1]
  cases s with
  | outer => exact t
  | inner =>
    refine ⟨t, ?_⟩
    have f := mc.start_dist .inner q p
    rw [Real.dist_eq, dist_eq_norm] at f
    change 0.5 ≤ startX .inner q
    price only [f.trans e.2, zs.2.1]

/-! ## Exact rays -/

omit [Epoch] in
lemma vec_scale (g : GField) (x : Node) {k : ℝ} (h : 0 < k) :
    vec g (x.dil k) = (vec g x).dil k :=
  Prod.ext rfl (Ray.rhs_dil g h x.t x.z)

def trail (g : GField) (a : ℝ) (u : Ray.Phase 3) : Route :=
  fun t => (t, Ray.flow g 0 a t u)

variable {u : ℋ (Ray.Phase 3)}

structure Passage (A : ℋ Atmosphere) (R : Region) (g : ℋ GField) (D : ℋ (Set (X 4)))
    (a b : ℋ ℝ) (u : ℋ (Ray.Phase 3)) : Prop where
  sound : Sound A R
  seg : Ev (Ray.Segment g a b u D)
  medium {t : ℋ ℝ} (h : Mid a b t) : Medium A R g (trail g a u t).pt

namespace Passage

lemma make (s : Sound A R) (seg : Ev (Ray.Segment g a b u D))
    (h : ∀ p : ℋ (X 4), Ev (p ∈ D) → Ev (TemporalAt 2 g p) → Medium A R g p) :
    Passage A R g D a b u := by
  refine ⟨s, seg, ?_⟩
  intro t ht
  apply h
  · evt [seg, ht]
    exact seg.stays _ ht
  · evt [seg, ht]
    exact (seg.flows.mono ht).good.metric

variable (j : Passage A R g D a b u)
include j

lemma flows (h : Mid a b t) : Ev (Ray.Flows g 0 a t u) := by
  evt [j.seg, h] with s h
  exact s.flows.mono h

lemma trail_deriv (h : Mid a b t) :
    Ev (HasDerivAt (trail g a u) (vec g (trail g a u t)) t) :=
  (j.flows h).mono fun f => (hasDerivAt_id' t).prodMk f.hasDerivAt

variable [Stage]

lemma cruise : Cruise A R a b (trail g a u) := by
  refine ⟨j.sound, ?_⟩
  intro t h
  refine ⟨(j.medium h).good, .all rfl,
    (j.flows h).mono (fun f => Node.ok_iff.mpr f.good.snd_ne),
    (j.trail_deriv h).mono (fun d => d.differentiableAt), ?_⟩
  intro k p tr
  have e : Ev ((deriv (trail g a u) t).dil k = vec g ((trail g a u t).dil k)) := by
    evt [j.trail_deriv h, p] with d p
    rw [d.deriv, vec_scale _ _ p]
  evrw [e]
  exact (Medium.vec_near (x := (trail g a u t).dil k) (j.medium h) tr).mono (by norm_num)

lemma scan (ab : Ev (a ≤ b)) (dur : K.Bd 0 (b - a)) :
    PReach R.scene (a, u) (b, Ray.flow g 0 a b u) := by
  simpa only [trail, Ray.flow_self] using j.cruise.scan ab dur

end Passage

/-! ## Regularization of fine paths -/

/-- A chamber with medium, safe also a little beyond D. -/
structure Waters (A : ℋ Atmosphere) (R : Region) (g : ℋ GField) (D : ℋ (Set (X 4))) : Prop where
  sound : Sound A R
  medium (p : ℋ (X 4)) : Ev (p ∈ R.chamber) → Medium A R g p
  margin : Margin R D

def sail (w : ℝ → Ray.Phase 3) : Route := fun t => (t, w t)

/-- Approximate ray as used by the lens analysis. -/
structure Trip (R : Region) (g : ℋ GField) (ε a b : ℋ ℝ)
    (w : ℋ (ℝ → Ray.Phase 3)) : Prop where
  approx : Ev (Approx g ε a b w)
  error : H.Bd (-10) ε
  chamber {t : ℋ ℝ} (ht : Mid a b t) : Ev ((sail w t).pt ∈ R.chamber)

omit [Epoch] in
lemma sail_resid {g : GField} {ε a b : ℝ} {w : ℝ → Ray.Phase 3} (h : Approx g ε a b w)
    {t k : ℝ} (ht : t ∈ Icc a b) (p : 0 < k) :
    ‖(deriv (sail w) t).dil k - vec g ((sail w t).dil k)‖ ≤
      max ε (ε * ((sail w t).dil k).freq) := by
  have d : deriv (sail w) t = (1, deriv w t) :=
    HasDerivAt.deriv ((hasDerivAt_id' t).prodMk (h.diff t ht).hasDerivAt)
  rw [d, vec_scale _ _ p, Prod.norm_def, Prod.norm_def]

  refine max_le (le_max_of_le_left ?_) (max_le (le_max_of_le_left (h.base t ht))
    (le_max_of_le_right ?_))
  · change ‖(1 : ℝ) - 1‖ ≤ ε
    simpa using (norm_nonneg _).trans (h.base t ht)
  · change ‖k • (deriv w t).2 - k • (Ray.rhs g 0 t (w t)).2‖ ≤ _
    rw [Node.freq_dil _ p, ← smul_sub, norm_smul, Real.norm_of_nonneg p.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.momentum t ht) p.le

lemma Trip.le {w : ℋ (ℝ → Ray.Phase 3)} (h : Trip R g ε a b w) : Ev (a ≤ b) :=
  h.approx.mono fun e => e.le

omit [Epoch] in
lemma Mid.icc (h : Mid a b t) (le : Ev (a ≤ b)) : Ev (t ∈ Icc a b) := by
  evt [h, le]
  rwa [← uIcc_of_le le]

lemma Trip.cruise [Stage] {w : ℋ (ℝ → Ray.Phase 3)} (h : Trip R g ε a b w)
    (r : Waters A R g D) :
    Cruise A R a b (sail w) := by
  refine ⟨r.sound, ?_⟩
  intro t ht
  have m := r.medium _ (h.chamber ht)
  have it := ht.icc h.le
  refine ⟨m.good, .all rfl, ?_, ?_, ?_⟩
  · evt [h.approx, it] with d i
    exact d.freq _ i
  · evt [h.approx, it] with d i
    exact differentiableAt_id.prodMk (d.diff _ i)
  intro k p tr

  have le := (h.approx.and (it.and p)).mono fun ⟨a, i, p⟩ => sail_resid a i p
  vdom [le, tr.hi, h.error, Medium.vec_near (x := (sail w t).dil k) m tr]

/-- Global coarse regularity, for regularization on microscopic scales. -/
lemma sun_sym [Day] (R : Region) (z : ℋ (X 4)) :
    H.g.Sym 2 R.sun z (fun _ => H.val ^ (5 : ℝ)) 1 := by
  suffices h : H.g.Sym 2 R.actual z (fun _ => H.val ^ (5 : ℝ)) 1 by
    exact h.clm ER.unpackCLM
  have hx (s : Side) : H.g.Sym 2 (gX s) z (fun _ => H.val ^ (5 : ℝ)) 1 := by
    simpa only [Real.rpow_zero] using
      ((Day.climate.actual_x s).all_sym (by norm_num) z).lower le_top
  cases R
  · have := Stage.ladder'
    change H.g.Sym 2 gStar _ _ _
    have j : (2 : ℕ∞) ≤ ((root / 7 : ℕ) : ℕ∞) := by norm_cast; price only
    have h := (Day.nominal.low z).lower j
    apply Gauge.Sym.cost _ (c := fun _ => H.val ^ (4 : ℝ)) (fun _ => by dominance only)
    exact ⟨h.uc, fun w hw m => by dominance +defeq only [h.bound w hw m]⟩
  · exact hx .inner
  · exact hx .outer

namespace Waters
variable [Day] (r : Waters A R g D)
include r

lemma vec_close (hp : Ev (x.pt ∈ D)) (tx : Trim x) (d : H.Bd (-100) (x - y)) :
    H.Bd (-90) (vec g x - vec g y) := by
  have ty := tx.near (y := y) (cv_zero_iff.mpr (by vdom [d, node_sub y x]))
  have near : ¬ K.Lo 0 (y.pt - x.pt) := by vdom [d, node_sub y x]
  have mx := r.medium _ (Margin.here r.margin hp)
  have my := r.medium _ (r.margin hp near)
  have spread := (Good_lit mx.good tx).vec_spread (Good_lit my.good ty)
    (fun z => (sun_sym R z).drift) (by dominance only)
  have f : H.Bd (-90) (vec R.sun x - vec R.sun y) := by dominance only [d, spread]
  vdom [f, mx.vec_near tx, my.vec_near ty]

local notation "C" => (H.val ^ (20 : ℝ))
local notation "δ" => (H.val ^ (-100 : ℝ))

lemma hv : Ev (∀ x : Node, x.freq = 1 → x.pt ∈ D → ‖Ray.rhs g 0 x.t x.z‖ ≤ C) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro x u p
  have tr := Trim.unit u
  have m := r.medium _ (Margin.here r.margin p)
  have bd : H.Bd 1 (vec R.sun x) := by
    dominance +defeq only [(Good_lit m.good tr).vec_bd, m.good.slope]
  have bd' : H.Bd 1 (vec g x) := by vdom [bd, m.vec_near tr]
  evt [bd' 20 (by norm_num)] with le
  rw [Prod.norm_def] at le
  exact (max_le_iff.mp le).2

lemma hlip : Ev (∀ x y : Node, x.freq = 1 → x.pt ∈ D → dist x y ≤ δ →
    dist (Ray.rhs g 0 x.t x.z) (Ray.rhs g 0 y.t y.z) ≤ C * δ) := by
  simp only [dist_eq_norm, Ev.forall_iff, Ev.imp_iff]
  intro x y u p d
  have h := r.vec_close p (Trim.unit u) (Scale.Bd.of_le d)
  have le : Ev (‖vec g x - vec g y‖ ≤ C * δ) := by dominance only [h]
  evt [le]
  rw [Prod.norm_def] at le
  exact (max_le_iff.mp le).2

lemma trip (h : Ev (Fine g D ε x y)) (small : H.Bd (-200) ε) (dur : K.Bd 0 (y.t - x.t)) :
    ∃ (e b : ℋ ℝ) (w : ℋ (ℝ → Ray.Phase 3)),
      Trip R g e x.t b w ∧ Ev (sail w x.t = x) ∧ PJump (sail w b) y ∧ K.Bd 0 (b - x.t) := by
  have le : Ev (ε ≤ δ) := by vdom [small]
  have he : Ev (δ ≤ 0.01) := by vdom [H.pow_mag (-100)]
  have hc : Ev (1 ≤ C) := by vdom [H.pow_mag 20]
  have reg : Ev (∃ b z w, FinePath g D δ x.t b z ∧ z b = y ∧
      Approx g (100 * C * δ) x.t b w ∧ sail w x.t = x ∧
      ∀ t ∈ Icc x.t b, (z t).gap (sail w t) ≤ 10 * δ) := by
    evt [h, le, he, hc, r.hv, r.hlip] with h le he hc hv hl
    obtain ⟨b, z, p, zx, zy⟩ := (h.mono le).start x.t
    obtain ⟨w, app, s, d⟩ := p.regularize (by rw [zx]) he hc hv hl
    rw [zx] at s
    exact ⟨b, z, w, p, zy, app, Prod.ext rfl s, d⟩
  simp only [Ev.exists_iff, Ev.and_iff] at reg
  obtain ⟨b, z, w, p, zy, app, start, d⟩ := reg

  have jump {t : ℋ ℝ} (i : Ev (t ∈ Icc x.t b)) : PJump (sail w t) (z t) := by
    apply PJump.symm
    refine pjump_iff.mpr ⟨(p.and i).mono (fun ⟨p, i⟩ => p.ok _ i),
      (app.and i).mono (fun ⟨a, i⟩ => a.freq _ i), ?_⟩
    have nn : Ev (0 ≤ (z t).gap (sail w t)) := .all Node.gap_nonneg
    vdom [nn, (d.and i).mono (fun ⟨d, i⟩ => d _ i), H.pow_mag (-100)]
  have j := jump (p.mono fun p => p.hb)
  evrw [zy] at j
  have time : ¬ K.Lo 0 (b - y.t) := j.time
  refine ⟨_, _, _, ⟨app, by vdom [], ?_⟩, start, j, by vdom [dur, time]⟩
  intro t ht
  have i := ht.icc (p.mono fun p => p.le)
  exact r.margin ((p.and i).mono (fun ⟨p, i⟩ => p.mem _ i)) (jump i).pt

lemma scan (h : Ev (Fine g D ε x y)) (small : H.Bd (-200) ε) (dur : K.Bd 0 (y.t - x.t)) :
    PReach R.scene x y := by
  obtain ⟨e, b, w, tr, st, j, d⟩ := r.trip h small dur
  have c := (tr.cruise r).scan tr.le d
  evrw [st] at c
  exact c.trans j.free.reach

end Waters

namespace Day

lemma small [Ladder] {E : Type} [NormedAddCommGroup E] {v : ℋ E}
    (h : K.Bd (-1000 * Ep.p) v) : H.Bd (-200) v := by dominance only [h]

variable [Day]

lemma sun (m : Margin R D) : ∃ A : ℋ Atmosphere, Waters A R R.sun D := by
  obtain ⟨A, s⟩ := worlds R
  exact ⟨A, s, fun p hp => Medium.exact_sun (s.good _ hp), m⟩

lemma low_water : ∃ A : ℋ Atmosphere, Waters A .interior (tensor g0) (work 55) := by
  obtain ⟨A, s⟩ := worlds .interior
  exact ⟨A, s, fun p hp => Medium.low (s.good _ hp), Margin.low⟩

lemma interior (h : Ev (Fine (tensor gStar) (work 58) ε x y))
    (sm : K.Bd (-1000 * Ep.p) ε) (dur : K.Bd 0 (y.t - x.t)) :
    PReach Region.interior.scene x y := by
  obtain ⟨_, w⟩ := sun Margin.star
  exact w.scan h (small sm) dur

lemma low (h : Ev (Fine (tensor g0) (work 55) ε x y))
    (sm : K.Bd (-1000 * Ep.p) ε) (dur : K.Bd 0 (y.t - x.t)) :
    PReach Region.interior.scene x y := by
  obtain ⟨_, w⟩ := low_water
  exact w.scan h (small sm) dur

lemma exterior {s : Side} (h : Ev (Fine (tensor (gX s)) s.region.safe ε x y))
    (sm : H.Bd (-1000) ε) (dur : K.Bd 0 (y.t - x.t)) :
    PReach s.region.scene x y := by
  obtain ⟨_, w⟩ := sun (Margin.outer s)
  apply w.scan _ (sm.mono (by norm_num)) dur
  cases s <;> exact h

lemma passage (s : Sound A .interior) (sub : Ev (D ⊆ work 58))
    (near : ∀ p : ℋ (X 4), Ev (p ∈ D) →
      K.Bd (-1000 * Ep.p) (tape 1 g p - tape 1 (tensor gStar) p))
    (h : Ev (Ray.Segment g a b u D)) :
    Passage A .interior g D a b u := by
  refine Passage.make s h ?_
  intro p d t
  have m : Ev (p ∈ work 58) := (sub.and d).mono fun ⟨q, h⟩ => q h
  exact Medium.of_tape (s.good p (Margin.star.here m)) t le_rfl (small (near p d))

end Day

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
