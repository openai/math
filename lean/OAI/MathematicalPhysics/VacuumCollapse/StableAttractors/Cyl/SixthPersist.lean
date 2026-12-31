module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoleTransfer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonPersistence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthDecay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessAction -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePeriods -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IsHorizon -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkGap

-- internal

/-!
# Station persistence, signals and curvature tests (V B2–3)

Transfer is formulated on the fixed ultrafilter as throughout the
construction. We include horizons and north–south in the persistence
package, using the separate stability results for those. The pole
arising from an independently constructed marker must be the source
(by repulsion); rates of the sink can be compared just by averaging
redshift over copies of the base period. Signs and witness at the
marker and broadcasting curvature to a later slice are independent
tests; in particular high jets at the marker need not be in an open
set of high-jet comparisons.

The file culminates in `StationGeo.weak_persist`. Given:

* Good regular periodic metric, tiled period (multiple of original)
* Weak ray comparison (`WeakCmp`, after integer-period translations)
* Marker for this metric with rates close
* High-jet comparisons for the curvature tests

we recover the full `StationGeo`, including outer horizon, rate windows,
certificates, curvature signs and visibility. And we have comparison
with the original periodic background at period cuts along the marker and on the
horizons. As a corollary there's also stability for strong perturbations
at fixed period.

Stages (several also used in `Course`):
* Signals tested in translated windows, horizon events, persistence
  of visibility to whole horizon cuts (`Reach.persist`).
* Finding witnesses strictly between seams and off the horizon.
* Metric pair goodness.
* Curvature tests; broadcast using just dense comparisons.
* `Echoes`: persistence of horizons from periodic bases (`echoes`,
  via `Horizon.Persistence`), north–south
  (`PoleTransfer`) and rates.
* Deriving full station persistence.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Extensions

open scoped Accelerate FastAdditive

open Set _root_.Filter Topology Real Ray

/-! ## Timelike signals -/

section Echo

variable {s : Side} {T : ℋ ℝ} {x y : ℋ (X 4)} {x₀ y₀ : X 4}

-- begin internal

theorem echo_const : Cv (echo s (-T) (echo s T x₀)) x₀ := by
  simp only [← echo_add, neg_add_cancel, echo_zero]
  exact cv_const

-- end internal

/-- Stability of sending a signal, in one chart, in echo-centered windows. -/
public theorem Ch.echo_stable {g : ℋ GField} {g₀ : GField}
    (h : Ch g₀ x₀ y₀)
    (hx : Cv (echo s (-T) x) x₀) (hy : Cv (echo s (-T) y) y₀)
    (mem : Ev (x ∈ tube 1 ∧ y ∈ tube 1))
    (cmp : ∀ {z : ℋ (X 4)} {z₀}, Cv (echo s (-T) z) z₀ → Ev (z ∈ tube 1) →
      Cv (g z) (g₀ z₀)) :
    Ev (Ch g x y) := /-impl-/ by
  have next : ∀ {x₀ y₀} {x y : ℋ (X 4)}, Step g₀ x₀ y₀ →
      Cv (echo s (-T) x) x₀ → Cv (echo s (-T) y) y₀ →
      Ev (x ∈ tube 1 ∧ y ∈ tube 1) → Ev (Step g x y) := by
    intro x₀ y₀ x y h hx hy mem
    have v : Cv (y-x) (y₀-x₀) := by
      have d : Cv _ _ := hy.sub hx
      simpa only [echo_eq, add_sub_add_right_eq_sub] using d
    have time : Ev (∀ t ∈ Icc (0 : ℝ) 1, Timelike (g (x + t • (y-x))) dtCov (y-x)) := by
      refine Ev.forall_imp.mpr fun t ht => ?_
      obtain ⟨a, ha, ct⟩ := exists_cv_mem isCompact_Icc ht
      have cg := cmp (z := x + t • (y-x)) (by
        refine Cv.congr_ev (hx.add (ct.smul v)) (.all ?_)
        intro; rw [echo_eq, echo_eq, add_right_comm])
        (by evt [mem, ht]; exact (tube_convex 1).add_smul_sub_mem mem.1 mem.2 ht)
      exact Cv.ev (cg.prodMk_nhds (cv_const.prodMk_nhds v)) (h.time a ha).eventually
    evt [mem, time]
    exact ⟨mem.1, mem.2, time⟩
  induction h generalizing y with
  | single step => exact (next step hx hy mem).mono (.single ·)
  | @tail z _ _ step ih =>
    have cz := echo_const (s := s) (T := T) (x₀ := z)
    have l := ih cz (mem.mono fun m => ⟨m.1, echo_tube.mpr step.start⟩)
    have r := next step cz hy (mem.mono fun m => ⟨echo_tube.mpr step.start, m.2⟩)
    evt [l, r]
    exact .tail l r

/-- Stability across charts, for the inner-to-outer signal. -/
public theorem Send.echo_stable {g : ℋ Pair} {g₀ : Pair}
    (h : Send g₀ x₀ y₀)
    (hx : Cv (echo .inner (-T) x) x₀) (hy : Cv (echo .outer (-T) y) y₀)
    (mem : Ev (x ∈ tube 1 ∧ y ∈ tube 1))
    (cmp : ∀ s {z : ℋ (X 4)} {z₀}, Cv (echo s (-T) z) z₀ → Ev (z ∈ tube 1) →
      Cv (g s z) (g₀ s z₀)) :
    Ev (Send g x y) := /-impl-/ by
  obtain ⟨z₀, h⟩ := h
  obtain ⟨z, hz, first⟩ : ∃ z : ℋ (X 4), Cv (echo .inner (-T) z) z₀ ∧
      Ev (z ∈ over ∧ (Ch (g .inner) x z ∨ x = z ∧ 0.5 < rad x)) := by
    rcases h.first with h1 | ⟨rfl, h1⟩
    · refine ⟨_, echo_const, ?_⟩
      have l := h1.echo_stable hx echo_const (mem.mono fun m =>
        ⟨m.1, echo_tube.mpr (over_subset h.via)⟩) (cmp _)
      evt [l]
      exact ⟨echo_over.mpr h.via, .inl l⟩
    · refine ⟨_, hx, ?_⟩
      have cv := hx.post continuous_rad.continuousAt
      simp only [rad_echo] at cv
      evt [mem, cv_gt cv h1] with m hx
      exact ⟨⟨hx.le, m.1⟩, .inr ⟨rfl, hx⟩⟩
  have cy := hz.post (cross_cAt (s := .inner) (k := 0) (over_rad h.via).1).continuousAt
  simp only [cross_echo] at cy
  have r := h.second.echo_stable cy hy (by
    evt [first, mem]
    exact ⟨over_subset (cross_over first.1), mem.2⟩) (cmp _)
  evt [first, r]
  exact ⟨_, first.1, first.2, r⟩

end Echo

-- begin internal

/-- View centered at time c in a single chart. `Looks x c` reduces to
echoing by −c in the inner chart; `Looks x (-c)` in the outer chart. -/
def Looks (x : ℋ (X 4)) (c : ℋ ℝ) (x₀ : X 4) :=
  Cv (echo .inner (-c) x) x₀

section Looks
variable {x : ℋ (X 4)} {x₀ : X 4} {c : ℋ ℝ}

theorem looks : Looks x c x₀ ↔ Cv (x-X.cons c 0) x₀ := by
  simp [Looks, echo, sub_eq_add_neg, ← X.cons_neg]

theorem Looks.time (l : Looks x c x₀) : Cv (x 0-c) (x₀ 0) := by
  simpa using (looks.mp l).apply_nhds 0

theorem Looks.space (l : Looks x c x₀) : Cv (X.tail x) (X.tail x₀) := by
  simpa using (looks.mp l).xtail

theorem looks_cons {t : ℋ ℝ} {u : ℋ (X 3)} {a v} (h : Cv (t-c) a) (j : Cv u v) :
    Looks (X.cons t u) c (X.cons a v) := by
  simpa only [looks, ← X.cons_sub, sub_zero] using h.xcons j

theorem looks_zero : Looks x 0 x₀ ↔ Cv x x₀ := by simp [looks]

theorem Looks.rad' (l : Looks x c x₀) : Cv (rad x) (rad x₀) :=
  l.space.post continuous_len.continuousAt

theorem get_looks {a : ℝ} (ht : Cv (x 0-c) a) (m : Ev (x ∈ tube 1)) :
    ∃ x₀, x₀ ∈ tube 1 ∧ x₀ 0 = a ∧ Looks x c x₀ := by
  obtain ⟨y, b, h⟩ := exists_cv_mem (x := X.tail x) (ball_compact 1) m
  refine ⟨X.cons a y, tube_mem_cons.mpr b, X.cons_zero .., ?_⟩
  simpa only [X.cons_tail] using looks_cons ht h

def Values (g : ℋ GField) (c : ℋ ℝ) (g₀ : GField) :=
  ∀ {x : ℋ (X 4)} {x₀}, Looks x c x₀ → Ev (x ∈ tube 1) → Cv (g x) (g₀ x₀)

theorem RayCmp.values {g : ℋ GField} {g₀ : GField} (cmp : RayCmp g c g₀) :
    Values g c g₀ := by
  intro x x₀ h mem
  simpa only [X.cons_tail] using cmp.val h.time h.space mem

variable {h : ℋ Horizon} {h₀ : Horizon} {s : Side} {g : ℋ GField}

theorem Looks.height (l : Looks x c x₀) (cmp : HorCmp 1 h c h₀)
    (r : 0 < rad x₀) : CvJet 1 h x h₀ x₀ := by
  simpa only [X.cons_tail] using cmp l.time l.space (rad_pos.mp r)

theorem IsHorizon.rad_lt {h : Horizon} {g : GField} {k : ℕ∞}
    (hh : IsHorizon k s g univ h) (hx : gap h x₀ ≤ 0) : rad x₀ < 1 :=
  lt_of_le_of_lt (sub_nonpos.mp hx) ((hh.range x₀ trivial).2.trans (by norm_num))

theorem hor_mem (hor : Ev (IsHorizon 0 s g univ h)) (hx : Ev (gap h x = 0)) :
    Ev (x ∈ tube 1) := by
  evt [hor, hx]
  exact (hor.rad_lt hx.le).le

theorem looks_hor {a : ℝ} (ht : Cv (x 0-c) a)
    (hor : Ev (IsHorizon 0 s g univ h))
    (cmp : HorCmp 1 h c h₀) (hx : Ev (gap h x = 0)) :
    ∃ x₀, x₀ 0 = a ∧ Looks x c x₀ ∧ gap h₀ x₀ = 0 := by
  obtain ⟨x₀, _, e, l⟩ := get_looks ht (hor_mem hor hx)
  have r : 0 < rad x₀ := lt_of_lt_of_le (show (0 : ℝ) < 0.24 by norm_num)
    (l.rad'.mem_closed isClosed_Ici (by
      evt [hor, hx]
      exact (hor.rad_mem trivial hx).1.le))
  have cv : Cv (gap h x) (gap h₀ x₀) := l.rad'.sub (l.height cmp r).val
  exact ⟨_, e, l, cv.mem_closed isClosed_singleton hx⟩

end Looks

def SendsCut (g : Pair) (C : Horizon) (x : X 4) :=
  ∃ t, ∀ y : X 4, y 0 = t → gap C y = 0 → Send g x y

def SendsOne (g : Pair) (C : Horizon) (x : X 4) :=
  ∃ y, gap C y = 0 ∧ Send g x y

structure Signals (g : ℋ Pair) (h : ℋ Horizon) (c : ℋ ℝ) (g₀ : Pair) (h₀ : Horizon) : Prop where
  inner : Values (g .inner) c (g₀ .inner)
  outer : Values (g .outer) (-c) (g₀ .outer)
  cmp : HorCmp 1 h (-c) h₀
  base : IsHorizon 0 .outer (g₀ .outer) univ h₀
  hor : Ev (IsHorizon 0 .outer (g .outer) univ h)

section Signals
variable {g : ℋ Pair} {g₀ : Pair} {h : ℋ Horizon} {h₀ : Horizon} {c : ℋ ℝ}
  (w : Signals g h c g₀ h₀)
  {x : ℋ (X 4)} {x₀ : X 4} (l : Looks x c x₀) (mem : Ev (x ∈ tube 1))

include w l mem

theorem Signals.send {y : ℋ (X 4)} {y₀}
    (hy : Ev (gap h y = 0)) (ly : Looks y (-c) y₀)
    (s : Send g₀ x₀ y₀) : Ev (Send g x y) := by
  refine s.echo_stable l ly (mem.and (hor_mem w.hor hy)) ?_
  rintro (_ | _)
  · exact w.inner
  · exact w.outer

theorem Signals.cut (cut : SendsCut g₀ h₀ x₀) : Ev (SendsCut g h x) := by
  obtain ⟨t, ht⟩ := cut
  refine Ev.exists_iff.mpr ⟨t-c, Ev.forall_imp.mpr fun y e => Ev.imp_iff.mpr fun m => ?_⟩
  have cv : Cv (y 0- -c) t :=
    cv_const.congr_ev (e.mono fun e => by rw [e, sub_neg_eq_add, sub_add_cancel])
  obtain ⟨_, et, ly, gap⟩ := looks_hor cv w.hor w.cmp m
  exact w.send l mem m ly (ht _ et gap)

theorem Signals.one (one : SendsOne g₀ h₀ x₀) : Ev (SendsOne g h x) := by
  obtain ⟨y, m, s⟩ := one
  have n := rad_pos.mp ((by norm_num : (0 : ℝ) < 0.24).trans (w.base.rad_mem trivial m).1)
  have gap := w.hor.mono fun hh => hh.gap_pos_eq (a := y 0-c) trivial n
  refine Ev.exists_iff.mpr ⟨_, gap.and (w.send l mem gap ?_ s)⟩
  have cv : Cv (y 0-c- -c) (y 0) := by simp
  have cp : Cv (horPos h (y 0-c) y.tail) (horPos h₀ (y 0) y.tail) :=
    (w.cmp cv cv_const n).val.smul cv_const
  simpa only [w.base.pos_eq trivial m, X.cons_tail] using looks_cons cv cp

end Signals

-- end internal

/-- Transfer of signals to outer horizon cuts, under freezing comparisons. -/
public theorem Reach.persist {g : ℋ Pair} {h : ℋ (Side → Horizon)}
    (hor : Ev (∀ s, IsHorizon 0 s (g s) univ (h s)))
    (freeze : ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, (∃ a, Cv (t-c) a) ∧
      ∃ (g₀ : Pair) (h₀ : Side → Horizon), Reach g₀ (h₀ .inner) (h₀ .outer) ∧
      (∀ s, IsHorizon 0 s (g₀ s) univ (h₀ s)) ∧
      RayCmp (g .inner) c (g₀ .inner) ∧ RayCmp (g .outer) (-c) (g₀ .outer) ∧
      HorCmp 1 (h .inner) c (h₀ .inner) ∧ HorCmp 1 (h .outer) (-c) (h₀ .outer)) :
    Ev (Reach g (h .inner) (h .outer)) := /-impl-/ by
  have ih := hor.mono fun h => h .inner
  have oh := hor.mono fun h => h .outer
  have cut : Ev (∀ x, gap (h .inner) x = 0 → SendsCut g (h .outer) x) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨_, ⟨_, ht⟩, _, _, r, b, i, o, ic, oc⟩ := freeze (x 0)
    obtain ⟨_, _, l, e⟩ := looks_hor ht ih ic hx
    exact Signals.cut ⟨i.values, o.values, oc, b _, oh⟩ l (hor_mem ih hx) (r.cut _ e)
  have one : Ev (∀ x ∈ tube 1, SendsOne g (h .outer) x) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨_, ⟨_, ht⟩, _, _, r, b, i, o, _, oc⟩ := freeze (x 0)
    obtain ⟨_, m, _, l⟩ := get_looks ht hx
    exact Signals.one ⟨i.values, o.values, oc, b _, oh⟩ l hx (r.some _ m)
  evt [cut, one]
  exact ⟨cut, one⟩

/-! ## Witness at and inside the horizon -/

-- begin internal

section Witness
variable {M : ℕ} {α L : ℝ} {g : Pair} {h : Side → Horizon} {m : Mark}
  (st : StationGeo M α L g h m)

include st

theorem StationGeo.pm (big : 1000 ≤ M) (t : ℝ) :
    MetricAt 11 (phys ell g .inner) (m.x t) :=
  (((st.good.phys (ell_good _ L)).of_le (by exact_mod_cast (show 11 ≤ 4*M by omega))).good
    .inner _ ((st.horizon _).rad_lt (st.mark_gap t).le).le).metricAt

theorem StationGeo.wit_near (big : 1000 ≤ M) {t : ℝ}
    (wit : HasWitness (phys ell g .inner) (m.x t)) :
    ∀ᶠ y in 𝓝 (m.x t), HasWitness (phys ell g .inner) y :=
  wit.eventually (st.pm big t).reg (st.pm big t).det

theorem StationGeo.wit_shift (big : 1000 ≤ M) (t : ℝ) (k : ℤ)
    (wit : HasWitness (phys ell g .inner) (m.x (t+k*L))) :
    HasWitness (phys ell g .inner) (m.x t) := by
  have e : m.x t + X.cons (k*L) 0 = m.x (t+k*L) := by
    have pa := (st.mark.periodic.zsmul k) t
    rw [zsmul_eq_mul] at pa
    unfold Mark.x Mark.z event
    rw [pa, ← X.cons_add, add_zero]
  rw [← e] at wit
  have w := wit.smul_translate _ (by rw [e]; exact st.pm big _)
    (inv_ne_zero (exp_ne_zero (-2*1*(k*L))))
  have p := (ell_good 0 (k*L)).phys_echo ((st.periodic .inner).int_mul k)
  simp only [echo] at p
  simpa only [p, inv_smul_smul₀ (exp_ne_zero _)] using w

end Witness

-- end internal

/-- We may take a witness strictly between the seams, and have another
witness at the same time, strictly inside. (The `Signs` witness may
initially be anywhere along the marker.) -/
public theorem StationGeo.witness {M : ℕ} {α L : ℝ} {g : Pair} {h : Side → Horizon} {m : Mark}
    (st : StationGeo M α L g h m) (hM : 1000 ≤ M) :
    ∃ t ∈ Ioo 0 L,
      HasWitness (phys ell g .inner) (m.x t) ∧
      ∃ y : X 4, y 0 = t ∧ gap (h .inner) y < 0 ∧ 0 < rad y ∧
        HasWitness (phys ell g .inner) y := /-impl-/ by
  obtain ⟨b, w⟩ := st.signs.witness
  obtain ⟨k, hb⟩ := (existsUnique_sub_zsmul_mem_Ico st.pos b 0).exists
  rw [zero_add, zsmul_eq_mul] at hb
  let u := b-k*L
  have wu := st.wit_shift hM u k (by simpa [u])
  have c : ContinuousAt m.x u :=
    continuousAt_id.xcons (st.mark.deriv u).continuousAt.fst.fst
  obtain ⟨t, up, lo, wt⟩ := ((frequently_gt_nhds u).and_eventually
    ((gt_mem_nhds hb.2).and (c.eventually (st.wit_near hM wu)))).exists
  refine ⟨t, ⟨lt_of_le_of_lt hb.1 up, lo⟩, wt, ?_⟩
  have pos : 0 < rad (m.x t) := (show (0 : ℝ) < 0.2 by norm_num).trans (st.mark.clearance t).1
  obtain ⟨y, ⟨time, off⟩, yp, wy⟩ :=
    (((st.horizon _).frequently_gap_neg (st.mark_gap t).le).and_eventually
      (((continuous_rad.tendsto _).eventually (lt_mem_nhds pos)).and (st.wit_near hM wt))).exists
  exact ⟨y, time.trans (X.cons_zero t (m.z t).1), off, yp, wy⟩

/-! ## Metric pair -/

section Good

-- begin internal

theorem ev_side {p : ℋ (Side → Prop)} (h : ∀ s, Ev (p s)) : Ev (∀ s, p s) := by
  evt [h .inner, h .outer] with i o
  rintro (_ | _)
  · exact i
  · exact o

-- end internal

/-- Check goodness by value comparison and inner-to-outer agreement.
Symmetry and regularity are needed on a neighborhood. -/
public theorem Good.persist {g : ℋ Pair} {k : ℕ∞}
    (smooth : Ev (∀ s, COn k (g s) (tube 1)))
    (symm : Ev (∀ s, ∀ x ∈ tube 1, ∀ᶠ y in nhds x, (g s y).Symm))
    (agree : Ev (∀ x ∈ over, g .inner x = pullMetric (cross .inner) (g .outer) x))
    (cmp : ∀ s (t : ℋ ℝ), ∃ c : ℋ ℝ, (∃ a, Cv (t-c) a) ∧
      ∃ g₀, Good 0 g₀ ∧
        ∀ {x : ℋ (X 4)} {x₀}, Cv (x - X.cons c 0) x₀ → Ev (x ∈ tube 1) →
          Cv (g s x) (g₀ s x₀)) :
    Ev (Good k g) := /-impl-/ by
  have good : Ev (∀ s, ∀ x ∈ tube 1, GoodAt k (g s) x) := by
    refine ev_side fun s => Ev.forall_imp.mpr fun x mem => ?_
    obtain ⟨_, ⟨_, ht⟩, _, b, v⟩ := cmp s (x 0)
    obtain ⟨_, m, _, l⟩ := get_looks ht mem
    have ok := (v (looks.mp l) mem).ev (b.good s _ m).temporal.eventually
    evt [mem, smooth, symm, ok]
    have a := symm s x mem
    exact .of_symm (smooth s x mem) (ok a.self_of_nhds) a
  have both : Ev (∀ x ∈ tube 1, 0.45 ≤ rad x → SwitchTime (g .inner) .inner x) := by
    refine Ev.forall_imp.mpr fun x mem => Ev.imp_iff.mpr fun r => ?_
    obtain ⟨_, ⟨_, ht⟩, _, b, v⟩ := cmp .inner (x 0)
    obtain ⟨_, m, _, l⟩ := get_looks ht mem
    have m' := l.rad'.mem_closed isClosed_Ici r
    have j := Cv.post l (jac_reg (k := 0) (cross_cAt (s := .inner)
      (lt_of_lt_of_le (show (0 : ℝ) < 0.45 by norm_num) m'))).continuousAt
    simp only [cross_jac_echo] at j
    exact Cv.ev ((v (looks.mp l) mem).prodMk_nhds (cv_const.prodMk_nhds (j.apply_nhds 0)))
      (IsTime.eventually (b.both _ m m'))
  evt [good, both, agree]
  exact ⟨good, agree, both⟩

end Good

-- begin internal

section
variable {k : ℕ∞}

theorem MetCmp.jet {g : ℋ GField} {g₀ : GField} {c : ℋ ℝ}
    (cmp : MetCmp k g c g₀) {x : ℋ (X 4)} {x₀} (l : Looks x c x₀) (m : Ev (x ∈ tube 1)) :
    CvJet k g x g₀ x₀ := by
  simpa only [X.cons_tail] using cmp l.time l.space m

theorem MetCmp.tile {g : ℋ GField} {g₀ : GField} {L : ℝ}
    (cmp : MetCmp k g 0 g₀) (p : Ev (Periodic g L)) (n : ℋ ℤ) :
    MetCmp k g (n*L) g₀ :=
  cmp.shift (p.mono fun h => by simpa only [sub_zero] using h.int_mul n)

end

/-! ## Testing curvature -/

section Curvature

def centered (g : Pair) (l : LogField) : GField :=
  fun x => exp (2*(l .inner x - l .inner 0)) • g .inner x

theorem phys_center (g : Pair) (l : LogField) :
    phys l g .inner = exp (2*l .inner 0) • centered g l := by
  funext x
  simp only [phys, centered, Pi.smul_apply, smul_smul, ← exp_add]
  rw [mul_sub, add_sub_cancel]

theorem phys_k (g : Pair) (l : LogField) (x : X 4) :
    kretsch (phys l g .inner) x = (exp (2*l .inner 0))⁻¹^2 * kretsch (centered g l) x := by
  rw [phys_center, kretsch_smul (exp_ne_zero _)]
  rfl

/-- Test using the inner physical metric (`phys`) normalized by the constant scale
factor from the origin. After this centering assume log scale compares
through order 11 on a window; metric proper may only compare on the
tests themselves. -/
structure TestsBase (g : ℋ Pair) (l : ℋ LogField) (g₀ : Pair) : Prop where
  good : Ev (Good 11 g)
  refGood : Good 11 g₀
  scale : ∀ {x : ℋ (X 4)} {x₀}, Cv x x₀ →
    CvJet 11 (fun y => l .inner y - l .inner 0) x (ell .inner) x₀

namespace TestsBase
variable {g : ℋ Pair} {l : ℋ LogField} {g₀ : Pair} (b : TestsBase g l g₀)
  {x : ℋ (X 4)} {x₀ : X 4} {k : ℕ∞}

include b

theorem jet (le : k ≤ 11) (cv : Cv x x₀) (j : CvJet k (g .inner) x (g₀ .inner) x₀) :
    CvJet k (centered g l) x (phys ell g₀ .inner) x₀ :=
  (((b.scale cv).lower le).smooth ((contDiffAt_const.mul contDiffAt_id).exp)).smul j

theorem ref_met (le : k ≤ 11) (m : rad x₀ < 1) : MetricAt k (phys ell g₀ .inner) x₀ :=
  (((b.refGood.of_le le).phys (ell_good k 1)).good .inner x₀ m.le).metricAt

theorem met (cv : Cv x x₀) (m : rad x₀ < 1) : Ev (MetricAt 11 (centered g l) x) := by
  evt [b.good, (b.scale cv).uc 11 le_rfl, cv_lt (cv.post continuous_rad.continuousAt) m] with g s r
  exact ((g.good _ _ r.le).smul (contDiffAt_const.mul s).exp (exp_pos _)).metricAt

theorem kr (cv : Cv x x₀) (m : rad x₀ < 1) (j : CvJet 2 (g .inner) x (g₀ .inner) x₀) :
    Cv (kretsch (centered g l) x) (kretsch (phys ell g₀ .inner) x₀) := by
  have le : (2 : ℕ∞) ≤ 11 := by decide
  exact (b.jet le cv j).cv_kretsch (b.ref_met le m).det

/-- Both signs of Kretschmann, and a witness, on the path. -/
theorem signs {z : ℋ (ℝ → X 4)} {z₀ : ℝ → X 4}
    (signs : Signs (phys ell g₀ .inner) z₀)
    (inside : ∀ t, rad (z₀ t) < 1)
    (cv : ∀ t : ℝ, Cv (z t) (z₀ t))
    (jet : ∀ t : ℝ, CvJet 11 (g .inner) (z t) (g₀ .inner) (z₀ t)) :
    Ev (Signs (phys l g .inner) z) := by
  have kr (t : ℝ) := b.kr (cv t) (inside t) ((jet t).lower (by decide))
  obtain ⟨⟨p, hp⟩, ⟨n, hn⟩, ⟨w, hw⟩⟩ := signs
  have wit := (b.jet le_rfl (cv w) (jet w)).hasWitness (b.ref_met le_rfl (inside w)).det hw
  evt [wit, b.met (cv w) (inside w), cv_gt (kr p) hp, cv_lt (kr n) hn] with wit met plus minus
  have pos : 0 < (exp (2*l .inner 0))⁻¹^2 := by positivity
  refine ⟨⟨p, by rw [phys_k]; exact mul_pos pos plus⟩,
    ⟨n, by rw [phys_k]; exact mul_neg_of_pos_of_neg pos minus⟩, w, ?_⟩
  rw [phys_center]
  exact wit.smul met (exp_ne_zero _)

/-- Recover nonvanishing on the monad even if 2-jet comparisons
are only dense in the limit. Else we'd have vanishing on a whole
neighborhood and could pass to the limit. -/
theorem broadcast_point (m : rad x₀ < 1) (nz : kretsch (phys ell g₀ .inner) x₀ ≠ 0)
    (dense : x₀ ∈ closure {x₀ | ∃ x : ℋ (X 4), Cv x x₀ ∧
      CvJet 2 (g .inner) x (g₀ .inner) x₀}) :
    ∃ x : ℋ (X 4), Cv x x₀ ∧ Ev (kretsch (phys l g .inner) x ≠ 0) := by
  have met := b.ref_met (k := 2) (by decide) m
  have ck := (kretsch_jet.cAt (k := 0) met.reg met.det).continuousAt
  by_contra! van
  obtain ⟨s, hs, vs⟩ := ev_follows_uniform (l := 𝓝 x₀)
    (p := fun x => kretsch (phys l g .inner) x = 0)
    (fun x c => by simpa only [ne_eq, Ev.not_iff, not_not] using van x c)
  obtain ⟨_, ⟨_, c, j⟩, hy, r, k⟩ := ((mem_closure_iff_frequently.mp dense).and_eventually
    ((eventually_eventually_nhds.mpr hs).and
      (((continuous_rad.tendsto x₀).eventually (gt_mem_nhds m)).and (ck.eventually_ne nz)))).exists
  refine k ((b.kr c r j).mem_closed isClosed_singleton ?_)
  evt [vs, c.ev hy] with vs mem
  have z := vs _ mem
  rw [phys_k] at z
  exact (mul_eq_zero.mp z).resolve_left (by positivity)

/-- Find nonzero curvature where we can send timelike signals to a whole slice. -/
theorem slice {h₀ : Horizon} (hor : IsHorizon k .inner (g₀ .inner) univ h₀)
    (base : Broadcast (g₀ .inner) (phys ell g₀ .inner) h₀)
    (dense : {x | gap h₀ x < 0} ⊆ closure
      {x₀ | ∃ x : ℋ (X 4), Cv x x₀ ∧ CvJet 2 (g .inner) x (g₀ .inner) x₀})
    (v : Values (g .inner) 0 (g₀ .inner))
    (P : ℋ (X 4 → Prop))
    (w : ∀ {x : ℋ (X 4)} {x₀}, Cv x x₀ → gap h₀ x₀ < 0 → Ev (P x)) :
    Ev (∃ x t, kretsch (phys l g .inner) x ≠ 0 ∧ P x ∧
      ∀ y ∈ tube 1, y 0 = t → Ch (g .inner) x y) := by
  obtain ⟨x₀, t, nz, r, slice⟩ := base
  obtain ⟨x, c, k⟩ := b.broadcast_point (hor.rad_lt r.le) nz (dense r)
  have m := cv_lt (c.post continuous_rad.continuousAt) (hor.rad_lt r.le)
  refine Ev.exists_iff.mpr ⟨x, Ev.exists_iff.mpr ⟨t, k.and ((w c r).and ?_)⟩⟩
  refine Ev.forall_imp.mpr fun y hy => Ev.imp_iff.mpr fun et => ?_
  have ht : Cv (y 0-0) t := cv_const.congr_ev (et.mono fun e => by simp [e])
  obtain ⟨_, my, e, l⟩ := get_looks ht hy
  exact (slice _ my e).echo_stable (looks_zero.mpr c) l ((m.mono le_of_lt).and hy) v

end TestsBase

end Curvature

/-! ## Cycles and poles on a tiling period -/

section Tiling

def Tiled (P L : ℝ) := ∃ n : ℕ, n > 0 ∧ P = n * L

theorem tiled (L : ℝ) : Tiled L L := ⟨1, by decide, by simp⟩

structure Basin (M : ℕ) (s : Side) (g : GField) (P : ℝ) (h : Horizon) : Prop where
  cy : HorCycle s g P h
  attracts : Attracts s g h
  hor : IsHorizon M s g univ h
  cert : ∃ f d, Cert (M-10:ℕ) s g univ h f d ∧ Periodic f P

/-- Output of weak transfer: horizons, attraction and certificate (`Basin`);
window-by-window comparison to the original horizon.
Here P is the new period, made of tiles of duration L. -/
structure Echoes (M : ℕ) (s : Side) (g : ℋ GField) (P : ℋ ℝ) (h : ℋ Horizon)
    (g₀ : GField) (L : ℝ) (h₀ : Horizon) : Prop where
  tile : Ev (Tiled P L)
  basin : Ev (Basin M s g P h)
  window (k : ℋ ℤ) : HorFreeze s g h (k*L) g₀ L h₀

variable {M : ℕ} {s : Side} {L : ℝ} {g₀ : GField} {h₀ : Horizon}
  {g : ℋ GField} {h : ℋ Horizon} {P : ℋ ℝ}

/-- Invoke the horizon transfer theorem and then certificate transfer. -/
theorem echoes (big : 1000 ≤ M)
    (attract : IsAttractor M s g₀ h₀) (base : Basin M s g₀ L h₀)
    (tile : Ev (Tiled P L)) (good : Ev (GoodSide (4*M) s g))
    (pg : Ev (Periodic g P)) {c : ℋ Corr}
    (hc : Ev (Corr.Regular (2*M) c ∧ Corr.Periodic c P))
    (cmp : ∀ k : ℋ ℤ, WeakCmp g c (k*L) g₀ (horSet s h₀)) :
    Echoes M s g P (theHorizon s g) g₀ L h₀ := by
  let h : ℋ Horizon := theHorizon s g
  have pos : Ev (0 < P) := by
    evt [tile]
    obtain ⟨_, n, e⟩ := tile
    rw [e]
    exact mul_pos (by positivity) base.cy.pos
  -- Put this into the general horizon comparison theorem.
  have gg : Ev (GoodSide (M+15) s g) := good.mono fun h => h.of_le (by norm_cast; omega)
  have cc : Ev (Corr.Regular (M+12) c) := hc.mono fun h => h.1.of_le (by norm_cast; omega)
  have fr : Freezes M s g c :=
    ⟨gg.mono fun h => h.of_le (le_trans (by decide) le_add_self),
      cc.mono fun h => h.of_le (le_trans (by decide) le_add_self), fun t => by
        obtain ⟨k, h⟩ := exists_cv_mod t base.cy.pos
        exact ⟨_, h, _, _, attract, cmp k⟩⟩
  have pp : Ev (∃ L > (0 : ℝ), Periodic g L ∧ Corr.Periodic c L) := by
    evt [pos, pg, hc]
    exact ⟨_, pos, pg, hc.2⟩
  have hor := fr.persist gg cc pp
  have tr (k : ℋ ℤ) := fr.trace gg cc pp (attract.of_le (Nat.zero_le _)) (cmp k)
  refine ⟨tile, ?_, fun k => ⟨base.cy, (cmp k).toRayCmp, _, tr k⟩⟩
  have cy : Ev (HorCycle s g P h) := by
    evt [pos, fr.good, pg, hor] with pos g10 pg hor
    have h10 := hor.1.of_le le_add_self
    exact ⟨pos, g10, h10, pg, hor.2.periodic (h10.of_le (by decide))
      (g10.of_le (by decide)) pg⟩
  obtain ⟨f, d, cert, p⟩ := base.cert
  have c1 := cert.mono (j := 1) (by norm_cast; omega) Subset.rfl
  have cert' := transfer_cert (g := g) (h := h) (L := P) (s := s) (M-10) (by omega) f
    (by
      evt [good, hor, cy]
      exact ⟨good.of_le (by norm_cast; omega), hor.1.of_le (by norm_cast; omega),
        cy.pos, cy.periodic, cy.horPeriodic⟩)
    (by
      evt [tile]
      obtain ⟨n, _, e⟩ := tile
      exact ⟨cert.trial, e.symm ▸ p.nat_mul n⟩)
    (fun t => by
      obtain ⟨k, h⟩ := exists_cv_mod t base.cy.pos
      exact ⟨_, _, _, _, _, _, h, fr.regular, attract.good.of_le (by decide),
        attract.horizon.of_le (by decide), c1, cmp k, (tr k).pos,
        CertCmp.recenter (CertCmp.constant c1.trial.reg)
          (.all (by intro; rw [sub_zero]; exact p.int_mul k))⟩)
  evt [cy, hor, cert']
  exact ⟨cy, hor.2, hor.1.of_le le_self_add, cert'⟩

theorem HorFreeze.hor {t : ℋ ℝ} (w : HorFreeze s g h t g₀ L h₀) : HorCmp 1 h t h₀ := by
  obtain ⟨_, tr⟩ := w.trace
  exact tr.pos

namespace Echoes
variable (e : Echoes M s g P h g₀ L h₀)
include e

theorem zero : HorFreeze s g h 0 g₀ L h₀ := by simpa using e.window 0

theorem base : HorCycle s g₀ L h₀ := e.zero.cycle

theorem neg (k : ℋ ℤ) : HorFreeze s g h (-(k*L)) g₀ L h₀ := by simpa using e.window (-k)

theorem cy : Ev (HorCycle s g P h) := e.basin.mono fun b => b.cy

theorem hzero : Ev (IsHorizon 0 s g univ h) :=
  e.cy.mono fun c => c.horizon.of_le bot_le

theorem growth {μ : ℋ ℝ} {μ₀ : ℝ} (c : Cv μ μ₀) (gr : HorGrowth s g₀ h₀ μ₀) :
    Ev (HorGrowth s g h μ) := by
  refine HorGrowth.persist c (e.cy.mono fun h => h.good) (e.cy.mono fun h => h.horizon) ?_
  intro t
  obtain ⟨k, h⟩ := exists_cv_mod t e.base.pos
  exact ⟨_, h, _, _, _, e.window k, gr⟩

theorem freq {l u : ℋ ℝ} {l₀ u₀ : ℝ} (cl : Cv l l₀) (cu : Cv u u₀)
    (f : Freq g₀ (tube 1) l₀ u₀) : Ev (Freq g (tube 1) l u) := by
  refine Freq.persist cl cu ?_
  intro t
  obtain ⟨k, h⟩ := exists_cv_mod t e.base.pos
  exact ⟨_, h, _, (e.window k).rays, f⟩

theorem inside {x : ℋ (X 4)} {x₀} (c : Cv x x₀) (r : gap h₀ x₀ < 0) :
    Ev (gap h x < 0) := by
  have l := looks_zero.mpr c
  rcases lt_or_ge 0 (rad x₀) with p|p
  · exact cv_lt (l.rad'.sub (l.height e.zero.hor p).val) r
  · evt [cv_lt l.rad' (p.trans_lt (show (0 : ℝ) < 0.24 by norm_num)), e.hzero] with m hh
    exact sub_neg.mpr (m.trans (hh.range x trivial).1)

theorem flat (f : Flat h₀) : Ev (Flat h) := by
  refine Ev.forall_imp.mpr fun x r => ?_
  obtain ⟨k, _, ht⟩ := exists_cv_mod (x 0) e.base.pos
  obtain ⟨x₀, _, _, l⟩ := get_looks ht (r.mono fun h => h.le)
  have m : rad x₀ = 1 := l.rad'.mem_closed isClosed_singleton r
  have j := l.height (e.window k).hor (by rw [m]; norm_num)
  refine eventually_all.mpr fun i => ?_
  exact cv_lt ((j.pd i.succ (l := 0) (by decide)).val.abs) (f _ m i)

end Echoes

theorem red_interval {P a b : ℝ} {G : GField} {N : Orbit}
    (tile : Tiled P L) (pos : 0 < L) (o : IsOrbit G P N)
    (step : ∀ k : ℤ, red G N (k*L) (k*L+L) ∈ Ioo (a*L) (b*L)) :
    N.κ ∈ Ioo a b := by
  have sum {k : ℕ} (h : 1 ≤ k) : red G N 0 (k*L) ∈ Ioo (a*(k*L)) (b*(k*L)) := by
    induction k, h using Nat.le_induction with
    | base => simpa only [Int.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] using step 0
    | succ k _ ih =>
      have h := step k
      rw [Int.cast_natCast] at h
      rw [Nat.cast_succ, add_mul, one_mul, mul_add, mul_add, ← o.red_add 0 (k*L)]
      exact ⟨add_lt_add ih.1 h.1, add_lt_add ih.2 h.2⟩
  obtain ⟨n, hn, rfl⟩ := tile
  have e := o.red_period 0
  rw [zero_add] at e
  have r : 0 < n*L := by positivity
  have t := sum hn
  rw [e] at t
  exact ⟨(mul_lt_mul_iff_left₀ r).mp t.1, (mul_lt_mul_iff_left₀ r).mp t.2⟩

/-- Knowing the redshift over one tile (uniformly for all tiles),
read off the rate, just by averaging (`red_interval`). -/
theorem tiled_rate {κ : ℝ} {N : ℋ Orbit}
    (tile : Ev (Tiled P L)) (pos : 0 < L) (o : Ev (IsOrbit g P N))
    (step : ∀ k : ℋ ℤ, Cv (red g N (k*L) (k*L+L)) (κ*L)) :
    Cv N.κ κ := by
  refine (nhds_basis_Ioo κ).tendsto_right_iff.mpr ?_
  rintro ⟨a, b⟩ ⟨l, r⟩
  have w : Ev (∀ k : ℤ, red g N (k*L) (k*L+L) ∈ Ioo (a*L) (b*L)) :=
    Ev.forall_iff.mpr fun k => (step k).ev
      (Ioo_mem_nhds (mul_lt_mul_of_pos_right l pos) (mul_lt_mul_of_pos_right r pos))
  change Ev (N.κ ∈ Ioo a b)
  evt [tile, o, w]
  exact red_interval tile pos o w

section NS
variable {N₀ S₀ : Orbit}

theorem IsOrbit.space_cv (o : IsOrbit g₀ L N₀) {k : ℋ ℤ} {t : ℋ ℝ} {a}
    (ht : Cv (t-k*L) a) : Cv (N₀.p t).1 (N₀.p a).1 := by
  refine (ht.post (continuousOn_univ.mp o.sol.continuousOn).fst.continuousAt).congr_ev (.all ?_)
  intro
  rw [← zsmul_eq_mul]
  have h := congrArg Prod.fst ((o.periodic.zsmul k).sub_eq t)
  exact h

theorem self_ref (o : IsOrbit g₀ L N₀) (on : N₀.On .inner h₀) (k : ℋ ℤ) :
    RefPole N₀.ang (k*L) N₀ := by
  intro t a ht
  refine (o.space_cv ht).post (continuousAt_ang fun z => ne_zero_of_mem_shell (on a).1 ?_)
  rw [Orbit.ang, z, ang_zero]

theorem tilt_ref {p q : ℋ (ℝ → X 3)} {c : ℋ ℝ} (ref : RefPole p c N₀)
    (h : ∀ t : ℋ ℝ, Cv (q t - p t) 0) : RefPole q c N₀ := by
  intro t a ht
  simpa using (h t).add (ref ht)

variable (e : Echoes M .inner g P h g₀ L h₀)
include e

/-- Invoke pole persistence, identify the new source with the new marker,
compare rates at the sink. -/
theorem Echoes.ns {m : ℋ Mark} (mark : Ev (IsMark g P m))
    (base : NorthSouth g₀ L h₀ N₀ S₀) :
    ∃ S : ℋ Orbit, Ev (NorthSouth g P h m.orbit S) ∧ Cv S.κ S₀.κ ∧
      ∀ (k : ℋ ℤ) {t : ℋ ℝ} {t₀}, Cv (t-k*L) t₀ → Cv (dir (m.ray t)) (dir (N₀.p t₀)) := by
  have rn := self_ref base.north base.liftN
  have rs := self_ref base.south base.liftS
  obtain ⟨N, S, ns, c⟩ := persist_poles e.cy N₀.ang S₀.ang
    (.all (fun t => ⟨(base.liftN t).1, (base.liftS t).1⟩))
    (by
      evt [e.tile] with tile
      obtain ⟨n, _, p⟩ := tile
      rw [p, ← nsmul_eq_mul]
      exact ⟨base.north.ang_periodic.nsmul _, base.south.ang_periodic.nsmul _⟩)
    (fun t => by
      obtain ⟨k, _, ht⟩ := exists_cv_mod t e.base.pos
      exact ⟨_, _, ht, _, _, _, e.window k, _, _, base.toHyperPair, rn k, rs k⟩)
    ⟨_, _, _, e.zero, _, _, base,
      fun c => rn 0 (by simpa using c),
      fun c => rs 0 (by simpa using c)⟩
  have same : Ev (∀ t, dir (m.ray t) = dir (N.p t)) := by
    evt [mark, e.basin, ns] with mk b ns
    exact ns.mark mk b.cy.markDomain b.cy.g2 b.cy.h2 b.cy.horPeriodic b.attracts
  refine ⟨S, ?_, ?_, ?_⟩
  · evt [mark, ns, e.cy, same] with mk ns cy same
    exact ns.replace (mk.orbit cy.markDomain) same
  · refine tiled_rate e.tile e.base.pos (ns.mono fun h => h.south) ?_
    intro k
    rw [← base.south.red_period 0]
    exact HorFreeze.red_cv e.cy (ns.mono fun h => ⟨h.south, h.liftS⟩)
      (e.window k) ⟨base.south, base.liftS⟩
      (tilt_ref (rs k) fun t => (c t).2)
      (by simp) (by simp)
  · intro k t t₀ ht
    exact (HorFreeze.dir_cv e.cy (ns.mono fun h => ⟨h.north, h.liftN⟩)
      (e.window k) ⟨base.north, base.liftN⟩
      (tilt_ref (rn k) fun t => (c t).1) ht).congr_ev
      (same.mono fun h => (h t).symm)

end NS

/-- Transfer outer visibility along a tracked path, by echo windows.
Requires only value convergence on the inner side. -/
theorem Echoes.path {g : ℋ Pair} {g₀ : Pair} {x : ℋ (ℝ → X 4)} {x₀ : ℝ → X 4}
    (e : Echoes M .outer (g .outer) P h (g₀ .outer) L h₀)
    (cmp : ∀ k : ℋ ℤ, Values (g .inner) (k*L) (g₀ .inner))
    (cut : ∀ t, SendsCut g₀ h₀ (x₀ t))
    (one : ∀ y ∈ tube 1, SendsOne g₀ h₀ y)
    (inside : ∀ t, rad (x₀ t) < 1)
    (track : ∀ {k : ℋ ℤ} {t : ℋ ℝ} {a}, Cv (t-k*L) a → Looks (x t) (k*L) (x₀ a)) :
    Ev (∀ t, SendsCut g h (x t)) ∧ Ev (∀ y ∈ tube 1, SendsOne g h y) := by
  have w (k : ℋ ℤ) : Signals g h (k*L) g₀ h₀ :=
    ⟨cmp k, (e.neg k).rays.values, (e.neg k).hor, e.base.horizon.of_le bot_le, e.hzero⟩
  constructor
  · refine Ev.forall_iff.mpr fun t => ?_
    obtain ⟨k, a, c⟩ := exists_cv_mod t e.base.pos
    exact (w k).cut (track c) ((cv_lt (track c).rad' (inside a)).mono le_of_lt) (cut a)
  · refine Ev.forall_imp.mpr fun y m => ?_
    obtain ⟨k, _, c⟩ := exists_cv_mod (y 0) e.base.pos
    obtain ⟨_, n, _, l⟩ := get_looks c m
    exact (w k).one l m (one _ n)

end Tiling

/-! ## Station persistence -/

theorem rate_k {v : ℋ Rates} {v₀ : Rates} (c : Cv v v₀) : Cv v.κ v₀.κ :=
  c.post (continuous_apply 0).continuousAt

theorem rate_good {v : ℋ Rates} {v₀ : Rates} {α : ℝ} (c : Cv v v₀)
    (g : v₀.Good α) : Ev (v.Good α) := by
  have k := rate_k c
  have a (i : Fin 2) : Cv (v.α i) (v₀.α i) :=
    (c.post (continuous_apply _).continuousAt).div k g.pos.ne'
  have near : Ev (∀ i, |v.α i-α| < α^3) :=
    eventually_all.mpr fun i => cv_lt ((a i).sub cv_const).abs (g.near i)
  evt [cv_gt k g.pos, cv_lt k g.small, near, cv_gt ((a 1).sub (a 0)) g.gap] with p s near d
  exact ⟨p, s, near, d⟩

-- end internal

section Station

variable {M : ℕ} {α L : ℝ} {g₀ : Pair} {h₀ : Side → Horizon} {m₀ : Mark}
    (st : StationGeo M α L g₀ h₀ m₀)
    (hM : 1000 ≤ M) (pos : 0 < α) (small : α < 1 / (10^9 * M))

include st hM pos small

variable {g : ℋ Pair} {m : ℋ Mark}

-- begin internal

theorem StationGeo.echoes_path (s : Side) {gs : ℋ GField} {P : ℋ ℝ}
    (tile : Ev (Tiled P L)) (good : Ev (GoodSide (4*M) s gs))
    (pg : Ev (Periodic gs P)) {c : ℋ Corr}
    (hc : Ev (Corr.Regular (2*M) c ∧ Corr.Periodic c P))
    (cmp : ∀ k : ℋ ℤ, WeakCmp gs c (k*L) (g₀ s) (horSet s (h₀ s))) :
    Echoes M s gs P (theHorizon s gs) (g₀ s) L (h₀ s) :=
  echoes hM (st.toStationOpt.attractor (by omega) pos small s (by omega))
    ⟨st.toStationOpt.cycle (by omega) s, st.attracts s, st.horizon s, st.cert s⟩
    tile good pg hc cmp

-- end internal

/-- Weak transfer to a possibly long tiling period.
For curvature tests we assume separate high-jet comparisons on the
new marked ray (even just at standard times) and on a set dense in
the limit. -/
public theorem StationGeo.weak_persist {P : ℋ ℝ} (c : ℋ (Side → Corr))
    (good : Ev (Good (4 * M) g)) (period : Ev (∀ s, Periodic (g s) P))
    (tile : Ev (∃ n : ℕ, n > 0 ∧ P = n * L))
    (mark : Ev (IsMark (g .inner) P m)) (rates : Cv m.v m₀.v)
    (corr : Ev (∀ s, Corr.Regular (2*M) (c s) ∧ Corr.Periodic (c s) P))
    (cmp : ∀ s (k : ℋ ℤ), WeakCmp (g s) (c s) (k*L) (g₀ s) (horSet s (h₀ s)))
    (marked : ∀ t : ℝ, Cv (m.x t) (m₀.x t) →
      CvJet 11 (g .inner) (m.x t) (g₀ .inner) (m₀.x t))
    (dense : {x | gap (h₀ .inner) x < 0} ⊆ closure
      {x₀ | ∃ x : ℋ (X 4), Cv x x₀ ∧ CvJet 2 (g .inner) x (g₀ .inner) x₀}) :
    Ev (StationGeo M α P g (fun s => theHorizon s (g s)) m) ∧
    (∀ s (k : ℋ ℤ), HorCmp 1 (theHorizon s (g s)) (k*L) (h₀ s)) ∧
    (∀ k : ℋ ℤ, Cv (Ray.dir (m.ray (k*L))) (Ray.dir (m₀.ray 0))) := /-impl-/ by
  have e (s : Side) := st.echoes_path hM pos small s tile
    (good.mono fun h => h.side s) (period.mono fun h => h s)
    (corr.mono fun h => h s) (cmp s)
  let h : ℋ (Side → Horizon) := fun s => theHorizon s (g s)
  -- Poles and reach.
  obtain ⟨S₀, ns₀, w⟩ := st.ns
  obtain ⟨S, ns, cs, d⟩ := (e .inner).ns mark ns₀
  refine ⟨?_, fun s k => ((e s).window k).hor, fun k => d k (by simp)⟩
  have reach : Ev (Reach g (h .inner) (h .outer)) := by
    refine Reach.persist (ev_side fun s => (e s).hzero) ?_
    intro t
    obtain ⟨k, cv⟩ := exists_cv_mod t st.pos
    have i := (e .inner).window k
    have o := (e .outer).neg k
    exact ⟨_, cv, _, _, st.reach, fun s => (st.horizon s).of_le bot_le,
      i.rays, o.rays, i.hor, o.hor⟩
  -- Curvature tests near time zero (no need to track high jets globally).
  have x (t : ℝ) : Cv (m.x t) (m₀.x t) := by
    have fig := d 0 (t := t) (t₀ := t) (by simp)
    exact (cv_const (a := t)).xcons fig.fst_nhds
  have high : (11 : ℕ∞) ≤ 4*M := by norm_cast; omega
  have tb : TestsBase g ell g₀ :=
    ⟨good.mono fun h => h.of_le high, st.good.of_le high, fun cv => by
      simpa [ell] using! CvJet.fixed (k := 11) (ell_cAt .inner _) cv⟩
  have signs := tb.signs st.signs (fun t => (st.horizon _).rad_lt (st.mark_gap t).le) x
    (fun t => marked t (x t))
  have slice := tb.slice (st.horizon _) st.broadcast dense (e .inner).zero.rays.values
    (fun x => gap (h .inner) x < 0) (fun c => (e .inner).inside c)
  -- Rates and other estimates.
  have k := rate_k rates
  have edge (a : ℝ) := k.add ((cv_const (a := a)).mul (k.pow 2))
  have sink : Ev (S.κ ∈ Ioo (m.v.κ + 0.002 * m.v.κ ^ 2) (m.v.κ + 0.02 * m.v.κ ^ 2)) :=
    ((edge _).eventually_lt cs w.1).and (cs.eventually_lt (edge _) w.2)
  have r := rate_good rates st.rates
  have flat := (e .inner).flat st.flat
  have gr := (e .inner).growth (cv_const.mul k) st.growth
  have ogr := (e .outer).growth ((cv_const.mul k).div_const _) st.extGrowth
  have freq := (e .outer).freq (cv_const.mul k) (cv_const.mul k) st.extFreq
  have b := ev_side fun s => (e s).basin
  evt [good, period, mark, ns, sink, signs, slice, flat, gr, ogr, freq, b, r, reach]
  exact ⟨⟨(b .inner).cy.pos, good, period, fun s => (b s).hor,
    fun s => (b s).cy.horPeriodic, flat, mark, r, ⟨_, ns, sink⟩, gr, freq, ogr, reach,
    fun s => (b s).attracts, fun s => (b s).cert⟩, signs, slice⟩

/-- Strong perturbation at fixed period. -/
public theorem StationGeo.perturb
    (good : Ev (Good (4 * M) g)) (period : Ev (∀ s, Periodic (g s) L))
    (mark : Ev (IsMark (g .inner) L m)) (rates : Cv m.v m₀.v)
    (cmp : ∀ s, MetCmp 11 (g s) 0 (g₀ s)) :
    Ev (StationGeo M α L g (fun s => theHorizon s (g s)) m) ∧
    (∀ s, HorCmp 1 (theHorizon s (g s)) 0 (h₀ s)) := /-impl-/ by
  have le : (2 : ℕ∞) ≤ 4*M := by norm_cast; omega
  have h := st.weak_persist hM pos small (fun _ => Corr.id) good period (.all (tiled L))
    mark rates (.all (fun _ => ⟨Corr.regular_id _, Corr.periodic_id L⟩))
    (fun s k => (MetCmp.weak
      (MetCmp.tile (MetCmp.of_le (cmp s) (by decide)) (period.mono fun h => h s) k)
      (good.mono fun h => (h.of_le le).side s) ((st.good.of_le le).side s)).mono
        (subset_univ _))
    (fun t c => MetCmp.jet (cmp _) (looks_zero.mpr c)
      (mark.mono fun h => (tube_mem.mp (h.mem t)).trans (by norm_num)))
    (by
      intro x hx
      have m := ((st.horizon _).rad_lt (show gap _ x < 0 from hx).le).le
      exact subset_closure ⟨x, cv_const,
        (MetCmp.jet (cmp _) (looks_zero.mpr cv_const) (.all m)).lower (by decide)⟩)
  exact ⟨h.1, fun s => fun c => h.2.1 s 0 (by simpa using c)⟩

end Station

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
