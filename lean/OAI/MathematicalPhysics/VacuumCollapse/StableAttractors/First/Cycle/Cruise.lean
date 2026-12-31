module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Dock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonPersistence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCompareAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

open Cyl

/-!
# General horizon transfer

`Cruise`: whenever we freeze a scene we get a comparison (`Stop`) with
a good stationary geometry. Hence the horizons, trapping, cones etc.
persist. Used both at Station (open conditions) and along slow cycles.
-/

open Set Ray Filter

local macro "room" : tactic => `(tactic| (have := Cut.hM; norm_cast <;> omega))

@[expose] public section

variable [Cut]

/-- A local comparison at a crest. -/
structure Stop (g : ℋ Pair) (c : ℋ (Side → Corr)) (t : ℋ ℝ)
    (g₀ : Pair) (κ : ℝ) : Prop where
  crest : Crest g₀ κ
  left : WeakCmp (g .inner) (c .inner) t (g₀ .inner) univ
  right : WeakCmp (g .outer) (c .outer) (-t) (g₀ .outer) univ

structure Cruise (g : ℋ Pair) (c : ℋ (Side → Corr)) (L : ℋ ℝ) : Prop where
  scene : Ev (Scene g c L)
  pos : Ev (0 < L)
  stop (t : ℋ ℝ) : ∃ g₀ κ, Stop g c t g₀ κ

omit [Cut] in
theorem sides {P : ℋ (Side → Prop)} (h : ∀ s, Ev (P s)) : Ev (∀ s, P s) := by
  evt [h .inner, h .outer] with hi ho
  intro s; cases s <;> assumption

variable {g : ℋ Pair} {c : ℋ (Side → Corr)} {L t : ℋ ℝ} {g₀ : Pair} {κ : ℝ}

theorem Steady.bi (h : Steady g₀) : BiAttractor g₀ (rims g₀) :=
  ⟨h.good.of_le (by room),
   ⟨1, zero_lt_one, fun s => ⟨h.periodic s _, h.periodic_h s _⟩⟩,
   fun s => (h.attractor s).of_le (Nat.zero_le _)⟩

/-- Clock center for a side. -/
def dialTime : Side → ℝ → ℝ
  | .inner, x => x
  | .outer, x => -x

theorem Stop.weak (h : Stop g c t g₀ κ) (s : Side) :
    WeakCmp (g s) (c s) (dialTime s t) (g₀ s) (horSet s (rims g₀ s)) := by
  cases s
  · exact h.left.mono (subset_univ _)
  · exact h.right.mono (subset_univ _)

omit [Cut] in
theorem center_cv (s : Side) (t : ℋ ℝ) :
    Cv (t - dialTime s (dialTime s t)) 0 := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  cases s <;> evt [] <;> simp [dialTime]

namespace Cruise
variable (p : Cruise g c L)
include p

theorem good (s : Side) {j : ℕ∞} (hj : j ≤ 10 * Cut.M) :
    Ev (GoodSide j s (g s)) := by
  evt [p.scene] with h
  exact (h.good.of_le hj).side _

theorem reg (s : Side) {j : ℕ∞} (hj : j ≤ 10 * Cut.M) :
    Ev (Corr.Regular j (c s)) := by
  evt [p.scene] with h
  exact (h.regular s).of_le hj

private theorem periodic (s : Side) :
    Ev (∃ L' > (0:ℝ), Periodic (g s) L' ∧ Corr.Periodic (c s) L') := by
  evt [p.scene, p.pos] with h pos
  exact ⟨_, pos, h.periodic _, h.corr_periodic _⟩

theorem freezes (s : Side) : Freezes Cut.M s (g s) (c s) where
  good := p.good _ (by room)
  regular := p.reg _ (by room)
  freeze t := by
    obtain ⟨_, _, h⟩ := p.stop (dialTime s t)
    exact ⟨_, ⟨_, center_cv s t⟩, _, _, h.crest.attractor s, h.weak s⟩

theorem horizons (s : Side) :
    Ev (IsHorizon Cut.M s (g s) univ (rims g s) ∧ Attracts s (g s) (rims g s)) := by
  evt [(p.freezes s).persist (p.good s (by room)) (p.reg s (by room)) (p.periodic s)] with h
  exact ⟨h.1.of_le (by room), h.2⟩

theorem cycle (s : Side) : Ev (HorCycle s (g s) L (rims g s)) := by
  evt [p.scene, p.pos, p.horizons s] with d pos h
  exact ⟨pos, (d.good.of_le (by room)).side s, h.1.of_le (by room), d.periodic s,
    h.2.periodic (h.1.of_le (by room)) ((d.good.of_le (by room)).side _) (d.periodic s)⟩

theorem trace (h : Stop g c t g₀ κ) (s : Side) :
    HorTrace s (g s) (rims g s) (c s) (dialTime s t) (g₀ s) (rims g₀ s) :=
  (p.freezes s).trace (p.good s (by room)) (p.reg s (by room)) (p.periodic s)
    (h.crest.toSteady.bi.attractor s) (h.weak s)

theorem horFreeze (h : Stop g c t g₀ κ) (s : Side) :
    HorFreeze s (g s) (rims g s) (dialTime s t) (g₀ s) 1 (rims g₀ s) where
  cycle := ⟨zero_lt_one, (h.crest.attractor s).good,
    (h.crest.attractor s).horizon, h.crest.periodic s _, h.crest.periodic_h s _⟩
  rays := (h.weak s).toRayCmp
  trace := ⟨_, p.trace h s⟩

theorem reach : Ev (Reach g (rims g .inner) (rims g .outer)) := by
  refine Reach.persist (h := rims g) ?_ ?_
  · apply sides
    intro s
    evt [p.horizons s] with h
    exact h.1.of_le bot_le
  intro t
  obtain ⟨g₀, _, h⟩ := p.stop t
  exact ⟨t, ⟨_, center_cv .inner t⟩, g₀, rims g₀, h.crest.reach,
    fun s => (h.crest.horizon s).of_le bot_le, h.left.toRayCmp, h.right.toRayCmp,
    (p.trace h .inner).pos, (p.trace h .outer).pos⟩

theorem cones (ha : Ev (BiAttractor g (rims g))) :
    Ev (CenterCones g (rims g)) := by
  have hc : Ev (∀ s, Corr.Regular 2 (c s) ∧ ∃ T > (0:ℝ), Corr.Periodic (c s) T) := by
    evt [p.scene, p.pos] with h l
    exact fun s => ⟨(h.regular s).of_le (by room), _, l, h.corr_periodic s⟩
  obtain ⟨_, h, e⟩ := transfer_cones c ha (le_refl 0) hc (by
    intro t
    obtain ⟨_, _, h⟩ := p.stop t
    exact ⟨t, _, _, ⟨_, center_cv .inner t⟩, h.crest.cones.tube h.crest.toSteady.bi, h.left, h.right⟩)
  evt [e] with a
  exact a.center h.le

theorem cert (s : Side) :
    Ev (∃ f d, Cert (Cut.M-10:ℕ) s (g s) univ (rims g s) f d ∧ Periodic f L) := by
  refine transfer_cert_simple _ (by room) ?_ ?_
  · evt [p.cycle s, p.horizons s, p.scene] with cy h d
    exact ⟨(d.good.of_le (by room)).side _, h.1.of_le (by room), cy.pos, cy.periodic, cy.horPeriodic⟩
  intro t
  obtain ⟨_, _, h⟩ := p.stop (dialTime s t)
  obtain ⟨_, e⟩ := h.crest.cert s
  exact ⟨_, _, _, _, _, ⟨_, center_cv s t⟩, p.reg s (by room),
    (h.crest.good.of_le (by room)).side _, (h.crest.horizon s).of_le (by room),
    e.mono (by decide) Subset.rfl, h.weak s, (p.trace h s).pos⟩

theorem flat : Ev (Flat (rims g .inner)) := by
  unfold Flat
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨z, hz, cv⟩ := exists_cv_mem (isCompact_shell 3) (x := x.tail) hx
  obtain ⟨g₀, _, h⟩ := p.stop (x 0)
  have jet := (p.trace h .inner).pos (center_cv .inner (x 0)) cv (ne_zero_of_mem_shell hz)
  apply eventually_all.mpr
  intro i
  have ha := h.crest.flat (X.cons 0 z) (by rw [rad_cons]; exact hz) i
  have cp := jet.cv [i.succ] (by simp)
  simp only [X.cons_tail] at cp
  exact cp.abs.eventually (gt_mem_nhds ha)

theorem bright (β : ℋ (X 4 → X 3 → ℝ)) (a : ℋ ℝ) (ha : Cv a 0)
    (freeze : ∀ t : ℋ ℝ, ∃ (f : Frame) (κ : ℝ), Stop g c t (toPair f.g) κ ∧ Bright f ∧
      ∀ {x : ℋ (X 4)} {x₀}, Cv x x₀ → x₀ ≠ 0 → ∀ q ∈ shell 3,
        Cv (β (Real.exp (-t) • x) q) (f.b x₀ q)) :
    Ev (∀ x, gap (rims g .inner) x = 0 →
      ∃ q ∈ shell 3, a < β (pun .inner x) q) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨f, _, s, b, cv⟩ := freeze (x 0)
  have hr : Ev (len x.tail ∈ Ioo 0.24 0.26) := by
    evt [hx, p.horizons .inner] with hg h
    exact h.1.rad_mem (mem_univ _) hg
  obtain ⟨z, _, hz⟩ := exists_cv_mem (isCompact_len_le 3 0.26)
    (x := x.tail) (by evt [hr] with h; exact h.2.le)
  have cr := hz.post continuous_len.continuousAt
  have nz : z ≠ 0 := len_pos.mp ((by norm_num : (0:ℝ)<0.24).trans_le
    (ge_of_tendsto cr (by evt [hr] with h; exact h.1.le)))
  have ch := ((p.trace s .inner).pos (center_cv .inner (x 0)) hz nz).val
  simp only [X.cons_tail] at ch

  have hg : gap (rims (toPair f.g) .inner) (X.cons 0 z) = 0 := by
    rw [gap, rad_cons]
    exact tendsto_nhds_unique_of_eventuallyEq (cr.sub ch) tendsto_const_nhds hx
  obtain ⟨q, hq, hpos⟩ := b _ hg
  have cp : Cv ((0:ℝ), x.tail) ((0:ℝ), z) := cv_const.prodMk_nhds hz
  have cpun : Cv (pun .inner (X.cons 0 x.tail)) (pun .inner (X.cons 0 z)) :=
    (cp.post (X.consEquiv 3).continuous.continuousAt).post (pun_cAt .inner 0 _).continuousAt
  have cb := cv cpun (pun_ne_zero _ _) _ hq
  evt [ha.eventually_lt cb hpos] with e
  rw [← pun_echo, echo, ← X.cons_add, add_zero, zero_add, X.cons_tail] at e
  exact ⟨_, hq, e⟩

end Cruise

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
