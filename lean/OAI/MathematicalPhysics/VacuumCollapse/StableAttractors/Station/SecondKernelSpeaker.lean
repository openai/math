module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Door.SecondKernelRoute
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Audio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelAudible
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailRestrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailLinPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.ChartRoundTrip

/-!
# Forward readings

[V] I1.1, I1.3 in fixed background: past ray integration from an inlet,
in aligned coordinates (see `Port`, `Reading`; fixed-chart version for
retarded waves in `Aerial`).

* `Query` bundles a receiver in the eligible region.
* `Hears` certifies an absolutely convergent reading at a port. This is
  **not** automatic: convergence at our receivers on the unstable and
  retarded responses is via quantitative past memory bounds and the
  analysis of ray contraction and alignment (see `Memory`, `Audible`).
* Thus we get the basic arithmetic of readings and the properties of
  `C`, the reading on unstable vectors (linear even though the
  representatives of their continuations are not necessarily linear).
* To see only the stable response to a retarded input, we subtract the
  unstable signal. We get estimates for this subtraction pinned at
  an arbitrary seam (`cooler`); for inputs stopping in finite time,
  we can pin after the input (`colder`) and get decay with derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

section

open Set Filter Topology Kernel ER Veil Cyl Aug Tail Wedge

variable {c : Source.Config}

/-! ## Queries -/

structure Query (s : Station c) (R : ℝ) (q : Port) : Prop where
  good : s.Good
  lobby : s.Lobby R
  inlet : s.Inlet R q

variable {s : Station c} {R : ℝ} {q : Port} {f g : TenF} {D : Drum}

theorem Console.clear_pull : COn ⊤ s.orbit.pull s.clear :=
  fun _ hx => cAt_tensor_iff.mp (temporal_clear hx).smooth

variable [c.Ready]

namespace Query

variable (h : s.Query R q)
include h

omit [c.Ready] in
theorem tube_mem : q.1 ∈ tube R := h.inlet.rad.le

theorem pilot : s.Pilot q.time (s.aim q) :=
  h.lobby.aim_pilot h.good h.tube_mem h.inlet.ne

theorem fair : s.airLabel q.time (s.aim q) ∉ s.poles := by
  rw [h.lobby.past_eq h.good h.tube_mem]
  exact h.inlet.past

theorem inside {t} (ht : t ≤ q.time) : s.airGap (q.hit s.glass t) < 0 :=
  (h.pilot.advance h.good (ht.trans_lt (h.pilot.time_gt h.good))).inside

theorem here {t} (ht : t ≤ q.time) : q.hit s.glass t ∈ s.clear :=
  h.good.clear_inside (h.inside ht)

theorem slab {t} (ht : t ≤ q.time) : q.hit s.glass t ∈ s.orbit.slab univ :=
  ⟨clear_subset_tube (h.here ht), trivial⟩

theorem near : ∀ᶠ p in 𝓝 q, s.Query R p :=
  (h.lobby.inlet_near h.good h.inlet).mono fun _ hp => ⟨h.good, h.lobby, hp⟩

theorem echo (n : ℤ) : s.Query R (q.shift (n*s.L)) :=
  ⟨h.good, h.lobby, (h.lobby.inlet_shift h.good n).mpr h.inlet⟩

/-! ## Reading algebra -/

variable {x y : Run c ℝ}

/-- Regularity of a run and a convergent reading. -/
structure Hears (s : Station c) (q : Port) (x : Run c ℝ) (a : ℝ) : Prop where
  reg : s.orbit.Reg univ c.W x
  heard : Heard s.glass (s.orbit.linPull x) q a

variable {a b : ℝ}

omit h [c.Ready] in
theorem Hears.eq (hx : Hears s q x a) : s.orbit.reading x q = a := hx.heard.eq

theorem Hears.same (hx : Hears s q x a) (hy : Hears s q y b)
    (he : s.orbit.Same univ x y) : a = b := by
  have hr := hx.heard.congr fun _ ht => h.good.host.solves.linPull_congr hx.reg
    (h.slab ht) hy.reg uniqueDiffWithinAt_univ he
  exact hr.eq.symm.trans hy.eq

theorem Hears.add (hx : Hears s q x a) (hy : Hears s q y b) :
    Hears s q (x+y) (a+b) :=
  ⟨hx.reg.add hy.reg, (hx.heard.add hy.heard).congr fun _ ht =>
    (h.good.host.solves.linPull_add hx.reg (h.slab ht) hy.reg).symm⟩

theorem Hears.sub (hx : Hears s q x a) (hy : Hears s q y b) :
    Hears s q (x-y) (a-b) :=
  ⟨hx.reg.sub hy.reg, (hx.heard.sub hy.heard).congr fun _ ht =>
    (h.good.host.solves.linPull_sub hx.reg (h.slab ht) hy.reg).symm⟩

theorem Hears.smul (hx : Hears s q x a) (r : ℝ) :
    Hears s q (r • x) (r*a) :=
  ⟨hx.reg.smul r, (hx.heard.smul r).congr fun _ ht =>
    (h.good.host.solves.linPull_smul hx.reg (h.slab ht) r).symm⟩

theorem Hears.echo (n : ℤ) (hx : Hears s (q.shift (n*s.L)) x a) :
    Hears s q (x.shift (n*s.L)) a := by
  refine ⟨hx.reg.shift h.good.host n fun _ _ => trivial, ?_⟩
  have hy := (heard_shift (h.good.glass_periodic.int_mul n)).mp hx.heard
  rwa [show s.L = s.orbit.L from rfl, h.good.host.solves.linPull_shift]

theorem Hears.deck (hx : Hears s q x a) (hd : s.Deck D)
    (hy : (s.deckPlay D).Reg univ c.W y) {T : ℝ} (ht : q.time ≤ T)
    (he : (s.deckPlay D).Same (Iic T) y x) :
    Heard s.glass ((s.deckPlay D).linPull y) q a := by
  have hr : (s.deckPlay D).Reg univ c.W x :=
    ⟨hx.reg.slots, fun z hz => hx.reg.g z (hd.lab_subset _ hz)⟩
  apply hx.heard.congr
  intro t ht'
  exact hd.host.solves.linPull_congr (hr.mono (subset_univ (Iic T)))
    ⟨hd.air_wedge (h.inside ht').le, ht'.trans ht⟩ (hy.mono (subset_univ _))
    (uniqueDiffOn_Iic T _ (ht'.trans ht)) he.symm

/-! ## Convergence via past estimates -/

omit h [c.Ready] in
theorem audible_here {ε G} {w : ℋ (ℝ → ℝ)} {T U : ℝ}
    {g : ℋ TenF} {y : Run c ℝ}
    (ha : s.Audible D R ε) (he : Envelope G ε (Iio U) w)
    (hy : s.Kept G (Iio U) w g y)
    (hi : s.Inlet R q) (ht : q.time < T) (hu : T < U) :
    Hears s q y (s.orbit.reading y q) := by
  have hl := (ha.low he hy q hi 0 T ht (by evt []; simpa) q cv_const).1
  simp only [Int.cast_zero, zero_mul, Port.shift_zero] at hl
  exact ⟨Ev.const_iff.mp (hy.lin.mono fun h => h.reg), Ev.const_iff.mp hl, rfl⟩

/-- Absolute convergence for retarded solutions. -/
theorem ret (hf : Retarded c f) :
    Hears s q (s.orbit.ret f) (s.orbit.retReading f q) := by
  obtain ⟨M, hM⟩ := hf.bounded
  obtain ⟨a, ha⟩ := hf.start
  obtain ⟨T, ht⟩ := exists_gt q.time
  obtain ⟨U, hu⟩ := exists_gt T
  obtain ⟨_, hd, -⟩ := h.good.exists_deck
  obtain ⟨_, he, hb⟩ := hd.audible h.lobby
  have hp : Payable c ordinary false f := ⟨.all hf, M, .const _, .all hM⟩
  exact audible_here hb (Envelope.one _ he.le _) (h.good.memory.ret hp a (.all ha) U).toKept
    h.inlet ht hu

private theorem continued (b : s.U) :
    Hears s q (s.orbit.continued b) (s.orbit.reading (s.orbit.continued b) q) ∧
      CAt ⊤ (s.orbit.reading (s.orbit.continued b)) q := by
  obtain ⟨T, ht⟩ := exists_gt q.time
  obtain ⟨U, hu⟩ := exists_gt T
  obtain ⟨_, hd, -⟩ := h.good.exists_deck
  obtain ⟨_, he, ha⟩ := hd.audible h.lobby
  have hm := h.good.memory.continued (G := ordinary) (.const b) U he
  refine ⟨audible_here ha (frostWeight.envelope le_rfl _) hm.toKept h.inlet ht hu, ?_⟩
  have hh := ha.high (frostWeight.envelope le_rfl _) hm WSmooth.zero q h.inlet 0 T ht
    (by evt []; simpa) q cv_const
  simp only [Int.cast_zero, zero_mul, Port.shift_zero] at hh
  exact hh.uc.cAt

theorem dyn : s.orbit.Dynamics := h.good.host.dynamics

/-- `C` evaluates to the reading as claimed. -/
theorem C_apply : ∀ b : s.U, s.C q b = s.orbit.reading (s.orbit.continued b) q := by
  have := h.dyn.finite
  let T : s.U →ₗ[ℝ] ℝ := {
    toFun b := s.orbit.reading (s.orbit.continued b) q
    map_add' a b := (h.continued _).1.same h
      ((h.continued a).1.add h (h.continued b).1) (h.dyn.continued_add a b)
    map_smul' r b := (h.continued _).1.same h
      ((h.continued b).1.smul h r) (h.dyn.continued_smul r b)
  }
  exact Classical.epsilon_spec
    (show ∃ S : s.U →L[ℝ] ℝ, ∀ b, S b = s.orbit.reading (s.orbit.continued b) q from
      ⟨T.toContinuousLinearMap, fun _ => rfl⟩)

theorem hear (b : s.U) : Hears s q (s.orbit.continued b) (s.C q b) := by
  rw [h.C_apply]; exact (h.continued b).1

theorem C_smooth : CAt ⊤ s.C q := by
  have := h.dyn.finite
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) s.C {p | s.Query R p} := by
    refine contDiffOn_clm_apply.mpr fun b p hp => ?_
    change s.Query R p at hp
    exact ((hp.continued b).2.congr_of_eventuallyEq
      (hp.near.mono fun _ h => h.C_apply b)).contDiffWithinAt
  exact hc.contDiffAt h.near

omit h [c.Ready] in
theorem C_unit : s.C q.unit = s.C q := by simp only [C, reading_unit]

/-! ## Linearity and covariance -/

theorem C_echo (n : ℤ) (b : s.U) :
    s.C (q.shift (n*s.L)) b = s.C q ((s.orbit.act ^ n) b) := by
  exact (((h.echo n).hear b).echo h n).same h (h.hear _) (h.dyn.continued_echo b n)

theorem ret_add (hf : Retarded c f) (hg : Retarded c g) :
    s.orbit.retReading (f+g) q = s.orbit.retReading f q + s.orbit.retReading g q :=
  (h.ret (hf.add hg)).same h ((h.ret hf).add h (h.ret hg)) (h.dyn.ret_add hf hg)

theorem ret_smul (hf : Retarded c f) (r : ℝ) :
    s.orbit.retReading (r • f) q = r • s.orbit.retReading f q :=
  (h.ret (hf.smul r)).same h ((h.ret hf).smul h r) (h.dyn.ret_smul hf r)

theorem ret_echo (hf : Retarded c f) (n : ℤ) :
    s.orbit.retReading (shift (n*s.L) f) q = s.orbit.retReading f (q.shift (n*s.L)) :=
  (h.ret (hf.shift _)).same h (((h.echo n).ret hf).echo h n) (h.dyn.ret_echo hf n).symm

theorem cooler (hf : Retarded c f) (n : ℤ) :
    s.orbit.reading (s.cooler f n) (q.shift (n*s.L)) =
      s.orbit.retReading f (q.shift (n*s.L)) - s.C q (s.orbit.seamU (s.orbit.ret f) n) := by
  have hx := h.echo n
  simp only [Station.cooler, ((hx.ret hf).sub hx (hx.hear _)).eq, h.C_echo, ZEcho.cancel]

theorem colder (hf : Retarded c f) :
    s.orbit.reading (s.colder f) q = s.orbit.retReading f q - s.C q (s.orbit.retU f) :=
  ((h.ret hf).sub h (h.hear _)).eq

theorem ret_zero : s.orbit.retReading 0 q = 0 := by simpa using h.ret_smul .zero 0

/-- Dependence only on forcing through receiver time on the restricted domain. -/
theorem ret_deck (hd : s.Deck D) (hf : Retarded c f) (hg : Retarded c g)
    {T} (ht : q.time ≤ T) (he : EqOn f g ((s.deckPlay D).lab (Iic T))) :
    s.orbit.retReading f q = s.orbit.retReading g q :=
  ((h.ret hg).deck h hd (hd.restrict_isRun (h.dyn.ret hf)).reg ht
    (((hd.restrict_ret hf).symm.mono (subset_univ _)).trans
      ((hd.host.dynamics.ret_congr hf hg he).trans
        ((hd.restrict_ret hg).mono (subset_univ _))))).eq

theorem ret_start (hf : Retarded c f) {T} (ht : q.time ≤ T) (ha : During (Ici T) f) :
    s.orbit.retReading f q = 0 := by
  have hm := h.dyn.ret_start hf ha
  obtain ⟨D, hd, -⟩ := h.good.exists_deck
  have hy := ((h.ret hf).deck h hd .zero ht
    ⟨hm.slots.symm, hm.g.symm.mono (hd.lab_subset _)⟩).eq
  rw [Play.linPull_zero] at hy
  exact hy.symm.trans Heard.zero.eq

/-! ## Smooth offset estimate -/

/-- Offset (seam-pinned cooled reading) estimate in coordinates of a
fixed echo, even as the seam `n` varies. -/
theorem cooler_high (hd : s.Deck D) {G} {f : ℋ TenF}
    (hf : Payable c G true f) (n : ℋ ℤ)
    (hs : ∀ U : ℝ, WSmooth G D (Iio (U + n*s.L)) 1 (order c - 1) (f ∘ s.orbit.phi))
    {p : ℋ Port} (hp : Cv p q) :
    G.Sym ⊤ (fun v : Port => s.orbit.reading (s.cooler f n) (v.shift (n*s.L))) p 1 1 := by
  obtain ⟨ε, he, ha⟩ := hd.audible h.lobby
  obtain ⟨T, ht⟩ := exists_gt q.time
  obtain ⟨U, hu⟩ := exists_gt T
  refine (ha.high (frostWeight.envelope le_rfl _) (h.good.memory.cooler hf n U he)
    ((hs U).lower (.all hd.sound) ?_ le_rfl) q h.inlet n T ht (by evt []; simpa)
    p hp).mono ?_
  · exact fun _ hi => frostWeight.warm he U hi
  · exact (Gauge.Dom.const (Real.exp (-ε*T))).congr (by
      evt []; simp [frostWeight])

end Query

/-! ## Decay of the subtracted readings -/

open Real

/-- Stable readout. Reading for retarded input minus unstable coefficient reading.
Used for long-delay estimates with the query in a fixed coordinate patch
and variable late echo. -/
def shade (s : Station c) (n : ℤ) (q : Port) (f : TenF) :=
  let p := q.shift (n*s.L)
  s.orbit.retReading f p - s.C p (s.orbit.retU f)

/-- Estimates for inputs in a fixed time interval, with exponential rate per unit
time. The low one needs less input regularity; the high one gives all derivatives
assuming corresponding forcing regularity on a deck (see `Audible`). -/
structure Fading (s : Station c) (D : Drum) (R η : ℝ) : Prop where
  low {G} {f : ℋ TenF} (hf : Payable c G false f) (a b : ℝ)
    (hs : Ev (During (Icc a b) f))
    {q} (hq : s.Query R q) (n : ℋ ℤ) (p : ℋ Port) (hp : Cv p q) :
    G.Dom (s.shade n p f) (exp (-η*(n*s.L)))
  high {G} {f : ℋ TenF} (hf : Payable c G true f) (a b : ℝ)
    (hs : Ev (During (Icc a b) f))
    (hw : WSmooth G D univ (frostWeight η 0) (order c - 1) (f ∘ s.orbit.phi))
    {q} (hq : s.Query R q) (n : ℋ ℤ) (p : ℋ Port) (hp : Cv p q) :
    G.Sym ⊤ (fun v : Port => s.shade n v f) p 1 (exp (-η*(n*s.L)))

theorem Deck.fading (hd : s.Deck D) (hl : s.Lobby R) :
    ∃ η > 0, s.Fading D R η := by
  obtain ⟨δ, hδ, hm⟩ := hd.good.memory.decay
  obtain ⟨ε, he, ha⟩ := hd.audible hl
  let η := min δ ε
  have hp := lt_min hδ he
  have hd' := min_le_left δ ε
  have he' : η ≤ ε := min_le_right ..
  refine ⟨η, hp, ?_⟩
  have hw (G) : Envelope G ε univ (frostWeight η 0) := frostWeight.envelope he' _
  have hb (G : Gauge) (n : ℋ ℤ) (T : ℝ) :
      G.Dom (frostWeight η 0 (T+n*s.L)) (exp (-η*(n*s.L))) := by
    apply frostWeight.exp_compare (-η*T)
    evt []
    rw [sub_zero, mul_add]
  constructor
  · intro G f hf a b hs q hq n p hy
    obtain ⟨T, ht⟩ := exists_gt q.time
    apply ((ha.low (hw G) (hm hp hd' hf a b hs).toKept q hq.inlet n T ht
      (.all trivial) p hy).2.trans (hb G n T)).congr
    evt [hf.ret, hy hq.near] with hf hq
    exact (hq.echo n).colder hf
  · intro G f hf a b hs hs' q hq n p hy
    obtain ⟨T, ht⟩ := exists_gt q.time
    refine ((ha.high (hw G) (hm hp hd' hf a b hs) hs' q hq.inlet n T ht
      (.all trivial) p hy).mono (hb G n T)).congr ?_
    evt [hf.ret, hy hq.near] with hf hq
    exact hq.near.mono fun _ h => ((h.echo n).colder hf).symm

end

/-! ## Acceleration tests and global chart facts -/

open ER Kernel Weak Aug Veil Set Filter
open scoped Topology ContDiff

variable {c : Source.Config} {s : Station c}

/-- Lab acceleration corresponding to an aligned acceleration, by tensorial
pullback along the fixed lab-to-aligned map. -/
def labForce (s : Station c) (f : TenF) : TenF :=
  pullTen s.orbit.psi f

variable {f g : TenF} {x : Pt}

theorem pull_eval {φ : VecF} (h : f (φ x) = g (φ x)) :
    pullTen φ f x = pullTen φ g x := pullTen_congr .rfl h

theorem pull_zero {φ : VecF} (h : f (φ x) = 0) : pullTen φ f x = 0 :=
  (pull_eval (g := 0) h).trans (by rw [pullTen_zero]; rfl)

theorem lab_during {I} (hf : During I f) : During I (s.labForce f) :=
  fun _ hx => pull_zero (hf _ (by rwa [Play.psi_time]))

namespace Good

variable [c.Ready] (hs : s.Good)
include hs

theorem chart_full : s.orbit.Charts ⊤ := by
  obtain ⟨_, hd, -⟩ := hs.exists_deck
  exact hd.charts

theorem pull_lab (f) : pullTen s.orbit.phi (s.labForce f) = f :=
  hs.chart_full.pull_phi_psi le_top f

theorem lab_pull (f) : s.labForce (pullTen s.orbit.phi f) = f :=
  hs.chart_full.pull_psi_phi le_top f

theorem lab_echo (n : ℤ) (f) :
    s.labForce (shift (n*s.L) f) = shift (n*s.L) (s.labForce f) :=
  (shift_pullTen (hs.chart_full.psi_shift n) f).symm

theorem lab_test {A} (hf : Test A f) :
    Test (s.orbit.phi '' A) (s.labForce f) := by
  have hc := hs.chart_full
  refine Test.of_supp (contDiff_iff_contDiffAt.mpr fun x =>
    cAt_pullTen ((hc.psi_reg _).lower le_top) hf.smooth.contDiffAt)
    (hf.compact.image hc.homeo.continuous) (image_mono hf.supp)
    (fun x hx => ⟨_, subset_closure (mt pull_zero hx), hc.phi_psi x⟩)

omit hs [c.Ready] in
theorem lab_times {A} (hA : IsCompact A) :
    ∃ a b, ∀ g, Test A g → During (Icc a b) (s.labForce g) := by
  have hi := hA.image (continuous_apply 0)
  obtain ⟨a, ha⟩ := hi.bddBelow
  obtain ⟨b, hb⟩ := hi.bddAbove
  refine ⟨a, b, fun g hg => lab_during fun x ht => not_not.mp fun h => ?_⟩
  exact ht ⟨ha ⟨x, hg.mem h, rfl⟩, hb ⟨x, hg.mem h, rfl⟩⟩

omit hs [c.Ready] in
theorem lab_short {A} (hf : Test A f) : ∃ a b, During (Icc a b) (s.labForce f) :=
  let ⟨a, b, h⟩ := lab_times (s := s) hf.compact
  ⟨a, b, h f { hf with supp := Set.Subset.rfl }⟩

theorem lab_transient {A} (hf : Test A f) : Transient c (s.labForce f) := by
  obtain ⟨_, _, h⟩ := lab_short (s := s) hf
  obtain ⟨_, hb⟩ := (hs.lab_test hf).cBd (c.r + 1000)
  exact .of_during hb h

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
