module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RankDialPlay
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

open scoped Names

open_stabilization_methods

/-!
# Setting up the rank test

* `Play`: combining clearance and symbolic probe rules we can play
  shots (dots) with specified scattering.
* `Match` data and reduction to winning every match (showing the cost
  functional is zero): we set up the Hb kit at enough depth and with
  extra privacy properties for choosing probes.
* Infrastructure for proving a win in stages: block decomposition of
  the cost, auxiliary tests, held values under privacy.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Code Filter Set
open SmoothBranching.Hb hiding Phase Cell Aperture
open SmoothBranching.Bichar hiding inputs shift
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.Rig.Probe.FastFinite

open Probe.OnCell

-- Limit excessive unfolding of chamber and of the kit implementation.

attribute [local irreducible] Cyl.back Readout.linkSpin MarkKit.scan MarkKit.detune
  Sample.eval MarkKit.source Frame.read

/-! ## Available tests -/

namespace Probe.OnCell
open SmoothBranching.Rig.Probe

variable {p n : ℕ} {m : Probe.Cell p n} {c : Ch} {Z : Set (V 4)} {z : V 4}

lemma plots {k} (hk : k + 3 ≤ n) : Plots k (chamber c) m :=
  fun _ hz => ⟨(joint c).contDiffAt.of_le (Nat.cast_le.mpr hk), sliced hz.sliced⟩

lemma held (hz : place c z ∈ Z) : z ∈ fixed (chamber c) m (away Z) := by
  intro w hw
  rw [fixedSet, mem_interior_iff_mem_nhds]
  filter_upwards [(contDiff_place c).continuous.continuousAt.eventually (mem_away.mp hw _ hz)]
    with y hy
  intro u
  unfold chamber back met
  rw [Cyc.val_add, Cyc.val_smul, Pi.add_apply, Pi.smul_apply, hy, Pi.zero_apply, smul_zero,
    add_zero]

lemma held_germ {w : Probe.Cell p n} (hw : w ∈ away Z) (u : ℝ) (hz : place c z ∈ Z) :
    chamber c (m + u • w) =ᶠ[𝓝 z] chamber c m :=
  fixed_germ _ _ (fixed_sub hw (held hz))

end Probe.OnCell

namespace Rank

open Branching.Rig.Probe SmoothBranching.Rig.Probe

variable {p n : ℕ} {m : Probe.Cell p n}

section

/-- A scatter test realized on some arc, with spin slot at positive order. -/
def Hit (D : Dot m) (Z : Set (V 4)) (c : Ch) (s : ℝ) (e : Phase) (q t : ℝ)
    (k : ℕ) (C : ℝ) (r : V 3) (σ : ℝ) : Prop :=
  ∃ a b, Strike (chamber c) m D (away Z) s e q a t b k
      (powerBeat k C r (ray (chamber c m) s e t)) ∧
    ∃ i, (∀ u ∈ uIcc a b, (ray (chamber c m) s e u).2 i ≠ 0) ∧
      (0 < k → D.Has (fun u =>
        Spin.turnAngle i (chamber c u) a (ray (chamber c m) s e a) b) σ)

/-- Availability of probes for the flight at interior times in an interval.
We add goals (such as protection) on the dot and its footprint. -/
def Play (c : Ch) (s : ℝ) (e : Phase) (q : ℝ)
    (goal : Dot m → Set (V 4) → Prop) : Prop :=
  ∃ lo hi, lo < hi ∧ Ioo lo hi ⊆ uIcc s q ∧
    ∀ t ∈ Ioo lo hi, ∀ k, k + 8 ≤ n → ∀ C r σ, (1 < k → σ = 0) →
      ∃ D Z, goal D Z ∧ Hit D Z c s e q t k C r σ

variable {s q t : ℝ}

private lemma arc {S : Set ℝ} (h : S ∈ 𝓝 t) (hs : S ⊆ uIcc s q) :
    ∃ a b, t ∈ uIoo a b ∧ uIcc a b ⊆ S ∧
      (∀ u ∈ uIcc s a, u ∉ uIoo a b) ∧ (∀ u ∈ uIcc b q, u ∉ uIoo a b) := by
  obtain ⟨l, r, ht, hn, sub⟩ := exists_Icc_mem_subset_of_mem_nhds h
  have hlr := ht.1.trans ht.2
  have ht' : t ∈ Ioo l r := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hn
  have hl := hs (sub (left_mem_Icc.mpr hlr))
  have hr := hs (sub (right_mem_Icc.mpr hlr))
  rcases le_total s q with hsq|hsq
  · rw [uIcc_of_le hsq] at hl hr
    refine ⟨l,r,?_⟩
    rw [uIoo_of_le hlr, uIcc_of_le hlr, uIcc_of_le hl.1, uIcc_of_le hr.2]
    exact ⟨ht', sub, fun _ hu hv => hu.2.not_gt hv.1, fun _ hu hv => hu.1.not_gt hv.2⟩
  · rw [uIcc_of_ge hsq] at hl hr
    refine ⟨r,l,?_⟩
    rw [uIoo_of_ge hlr, uIcc_of_ge hlr, uIcc_of_ge hr.2, uIcc_of_ge hl.1]
    exact ⟨ht', sub, fun _ hu hv => hu.1.not_gt hv.2, fun _ hu hv => hu.2.not_gt hv.1⟩

theorem Band.play {c x protect} {α ν : ℝ} {F : Probe.Cell p n → ℝ}
    (h : Band α p m.val ν c (uIcc s q) x protect)
    (rules : Rules α ν m F)
    {e} (l : Lives (chamber c m) s e q)
    (he : ∀ u ∈ uIcc s q, x u = tx u (ray (chamber c m) s e u).1) :
    Play (m := m) c s e q (fun D Z => D.Has F 0 ∧ protect Z) := by
  obtain ⟨lo, hi, hlt, hsub, h⟩ := h
  refine ⟨lo, hi, hlt, hsub, fun t ht k hk C r σ hσ => ?_⟩
  have lt := l.sub (hsub ht)
  let f := ray (chamber c m) s e
  obtain ⟨i, hi⟩ : ∃ i, (f t).2 i ≠ 0 := by
    by_contra! h'
    exact lt.finish.2 (funext h')
  obtain ⟨a,b,ht',hab,ha,hb⟩ := arc
    (inter_mem (isOpen_Ioo.mem_nhds ht)
      ((continuousAt_pi.mp lt.deriv.continuousAt.snd i).eventually (eventually_ne_nhds hi)))
    (inter_subset_left.trans hsub)
  have sub := hab.trans inter_subset_left
  obtain ⟨Z,hap,hz,hp⟩ := h a t b ht' sub
  have hfull := sub.trans hsub
  have ua := hfull left_mem_uIcc
  have ub := hfull right_mem_uIcc
  have la := l.sub ua
  have lb := l.sub ub
  have he' (u) (hu : u ∈ uIcc a b) : ray (back c m.val) t (f t) u = f u :=
    lt.comp (l.sub (hfull hu))
  have htr : Probe.trace c m.val a t b (f t) = (place c ∘ x) '' uIcc a b := by
    refine image_congr fun u hu => ?_
    rw [Function.comp_apply, he u (hfull hu), he' u hu]
  rw [he t (hsub ht), ← htr] at hap
  obtain ⟨D,hD,h0,hjet,hspin⟩ := rules.scatter hap ht'
    (lt.changeStart la) (lt.changeStart lb)
    (k := i) (fun u hu => by rw [he' u hu]; exact (hab hu).2) hk r C σ hσ
  refine ⟨D, Z, ⟨h0,hp⟩, a, b, ⟨plots (by omega), hD, ?_, hjet⟩, i, fun _ hu => (hab hu).2, ?_⟩
  · refine ⟨⟨la, ?_⟩, lt, lb, lb.changeStart l, ?_⟩
    · intro u hu
      have us := uIcc_subset_uIcc left_mem_uIcc ua hu
      rw [← he u us]
      exact held (hz u us (ha u hu))
    · intro u hu
      have us := uIcc_subset_uIcc ub right_mem_uIcc hu
      rw [lb.comp (l.sub us), ← he u us]
      exact held (hz u us (hb u hu))
  · rw [← lt.comp la]
    exact hspin

variable {c : Ch} {e : Phase} {goal : Dot m → Set (V 4) → Prop}
    {k : ℕ} {C σ : ℝ} {D : Dot m} {Z : Set (V 4)} {r : V 3}

lemma Hit.support (h : Hit D Z c s e q t k C r σ) : D.In (away Z) := by
  obtain ⟨_, _, hs, _⟩ := h
  exact hs.support

lemma Play.some (h : Play c s e q goal)
    (hk : k + 8 ≤ n) (C : ℝ) (r : ℝ → V 3) (σ : ℝ) (hσ : 1 < k → σ = 0) :
    ∃ t D Z, goal D Z ∧ Hit D Z c s e q t k C (r t) σ := by
  obtain ⟨_,_,hlt,_,hr⟩ := h
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hlt
  exact ⟨t, hr t ht k hk C _ σ hσ⟩

lemma Play.value (h : Play c s e q goal) (hn : 8 ≤ n) :
    ∃ D Z v, goal D Z ∧ D.In (away Z) ∧ D.Has (fun u => ray (chamber c u) s e q) v ∧
      taut (ray (chamber c m) s e q) v = 1 := by
  obtain ⟨_, _, _, hg, _, _, hs, _⟩ := h.some (k := 0) hn 1 (fun _ => 0) 0 (fun _ => rfl)
  obtain ⟨_, hv, h1⟩ := hs.value
  exact ⟨_, _, _, hg, hs.support, hv, by simpa [powerBeat] using h1⟩

end

/-! ## Choosing the kit -/

def armPath (j : Job) (q : Hb.Program) (x : Socket) (k : ℕ) : Set ℝ :=
  uIcc (signed x.side (k * j.P)) (q.time x.cord)

/-- Other marks protected for the arm test. -/
def Guard (j : Job) (g : Fabric) (q : Hb.Program) (shield : Set (V 4) → Prop) (tube : Node → Set (V 4))
    (x : Socket) (Z : Set (V 4)) : Prop :=
  (∀ y ∈ j.c.sockets, y ≠ x → ∀ t ∈ q.half y, ofI (q.point (gi g) y.cord t) ∈ Z) ∧
  (∀ n ∈ j.c.nodes, ∀ z ∈ tube n, ofI z ∈ Z) ∧
  (∀ a ∈ j.c.emitters, ofI (logicEvent q.knob a) ∈ Z) ∧
  (∀ t ∈ Icc 0 j.P, ofI (Frame.point (gi g) q.source t) ∈ Z) ∧
  shield Z

/-- Seams deep enough to test before reaching them. -/
def Deep (α : ℝ) (p : ℕ) (g : Fabric) (ν : ℝ) (j : Job) (q : Hb.Program) (shield : Set (V 4) → Prop)
    (tube : Node → Set (V 4)) (k : ℕ) : Prop :=
  ∀ x ∈ j.c.sockets,
    armPath j q x k ⊆ q.half x ∧
    Band α p g ν .i (armPath j q x k) (q.point (gi g) x.cord) (Guard j g q shield tube x)

lemma ClearWith.deep {α g ν j q shield tube}
    (h : ClearWith α p g ν j q shield tube) (hP : 0 < j.P) :
    ∀ᶠ k in atTop, Deep α p g ν j q shield tube k := by
  have ht : Tendsto (fun k : ℕ => k * j.P) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const' hP
  unfold Deep
  refine (eventually_all_finset _).mpr fun x hx => ?_
  obtain ⟨r,s,hrs,hsub,hband⟩ := h.arm x hx
  have hu : ∀ᶠ k in atTop, Ioo r s ⊆ armPath j q x k ∧ armPath j q x k ⊆ q.half x := by
    unfold armPath Program.half
    unfold Program.half at hsub
    cases hc : x.side with
    | stable =>
      rw [hc] at hsub
      filter_upwards [ht.eventually (eventually_ge_atTop s),
        ht.eventually (eventually_ge_atTop (q.time x.cord))] with k h₁ h₂
      rw [signed, uIcc_of_ge h₂]
      exact ⟨fun _ hy => ⟨sub_nonneg.mp (hsub hy), hy.2.le.trans h₁⟩,
        fun _ hy => sub_nonneg.mpr hy.1⟩
    | unstable =>
      rw [hc] at hsub
      filter_upwards [ht.eventually (eventually_ge_atTop (-r)),
        ht.eventually (eventually_ge_atTop (-q.time x.cord))] with k h₁ h₂
      rw [signed, uIcc_of_le (neg_le.mp h₂)]
      exact ⟨fun _ hy => ⟨(neg_le.mp h₁).trans hy.1.le,
        sub_nonpos.mp (neg_nonneg.mp (hsub hy))⟩,
        fun _ hy => neg_nonneg.mpr (sub_nonpos.mpr hy.2)⟩
  filter_upwards [hu] with k hk
  refine ⟨hk.2, r, s, hrs, hk.1, fun a t b ht' hs => ?_⟩
  obtain ⟨Z, hZ, ha, hp⟩ := hband a t b ht' hs
  exact ⟨Z, hZ, fun u hu => ha u (hk.2 hu), hp⟩

set_option genSizeOf false
set_option genInjectivity false

/-- Data for a joint rank test. The main claim will be that in every
such test, `cost` (the output covector) vanishes. -/
structure Match where
  p : ℕ
  n : ℕ
  g : Probe.Cell p n
  j : Job
  d : Dials
  x : Dials.X j
  a : Dials.A j
  R : Type
  [nac : NormedAddCommGroup R]
  [spc : NormedSpace ℝ R]
  [fin : FiniteDimensional ℝ R]
  obs : Fabric → R
  cost : Dials.Y j R →L[ℝ] ℝ
  α : ℝ
  ν : ℝ

  period : j.P = shift p
  budget : j.loss + 10 ≤ n
  aux : fderiv ℝ (fun b => cost (d.eval j obs g.val x b)) a = 0
  rules : Rules α ν g (fun u => cost (d.eval j obs u.val x a))
  probe : CanProbe α p n (fun u => cost (d.eval j obs u.val x a)) g.val

  q : Hb.Program
  shield : Set (V 4) → Prop
  U : Set (V 4)
  works : d.kit.Works j 5
  mount : d.Mounted j U g.val x a q
  slicedI : ∀ y ∈ interior U, Sliced (gi g.val y)
  extra : Extra α p n g.val obs shield

  tube : Node → Set (V 4)
  clear : ClearWith α p g.val ν j q shield tube
  seed : d.kit.seed = q.source
  keep : ∀ i ∈ j.c.nodes, (d.kit.setting i).keep ⊆ tube i
  deep : Deep α p g.val ν j q shield tube d.kit.depth

attribute [instance] Match.nac Match.spc Match.fin

lemma joint [MarkAPI] {α ν}
    (win : ∀ w : Match, w.cost = 0)
    (rules : ∀ {F}, CanProbe α p n F m.val → Rules α ν m F)
    {j : Job} (hP : j.P = shift p) (budget : j.loss + 10 ≤ n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {obs : Fabric → E} {shield}
    (ho : Extra α p n m.val obs shield)
    {U} {q} (hq : IsMarked j (gi m.val) q)
    (hr : protectedRays j.c (gi m.val) q ⊆ interior U)
    (hi : ∀ y ∈ interior U, Sliced (gi m.val y))
    (hc : Clearance α p m.val ν j q shield)
    (k : ℕ) :
    ∃ d : Dials, ∃ x a, d.kit.Works j k ∧
      d.Mounted j U m.val x a q ∧ Active α p n (d.eval j obs) m.val x a := by
  obtain ⟨tube, ht⟩ := hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.deep hq.job.1)
  let app : Hb.Aperture := { Hb.Aperture.simple U with keep := tube, minDepth := N }
  have ha : app.Open j (gi m.val) q := { Hb.Aperture.open_simple hr with keep := ht.around }
  have hreg : MarkReg j.loss j.c (gi m.val) q :=
    fun _ _ => ((smooth .i m).of_le (Nat.cast_le.mpr (by omega))).contDiffAt
  obtain ⟨kit, z, hk⟩ := MarkAPI.build hq hreg ha (max k 5)
  obtain ⟨axes, x, a, hmount⟩ := Dials.mount hk.works hk.mounted
  let d : Dials := ⟨kit, axes⟩
  have works : d.kit.Works j 5 := hk.works.of_le (le_max_right ..)
  refine ⟨d, x, a, hk.works.of_le (le_max_left ..), hmount, ?_, fun f aux hf => ?_⟩
  · rw [Cyc.lift_val]
    exact Dials.cd_eval works hmount (by omega) hP hi (by decide)
      (Cyc.lift_val m ▸ ho.cd)
  exact win
    ⟨p, n, m, j, d, x, a, E, obs, f, α, ν, hP, budget,
     aux, rules hf, hf,
     q, shield, U, works, hmount, hi, ho, tube, ht, hk.seed, hk.keep, hN _ hk.depth⟩

/-! ## Running a match -/

namespace Match
open SmoothBranching.Extensions

variable (w : Match)

abbrev M := Probe.Cell w.p w.n
abbrev k := w.d.kit
abbrev z := Dials.inputs w.j w.x w.a

abbrev G (u : w.M) := chamber .i u

abbrev s (u : w.M) := w.k.sample w.j (w.G u) w.z 0

theorem job : w.j.Good := w.works.job

lemma P : 0 < w.j.P := w.job.1

lemma levels : w.j.depth + 160 ≤ w.n := by
  have := w.budget
  have := w.j.loss_bound
  omega

lemma plots (c : Ch) : Plots (w.j.depth + 5) (chamber c) w.g :=
  Probe.OnCell.plots (by have := w.levels; omega)

section

variable [MarkAPI]

lemma marks : IsMarked w.j (w.G w.g) w.q :=
  MarkAPI.mounted w.works w.mount.kit

lemma run :
    MarkKit.Execution w.k w.j 5 w.U (⊥ : Filter Unit) (fun _ => w.G) w.G
      (fun _ _ => w.z) (fun _ => w.z) (fun _ => 0) 0 w.g :=
  Dials.exec w.works w.mount (by have := w.budget; omega) w.period w.slicedI

lemma sample :
    TendsSampleAt w.j (5 + w.j.depth) (⊥ : Filter Unit) (fun _ => w.s) w.s w.g :=
  w.run.sample_more (fun _ _ => contDiffAt_const.tendsCAt)

lemma regular : (w.s w.g).Regular w.j :=
  w.run.regular.self_of_nhds

end

lemma rows : (w.s w.g).ZeroRows w.j 0 :=
  w.mount.kit.calibrated.rows

lemma tendsMetric {ι : Type} {l : Filter ι} {f : ι → w.M} (hf : Tendsto f l (𝓝 w.g)) :
    TendsMetric w.j w.j.loss (interior w.U) l (w.G ∘ f) (w.G w.g) :=
  (Probe.OnCell.tendsMetric (by have := w.levels; omega) w.slicedI hf w.period).of_le
    (by have := w.budget; omega)

-- Split the scalar cost into five pieces.

def sideL : w.R →ₗ[ℝ] ℝ :=
  w.cost.toLinearMap.comp (.prod .id 0)

def bridgeL : (w.j.c.nodes → ℝ) →ₗ[ℝ] ℝ :=
  w.cost.toLinearMap.comp (.prod 0 (.prod .id 0))

def rowL : (w.j.rows → ℝ) →ₗ[ℝ] ℝ :=
  w.cost.toLinearMap.comp (.prod 0 (.prod 0 (.prod .id 0)))

def redL : Frame.Rates →ₗ[ℝ] ℝ :=
  w.cost.toLinearMap.comp (.prod 0 (.prod 0 (.prod 0 (.pi (fun _ => .prod .id 0)))))

def spinL : (w.j.c.links → ℝ) →ₗ[ℝ] ℝ :=
  w.cost.toLinearMap.comp (.prod 0 (.prod 0 (.prod 0 (.pi (fun _ => .prod 0 .id)))))

lemma split (p b y r s) :
    w.cost (p,b,y,fun _ => (r,s)) = w.sideL p + w.bridgeL b + w.rowL y + w.redL r + w.spinL s := by
  have h : (p,b,y,fun _ => (r,s)) = (p,0) + (0,b,0) + (0,0,y,0) +
      (0,0,0,fun _ : Dials.Top w.j => (r,0)) + (0,0,0,fun _ => (0,s)) := by
    ext <;> simp
  rw [h]
  simp only [map_add]
  rfl

lemma red_base (h : w.j.tier ≠ .top) : w.redL = 0 := by
  refine LinearMap.ext fun r => ?_
  change w.cost (0,0,0,fun _ => (r,0)) = 0
  rw [show (fun _ => (r,0)) = (0 : Dials.Extra w.j) from
    funext fun i => False.elim (h i.property)]
  exact map_zero w.cost

lemma spin_base (h : w.j.tier ≠ .top) : w.spinL = 0 := by
  refine LinearMap.ext fun r => ?_
  change w.cost (0,0,0,fun _ => (0,r)) = 0
  rw [show (fun _ => (0,r)) = (0 : Dials.Extra w.j) from
    funext fun i => False.elim (h i.property)]
  exact map_zero w.cost

variable (D : Dot w.g)

/-- The dot ignores the cost. -/
def Balanced : Prop :=
  D.Has (fun u => w.cost (w.d.eval w.j w.obs u.val w.x w.a)) 0

-- Blocks of the effect of a dot. Include red and spin even when their costs are zero.

def side : w.R := D.on fun u => w.obs u.val

def bridge (i : w.j.c.nodes) : ℝ :=
  D.on fun u => w.k.detune w.j (w.G u) i

def row (r : w.j.rows) : ℝ :=
  D.on fun u => w.k.eval w.j (w.G u) w.z 0 0 r

def red : Frame.Rates :=
  D.on fun u => w.k.red w.j (w.G u)

def spin (i : w.j.c.links) : ℝ :=
  D.on fun u => (w.d.angle w.j u.val w.x w.a i).im

lemma cd_obs : ContDiffAt ℝ 2 (fun u => w.obs u.val) w.g := Cyc.lift_val w.g ▸ w.extra.cd

lemma hasSide : D.Has (fun u => w.obs u.val) (w.side D) := D.has w.cd_obs

section

variable [MarkAPI]

lemma hasBridge (i : w.j.c.nodes) :
    D.Has (fun u => w.k.detune w.j (w.G u) i) (w.bridge D i) :=
  D.has ((w.run.detunePlot.detune _ i.property).contDiffAt.of_le (by
    exact_mod_cast (show 2 ≤ 5 + w.j.depth + 20 by omega)))

lemma hasRow (r : w.j.rows) :
    D.Has (fun u => w.k.eval w.j (w.G u) w.z 0 0 r) (w.row D r) :=
  D.has ((w.run.eval (v := fun _ _ => 0) (v₀ := fun _ => 0)
    (fun _ _ => contDiffAt_const.tendsCAt) r.property).contDiffAt.of_le (by decide))

lemma hasRed :
    D.Has (fun u => w.k.red w.j (w.G u)) (w.red D) :=
  D.has (w.run.red.contDiffAt.of_le (by decide))

lemma hasSpin (i : w.j.c.links) :
    D.Has (fun u => (w.d.angle w.j u.val w.x w.a i).im) (w.spin D i) :=
  D.has (Complex.imCLM.contDiff.contDiffAt.fun_comp _
    (((w.run.linkSpin _ i.property).contDiffAt.of_le (by decide)).mul contDiffAt_const))

lemma cd_eval : ContDiffAt ℝ 2 (fun z => w.d.eval w.j w.obs z.1.val z.2.1 z.2.2) (w.g,w.x,w.a) :=
  Dials.cd_eval w.works w.mount (by have := w.budget; omega) w.period w.slicedI (by decide)
    w.cd_obs

lemma balance (h : w.Balanced D) :
    w.sideL (w.side D) + w.bridgeL (w.bridge D) + w.rowL (w.row D)
      + w.redL (w.red D) + w.spinL (w.spin D) = 0 := by
  rw [← w.split]
  obtain ⟨y,hy⟩ : ∃ y, D.Has (fun u => w.d.eval w.j w.obs u.val w.x w.a) y :=
    ⟨_, D.has (w.cd_eval.fun_comp (f := fun u => (u,w.x,w.a)) w.g
      (contDiffAt_id.prodMk contDiffAt_const))⟩
  have h' : y = (w.side D, w.bridge D, w.row D, fun _ => (w.red D, w.spin D)) := by
    refine Prod.ext (hy.fst.unique (w.hasSide D)) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (funext fun t => ?_)))
    · exact (hy.snd.fst.clm (.proj i)).unique (w.hasBridge D i)
    · exact (hy.snd.snd.fst.clm (.proj i)).unique (w.hasRow D i)
    · have h'' := hy.snd.snd.snd.clm (.proj t)
      exact Prod.ext (h''.fst.unique (w.hasRed D))
        (funext fun i => (h''.snd.clm (.proj i)).unique (w.hasSpin D i))
  rw [← h']
  exact (hy.clm w.cost).unique h

end

lemma held_side {Z} (hZ : D.In (away Z))
    (hp : w.shield Z) : w.side D = 0 := w.extra.held rfl hp hZ

/-- Last grade: only side remains. -/
theorem finish
    (hb : w.bridgeL = 0) (hy : w.rowL = 0) (hr : w.redL = 0) (hs : w.spinL = 0) :
    w.cost = 0 := by
  suffices hp : ∀ z, w.cost z = w.sideL z.1 by
    have h : w.sideL.toContinuousLinearMap = 0 := w.extra.test _ (by
      convert w.probe using 1
      funext u
      symm; exact hp _)
    exact ContinuousLinearMap.ext fun z => (hp z).trans (DFunLike.congr_fun h z.1)
  rintro ⟨p,b',y,f⟩
  obtain ⟨r,s,rfl⟩ : ∃ r s, f = fun _ => (r,s) := by
    by_cases ht : w.j.tier = .top
    · refine ⟨(f ⟨(),ht⟩).1, (f ⟨(),ht⟩).2, funext ?_⟩
      rintro ⟨⟨⟩, -⟩
      rfl
    · exact ⟨0, 0, funext fun t => False.elim (ht t.property)⟩
  rw [w.split, hb, hy, hr, hs]
  simp

/-- The cost doesn't notice gauge-polynomial knobs, to first order.
Here we test against just the rows of a modified sample. -/
lemma aux_row [MarkAPI]
    (dz : Knob → ℝ) (hd : ∀ i, dz i ≠ 0 → i ∈ w.j.knobs ∧ i.localChart) :
    HasDerivAt (fun t => w.rowL fun r =>
      ({ w.s w.g with z := w.z + t • dz } : Sample).eval w.j.d 0 r) 0 (0 : ℝ) := by
  let da : Dials.A w.j := fun i => dz i
  let f b := w.d.eval w.j w.obs w.g.val w.x b
  let b (t : ℝ) := w.a + t • da
  have hb : HasDerivAt b da 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const da).const_add w.a
  have hf : ContDiffAt ℝ 2 f w.a :=
    w.cd_eval.fun_comp (f := fun a => (w.g,w.x,a)) w.a
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have h0 : HasFDerivAt (fun a => w.cost (f a)) (0 : Dials.A w.j →L[ℝ] ℝ) (b 0) := by
    rw [show b 0 = w.a by simp [b], ← w.aux]
    exact ((w.cost.contDiff.contDiffAt.fun_comp w.a hf).differentiableAt (by decide)).hasFDerivAt
  have ht : HasDerivAt (fun t => w.cost (f (b t)) - w.cost (f w.a)) 0 (0 : ℝ) :=
    (h0.comp_hasDerivAt 0 hb).sub_const _
  refine ht.congr_of_eventuallyEq (.of_forall fun t => ?_)
  have hz : Dials.inputs w.j w.x (b t) = w.z + t • dz := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply]
    by_cases hi : i ∈ w.j.knobs
    · unfold z; rw [Dials.inputs_knob _ _ _ hi, Dials.inputs_knob _ _ _ hi]; rfl
    rw [show dz i = 0 from not_not.mp (fun h => hi (hd _ h).1), smul_zero, add_zero]
    simp [z, Dials.inputs, hi]
  have he : ∀ i, ¬ i.localChart → w.z i = Dials.inputs w.j w.x (b t) i := by
    intro i hi
    rw [hz, Pi.add_apply, Pi.smul_apply,
      show dz i = 0 from not_not.mp (fun h => hi (hd _ h).2), smul_zero, add_zero]
  obtain ⟨_, hs, hl⟩ := MarkAPI.aux w.k w.j (w.G w.g) 0 he
  have hj : (fun r : w.j.rows =>
      w.k.eval w.j (gi w.g.val) (Dials.inputs w.j w.x (b t)) 0 0 r) =
      (fun r : w.j.rows => ({ w.s w.g with z := w.z + t • dz } : Sample).eval w.j.d 0 r) := by
    rw [← hz]
    exact congrArg (fun s : Sample => fun r : w.j.rows => s.eval w.j.d 0 r) hs
  have hj0 : (fun r : w.j.rows =>
      w.k.eval w.j (gi w.g.val) (Dials.inputs w.j w.x w.a) 0 0 r) = 0 :=
    (w.mount.zero (obs := w.obs)).2
  dsimp only [f, Dials.eval, Dials.angle]
  rw [w.split, w.split, hj, hj0, hl]
  rw [map_zero, add_zero, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
    add_sub_cancel_left]

end Match
end Rank

/-! ## Privacy -/
namespace Probe
open SmoothBranching.Rig.Probe

variable {p n : ℕ} {m : Probe.Cell p n} {Z : Set (V 4)}

/-- Nearby metrics differing off the protected points only. -/
abbrev off (m : Probe.Cell p n) (Z : Set (V 4)) : Filter (Probe.Cell p n) :=
  𝓝[{u | u - m ∈ away Z}] m

lemma off_germ {u} (hu : u - m ∈ away Z) {c z} (hz : place c z ∈ Z) :
    chamber c u =ᶠ[𝓝 z] chamber c m := by
  simpa using held_germ (m := m) hu 1 hz

lemma offI {u} (hu : u - m ∈ away Z) {z} (hz : ofI z ∈ Z) :
    chamber .i u =ᶠ[𝓝 z] chamber .i m := off_germ hu hz

lemma off_mem : ∀ᶠ u in off m Z, u - m ∈ away Z :=
  self_mem_nhdsWithin

lemma off_le : off m Z ≤ 𝓝 m := nhdsWithin_le_nhds

lemma off_line {v : Probe.Cell p n} (hv : v ∈ away Z) :
    Tendsto (fun t : ℝ => m + t • v) (𝓝 0) (off m Z) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_line .., .of_forall fun t => by
    change m + t • v - m ∈ away Z
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hv⟩

variable {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {D : Dot m}

lemma Dot.Has.unique_off {F G : Probe.Cell p n → X} {v w}
    (h : D.Has F v) (h' : D.Has G w)
    (hs : D.In (away Z)) (he : F =ᶠ[off m Z] G) : v = w :=
  h.unique (h'.congr_line hs h.cd (fun _ hu => (off_line hu).eventually he))

lemma Dot.Has.zero_off {F : Probe.Cell p n → X} {v w}
    (h : D.Has F v)
    (hs : D.In (away Z)) (he : ∀ᶠ u in off m Z, F u = w) : v = 0 :=
  h.unique_off (Dot.Has.const w) hs he

lemma Dot.Jet.off {F G : Probe.Cell p n → X → Y} {k f x}
    (h : D.Jet k F f x)
    (hs : D.In (away Z)) (hg : Joint (k + 2) G m x)
    (he : ∀ᶠ u in Probe.off m Z, G u =ᶠ[𝓝 x] F u) :
    D.Jet k G f x :=
  h.congr_line hs hg (fun _ hu => (off_line hu).eventually he)

end Probe

namespace Rank.Match

open Branching.Rig.Probe SmoothBranching.Rig.Probe

variable (w : Match) {Z : Set (V 4)}

abbrev cell (i : Node) (u : w.M) : Hb.Cell :=
  (w.k.setting i).cell (w.G u)

lemma rate_formula (i : Node) (u : w.M) :
    w.k.eval w.j (w.G u) w.z 0 0 (.rate i) =
      (w.cell i u).chart.exponent / w.j.P - w.j.d.rate i := by
  unfold MarkKit.eval
  rw [Sample.eval]
  unfold MarkKit.sample MarkKit.scan
  rfl

lemma cell_off {i : Node} (hi : i ∈ w.j.c.nodes)
    (hz : ∀ z ∈ w.tube i, ofI z ∈ Z) {u} (hu : u - w.g ∈ away Z) :
    w.cell i u = w.cell i w.g :=
  ((w.works.setting i hi).localized (w.mount.kit.accepts.bridges.pass i hi)
    (fun z hz' => (offI hu (hz z (w.keep i hi hz'))).symm)).2.symm

variable [MarkAPI]

lemma detune_off {D : Dot w.g} (h : D.In (away Z)) (i : w.j.c.nodes)
    (hz : ∀ z ∈ w.tube i, ofI z ∈ Z) : w.bridge D i = 0 :=
  (w.hasBridge D i).zero_off (w := (w.cell i w.g).chart.d) h <|
    off_mem.mono fun u hu => by
      unfold MarkKit.detune
      exact congrArg (fun c => c.chart.d) (w.cell_off i.property hz hu)

lemma rate_off {D : Dot w.g} (h : D.In (away Z)) {i : Node} (hi : i ∈ w.j.c.nodes)
    (hr : Row.rate i ∈ w.j.rows) (hz : ∀ z ∈ w.tube i, ofI z ∈ Z) :
    w.row D ⟨_, hr⟩ = 0 :=
  (w.hasRow D ⟨_, hr⟩).zero_off
    (w := (w.cell i w.g).chart.exponent / w.j.P - w.j.d.rate i) h <|
    off_mem.mono fun u hu => (w.rate_formula i u).trans (by rw [w.cell_off hi hz hu])

lemma arm_private {x}
    (hg : Guard w.j w.g.val w.q w.shield w.tube x Z) :
    ∀ᶠ u in off w.g Z, w.k.Private w.j {x}ᶜ (w.G w.g) (w.G u) w.z := by
  refine MarkAPI.privacy w.works w.mount.kit
    (w.tendsMetric (tendsto_id'.mpr off_le)) ?_
  obtain ⟨hx, hb, hl, hr, _⟩ := hg
  filter_upwards [off_mem] with u hu
  exact {
    bridges i hi t ht := (offI hu (hb i hi _
      (interior_subset (w.clear.around i hi t ht)))).symm
    red t ht := (offI hu (hr t ht)).symm
    logic i hi := (offI hu (hl i hi)).symm
    socket y hy hne t ht := (offI hu (hx y hy hne t ht)).symm
  }

end Rank.Match

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
