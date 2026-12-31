module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteFoyerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteFoyerAdmit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksLadderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteSpinal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Braid.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Links
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.CycDensity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal

/-!
# The path

The two assemblies: preliminary path, final path via focusing lasers.

## Raising a preliminary road

The half-infinite path of input stations for PRS IV.A, with branch-offs
to one station at the quiet anchor and others admitting regular fillings.
We start with the ladder, a family of arcs in finite regularity, passing
from macroscopic to vacuum. We have geometry along each arc by uniform
transfer from auditions (on the respective compact macroscopic arc).
The challenge is then to make regularity increase indefinitely, despite
just one anchor station and one path.

We extricate the upgrade step entirely from the raw construction. Each
raw station has high-order vacuum approximants. What matters is their *path
component* at some still-high order. Nearby approximants of a station
can always be joined, by local retraction and stability of geometry.
Thus approximants at the two endpoints of each arc can always be joined
(provided close enough, at low order).

Compare PRS I.A.2, I.K, IV.E.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

section
namespace Foyer

open Set Filter
open Cyl Render PRS.Cone Cone.Center Vacuum
open scoped Topology unitInterval ContDiff

/-! ### Heights and geometry

* `k` arbitrarily high, the initial height. Covers all fixed losses and
  minimum requirements.
* `k + n` target height at stage `n`.
* `6k + n` input damping budget.
* `4k` input regularity at vacuum stations; `3k` regularity for proximity.
* `3k + n` regularity of high-order approximants.
-/

abbrev High (k : ℕ) := coreLevel + loss 1 + G.order + Dial.loss + 100 ≤ k

variable {k n p : ℕ} {g : Fabric} {main : Prop}

/-- Raw invariants on every arc. Course geometry needed only on the
main arcs. -/
structure Early (k n p : ℕ) (main : Prop) (g : Fabric) : Prop where
  station : VacGood (6 * k + n) (4 * k) p g
  base : ∀ b, Base (PRS.face b g)
  ward : Hardened g
  course : main → Course (k + n) p g

/-- After the upgrade. -/
structure Late (k n p : ℕ) (main : Prop) (g : Fabric) : Prop where
  clean : Clean (2 * k + n) p g
  ward : Hardened g
  course : main → Course (k + n) p g

/-- High-order approximant class. -/
structure Lift (k n p : ℕ) (g : Fabric) : Prop where
  echo : Echo p g
  vac : grav g = 0
  mem : (cdGauge (3 * k + n)).mem g

/-! ### The upgrade, local -/

/-- Retract near a raw station, asking proximity of the input through `m` and
input regularity through `r`. -/
theorem project [Station.API] {M m r : ℕ}
    (h : VacGood M m p g) (hm : coreLevel + loss 1 ≤ m) (h₁ : m ≤ r) (h₂ : r ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ P : Fabric → Fabric, ∀ x : Fabric,
      CdBall m (x - g) δ → Echo p x → IsCd r x →
      CdBall (m - loss 1) (P x - g) ε ∧
      VacGood M (r - loss 1) p (P x) ∧
      (grav x = 0 → P x = x) ∧
      Gauge.SmoothNear (cdGauge r) (cdGauge (r - loss 1)) 1 P x := by
  have v := cdGauge_valid (n := 4) (E := EAlg.Ten ℝ) m
  obtain ⟨e, he, P, hP⟩ := Station.API.retract h.pos hm (h₁.trans h₂)
    (v.compact_singleton h.mem) (by simpa)
  obtain ⟨-, pe, cont⟩ := hP m ⟨le_rfl, h₁.trans h₂⟩ h.echo h.cd
    ⟨g, rfl, by rw [sub_self]; exact v.zero_of_nonneg he.le⟩
  obtain ⟨d, hd, hd'⟩ := v.around_iff.mp (Gauge.tendsto_around_iff.mp (cont.around le_rfl) ε hε)
  rw [pe h.vac] at hd'
  exact ⟨_, lt_min hd he, P, fun x hx a b =>
    ⟨hd' x (hx.mono (min_le_left ..)), hP r ⟨h₁, h₂⟩ a b
      ⟨g, rfl, hx.mono (min_le_right ..)⟩⟩⟩

/-- Density (even at the height needed for the next arc). -/
theorem Early.lift [Station.API] (h : Early k n p main g) (hk : High k)
    {m : ℕ} (hm : m ≤ n + 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x, Lift k m p x ∧ CdBall (3 * k) (x - g) ε := by
  obtain ⟨δ, hd, P, hP⟩ := project h.station (by omega) (by omega) le_rfl hε
  let f := Cyc.of h.station.pos h.station.echo h.station.cd
  obtain ⟨x, hx, hx' : IsCd ∞ x.val⟩ := Metric.dense_iff.mp (Cyc.dense_smooth h.station.pos) f δ hd
  rw [Metric.mem_ball, dist_eq_norm] at hx
  obtain ⟨near, hs, -, -⟩ := hP x.val (by simpa [f] using (x - f).ball.mono hx.le) x.echo
    (hx'.of_le (WithTop.coe_le_coe.mpr le_top))
  exact ⟨P x.val,
    ⟨hs.echo, hs.vac, (cdGauge_drop (by omega)).mem hs.mem⟩,
    near.lower (by omega)⟩

section Upgrade

variable [FaceAPI] [Course.API] [Station.API] [EAlg.GeometryAPI]

theorem Early.stable (h : Early k n p main g) (hk : High k) :
    ∃ ε > 0, ∀ x : Fabric, CdBall 5 (x - g) ε →
      VacGood (2 * k + n) (2 * k + n) p x → Late k n p main x := by
  obtain ⟨a, pa, ha⟩ := FaceAPI.stable h.station.pos h.station.echo
    (h.station.cd.of_le (by simp)) h.base
  obtain ⟨b, pb, hb⟩ := h.ward.stable
  obtain ⟨c, pc, hc⟩ : ∃ c > 0, main → ∀ x : Fabric, cdGauge 5 (x - g) c →
      Echo p x → Course (k + n) p x := by
    by_cases hm : main
    · obtain ⟨c, pc, hc⟩ := (h.course hm).robust
      exact ⟨c, pc, fun _ => hc⟩
    · exact ⟨1, zero_lt_one, fun h => (hm h).elim⟩
  refine ⟨_, lt_min (lt_min pa pb) pc, fun x near hx => ?_⟩
  have near' := near.mono (min_le_left ..)
  have hbase := ha x (fun z _ => (near'.eval z).trans (min_le_left ..))
  exact ⟨.of_station (by omega) hx hbase,
    hb _ ((near'.mono (min_le_right ..)).lower (by decide)),
    fun hm => hc hm _ (near.mono (min_le_right ..)) hx.echo⟩

/-- Join nearby high approximants within the desired station set. -/
theorem Early.links (h : Early k n p main g) (hk : High k) :
    ∃ δ > 0, ∀ ⦃x y⦄, Lift k n p x → cdGauge (3 * k) (x - g) δ →
      Lift k n p y → cdGauge (3 * k) (y - g) δ →
      (cdGauge (k + n)).Links (Late k n p main) x y := by
  obtain ⟨ε, he, stable⟩ := h.stable hk
  obtain ⟨δ, hd, P, proj⟩ := project (r := 3 * k + n) (m := 3 * k)
    (h.station.mono le_rfl (by omega)) (by omega) (by omega) (by omega) he
  refine ⟨δ, hd, fun x y hx dx hy dy => ?_⟩
  let v := cdGauge_valid (n := 4) (E := EAlg.Ten ℝ) (3 * k + n)
  let seg (t : I) : v.Space :=
    (1 - (t : ℝ)) • (⟨x, hx.mem⟩ : v.Space) + (t : ℝ) • (⟨y, hy.mem⟩ : v.Space)
  have cs : Continuous seg :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have se (t : I) : (seg t).val = (1 - (t : ℝ)) • x + (t : ℝ) • y := rfl
  have near (t : I) : cdGauge (3 * k) ((seg t).val - g) δ := by
    have v' := cdGauge_valid (n := 4) (E := EAlg.Ten ℝ) (3 * k)
    have q := v'.add (v'.smul (1 - (t : ℝ)) dx) (v'.smul (t : ℝ) dy)
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1, ← add_mul,
      sub_add_cancel, one_mul, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul,
      sub_add_cancel, one_smul] at q
    exact q
  have echo (t : I) : Echo p (seg t).val := by
    intro z
    simp only [se, Pi.add_apply, Pi.smul_apply, hx.echo z, hy.echo z]
  have aux (t : I) := proj _ (near t) (echo t) (seg t).mem.choose_spec.isCd
  have ok (t : I) : Late k n p main (P (seg t).val) :=
    stable _ ((aux t).1.lower (by omega)) ((aux t).2.1.mono (by omega) (by omega))
  refine ⟨fun t => P (seg t).val, ?_, ?_, ok,
    fun t => ((ok t).clean.mono (by omega)).mem, fun t => ?_⟩
  · have h0 := (aux 0).2.2.1
    dsimp only
    rw [show (seg 0).val = x by simp [se]] at h0 ⊢
    exact h0 hx.vac
  · have h1 := (aux 1).2.2.1
    dsimp only
    rw [show (seg 1).val = y by simp [se]] at h1 ⊢
    exact h1 hy.vac
  · intro r hr
    exact ((aux t).2.2.2.tendsto le_rfl (v.tendsto_iff.mp (cs.tendsto t)) r hr).mono
      fun _ e => CdBall.lower e (by omega)

/-! ### Upgrade of the ladder -/

/-- Stage `n` spine arc goes from junction `n-1` (or anchor) to
junction `n`; also a stub arc on that junction. Each arc parametrized
by `I`. Main arcs are spine arcs after the first. -/
def Main (n : ℕ) (b : Bool) := n ≠ 0 ∧ b = false

structure Prospect (k : ℕ) (p : Schedule) (raw : Ladder Fabric) : Prop
    extends raw.Glue where
  early (n b t) : Early k n (p.ticks n) (Main n b) (raw.arm n b t)
  cont (n b t) : (cdGauge (4 * k)).Tendsto (raw.arm n b) (𝓝 t) (raw.arm n b t)
  anchor : G.Anchor (met raw.anchor)
  dock (n : ℕ) : Dock (6 * k + n) (4 * k) (raw.stub n 1)

variable {s : Schedule} {raw : Ladder Fabric}

theorem Prospect.arcs (h : Prospect k s raw) (hk : High k) (n : ℕ) (b : Bool) :
    ∃ δ > 0, ∀ ⦃x y⦄,
      Lift k n (s.ticks n) x → CdBall (3 * k) (x - raw.arm n b 0) δ →
      Lift k n (s.ticks n) y → CdBall (3 * k) (y - raw.arm n b 1) δ →
      (cdGauge (k + n)).Links (Late k n (s.ticks n) (Main n b)) x y :=
  Gauge.Links.of_local (cdGauge_valid (3 * k)) (cdGauge_valid _) (raw.arm n b)
    (fun t _ hr => (h.cont n b t _ hr).mono fun _ e => CdBall.lower e (by omega))
    (fun t => (h.early n b t).lift hk (Nat.le_succ n))
    (fun t => (h.early n b t).links hk) 0 1

variable [Dial.API]

/-- On the stubs, reach a filling. -/
theorem Prospect.branch (h : Prospect k s raw) (hk : High k) (n : ℕ) :
    ∃ δ > 0, ∀ x,
      Lift k n (s.ticks n) x → CdBall (3 * k) (x - raw.stub n 0) δ →
      ∃ y, RootPath (k + n) (s.ticks n) x y ∧ Dock (k + n) (k + n) y := by
  obtain ⟨δ, hd, arc⟩ := h.arcs hk n true
  have endpoint := h.early n true 1
  obtain ⟨ε, he, persist⟩ := Dial.API.persists (H := k + n) (by omega)
    (endpoint.station.mono (by omega) (by omega))
    ((h.dock n).mono (by omega) (by omega))
  obtain ⟨y, ly, ny⟩ := endpoint.lift hk (Nat.le_succ n) _ (lt_min hd he)
  refine ⟨δ, hd, fun x lx nx => ?_⟩
  have xy := arc lx nx ly (ny.mono (min_le_left ..))
  have dock := persist y _ (xy.right.clean.station.mono (by omega) (by omega))
    ((ny.mono (min_le_right ..)).lower (by omega))
  obtain ⟨f, f0, f1, ok, -, cont⟩ := xy
  exact ⟨y, ⟨f, f0, f1, fun t => (ok t).clean.mono (by omega), cont⟩, dock⟩

theorem Prospect.upgrade (h : Prospect k s raw) (hk : High k) :
    ∃ a : Road, a.Branched k raw.anchor := by
  choose r pr branch using h.branch hk
  choose d pd arc using fun n => h.arcs hk n false
  -- Lift each junction. It must be close enough for three arcs.
  choose j lift near using fun n => (h.early n false 1).lift hk le_rfl _
    (lt_min (pd n) (lt_min (pd (n + 1)) (pr n)))
  have left (n) : Lift k n (s.ticks n) (j n) :=
    { lift n with mem := (cdGauge_drop (by omega)).mem (lift n).mem }
  have right (n) : Lift k (n + 1) (s.ticks (n + 1)) (j n) :=
    { lift n with echo := (lift n).echo.of_dvd (s.dvd_succ n) }
  -- Approach to the first junction directly from the anchor.
  have anchor := h.early 0 false 0
  have lift₀ : Lift k 0 (s.ticks 0) raw.anchor :=
    ⟨anchor.station.echo, anchor.station.vac,
      (anchor.station.mono le_rfl (by omega)).mem⟩
  have pre : RootPath k (s.ticks 0) raw.anchor (j 0) := by
    have own : CdBall (3 * k) (raw.anchor - raw.anchor) (d 0) := by
      rw [sub_self]; exact (cdGauge_valid _).zero_of_nonneg (pd 0).le
    obtain ⟨f, f0, f1, ok, -, cont⟩ :=
      arc 0 lift₀ own (left 0) ((near 0).mono (min_le_left ..))
    exact ⟨f, f0, f1, fun t => (ok t).clean.mono (by omega), cont⟩
  -- Upgraded road: from junction n to junction n + 1.
  have near_right (n) : CdBall (3 * k) (j n - raw.spine (n + 1) 0) (d (n + 1)) := by
    rw [← h.step n]
    exact ((near n).mono (min_le_right ..)).mono (min_le_left ..)
  choose path p0 p1 ok _ cont using fun n =>
    arc (n + 1) (right n) (near_right n) (left (n + 1)) ((near (n + 1)).mono (min_le_left ..))
  let a : Road :=
    ⟨⟨fun n => s.ticks (n + 1), fun _ => s.two _, fun _ => s.dvd_succ _⟩, path⟩
  have clean (n t) : Clean (k + n) (a.pitch n) (a.raw n t) :=
    (ok n t).clean.mono (by omega)
  exact ⟨a, {
    join := fun n => (p1 n).trans (p0 _).symm
    mem := fun n t => (clean n t).mem
    cont := fun n t _ h => (cont n t _ h).mono fun _ e => CdBall.lower e (by omega)
    course := fun n t =>
      ((ok n t).course ⟨Nat.succ_ne_zero _, rfl⟩).mono (by omega) (s.pos _) (dvd_refl _)
    clean := clean
    ward := fun n t => (ok n t).ward
    anchor := h.anchor
    wardDeck := anchor.ward
    pre := by change ∃ p, RootPath k p _ (path 0 0); rw [p0]; exact ⟨_, pre⟩
    dock := fun n => by
      rw [show a.raw n 0 = j n from p0 n]
      refine ⟨_, branch n _ (left n) ?_⟩
      rw [← h.seam n]
      exact ((near n).mono (min_le_right ..)).mono (min_le_right ..)
  }⟩

end Upgrade

/-! ### Getting the raw ladder -/

open DeckStat

theorem Early.anchor [Station.API] [EAlg.GeometryAPI]
    (h : Early k n p main g) (hk : High k) {d : TwinDraw} {P : Plan} {M : ℝ}
    (hd : d.Valid (4 * k) P (met g) M) : G.Anchor (met g) := by
  have vg : VacGood k k p g := h.station.mono (by omega) (by omega)
  have sound := (Clean.of_station (by omega) vg h.base).sound
  have ho : G.order ≤ k := by omega
  have ht : 2 ≤ k := by omega
  have twin := hd.of_le (show G.order ≤ 4 * k by omega)
  refine ⟨sound.sliced, fun z hz => contDiffAt_met
    ((sound.cd z hz).of_le (by exact_mod_cast ho)), sound.vac,
    (h.ward.shields vg.good (vg.cd.of_le (by exact_mod_cast ht))).rim,
    _, _, twin.common, twin.clean.good, twin.clean.upright, fun b => ?_, fun b y hy => ?_⟩
  · rw [twin.mass, twin.radius]
    cases b
    · exact twin.past .past
    · exact twin.past .future
  · cases b
    · exact twin.seam .past hy
    · exact twin.seam .future hy

/-- Audition order for the required geometric conditions. Uniform transfer
on a compact set (we'll take the image of each macroscopic arc). -/
theorem transfer [GeoAPI] [Course.API] (hk : High k) :
    ∃ m : ℕ, ∀ (n : ℕ) (main : Prop) (K : Set Fabric),
      (cdGauge 100).Compact K →
      (∀ g ∈ K, (∀ b, Base (PRS.face b g)) ∧ Lit g ∧ IsCSS g ∧ Damping.Damped (6 * k + n) g) →
      (main → ∀ g ∈ K, Course (k + n) 1 g) →
      ∃ M : ℝ, 2 ≤ M ∧ ∀ M' ≥ M, ∀ g ∈ K, ∀ p v,
        0 < p → Goal (4 * k) m p M' g v → Early k n p main v := by
  obtain ⟨m, hm⟩ := GeoAPI.transfer
  refine ⟨m, fun n main K compact hyp course => ?_⟩
  let P (p : ℕ) (v : Fabric) :=
    (∀ b, Base (PRS.face b v)) ∧ (main → Course (k + n) p v)
  have pass (g) (hg : g ∈ K) (p : Ultra.Hy ℕ) (v : Ultra.Hy Fabric)
      (h : Imitates p v g) : Ultra.Ev (P p v) :=
    Ultra.ev_and.mpr ⟨h.target.right.right.right, Ultra.ev_imp.mpr fun e =>
      (course (Ultra.ev_const.mp e) g hg).transfer h.target h.weak⟩
  obtain ⟨M, hM, get⟩ := hm (6 * k + n) K P compact hyp pass
  refine ⟨M, hM, fun M' hle g hg p v hp h => ?_⟩
  obtain ⟨damp, ward, base, ready⟩ := get M' hle g hg p v hp (h.base.of_le (by omega)) h.audition
  exact ⟨⟨hp, h.base.echo, Cap.eq_zero_two h.base.vac (grav_at_zero _),
    h.base.intrinsic p hp (dvd_refl _), damp, h.base.mem⟩, base, ward, ready⟩

theorem prepare [BlocksAPI] [LadderAPI] [GeoAPI] [Course.API]
    [Station.API] [EAlg.GeometryAPI] (hk : High k) : ∃ s raw, Prospect k s raw := by
  obtain ⟨m, hm⟩ := transfer hk
  -- One macroscopic ladder with damping requested ever higher.
  let D n := 6 * k + n
  obtain ⟨l, ⟨blocks, realize⟩, hl⟩ :=
    ((BlocksAPI.blocks.and (LadderAPI.realize (4 * k) m)).and (eventually_ge_atTop 100)).exists
  obtain ⟨gas, hg, allArcs, mainArcs, anchor⟩ := blocks D
  obtain ⟨B, ladder⟩ := realize gas hg
  obtain ⟨P, twin, hB⟩ := anchor B
  -- Choose the audition accuracy on each arc.
  have accuracy (n : ℕ) (b : Bool) := hm n (Main n b) _
    ((cdGauge_drop hl).compact (hg.compact n b))
    (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨gentle, bare, lit⟩ := allArcs n b t
      exact ⟨bare.base, lit, (hg.seed n b t).css.fst, gentle.damped⟩)
    (by
      rintro ⟨hne, rfl⟩ _ ⟨t, rfl⟩
      exact (mainArcs n hne t).mono (by unfold D; omega) one_pos (dvd_refl _))
  choose M bound get using accuracy
  let test n := max (M n false) (M n true)
  -- Realize at one fixed order; transfer geometry.
  obtain ⟨pitch, raw, track, d, draw⟩ := ladder P twin hB test D
    (fun n => (bound n false).trans (le_max_left ..))
  let s : Schedule := ⟨pitch, track.large, track.step_dvd⟩
  have early (n b t) : Early k n (s.ticks n) (Main n b) (raw.arm n b t) := by
    have le : M n b ≤ test n := by
      cases b
      · exact le_max_left ..
      · exact le_max_right ..
    obtain ⟨u, goal⟩ := track.goal n b t
    exact get n b (test n) le _ ⟨u, rfl⟩ _ _ (s.pos n) goal
  exact ⟨s, raw, track.toGlue, early, track.cont, (early 0 false 0).anchor hk draw,
    fun n => track.dock n ((early n true 1).station.damped.of_le (by omega))⟩

public theorem provide [BlocksAPI] [LadderAPI] [GeoAPI] [FaceAPI] [Course.API]
    [Station.API] [Dial.API] [EAlg.GeometryAPI] : FoyerAPI := by
  refine ⟨⟨_, fun k (hk : High k) => ?_⟩⟩
  obtain ⟨_, _, h⟩ := prepare hk
  obtain ⟨a, ha⟩ := h.upgrade hk
  exact ⟨a, _, ha⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Foyer.provide

end Foyer
end

/-!
## The infinite chain

Final diagonalization and core-swap capabilities.
PRS IV.A, VI.B.1.
-/

namespace Spine

open Set Filter
open scoped Topology

/-! ### General tools -/

/-- Heights tending to infinity slowly enough. -/
theorem slow {OK : ℕ → ℕ → Prop} (h : ∀ᶠ H in atTop, ∀ᶠ n in atTop, OK H n) :
    ∃ u : ℕ → ℕ, Monotone u ∧ Tendsto u atTop atTop ∧ ∀ᶠ n in atTop, OK (u n) n := by
  classical
  let u (n : ℕ) := Nat.findGreatest (fun H => ∀ m ≥ n, OK H m) n
  have hm : Monotone u :=
    fun _ _ le => Nat.findGreatest_mono (fun _ a m l => a m (le.trans l)) le
  refine ⟨u, hm, hm.tendsto_atTop_atTop ?_, ?_⟩
  · intro b
    obtain ⟨H, hH, hb⟩ := (h.and (eventually_ge_atTop b)).exists
    obtain ⟨n, hn⟩ := eventually_atTop.mp hH
    refine ⟨max H n, le_trans hb (Nat.le_findGreatest (le_max_left ..) ?_)⟩
    exact fun m l => hn m ((le_max_right ..).trans l)
  · obtain ⟨H, hH⟩ := h.exists
    obtain ⟨a, ha⟩ := eventually_atTop.mp hH
    filter_upwards [eventually_ge_atTop H, eventually_ge_atTop a] with n hn l
    have hok : ∀ m ≥ n, OK (u n) m :=
      Nat.findGreatest_spec (P := fun i => ∀ m ≥ n, OK i m) hn (fun m t => ha m (l.trans t))
    exact hok n le_rfl

/-- Pick an offset, height and laser threshold. At node `i`, with
`n = offset + i`, we will use segments `n` (for a way back from the node)
and `n+1` (for the next leg). We can set a laser parameter `K i` at the node
large enough to satisfy its own and the previous threshold. -/
theorem schedule (k : ℕ) {P : ℕ → ℕ → ℝ → Prop}
    (hp : ∀ᶠ H in atTop, ∀ᶠ n in atTop, ∀ᶠ K in atTop, P H n K) :
    ∃ (offset : ℕ) (H : ℕ → ℕ) (L K : ℕ → ℝ),
      Monotone H ∧ Tendsto H atTop atTop ∧
      (∀ i, k ≤ H i) ∧ (∀ i, H i ≤ k + (offset + i + 1)) ∧
      (∀ i, L i ≤ K i) ∧ (∀ i, L i ≤ K (i + 1)) ∧
      ∀ i, ∀ x ≥ L i, P (H i) (offset + i) x ∧ P (H i) (offset + i + 1) x := by
  have h : ∀ᶠ H in atTop, ∀ᶠ n in atTop, k ≤ H ∧ H ≤ k + (n + 1) ∧
      ∀ᶠ x in atTop, P H n x ∧ P H (n + 1) x := by
    filter_upwards [hp, eventually_ge_atTop k] with H hH hk
    filter_upwards [hH, (tendsto_add_atTop_nat 1).eventually hH, eventually_ge_atTop H]
      with n hn hn' hl
    exact ⟨hk, by omega, hn.and hn'⟩
  obtain ⟨u, hm, ht, hu⟩ := slow h
  obtain ⟨a, ha⟩ := eventually_atTop.mp hu
  have hv := fun i => ha (a + i) (Nat.le_add_right ..)
  choose L hL using fun i => eventually_atTop.mp (hv i).2.2
  exact ⟨a, fun i => u (a + i), L, fun i => max (L i) (L (i - 1)),
    fun _ _ hi => hm (Nat.add_le_add_left hi _),
    ht.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i a) tendsto_id),
    fun i => (hv i).1, fun i => (hv i).2.1, fun _ => le_max_left ..,
    fun _ => le_max_right .., hL⟩

open Ultra

theorem window_extract {α : Type} {P : ℕ → α → ℝ → Prop}
    (h : ∀ (n : Hy ℕ) (x : Hy α) (K : Hy ℝ), Lantern.Window n K → Ev (P n x K)) :
    ∀ᶠ n in atTop, ∀ᶠ K in atTop, ∀ x, P n x K := by
  simp only [eventually_atTop]
  by_contra! bad
  choose n hn bad₂ using bad
  choose k hk bad₃ using bad₂
  choose x hx using bad₃
  -- Pick a counterexample in the window.
  have gap (i : ℕ) : ∃ a : Hy ℕ, Std (i + 1) a ∧ ¬ Std i a :=
    ⟨_, std_fresh (Nat.lt_succ_self i), not_std_fresh⟩
  obtain ⟨a, ha, ha'⟩ := gap 0
  obtain ⟨b, hb⟩ := (Budget.level 1).proper
  let y : Hy ℝ := |b| + 1
  have w : Lantern.Window (n a) (k a y) := by
    refine ⟨fun hna => ha' (hna.of_le (.of_forall (hn _))), ha.map _, ?_, ?_⟩
    · exact .of_forall (lt_of_lt_of_le (by dsimp [y]; positivity) (hk _ y))
    · intro bd
      refine hb ((Budget.level 1).down ?_ ((Budget.level 1).bound_one.mp bd))
      exact .of_forall ((le_add_of_nonneg_right zero_le_one).trans
        ((hk _ y).trans (le_abs_self _)))
  exact ev_not.mp (.of_forall (hx _ _)) (h (n a) (x a y) (k a y) w)

/-! ### Connectedness on one segment -/

open PRS.Cone Cyl Outward.Exact.Bog
open scoped unitInterval

variable {k H p : ℕ} {pitch : ℕ → ℕ} {knot : ℕ → Fabric}
variable {f : ℕ → I → ℝ → Lantern} {n : ℕ}

/-- The assignments on a segment at any large parameter values
can all be joined. -/
theorem joined {l u v : ℝ} (hu : l ≤ u) (hv : l ≤ v)
    (h : ∀ K ≥ l, ∀ x, Shows H pitch knot f n x K) (x y : I) :
    Lantern.Join H (pitch n) (f n x u) (f n y v) := by
  have hs : IsPreconnected ((univ : Set I) ×ˢ Ici l) :=
    isPreconnected_univ.prod isPreconnected_Ici
  exact Lantern.chain hs (fun a b => Lantern.Join H (pitch n) (f n a.1 a.2) (f n b.1 b.2))
    (fun _ _ ha => ha.symm) (fun _ _ _ ha hb => ha.trans hb)
    (fun a ha => (h a.2 ha.2 a.1).1)
    (x := (x, u)) (y := (y, v)) ⟨trivial, hu⟩ ⟨trivial, hv⟩

/-! ### Swap supply -/

variable {a b : Lantern} {W : I → Fabric}

theorem arc (h : ∀ t, Clean H p (W t)) (wit : SeamWitness (W 0))
    (hc : ∀ t, (cdGauge H).Tendsto W (𝓝 t) (W t)) :
    Dial.Arc H p W :=
  ⟨fun t => (h t).station, fun t => (h t).sound.tempered, hc, wit⟩

theorem stops [Dial.API] (h : ∀ t, Clean H p (W t)) (wit : SeamWitness (W 0))
    (hc : ∀ t, (cdGauge H).Tendsto W (𝓝 t) (W t)) :
    SpinalArc Dial.loss H p W :=
  ⟨(h 0).pos, fun t => (h t).sound, fun t => (h t).echo,
    fun t => of_cdGauge_tendsto (h t).station.cd (hc t),
    Dial.API.stops (arc h wit hc)⟩

/-- A leg from joined endpoints and a rank increase. -/
theorem leg [Dial.API] {c : Lantern}
    (h : Lantern.Join H p a b) (e : b.tune c.rate = c) (hr : Rise H p b c.rate) :
    SpinalLeg Dial.loss H a c := by
  obtain ⟨w, rfl, rfl, m, gl⟩ := h
  refine ⟨p, w, rfl, e, m, fun t => (gl t).light, hr,
    stops (fun t => (gl t).clean) (gl 0).witness ?_⟩
  intro t
  exact (cdGauge_tendsto_iff_echo (gl t).clean.pos
    (.of_forall fun s => ⟨(gl s).clean.station.cd.at_zero, (gl s).clean.echo⟩)
    (gl t).clean.station.cd (gl t).clean.echo).mpr (m.g t)

variable {g h i deck : Fabric} {r : Road}

theorem splice (h₁ : ∃ p, RootPath k p g h) (h₂ : ∃ p, RootPath k p h i) :
    ∃ p, RootPath k p g i := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hs : 0 < p * q := Nat.mul_pos hp.left.pos hq.left.pos
  exact ⟨_, (hp.of_dvd hs (dvd_mul_right ..)).trans (hq.of_dvd hs (dvd_mul_left ..))⟩

theorem fork (hr : r.Branched k deck) (n : ℕ) :
    ∃ p, RootPath k p deck (r.raw n 0) := by
  induction n with
  | zero => exact hr.pre
  | succ n ih =>
    rw [← hr.join n]
    exact splice ih ⟨_, (hr.path n).mono (Nat.le_add_right ..)⟩

/-- Prelude to a station with an access spoke. -/
theorem prelude [Dial.API] (hr : r.Branched k deck) (hk : 2 ≤ k)
    (hp : RootPath k p g (r.raw n 0)) :
    ∃ q, ∃ W : I → Fabric, W 0 = deck ∧ W 1 = g ∧ SpinalArc Dial.loss k q W := by
  obtain ⟨q, W, rfl, e, cl, cont⟩ := splice (fork hr n) ⟨_, hp.symm⟩
  -- Seam witness at the deck from hardening.
  have hg := (cl 0).station.mono le_rfl hk
  have wit : SeamWitness (W 0) := (hr.wardDeck.shields hg.good hg.cd).seam
  exact ⟨q, W, rfl, e, stops cl wit cont⟩

/-- Fill at a station via its access spoke and an offshoot for docking. -/
theorem resolve [Dial.API] (hr : r.Branched k deck) (le : H ≤ k + n)
    (hp : RootPath H p g (r.raw n 0)) (wit : SeamWitness g) :
    Rect.Fills Dial.loss H g := by
  obtain ⟨_, h, path, dock⟩ := hr.dock n
  obtain ⟨_, W, rfl, rfl, cl, cont⟩ := splice ⟨_, hp⟩ ⟨_, path.mono le⟩
  exact Dial.API.fills (arc cl wit cont) (dock.mono le le)

/-! ### Assembly -/

theorem build [Dial.API] (hr : r.Branched k deck) (hk : 2 ≤ k)
    (hb : Braided pitch (fun n => r.raw n 1)) :
    Nonempty (Spine Dial.loss k deck) := by
  obtain ⟨f, hf⟩ := hb
  obtain ⟨offset, height, L, K, mono, tends, large, upper, threshold, next, ok⟩ :=
    schedule k (hf.mono fun _ h => window_extract h)
  -- Node i lives at the start of segment (offset + i + 1).
  let node (i : ℕ) := f (offset + i + 1) 0 (K i)
  -- Traverse the segment, ending at the next laser parameter.
  have path (i : ℕ) : Lantern.Join (height i) (pitch (offset + i + 1))
      (node i) (f (offset + i + 1) 1 (K (i + 1))) :=
    joined (threshold i) (next i) (fun x hx => (ok i x hx).2) 0 1
  have wit (i : ℕ) : SeamWitness (node i).g := (path i).left.witness
  -- Match for the rank increase.
  have step (i : ℕ) : SpinalLeg Dial.loss (height i) (node i) (node (i + 1)) := by
    obtain ⟨e, rise, -⟩ := ((ok i _ (next i)).2 1).2 rfl
    exact leg (path i) e rise
  -- Use preceding segment for access to the preliminary path.
  have spoke (i : ℕ) : RootPath (height i) (pitch (offset + i))
      (node i).g (r.raw (offset + i + 1) 0) := by
    obtain ⟨e, -, sp⟩ := ((ok i _ (threshold i)).1 1).2 rfl
    unfold node
    rw [← e, ← hr.join]
    exact sp
  exact ⟨⟨height, node, large, mono, tends,
    prelude hr hk ((spoke 0).mono (large 0)), step,
    fun i => resolve hr (upper i) (spoke i) (wit i), wit⟩⟩

public theorem provide [FoyerAPI] [Braid.API] [Dial.API] : SpineAPI := by
  obtain ⟨k₁, raw⟩ := FoyerAPI.road
  obtain ⟨k₂, braid⟩ := Braid.API.insert
  refine ⟨Dial.loss, ?_⟩
  filter_upwards [eventually_ge_atTop k₁, eventually_ge_atTop k₂, eventually_ge_atTop 2]
    with k h₁ h₂ hk
  obtain ⟨r, deck, hr⟩ := raw k h₁
  obtain ⟨_, -, hb⟩ := braid k h₂ r hr.toReady
  exact ⟨deck, hr.anchor, build hr hk hb⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spine.provide

end Spine

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
