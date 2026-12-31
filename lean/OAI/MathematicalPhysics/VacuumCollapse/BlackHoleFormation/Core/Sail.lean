module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Walk
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord.Persistence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track.Connector
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Crew
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cord.Good

/-!
# Attachment tracking from strict walk to anchor
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
noncomputable section

open SmoothBranching

/-!
Strict regime along the whole walk.
-/

section

open SmoothBranching.Attach SmoothBranching.Attach.Setup

/-- Strict geometry at every stop, including the initial station. -/
public class StrictRoute [Setup] [Lyric] : Prop where
  basic : LyricBasic
  handle (t : ℝ) : Cal.Handle z p (Lyric.curve t)

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.StrictRoute.basic

end

/-!
Construct the lyric without the rank/detuning flags.
We pause at the initial station so the required secant is zero.
Use the walk-packing lemma from `Attach.Crew`.
-/

namespace Sail

open SmoothBranching.Attach SmoothBranching.Attach.Setup Set Filter
open scoped Topology

variable [Setup] [ExitAccess]

public theorem exists_route : ∃ L : Lyric, @StrictRoute _ L := by
  obtain ⟨_, hg, hw⟩ := ExitAccess.walk
  obtain ⟨f, hf, hl, hr⟩ := Extrude.stretch hw (half_lt_self (show (0 : ℝ) < 1 from zero_lt_one))
  let : Lyric := ⟨f, 0⟩
  have he (t : ℝ) (ht : t ≤ 1/2) : Lyric.g t = g :=
    (congrArg Cal.Root.g (hl t ht)).trans hg
  refine ⟨inferInstance, ⟨fun t => (hf t).2.1.floor, he _ (by norm_num),
    fun ht => hr _ ht, fun t => (hf t).1, ?_⟩, fun t => (hf t).2.1⟩
  intro x _
  refine (tendsCAt_fixed (c := 0)).congr ?_ .rfl
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1/2 :=
    nhdsWithin_le_nhds (ge_mem_nhds (half_pos zero_lt_one))
  filter_upwards [tendsto_fst.eventually ht] with z hz
  rw [he _ hz, sub_self, smul_zero]
  rfl

@[instance_reducible, expose]
public def lyric : Lyric := exists_route.choose

public theorem route : @StrictRoute _ lyric := exists_route.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Sail.lyric BlackHoleFormation.Core.Sail.route

end Sail

namespace Sail
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions

open _root_.Set _root_.Filter SmoothBranching.Geometry SmoothBranching.Graph SmoothBranching.Bichar
open SmoothBranching.Attach.Track Cord SmoothBranching.Ultra
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

/-!
Version of the tracking problem where the path goes through
strictly bunched stations from the very start.
-/

section

/-- Strict drive conditions. No pole or splitting assumptions. -/
structure Fleet (d : Drive) (h : Knob → Sheet) : Prop where
  order : 2 ≤ d.k
  station (x) : Station d.k (d.g x) (h x)
  periodic (x) : (h x).Periodic (d.g x) d.P
  high (x) : (h x).Reg d.k
  radius (x) : d.r x = (h x).extGraph.r
  range (x) : MapsTo (d.r x) Attach.Track.shell bounds
  metric (x p) : TendsCAt (d.k+3 : ℕ) (𝓝 x) d.g (d.g x) p
  state (x) : TendsCOn 1 (𝓝 x) (fun y => (h y).state) (h x).state Attach.Track.shell

def pace (x : Knob) : ℝ := if 0 < x then x else (1 : ℝ)

lemma pace_pos (x : Knob) : 0 < pace x := by
  rw [pace]
  split
  · assumption
  exact zero_lt_one

/-- Slice locator: follow the drive, using a frozen station in
each epoch. -/
def guide (d : Drive) (r : Attach.Track.Run) (h : Knob → Sheet) (j : ℕ) : Sheet :=
  ⟨fun q => (h (r.u j (tick d.P q.1))).state q⟩

end

/-!
The locator tracks through the epochs thanks to slow rolling.
-/

section

variable {d : Drive} {h : Knob → Sheet}
  (f : Fleet d h)
  {r : Attach.Track.Run} (ok : r.OK d pace)
  {j : Hy ℕ} (late : Near atTop j)
  {n : Hy ℤ} {x : Knob}
  (knob : Near (𝓝 x) (r.u j n))

private lemma tick_local {P : ℝ} (hp : 0 < P) (n : Hy ℤ) {s : Hy ℝ} {s₀ : ℝ}
    (near : Near (𝓝 s₀) s) :
    ∃ i : ℤ, Ev (tick P (s + n * P) = n + i) := by
  obtain ⟨a, ha⟩ := exists_lt (s₀ / P)
  obtain ⟨b, hb⟩ := exists_gt (s₀ / P)
  have mem : Ev (⌊s/P⌋ ∈ Icc ⌊a⌋ ⌊b⌋) :=
    ((near.tendsto.div_const P).eventually (Icc_mem_nhds ha hb)).mono
      fun _ h => ⟨Int.floor_mono h.1, Int.floor_mono h.2⟩
  obtain ⟨i, -, lim⟩ := isCompact_Icc.exists_near mem
  refine ⟨i, ?_⟩
  have ev : Ev (⌊s / P⌋ = i) := lim.ev (p := (· = i)) (by simp [nhds_discrete])
  filter_upwards [ev] with k e
  rw [tick, add_div, mul_div_cancel_right₀ _ hp.ne', Int.floor_add_intCast, e, add_comm]

include ok late knob

private lemma also (i : ℤ) : Near (𝓝 x) (r.u j (n+i)) := by
  have tiny : Near (𝓝 0) (pace (r.δ j)) := by
    have lim := (ok.δ_lim.comp late).mono_right nhdsWithin_le_nhds
    exact (continuous_subtype_val.continuousAt.tendsto.comp lim).congr fun _ =>
      (ite_eq_left (ok.δ_pos _)).symm
  have step {a b : Hy ℤ} (na : Near (𝓝 x) (r.u j a))
      (c : Ev (dist (r.u j b) (r.u j a) ≤ pace (r.δ j))) :
      Near (𝓝 x) (r.u j b) := by
    have bound := tiny.tendsto.add (tendsto_iff_dist_tendsto_zero.mp na)
    rw [add_zero] at bound
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) (c.mono fun h => ?_) bound)
    exact (dist_triangle _ _ _).trans (add_le_add h le_rfl)
  induction i using Int.induction_on with
  | zero => simpa only [add_zero] using knob
  | succ k h =>
    refine step h (.of_forall fun {_} => ?_)
    rw [dist_comm, ← add_assoc]
    exact ok.slow ..
  | pred k h =>
    refine step h (.of_forall fun {_} => ?_)
    rw [← add_sub_assoc]
    simpa only [sub_add_cancel] using ok.slow j (n + -(k:ℤ) - 1)

include f

lemma locates :
    Sheet.Locates (guide d r h j) (n * d.P) (h x) := by
  intro s₀ s near y unit
  obtain ⟨i, e⟩ := tick_local (f.periodic x).pos n near
  let index : Hy Knob := r.u j (tick d.P (s + n * d.P))
  have lim : Near (𝓝 x) index :=
    (also ok late knob i).tendsto.congr' (e.mono fun h => congrArg (r.u j) h.symm)
  refine (((tendsCAt_const near).prodMk contDiffAt_id.tendsCAt).andThen
    ((f.state x (s₀, y) unit).reindex lim)).congr (.of_forall fun z => ?_) .rfl
  let : UIdx := z.1
  have per : (h index).shift (n * d.P) = h index :=
    by simpa only [zsmul_eq_mul] using Sheet.shift_zsmul (f.periodic index).sheet n
  exact congrArg (fun H : Sheet => H.state (s, z.2)) per.symm

end

/-!
Apply persistence in all rolling windows.
-/

section

variable {d : Drive} {h : Knob → Sheet}
  (f : Fleet d h)
  {r : Attach.Track.Run} (ok : r.OK d pace)
  {j : Hy ℕ} (late : Near atTop j)
  {n : Hy ℤ} {x : Knob}
  (knob : Near (𝓝 x) (r.u j n))

include f ok late

include knob in
private lemma frame : Frame d.k (r.g j) (n * d.P) (d.g x) (h x) := by
  refine ⟨f.station x, ?_⟩
  have pos (a : ℕ) : 0 < mid (r.δ a) :=
    have l := Real.sqrt_pos.mpr (ok.δ_pos a)
    mul_pos l (Real.sqrt_pos.mpr l)
  have tiny : Near (𝓝 0) (mid (r.δ j)) := by
    have cd : Continuous mid := continuous_subtype_val.sqrt.mul
      continuous_subtype_val.sqrt.sqrt
    have t := (cd.tendsto 0).comp ((ok.δ_lim.comp late).mono_right nhdsWithin_le_nhds)
    rw [show mid 0 = 0 by simp [mid]] at t
    exact t
  intro p _
  have step := (ok.err ultra _ @n mid late (.inl rfl) p).of_le
    (show ((d.k+3 : ℕ) : ℕ∞ω) ≤ _ by norm_cast; omega)
  have near := (f.metric x p).reindex knob
  refine (((tendsCAt_const tiny).smul step).add near).congr (.of_forall fun z => ?_)
    (.of_forall fun _ => by simp only [zero_smul, zero_add])
  let : UIdx := z.1
  rw [Pi.smul_apply, smul_inv_smul₀ (pos j).ne', Pi.sub_apply, sub_add_cancel]
  rfl

variable [Persistence]

private lemma persists : Persists d.k (r.g j) (guide d r h j) := by
  refine Persistence.persists _ f.order (.of_forall ?_) (f.periodic 0).pos ?_
  · intro
    exact ⟨⟨(ok.cd j).of_le (by norm_cast; omega), ok.sliced j⟩,
      (ok.cd j).of_le (by norm_cast; omega)⟩
  intro n
  obtain ⟨x, nx⟩ := exists_near_of_compactSpace (r.u j n)
  exact ⟨_, _, frame f ok late nx, locates f ok late nx⟩

include knob in
lemma epoch :
    TendsCOn d.k uf
      (fun _ q => (lip (r.g j)).r (q.1 + n * d.P, q.2)) (d.r x) univ := by
  rw [f.radius]
  exact tracks_ext ((persists f ok late).tracks (f.station x).edge.canonical
    (locates f ok late knob))

private lemma range : Ev (MapsTo (lip (r.g j)).r Attach.Track.shell bounds) := by
  refine ev_forall.mpr ?_
  intro q
  refine ev_imp.mpr fun unit => ?_
  obtain ⟨y, hy, ny⟩ := (isCompact_rad_eq 1).exists_near (x := q.2) unit
  obtain ⟨n, s₀, s, near, eqn⟩ := split_time (f.periodic 0).pos q.1
  obtain ⟨x, nx⟩ := exists_near_of_compactSpace (r.u j n)
  have lim := (epoch f ok late nx _ trivial).tendsto_apply (Tendsto.prodMk_nhds near ny)
  have target := isOpen_Ioo.mem_nhds (f.range x (show (s₀, y) ∈ Attach.Track.shell from hy))
  filter_upwards [lim.eventually target] with i h
  exact (show (s + n * d.P, q.2) = q from Prod.ext (congrFun eqn i).symm rfl) ▸ h

omit late in
lemma sturdy :
    ∀ᶠ j in atTop, Sturdy d.k (r.g j) ∧
      MapsTo (lip (r.g j)).r Attach.Track.shell bounds :=
  eventually_iff_near.mpr fun _ late =>
    ((persists f ok late).filled.mono fun h => h.toSturdy).and (range f ok late)

end

/-!
Solution for a strict drive.
-/

section

variable {d : Drive} {h : Knob → Sheet}
  (f : Fleet d h)
include f
variable [Persistence] [EdgeFacts] [Lor.PathTheory] [SpeedAPI] [Sheet.BridgeAPI]

theorem Fleet.solve (r : Attach.Track.Run) (ok : r.OK d pace) :
    r.Solution d (fun j => lip (r.g j)) where
  late := by
    have eqn : h 0 = hull (d.g 0) := (f.station 0).edge.eq_edge
    have base : Sturdy d.k (d.g 0) :=
      ⟨(f.station 0).nice.of_le (by omega), eqn ▸ (f.station 0).edge, eqn ▸ f.high 0⟩
    filter_upwards [sturdy f ok] with j ⟨good, range⟩
    refine ⟨range, good.reg, good.front.null, ?_⟩
    intro q u t
    rw [f.radius, eqn]
    exact good.eq_of_past base (fun p hp => ok.core j p (le_trans hp.1
      (t.trans zero_le_one))) u
  track l J N x late knob q u := by
    -- Pass from uf to general filters by testing over pairs (sequence index, epoch).
    let pick (i : ℕ × ℤ) := r.u i.1 i.2
    let L := comap Prod.fst atTop ⊓ comap pick (𝓝 x)
    have smooth : ContDiff ℝ d.k (d.r x) := by
      rw [f.radius]
      exact (f.high x).cd_ext (WithTop.coe_le_coe.mpr le_top)
    have raw : TendsCAt d.k L
        (fun i q => (lip (r.g i.1)).r (q.1 + i.2 * d.P, q.2)) (d.r x) (Aj.proj q) := by
      refine TendsCAt.of_near smooth.contDiffAt fun pair near => ?_
      exact epoch f ok
        (near.map (tendsto_comap.mono_left inf_le_left))
        (n := pair.2) (near.map (tendsto_comap.mono_left inf_le_right)) _ trivial
    have change : Tendsto (fun i => (J i, N i)) l L :=
      tendsto_inf.mpr ⟨tendsto_comap_iff.mpr late, tendsto_comap_iff.mpr knob⟩
    exact (Aj.cd_proj u).tendsCAt.andThen (raw.reindex change)

end

/-!
Attachment tracking through the strict path.
-/

section

open SmoothBranching.Attach SmoothBranching.Attach.Setup SmoothBranching.World

variable [Target] [Setup] [Lyric] [SetupBasic] [StrictRoute] [RoundCase]
attribute [local instance] StrictRoute.basic
variable [Cal.OverlayAPI] [EdgeTransfer]

private lemma fleet (s : Pins) : Fleet s.drive H := by
  have strict (x : Knob) : StrictEdge (G x) rim stop θ.G :=
    (StrictRoute.handle x).edge RoundCase.branch
  have cover (x : Knob) : Cal.Overlay (G x) P θ.G θ.M :=
    (LyricBasic.floor x).overlay SetupBasic.proper
  have on (x : Knob) := (cover x).onEdge (strict x).toEdge
  have room : s.drive.k + 10 ≤ θ.G := margins.1
  have le := margins.2
  exact {
    order := by change 2 ≤ vesselOrder; unfold vesselOrder; omega
    station x := {
      nice :=
        ⟨⟨(cover x).cd.of_le (by norm_cast; omega), (cover x).sliced⟩,
          (cover x).cd.of_le (by norm_cast; omega)⟩
      edge := by
        refine ⟨(on x).edge.toValid, (strict x).toInShell, fun y pre => ?_⟩
        obtain ⟨t, low⟩ := (on x).edge.finite y pre
        exact ⟨t, fun z c => low z (c.mono fun _ h =>
          ⟨le_trans (by norm_num [rim]) h.1, h.2⟩)⟩
      period := ⟨_, (on x).periodic⟩
      strict := ((on x).strict (strict x).strict).of_le (by omega)
    }
    periodic x := (on x).periodic
    high x := (strict x).high.of_le (by norm_cast; omega)
    radius _ := rfl
    range x q u := by
      change (H x).extGraph.r q ∈ bounds
      rw [Sheet.ext_radius u]
      exact (on x).bounds ..
    metric x p := (tend_ext x p).of_le (by
      change ((vesselOrder + 3 : ℕ) : ℕ∞ω) ≤ _
      norm_cast; omega)
    state x q hq := (((edge_lim x).stability.strict (strict x)).2 q hq).of_le
      (by norm_cast; omega)
  }

public theorem join [ECore] [BaseStation] [PlacementBasic] [Persistence]
    [Lor.PathTheory] [SpeedAPI] [Sheet.BridgeAPI] [EdgeFacts] : Attach.Track.API := by
  let s : Pins := ⟨0, 0, 0, 0⟩
  have f := fleet s
  exact connection_of_solve (f.periodic 0).ext_period s
    ⟨pace, pace_pos, fun r ok => ⟨_, f.solve r ok⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Sail.join

end

end Sail

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
