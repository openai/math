module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonShift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Isolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact

/-!
# E weak persistence in a family of moving windows

Framework for Ac2 global transfer; implementation of `EdgeTransfer`
(and tools for cycle arguments).

A `Scan` sees, at every seam, weak comparison against one of many possible seeds.
When they have strict edges, we simply obtain the intrinsic edge of the scanned
geometry, following the corresponding edge of every seed.

When they also carry pin transitions, the aim is that *all* relevant regimes
transfer, in particular existence and intrinsic nature of the north–south
edge when needed. We capture this by a `Route` (produced either around
tangencies with Wrap, or around a split case, or around a clear case).
Whenever the actual geometry carries an upper mark, it feeds the transfer
argument, by following the corresponding mark of every seed. Either the
seeds are all strict, or actual pin order holds. In the former case, it is
important that the upper mark still falls into the attraction wedge (so it
lies on the sheet and is the source). In the latter case we use the pinned
wedge argument. In either case the transferred sheet *is* the intrinsic
edge, by finite past.

Both arguments need locator hypotheses: this is automatic for repeats of
a single seed. In addition, each has a high-regularity variant (tracking
the edge to high order when comparison is strong to high order).

In a final section, we also collect detuning direction results, with an
application to pseudoclearance (`IsolationAPI`). This uses a different
weak-comparison route: by lapse perturbation through a tangent pin, we
can move through to actual absence of trapping. This section and the
strong limit analysis have a common dependency on plus comparison in
the case of strong convergence (`edge_strong`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open _root_.Set _root_.Filter Topology

section
namespace Geometry

open Bichar Ultra
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

namespace Sheet
variable {g : Met} {h : Sheet} {a b P : ℝ} {J : ℕ} {src sink : ℝ → V 3} {K : Set (V 3)} {e : Phase}

lemma InShell.pt_interior (hi : h.InShell a b) (hv : h.Valid g) (s : ℝ) (x : V 3) :
    h.pt s x ∈ interior (shell a b) := by
  have hp : rad (sp (h.pt s x)) ∈ Ioo a b := by
    rw [sp_pt, hv.rad_phase]; exact hi.bounds ..
  exact mem_interior_iff_mem_nhds.mpr
    ((continuous_rad.comp continuous_sp).continuousAt (Icc_mem_nhds hp.1 hp.2))

/-- Canonical sink. -/
def poleS (h : Sheet) (g : Met) : ℝ → V 3 :=
  Classical.epsilon fun sink => ∃ src, h.NS g 1 src sink

lemma NS.eq_poleS [RayAPI] (hn : h.NS g 1 src sink)
    (hv : h.Valid g) (hp : h.Periodic g P) :
    sink = h.poleS g := by
  obtain ⟨_, hn'⟩ : ∃ src, h.NS g 1 src (h.poleS g) :=
    Classical.epsilon_spec (p := fun sink => ∃ src, h.NS g 1 src sink) ⟨_, _, hn⟩
  exact (hn'.unique hv hp abs_one hn).2

lemma Clamp.clamped (hc : h.Clamp g 1) : h.Clamped g a b := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  refine ⟨δ, hδ, fun x y hd => ?_⟩
  simpa only [one_mul] using
    h x y (fun _ => hd.mono (subset_univ _)) (by norm_num)

variable [BridgeAPI]

lemma Strict.clamped (hs : h.Strict g 1 J)
    (hv : h.Valid g) (hp : h.Periodic g P) (hi : h.InShell a b) :
    h.Clamped g a b :=
  (Front.beads ⟨hv, hi.face⟩ hp (.inl rfl) hs.decay_m).clamp.clamped

lemma North.clamped [RayAPI] (hn : h.North g J src sink)
    (hv : h.Valid g) (hp : h.Periodic g P) (hi : h.InShell a b) (hr : h.Reg J)
    (hs : EdgeSetup g P a b J)
    (hc : Pin.Crossing g P K) (he : Pin.Up g P K (h.phase 0 (src 0))) :
    h.Clamped g a b := by
  rcases hc.cases_up he with he'|he'
  · exact (hn.strict_of_lt hv hp he'.lt).clamped hv hp hi
  suffices h.Clamp g 1 from this.clamped
  have hj := hs.large
  obtain ⟨hx, hy⟩ := hn.periodic hv hp abs_one
  refine Front.clamp_pin (sink := sink) ⟨hv, hi.face⟩ hp (hr.of_le ?_) (fun s x => ?_)
    ⟨hn.toNS, hx, hy, fun i h => hn.decay i (by omega)⟩ he'
  · exact_mod_cast show (6 : ℕ) ≤ J by omega
  · refine (hs.high _ (interior_subset (hi.pt_interior hv s x))).of_le ?_
    exact_mod_cast show (6 : ℕ) ≤ J+5 by omega

end Sheet

/-! ## Basic setup along a chain of windows -/

/-- Comparison setup as we follow all seams across a period. -/
structure Scan where
  a : ℝ
  b : ℝ
  J : ℕ
  L : ℝ
  g : Hy Met
  c : Hy Corr
  P : Hy ℝ
  high : Prop
  seed : Hy ℤ → Met
  template (i : Hy ℤ) : EdgeSetup (seed i) L a b J
  setup : Ev (EdgeSetup g P a b J)
  periods : Ev (∃ n : ℕ, n * L = P)
  corr_period : Ev (c.shift P = c)
  corr_reg : Ev (∀ x ∈ shell a b, c.Regular (J+4 : ℕ) x)
  weak (i : Hy ℤ) : ∃ U, shell a b ⊆ U ∧
    Weak uf (fun _ => shift (i * L) g) (fun _ => c.shift (i * L)) (seed i) U
  higher (i : Hy ℤ) : high →
    TendsCOn (J+5 : ℕ) uf (fun _ => shift (i * L) g) (seed i) (shell a b) ∧ Ev (c = Corr.unit)

namespace Scan

variable (w : Scan)

lemma pos : 0 < w.L := (w.template 0).pos

def seam (i : Hy ℤ) : Hy ℝ := i * w.L
@[simp] lemma seam_zero : @Eq (Hy ℝ) (w.seam 0) 0 := by
  funext; simp [seam]

lemma split (τ : Hy ℝ) :
    ∃ (i : Hy ℤ) (s : ℝ) (t : Hy ℝ),
      Near (𝓝 s) t ∧ @Eq (Hy ℝ) @τ (t + w.seam i) := by
  obtain ⟨i, s, hs⟩ := EdgePass.seam w.pos τ
  exact ⟨i, s, _, hs, by funext; simp [seam]⟩

abbrev ref (i : Hy ℤ) := edge (w.seed i) w.a w.b
abbrev actual : Hy Sheet := edge w.g w.a w.b

def Edges : Prop := ∀ i, HasEdge (w.seed i) w.a w.b w.J

def Located : Prop :=
  ∃ guide : Hy Sheet, Ev (guide.shift w.P = guide) ∧
    ∀ i, Sheet.Locates guide (w.seam i) (w.ref i)

/-- Candidate sheet displaying the reference edges (at all seams). -/
structure Display (h : Hy Sheet) : Prop where
  edges : w.Edges
  valid : Ev (h.Valid w.g)
  periodic : Ev (h.Periodic w.g w.P)
  high : Ev (h.Reg w.J)
  tracks (i) : Sheet.Tracks 1 (h.corrected w.c) (w.seam i) (w.ref i)
  higher (i) : w.high → Sheet.Tracks w.J h (w.seam i) (w.ref i)

variable {w} {guide h : Hy Sheet}

lemma repeats (hg : Ev (guide.shift w.P = guide)) :
    Ev (Sheet.Repeat w.g w.c guide w.P) := by
  filter_upwards [w.setup, hg, w.corr_period] with j hs hg hc
  exact ⟨⟨hs.pos, hs.period, hg⟩, hc⟩

lemma Edges.periodic [EdgeFacts] (he : w.Edges) (i) :
    (w.ref i).Periodic (w.seed i) w.L :=
  (he i).periodic w.pos (w.template i).period

lemma Edges.model [EdgeFacts] (he : w.Edges) (i : Hy ℤ)
    (hl : Sheet.Locates guide (w.seam i) (w.ref i)) :
    Sheet.Model (w.J+2) w.high w.g w.c guide (w.seam i) (w.seed i) (w.ref i)
      (interior (shell w.a w.b)) where
  valid := (he i).toValid
  inside := fun s x _ => (he i).pt_interior (he i).toValid s x
  weak := by
    obtain ⟨_, hU, hw⟩ := w.weak i
    exact hw.mono isOpen_interior (interior_subset.trans hU)
  periodic := ⟨_, he.periodic i⟩
  locates := hl
  regular y hy := by
    have hy' : ∀ᶠ z in 𝓝 y, z ∈ shell w.a w.b := mem_interior_iff_mem_nhds.mp hy
    filter_upwards [tendsto_fst.eventually w.setup, tendsto_fst.eventually w.corr_reg,
      tendsto_snd.eventually hy'] with z hs hc hz
    let : UIdx := z.1
    have hz' : z.2 + tx (w.seam i) 0 ∈ shell w.a w.b := by
      change rad (sp (z.2 + tx (w.seam i) 0)) ∈ Icc w.a w.b
      rw [sp_add, sp_tx, add_zero]
      exact hz
    exact ⟨(hs.high _ hz').comp (f := (· + tx (w.seam i) 0)) _ (contDiffAt_id.add contDiffAt_const),
      (hc _ hz').of_shift⟩
  higher hh := ⟨fun _ hy => (w.higher i hh).1 _ (interior_subset hy), (w.higher i hh).2⟩

lemma Edges.display (he : w.Edges)
    (hl : ∀ i, Sheet.Locates guide (w.seam i) (w.ref i))
    (hc : Sheet.Continued (w.J+2) w.high w.g w.c guide w.P h) :
    w.Display h where
  edges := he
  valid := hc.valid
  periodic := hc.periodic
  high := hc.reg.mono fun hr => hr.of_le (by exact_mod_cast w.J.le_add_right 2)
  tracks i := hc.tracks (he i).canonical (hl i)
  higher i hh := (hc.higher hh (he i).canonical (hl i)).of_le
    (by exact_mod_cast w.J.le_add_right 2)

namespace Display
open Ultra.Extensions

variable (d : w.Display h)
include d

lemma pane (i) :
    ∃ U, EdgePass.Pane w.a w.b w.g w.c h (w.seam i) (w.seed i) (w.ref i) U := by
  obtain ⟨U, hU, hw⟩ := w.weak i
  have he := d.edges i
  exact ⟨U, {
    valid := he.toValid
    inside := fun s x _ => hU (interior_subset (he.pt_interior he.toValid s x))
    weak := hw
    raw := d.valid.mono fun hv => hv.raw
    tracks := d.tracks i
    edge := he.toEdge
    covers := hU
    pos := (w.template i).inner }⟩

lemma ordinary (i) : Sheet.Tracks 0 h (w.seam i) (w.ref i) := by
  obtain ⟨_, hp⟩ := d.pane i
  exact hp.ordinary

lemma congr {h' : Hy Sheet} (he : Ev (h = h')) : w.Display h' where
  edges := d.edges
  valid := by filter_upwards [d.valid, he] with _ hv he; rwa [← he]
  periodic := by filter_upwards [d.periodic, he] with _ hp he; rwa [← he]
  high := by filter_upwards [d.high, he] with _ hr he; rwa [← he]
  tracks i _ hx := (d.tracks i _ hx).uf_congr fun _ _ => he.mono fun he => by simp only [he]
  higher i hh _ hx := (d.higher i hh _ hx).uf_congr fun _ _ => he.mono fun he => by simp only [he]

lemma at_angle (τ : Hy ℝ) (x : Hy (V 3)) :
    ∃ i s y, Near (𝓝 ((w.ref i).r s y)) (h.r τ x) ∧
      Near (𝓝 ((w.ref i).facing s y)) (h.facing τ x) := by
  obtain ⟨y, hy, hx⟩ := (ring3_compact 1 1).exists_near (x := angle x)
    (by filter_upwards with _; change rad (angle x) ∈ Icc 1 1; simp)
  have hy' : rad y = 1 := le_antisymm hy.2 hy.1
  obtain ⟨i, s, t, ht, rfl⟩ := w.split @τ
  have hn := ((d.ordinary i).near hy' ht hx).congr (d.valid.mono fun hv => hv.canonical _ x)
  refine ⟨i, s, y, hn.fst, ?_⟩
  unfold Sheet.facing
  rw [angle_eq hy']
  exact hn.snd.tendsto.dotProduct hx.tendsto

lemma bounds {u v : ℝ} (hb : ∀ i s x, (w.ref i).r s x ∈ Ioo u v) :
    Ev (∀ s x, h.r s x ∈ Ioo u v) := by
  refine ev_forall.mpr fun s => ev_forall.mpr fun x => ?_
  obtain ⟨_, _, _, hn, -⟩ := d.at_angle s x
  exact hn.mem (isOpen_Ioo.mem_nhds (hb ..))

lemma inside : Ev (h.InShell w.a w.b) := by
  have hf : Ev (∀ s x, 0 < h.facing s x) := by
    refine ev_forall.mpr fun s => ev_forall.mpr fun x => ?_
    obtain ⟨i, _, _, -, hn⟩ := d.at_angle s x
    exact hn.mem (Ioi_mem_nhds ((d.edges i).face ..))
  filter_upwards [d.bounds (fun i => (d.edges i).bounds), hf] with _ hb hf
  exact ⟨hb, hf⟩

lemma identify [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    (hc : Ev (h.Clamped w.g w.a w.b))
    (hn : Ev (∀ δ e, ¬BadRay w.g h w.a w.b δ e)) :
    Ev (h = w.actual ∧ HasEdge w.g w.a w.b w.J) := by
  filter_upwards [w.setup, d.valid, d.periodic, d.high, d.inside, hc, hn]
    with _ hs hv hp hr hi hc hn
  have he : h.Edge w.g w.a w.b := ⟨hv, hi, hc.finitePast hs.setup hs.inner hv hp hn⟩
  have hh := he.eq_edge
  rw [hh] at he hr
  exact ⟨hh, he, hr⟩

end Display

/-! ## Strict continuation -/

def NoBad (w : Scan) (h : Hy Sheet) : Prop :=
  Ev (∀ δ e, ¬BadRay w.g h w.a w.b δ e)

section

variable [Lor.PathTheory] [EdgeFacts] [Sheet.RayAPI] [Sheet.TransferAPI]
    (he : ∀ i, StrictEdge (w.seed i) w.a w.b w.J) (hl : w.Located)
include he hl

lemma strict_display :
    ∃ h : Hy Sheet, w.Display h ∧ w.NoBad h ∧
      Ev (h.Strict w.g 1 (w.J+5)) ∧
      ∃ T ε : ℝ, 0 < ε ∧ Ev (Sheet.Wedge w.g w.c h 1 1 T ε) := by
  have hed : w.Edges := fun i => (he i).toHasEdge
  obtain ⟨guide, hp, hg⟩ := hl
  obtain ⟨h, hc, hs, T, ε, -, hε, hw⟩ := Sheet.TransferAPI.strict w.high
    (by omega : 2 ≤ w.J + 2) abs_one (repeats hp) (fun τ => by
      obtain ⟨i, s, t, ht, rfl⟩ := w.split @τ
      exact ⟨_, _, _, (hed.model i (hg i)).shift ht,
        (he i).strict.shift (he i).raw s⟩)
  have d := hed.display hg hc
  obtain ⟨_, hp⟩ := d.pane 0
  exact ⟨h, d, hp.strict hε hw, hs, T, ε, hε, hw⟩

lemma strict [ReachAPI] [Sheet.BridgeAPI] :
    Ev (StrictEdge w.g w.a w.b w.J) ∧ w.Display w.actual := by
  obtain ⟨h, d, hn, hs, -⟩ := strict_display he hl
  have hi := d.identify (by
    filter_upwards [d.valid, d.periodic, d.inside, hs] with _ hv hp hi hs
    exact hs.clamped hv hp hi) hn
  refine ⟨?_, d.congr hi.left⟩
  filter_upwards [hi, hs] with _ hi hs
  rw [hi.1] at hs
  exact ⟨hi.2, hs⟩

end

end Scan

/-! ## North–south continuation including decay at the sink -/

namespace Sheet

variable [RayAPI] {J : ℕ}

lemma North.shift {g : Met} {h : Sheet} {p q : ℝ → V 3} (hn : h.North g J p q)
    (hv : h.Raw g) (a : ℝ) :
    (h.shift a).North (Bichar.shift a g) J (fun s => p (s+a)) (fun s => q (s+a)) where
  toNS := hn.toNS.shift hv a
  decay i hi := (hn.decay i hi).shift a fun _ _ _ => by
    simp only [Pi.mul_apply, Pi.pow_apply, hv.shift_m, hv.shift_a]

lemma transfer_north [DynamicsAPI] {g : Hy Met} {c : Hy Corr} {h : Hy Sheet} {P : Hy ℝ}
    {p q : Hy (ℝ → V 3)}
    (hv : Ev (h.Valid g)) (hP : Ev (h.Periodic g P))
    (hp : Ev (Function.Periodic p P)) (hq : Ev (Function.Periodic q P))
    (m : ∀ τ : Hy ℝ, ∃ g₀ h₀ U p₀ q₀, TracksWindow g c h τ g₀ h₀ U ∧
      h₀.North g₀ J p₀ q₀ ∧ Follows p τ p₀ ∧ Follows q τ q₀) :
    ∃ src sink : Hy (ℝ → V 3), Ev (h.North g J src sink) ∧ AngularClose sink q := by
  obtain ⟨src, sink, -, hc, -, -, hn⟩ := DynamicsAPI.north_south c abs_one hv hP hp hq (fun τ => by
    obtain ⟨_, _, _, _, _, ht, hn, hf⟩ := m τ
    exact ⟨_, _, _, _, _, ht.toWindow, ht.tracks, hn.toNS, hf⟩)
  have hd : Ev (∀ i ≤ J+5, DecayAt 1 (h.m g * h.a g ^ i) sink) := by
    refine ev_nat_le fun i hi => ev_decayAt (g' := g) (h' := h) abs_one
      (hv.mono fun hv => hv.raw.factor_m.mul (hv.raw.factor_a.pow i))
      (hn.mono fun hn => hn.sinkPole.orbit) (fun τ => ?_)
    obtain ⟨_, _, _, _, _, ht, hn₀, -, hf⟩ := m τ
    exact ⟨_, _, ht.matches_m.mul (ht.stepTracks.matches_a.pow i), hn₀.decay i hi,
      (hc.follows hf).center⟩
  refine ⟨src, sink, ?_, hc⟩
  filter_upwards [hn, hd] with _ hn hd
  exact ⟨hn, hd⟩

end Sheet

namespace Scan

variable (w : Scan)

abbrev sink₀ (i : Hy ℤ) := (w.ref i).poleS (w.seed i)
abbrev south : Hy (ℝ → V 3) := w.actual.poleS w.g

def FollowsSink (q : Hy (ℝ → V 3)) : Prop :=
  ∀ i, Sheet.Follows q (w.seam i) (w.sink₀ i)

def SinkLocated : Prop :=
  ∃ q : Hy (ℝ → V 3), Ev (Function.Periodic q w.P) ∧ w.FollowsSink q

abbrev mark (e : Hy Phase) : Hy (ℝ → Phase) := pRay w.g 0 e
def dir (e : Hy Phase) : Hy (ℝ → V 3) := Sheet.markDir (w.mark e)

def Order (K : Set (V 3)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Ev (∀ x y, Pin.Up w.g w.P K x → Pin.Trapped w.g K y →
    dist x.1 y.1 ≤ C * taut x (y - x))

/-- Source feeding north–south continuation. -/
structure Feed (K : Set (V 3)) (e : Hy Phase) : Prop where
  edges : w.Edges
  loc : w.Located
  sink : w.SinkLocated
  up : Ev (Pin.Up w.g w.P K e)
  crossing : Ev (Pin.Crossing w.g w.P K)
  obs (i) : ∃ p, (w.ref i).North (w.seed i) w.J p (w.sink₀ i) ∧
    Pin.Up (w.seed i) w.L K ((w.ref i).phase 0 (p 0)) ∧
    Pin.Trapped (w.seed i) (interior K) ((w.ref i).phase 0 (p 0)) ∧
    Sheet.Follows (w.mark e) (w.seam i) (fun s => (w.ref i).phase s (p s))
  strategy : (∀ i, StrictEdge (w.seed i) w.a w.b w.J) ∨ w.Order K

variable {w} {K : Set (V 3)} {e : Hy Phase}

namespace Feed

variable (f : w.Feed K e)
include f

lemma marked : Ev (Sheet.Marked w.g (w.mark e) ∧ Function.Periodic (w.mark e) w.P) := by
  filter_upwards [w.setup, f.up] with _ hs he
  refine ⟨fun s t => ⟨?_, (he.goes s).p_comp (he.goes t)⟩, he.periodic_impl hs.period⟩
  exact ((he.stays s).p_iff.mpr (he.stays t)).lives

lemma follow_dir (i) :
    ∃ p, (w.ref i).North (w.seed i) w.J p (w.sink₀ i) ∧
      Sheet.Follows (w.dir e) (w.seam i) p := by
  obtain ⟨p, hn, -, -, hf⟩ := f.obs i
  have hv := (f.edges i).toValid
  refine ⟨p, hn, fun s t ht => ?_⟩
  have hh := EdgePass.follows_mark hf (fun s => hv.phase_ne _ _) s t ht
  simpa only [dir, Sheet.markDir, hv.angle_phase, angle_eq (hn.sourcePole.orbit.rad s)] using hh

lemma zero : Ev (w.mark e 0 = e) := f.up.mono fun h => h.at_zero

lemma separated {q : Hy (ℝ → V 3)} (hq : w.FollowsSink q) :
    Ev (angle e.1 ≠ q 0) := by
  obtain ⟨p, hn, hp⟩ := f.follow_dir 0
  have hq' := hq 0
  rw [seam_zero] at hp hq'
  have hp' : Near (𝓝 (p 0)) (angle e.1) :=
    hp.center.congr (f.zero.mono fun h => congrArg (fun z : Phase => angle z.1) h)
  exact (hp'.prodMk hq'.center).mem
    ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hn.ne _))

variable [Sheet.RayAPI] {h : Hy Sheet}

lemma north [Sheet.DynamicsAPI] (d : w.Display h) :
    ∃ src sink : Hy (ℝ → V 3), Ev (h.North w.g w.J src sink) ∧ w.FollowsSink sink := by
  obtain ⟨q, hq, hs⟩ := f.sink
  have hp : Ev (Function.Periodic (w.dir e) w.P) := f.marked.mono fun hm => by
    intro s
    exact congrArg (fun z : Phase => angle z.1) (hm.2 s)
  obtain ⟨src, sink, hn, hc⟩ := Sheet.transfer_north (J := w.J) (c := w.c)
    d.valid d.periodic hp hq (fun τ => by
      obtain ⟨i, s, t, ht, rfl⟩ := w.split @τ
      obtain ⟨_, hn, hf⟩ := f.follow_dir i
      obtain ⟨_, hP⟩ := d.pane i
      exact ⟨_, _, _, _, _, hP.toTracksWindow.shift ht,
        hn.shift (f.edges i).raw s, hf.shift ht, (hs i).shift ht⟩)
  exact ⟨src, sink, hn, fun i => hc.follows (hs i)⟩

omit [Sheet.RayAPI] in
lemma strict_align (d : w.Display h) {T ε : ℝ} (hε : 0 < ε)
    (hw : Ev (Sheet.Wedge w.g w.c h 1 1 T ε)) :
    Ev (e = h.phase 0 (angle e.1)) := by
  obtain ⟨_, -, -, -, hf⟩ := f.obs 0
  obtain ⟨_, hp⟩ := d.pane 0
  rw [seam_zero] at hf hp
  have hd := hp.drift (hf.center.congr f.zero) (f.up.mono fun h => h.unit)
  filter_upwards [d.valid, d.periodic, f.up, hw, hd.mem (Iic_mem_nhds hε)] with _ hv hp he hw hd
  exact hw.on_sheet hv hp he.toRoot (by simpa using hd)

omit [Sheet.RayAPI] in
lemma pin_eliminate [Lor.PathTheory] (d : w.Display h) (ho : w.Order K)
    (ha : Ev (e = h.phase 0 (angle e.1)))
    {T ε : ℝ} (hε : 0 < ε)
    (hw : Ev (Sheet.Wedge w.g w.c h 1 (Sheet.pinWeight (Sheet.markDir (w.mark e))) T ε)) :
    w.NoBad h := by
  refine EdgePass.pinned (K := K) w.pos (fun i => ?_) ?_ ?_ hε hw
  · obtain ⟨_, hp⟩ := d.pane i
    obtain ⟨_, -, -, ht, hf⟩ := f.obs i
    exact ⟨_, _, _, _, hp, hf.center, ht⟩
  · filter_upwards [f.zero, ha, d.valid] with _ hz ha hv
    rw [hz, ha]
    exact hv.gap_pt ..
  · obtain ⟨C, hC, ho⟩ := ho
    refine ⟨C, hC, ?_⟩
    filter_upwards [f.zero, f.up, ho] with _ hz he ho
    rw [hz]
    exact fun x => ho _ x he

variable [EdgeFacts] [Lor.PathTheory] [Sheet.TransferAPI]

lemma display :
    ∃ h : Hy Sheet, w.Display h ∧ w.NoBad h ∧ Ev (e = h.phase 0 (angle e.1)) := by
  rcases f.strategy with hs|ho
  · obtain ⟨_, d, hn, -, _, _, hε, hw⟩ := strict_display hs f.loc
    exact ⟨_, d, hn, f.strict_align d hε hw⟩
  obtain ⟨guide, hp, hg⟩ := f.loc
  obtain ⟨h, hc, -, ha, T, ε, -, hε, hw⟩ := Sheet.TransferAPI.pin w.high
    (by omega : 2 ≤ w.J + 2) abs_one (repeats hp) f.marked (fun τ => by
      obtain ⟨i, s, t, ht, rfl⟩ := w.split @τ
      obtain ⟨p, hn, hu, -, hf⟩ := f.obs i
      have hv := (f.edges i).toValid
      have hr := hn.pin_of_le hv (f.edges.periodic i) hu.le
      exact ⟨_, _, _, _, (f.edges.model i (hg i)).shift ht,
        hr.shift hv.raw s, hf.shift ht⟩)
  have ha' : Ev (e = h.phase 0 (angle e.1)) := by
    filter_upwards [f.zero, ha] with _ hz ha
    rw [← hz]
    exact (ha 0).symm
  have d := f.edges.display hg hc
  exact ⟨h, d, f.pin_eliminate d ho ha' hε hw, ha'⟩

lemma persists [ReachAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI] :
    Ev (NorthEdge w.g w.a w.b w.J e) ∧ w.Display w.actual ∧ w.FollowsSink w.south := by
  obtain ⟨h, d, hb, ha⟩ := f.display
  obtain ⟨p, q, hn, hq⟩ := f.north d
  have hal : Ev (h.phase 0 (p 0) = e) := by
    filter_upwards [d.valid, d.periodic, hn, f.up, ha, f.separated hq] with _ hv hp hn he ha hne
    exact hn.source_phase hv hp he.toRoot ha hne
  have hc : Ev (h.Clamped w.g w.a w.b) := by
    filter_upwards [w.setup, d.valid, d.periodic, d.inside, d.high,
      hn, f.crossing, f.up, hal] with _ hs hv hp hi hr hn hc he hal
    exact hn.clamped hv hp hi hr hs hc (by rwa [hal])
  have hi := d.identify hc hb
  refine ⟨?_, d.congr hi.left, fun i s t ht => (hq i s t ht).congr ?_⟩
  · filter_upwards [hi, hn, hal] with _ hi hn hal
    rw [hi.1] at hn hal
    exact ⟨hi.2, p, q, hn, hal⟩
  · filter_upwards [hi, hn, d.valid, d.periodic] with _ hi hn hv hp
    rw [hn.eq_poleS hv hp, hi.1]

end Feed

/-! ## Along a route for crossings -/

/-- Hypotheses for transferring health along such a scan. See also `Scan.Wrapped`. -/
structure Route (w : Scan) (K : Set (V 3)) : Prop where
  crossing : Ev (Pin.Crossing w.g w.P K)
  reflects {e : Hy Phase} : Ev (Pin.Up w.g w.P K e) → ∀ i,
    ∃ e₀, Pin.Up (w.seed i) w.L K e₀ ∧
      Sheet.Follows (w.mark e) (w.seam i) (pRay (w.seed i) 0 e₀)
  strategy : (∀ i e₀, ¬Pin.Tangency (w.seed i) w.L K e₀) ∨ w.Order K

/-- The two locator hypotheses in case of needed continuation from all north–south edges. -/
def Locators (w : Scan) (creased : Bool) : Prop :=
  creased = false → (∀ i, ∃ e₀, NorthEdge (w.seed i) w.a w.b w.J e₀) →
    w.Located ∧ w.SinkLocated

def Ready (w : Scan) (K : Set (V 3)) (creased : Bool) : Prop :=
  ∀ i, Healthy (w.seed i) w.L w.a w.b creased w.J K

namespace Route

variable (r : w.Route K) {creased : Bool}
include r

lemma feed [EdgeFacts] [Sheet.RayAPI]
    (hs : w.Ready K false) (hl : w.Locators false)
    (he : Ev (Pin.Up w.g w.P K e)) : w.Feed K e := by
  choose e₀ hu hf using r.reflects he
  have hn (i) := (hs i).north _ (hu i) rfl
  have hed : w.Edges := fun i => (hn i).toHasEdge
  obtain ⟨hl, hq⟩ := hl rfl fun i => ⟨_, hn i⟩
  refine ⟨hed, hl, hq, he, r.crossing, fun i => ?_, ?_⟩
  · obtain ⟨p, q, hn', hp⟩ := (hn i).north
    have hv := (hn i).toValid
    rw [hn'.eq_poleS hv (hed.periodic i)] at hn'
    refine ⟨p, hn', ?_⟩
    change (w.ref i).phase _ _ = _ at hp
    rw [hp]
    refine ⟨hu i, ?_, fun s t ht => ?_⟩
    · exact ((hs i).crossing.cases_up (hu i)).elim Pin.Split.enclosed Pin.Tangency.enclosed
    · have h := hn'.sourcePole.orbit.pRay_phase hv 0 s
      rw [hp] at h
      simpa only [h] using hf i s t ht
  · refine r.strategy.imp_left fun h i =>
      (hs i).strictEdge_of_split (e := e₀ i) w.pos (w.template i).period ?_
    exact ((hs i).crossing.cases_up (hu i)).resolve_right (h i _)

lemma localized {loc : Set (V 3)}
    (hg : ∀ i, EGood (w.seed i) w.L w.a w.b creased w.J K loc)
    (he : Ev (Pin.Up w.g w.P K e)) :
    Ev (Pin.Trapped w.g (interior loc) e) := by
  have ht : Ev (∀ t, (pRay w.g 0 e t).1 ∈ interior loc) := by
    refine ev_forall.mpr fun t => ?_
    obtain ⟨i, s, u, hu, rfl⟩ := w.split @t
    obtain ⟨_, he₀, hf⟩ := r.reflects he i
    exact (hf s u hu).fst.mem
      (isOpen_interior.mem_nhds (((hg i).localized _ he₀).pos_mem s))
  filter_upwards [ht, he] with _ ht he
  exact ⟨he.unit, fun _ => ⟨he.goes _, fun u _ => (Pin.cage_tx ..).mpr (ht u)⟩⟩

variable [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI]

lemma tracks (hs : w.Ready K false) (hl : w.Locators false)
    (hu : Ev (∃ e, Pin.Up w.g w.P K e)) :
    w.Display w.actual ∧ w.FollowsSink w.south := by
  obtain ⟨_, he⟩ := ev_exists.mp hu
  exact (r.feed hs hl he).persists.2

lemma healthy (hs : w.Ready K creased) (hl : w.Locators creased) :
    Ev (Healthy w.g w.P w.a w.b creased w.J K) := by
  have hn : Ev (∀ e, Pin.Up w.g w.P K e → creased = false → NorthEdge w.g w.a w.b w.J e) := by
    refine ev_forall.mpr fun e => ev_imp.mpr fun he => ev_imp.mpr fun h => ?_
    obtain rfl := ev_const.mp h
    exact (r.feed hs hl he).persists.1
  filter_upwards [r.crossing, hn] with _ hc hn
  exact ⟨hc, hn⟩

lemma good {loc : Set (V 3)}
    (hg : ∀ i, EGood (w.seed i) w.L w.a w.b creased w.J K loc)
    (hl : w.Locators creased) :
    Ev (EGood w.g w.P w.a w.b creased w.J K loc) := by
  have hs : w.Ready K creased := fun i => (hg i).toHealthy
  have ht : Ev (∀ e, Pin.Up w.g w.P K e → Pin.Trapped w.g (interior loc) e) :=
    ev_forall.mpr fun _ => ev_imp.mpr (r.localized hg)
  have hb : Ev (∀ e, Pin.Up w.g w.P K e → creased = false →
      ∀ s x, w.actual.r s x ∈ Ioo 0.14 0.18) := by
    refine ev_forall.mpr fun e => ev_imp.mpr fun he => ev_imp.mpr fun h => ?_
    obtain rfl := ev_const.mp h
    refine (r.feed hs hl he).persists.2.1.bounds fun i => ?_
    obtain ⟨_, he₀, -⟩ := r.reflects he i
    exact (hg i).bounds _ he₀ rfl
  filter_upwards [r.healthy hs hl, ht, hb] with _ h ht hb
  exact ⟨h, ht, hb⟩

end Route

lemma reflects_trapped (hk : PinZone w.a w.b K) (he : Ev (Pin.Trapped w.g K e)) (i) :
    ∃ e₀, Pin.Trapped (w.seed i) K e₀ ∧
      Sheet.Follows (w.mark e) (w.seam i) (pRay (w.seed i) 0 e₀) := by
  obtain ⟨_, hU, hw⟩ := w.weak i
  exact EdgePass.follows_trapped hw.toLite hk.compact (hk.sub.trans hU) he

structure Wrapped (w : Scan) (K : Set (V 3)) : Prop where
  zone : PinZone w.a w.b K
  plus (i) : ∃ e, Pin.Tangency (w.seed i) w.L K e ∧
    ∃ U, (∀ t, Through (w.seed i) U 0 e t) ∧
      Plus uf (fun _ => shift (w.seam i) w.g)
        (fun _ => w.c.shift (w.seam i)) (w.seed i) U

lemma Wrapped.wrap (h : w.Wrapped K) :
    Pin.Wrap w.g w.P K w.c w.L where
  setup := w.setup.mono fun hs => hs.pin h.zone
  period := w.corr_period
  periods := w.periods
  frozen i := by
    obtain ⟨_, hU, hw⟩ := w.weak i
    obtain ⟨_, ht, hp⟩ := h.plus i
    exact ⟨_, _, _, (w.template i).pin h.zone, ht, tendsto_const_nhds,
      ⟨_, h.zone.sub.trans hU, hw.toLite⟩, hp⟩

lemma Wrapped.route [Pin.WrapAPI] (h : w.Wrapped K) : w.Route K where
  crossing := h.wrap.crossing
  strategy := .inr h.wrap.order
  reflects he i := by
    obtain ⟨e₀, ht, -⟩ := h.plus i
    obtain ⟨e', he', hf⟩ := reflects_trapped h.zone (he.mono fun he => he.toTrapped) i
    obtain rfl := ht.uniq _ he'
    exact ⟨_, ht.toUp, hf⟩

end Scan

lemma NorthEdge.south [Sheet.RayAPI] [EdgeFacts]
    {g : Met} {P a b : ℝ} {J : ℕ} {e : Phase} (hn : NorthEdge g a b J e)
    (hs : EdgeSetup g P a b J) :
    Continuous ((edge g a b).poleS g) ∧ Function.Periodic ((edge g a b).poleS g) P := by
  have hp := hn.periodic hs.pos hs.period
  obtain ⟨_, _, hn', -⟩ := hn.north
  rw [← hn'.eq_poleS hn.toValid hp]
  exact ⟨(hn'.sinkPole.orbit.cd hn.raw).continuous, (hn'.periodic hn.toValid hp abs_one).2⟩

/-! ## Fixed seed and weak repeats -/

namespace Scan

variable [EdgeFacts] {w : Scan} (he : ∀ i, w.seed i = w.seed 0)
include he

lemma located_fixed (h : HasEdge (w.seed 0) w.a w.b w.J) : w.Located := by
  have hp := (h.periodic w.pos (w.template 0).period).sheet
  refine ⟨w.ref 0, ?_, fun i => ?_⟩
  · filter_upwards [w.periods] with _ hp'
    obtain ⟨n, hP⟩ := hp'
    rw [← hP]
    simpa only [zsmul_eq_mul, Int.cast_natCast] using Sheet.shift_zsmul hp n
  · simp only [ref, he i]
    refine h.locates.change ?_
    filter_upwards with _
    rw [Sheet.shift_zero]
    simpa only [seam, zsmul_eq_mul] using (Sheet.shift_zsmul hp i).symm

lemma locators_fixed [Sheet.RayAPI] {creased : Bool} : w.Locators creased := by
  intro _ hn
  obtain ⟨_, hn⟩ := hn 0
  obtain ⟨hc, hp⟩ := hn.south (w.template 0)
  refine ⟨located_fixed he hn.toHasEdge, w.sink₀ 0, ?_, fun i => ?_⟩
  · filter_upwards [w.periods] with _ hp'
    obtain ⟨n, hP⟩ := hp'
    rw [← hP, ← nsmul_eq_mul]
    exact hp.nsmul n
  · simp only [sink₀, ref, he i]
    intro s t ht
    refine (ht.map_nhds hc.continuousAt).congr ?_
    filter_upwards with _
    simpa only [seam, zsmul_eq_mul] using (hp.zsmul i t).symm

end Scan

namespace EdgeRepeat

variable {g : Hy Met} {P : Hy ℝ} {c : Hy Corr} {g₀ : Met} {P₀ a b : ℝ} {J : ℕ}
    (h : EdgeRepeat g P c g₀ P₀ a b J)

def scan (h : EdgeRepeat g P c g₀ P₀ a b J) : Scan where
  a := a
  b := b
  J := J
  L := P₀
  g := g
  c := c
  P := P
  high := False
  seed := fun _ => g₀
  template _ := h.seed
  setup := h.setup
  periods := h.periods
  corr_period := h.corr_period
  corr_reg := h.corr_high
  weak := h.weak
  higher _ := False.elim

lemma route [Pin.WrapAPI] {K : Set (V 3)} {e : Phase} (hk : PinZone a b K)
    (ht : Pin.Tangency g₀ P₀ K e) (hp : PinPlus g c g₀ P₀ e) :
    h.scan.Route K :=
  Scan.Wrapped.route ⟨hk, fun i => ⟨_, ht, hp i⟩⟩

variable [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI] [Pin.WrapAPI]
include h

lemma repeat_impl : EdgeRepeatStability g P c g₀ P₀ a b J where
  strict he := by
    obtain ⟨he, d⟩ := Scan.strict (w := h.scan) (fun _ => he)
      (Scan.located_fixed (fun _ => rfl) he.toHasEdge)
    exact ⟨he, d.tracks, d.ordinary⟩
  healthy hk he ht hp := (h.route hk ht hp).healthy (fun _ => he)
    (Scan.locators_fixed (fun _ => rfl))
  good hk he ht hp := (h.route hk ht hp).good (fun _ => he)
    (Scan.locators_fixed (fun _ => rfl))
  tracking hk he ht hp hu := by
    have d := ((h.route hk ht hp).tracks (fun _ => he) (Scan.locators_fixed (fun _ => rfl)) hu).1
    exact ⟨d.tracks, d.ordinary⟩
  follows hk ht he i := by
    obtain ⟨_, he₀, hf⟩ := Scan.reflects_trapped (w := h.scan) hk he i
    obtain rfl := ht.uniq _ he₀
    exact hf

end EdgeRepeat

/-! ## Fixed-period strong convergence -/

lemma edge_strong {ι : Type} {l : Filter ι} {gi : ι → Met} {g : Met} {U : Set (V 4)}
    (ho : IsOpen U)
    (hh : TendsCOn 2 l gi g U)
    (hs : ∀ x ∈ U, Sliced (g x))
    (hi : ∀ᶠ i in l, ∀ x ∈ U, Sliced (gi i x)) :
    Plus l gi (fun _ => Corr.unit) g U := by
  refine plus_of_tends (baseLimit_of_sliced ho hh hs fun _ hz => ?_) hh
  filter_upwards [tendsto_fst.eventually hi,
    tendsto_snd.eventually (ho.eventually_mem hz)] with _ h hz
  exact h _ hz

namespace EdgeLimit

section

variable {g : Hy Met} {g₀ : Met} {P a b : ℝ} {J : ℕ}
    (h : EdgeLimit uf @g g₀ P a b J)
include h

lemma shifted (i : Hy ℤ) : Ev (g = shift (i * P) g) :=
  (show Ev (EdgeSetup g P a b J) from h.setup).mono fun hs => by
    rw [← zsmul_eq_mul]
    exact (Sheet.regionShift_zsmul hs.period _).symm

lemma plus :
    ∃ U, shell a b ⊆ U ∧ Plus uf @g (fun _ => Corr.unit) g₀ U := by
  obtain ⟨_, ho, hs, hh, h₀, hi⟩ := h.strong
  exact ⟨_, hs, edge_strong ho
    (fun _ hx => (hh _ hx).of_le (by exact_mod_cast show 2 ≤ J + 5 by omega)) h₀ hi⟩

def scan : Scan where
  a := a
  b := b
  J := J
  L := P
  g := g
  c := Corr.unit
  P := P
  high := True
  seed := fun _ => g₀
  template _ := h.seed
  setup := h.setup
  periods := ev_const.mpr ⟨1, by simp⟩
  corr_period := ev_const.mpr rfl
  corr_reg := ev_const.mpr fun _ _ => Corr.regular_unit _ _
  weak i := by
    obtain ⟨_, hs, hp⟩ := h.plus
    exact ⟨_, hs, (hp.congr (h.shifted i) (Eventually.of_forall fun _ => rfl)).toWeak⟩
  higher i _ := by
    obtain ⟨_, -, hs, hh, -⟩ := h.strong
    refine ⟨fun _ hx => (hh _ (hs hx)).uf_congr fun _ _ => ?_, ev_const.mpr rfl⟩
    exact (h.shifted i).mono fun he => congrFun he _

lemma convergence (d : h.scan.Display h.scan.actual) :
    EdgeConvergence uf @g g₀ a b J := by
  have hi := d.higher 0 trivial
  rw [Scan.seam_zero] at hi
  simp only [Sheet.Tracks, Sheet.shift_zero] at hi
  exact hi

variable {K : Set (V 3)} (hk : PinZone a b K)
include hk

lemma upper_limit {e : Hy Phase} (he : Ev (Pin.Up g P K e)) :
    ∃ e₀, Pin.Up g₀ P K e₀ ∧ Near (𝓝 e₀) e := by
  obtain ⟨_, hs, hp⟩ := h.plus
  exact Pin.Limits.up_limit hk.compact (hk.sub.trans hs) hp.toLite he

lemma reflects {e : Hy Phase} (he : Ev (Pin.Up g P K e)) (i : Hy ℤ) :
    ∃ e₀, Pin.Up g₀ P K e₀ ∧ Sheet.Follows (pRay g 0 e) (i*P) (pRay g₀ 0 e₀) := by
  obtain ⟨e₀, he₀, hn⟩ := h.upper_limit hk he
  obtain ⟨e', he', hf⟩ := Scan.reflects_trapped (w := h.scan) hk
    (he.mono fun he => he.toTrapped) i
  have hn' : Near (𝓝 e') e := by
    have hc := hf.center
    rw [he'.at_zero] at hc
    refine hc.congr ?_
    filter_upwards [h.setup, he] with _ hs he
    change pRay g 0 e (i*P) = e
    simpa only [zero_add, zsmul_eq_mul, he.at_zero] using (he.periodic_impl hs.period).zsmul i 0
  obtain rfl := hn.unique hn'
  exact ⟨_, he₀, hf⟩

lemma clear (hc : Pin.Clear g₀ P K) : Ev (Pin.Clear g P K) := by
  obtain ⟨_, hs, hp⟩ := h.plus
  exact Pin.Limits.clear hk.compact (hk.sub.trans hs) hp.toLite hc

lemma split {e : Phase} (hc : Pin.Split g₀ P K e) : Ev (∃ e', Pin.Split g P K e') := by
  obtain ⟨_, hs, hp⟩ := h.plus
  exact Pin.Limits.split hk.compact (hk.sub.trans hs) hp.toWeak hc h.seed.pos
    (h.setup.mono fun _ hs => hs.period)

lemma wrapped {e : Phase} (ht : Pin.Tangency g₀ P K e) : h.scan.Wrapped K := by
  obtain ⟨_, hs, hp⟩ := h.plus
  refine ⟨hk, fun i => ⟨_, ht, _, fun t => ?_,
    hp.congr (h.shifted i) (Eventually.of_forall fun _ => rfl)⟩⟩
  exact (ht.stays t).mono (hk.sub.trans hs)

lemma route [Pin.WrapAPI] (hc : Pin.Crossing g₀ P K) : h.scan.Route K := by
  rcases hc with hc | ⟨_, hs⟩ | ⟨_, ht⟩
  · exact ⟨(h.clear hk hc).mono fun hc => .inl hc, h.reflects hk,
      .inl fun _ _ ht => ht.not_clear hc⟩
  · exact ⟨(h.split hk hs).mono fun hs => .inr (.inl hs), h.reflects hk,
      .inl fun _ _ ht => ht.not_split hs⟩
  · exact (h.wrapped hk ht).route

variable [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI] [Pin.WrapAPI]

lemma north (hs : Healthy g₀ P a b false J K) (hu : Ev (∃ e, Pin.Up g P K e)) :
    EdgeConvergence uf @g g₀ a b J ∧
      Sheet.Follows ((edge g a b).poleS g) 0 ((edge g₀ a b).poleS g₀) := by
  obtain ⟨d, ht⟩ := (h.route hk hs.crossing).tracks (fun _ => hs)
    (Scan.locators_fixed (fun _ => rfl)) hu
  have hh := ht 0
  rw [Scan.seam_zero] at hh
  exact ⟨h.convergence d, hh⟩

omit hk in
lemma absolute : EdgeStability uf @g g₀ P a b J where
  strict he := by
    obtain ⟨he, d⟩ := Scan.strict (w := h.scan) (fun _ => he)
      (Scan.located_fixed (fun _ => rfl) he.toHasEdge)
    exact ⟨he, h.convergence d⟩
  healthy hk he := (h.route hk he.crossing).healthy (fun _ => he)
    (Scan.locators_fixed (fun _ => rfl))
  good hk he := (h.route hk he.crossing).good (fun _ => he)
    (Scan.locators_fixed (fun _ => rfl))
  converges hk hs _ hu := (h.north hk hs hu).1
  upper hk hc he₀ he := by
    obtain ⟨_, hu, hn⟩ := h.upper_limit hk he
    obtain rfl := hc.unique_up hu he₀
    exact hn
  split hk hs := h.split hk hs
  clear hk hc := h.clear hk hc

end

variable {ι : Type} {l : Filter ι} {g : ι → Met} {g₀ : Met} {P a b : ℝ} {J : ℕ}
    (h : EdgeLimit l g g₀ P a b J)
include h

lemma near {x : Hy ι} (hx : Near l x) :
    EdgeLimit uf (fun _ => g x) g₀ P a b J where
  seed := h.seed
  setup := hx.tendsto.eventually h.setup
  strong := by
    obtain ⟨_, ho, hs, hh, h₀, hi⟩ := h.strong
    exact ⟨_, ho, hs, fun _ hy => (hh _ hy).reindex hx.tendsto, h₀, hx.tendsto.eventually hi⟩

variable [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI] [Pin.WrapAPI]

lemma stability_impl [l.IsCountablyGenerated] : EdgeStability l g g₀ P a b J where
  strict he := by
    refine ⟨eventually_iff_near.mpr (fun _ hx => ((h.near hx).absolute.strict he).1), ?_⟩
    rintro ⟨s, y⟩ hy
    exact TendsCAt.of_near (he.high s hy) fun _ hx => ((h.near hx).absolute.strict he).2 _ hy
  healthy hk hs := eventually_iff_near.mpr fun _ hx => (h.near hx).absolute.healthy hk hs
  good hk hs := eventually_iff_near.mpr fun _ hx => (h.near hx).absolute.good hk hs
  converges hk hs he hu := by
    rintro ⟨s, y⟩ hy
    exact TendsCAt.of_near ((hs.north _ he rfl).high s hy) fun _ hx =>
      (h.near hx).absolute.converges hk hs he (hx.tendsto.eventually hu) _ hy
  upper {K e} _ hk hc he hu := tendsto_iff_near.mpr fun x hx =>
    (h.near hx).absolute.upper (e := fun _ => e x) hk hc he (hx.tendsto.eventually hu)
  split hk hs := eventually_iff_near.mpr fun _ hx => (h.near hx).absolute.split hk hs
  clear hk hc := eventually_iff_near.mpr fun _ hx => (h.near hx).absolute.clear hk hc

end EdgeLimit

theorem edge_transfer [EdgeFacts] [Lor.PathTheory] [ReachAPI] [Sheet.RayAPI]
    [Sheet.TransferAPI] [Sheet.DynamicsAPI] [Sheet.BridgeAPI] [Pin.WrapAPI] :
    EdgeTransfer where
  stability h := h.stability_impl
  repeating h := h.repeat_impl

end Geometry
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.edge_transfer

section
namespace Pin

open Bichar Ultra
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-! ## Positive-action directions through tangency -/

variable {g : Met} {K : Set (V 3)} {P : ℝ} {e : Phase} {D : Device}

lemma Tangency.device [DeviceAPI] (ht : Tangency g P K e) :
    ∃ D : Device, D.Centered g P (cage K) e := by
  have hsub : cage (interior K) ⊆ interior (cage K) :=
    fun _ hz => mem_interior_iff_mem_nhds.mpr (continuous_sp.continuousAt
      (mem_interior_iff_mem_nhds.mp hz))
  obtain ⟨D, -, -, hd⟩ := ht.exists_centered ((ht.enclosed.stays P).mono hsub)
    (-e.2) (by rw [dotProduct_neg, rad_eq_one.mp ht.unit]; norm_num)
  exact ⟨D, hd⟩

variable {G : ℝ → Met} {x : ℝ} {U : Set (V 4)}

/-- Positive direction condition for a shot-based reading at a pin.
Evaluate the external variation form on each generator velocity. -/
def Warmer (G : ℝ → Met) (x P : ℝ) (e : Phase) : Prop :=
  ∀ t ∈ Icc 0 P,
    let z := event (G x) 0 e t
    let v := tang (G x z) (ray (G x) 0 e t).2
    0 < bil (varMet G x 1 z) v v

lemma Warmer.action_pos (hw : Warmer G x P e) (hP : 0 < P)
    (he : Lives (G x) 0 e P)
    (hc : Along (G x) 0 e P (fun z => FamilyAt 2 G (x,z))) :
    0 < action (G x) (varMet G x 1) 0 e P := by
  have hp (t) (ht : t ∈ Icc 0 P) :
      0 < actionRate (G x) (varMet G x 1) t (ray (G x) 0 e t) := by
    have hd := (he.sub (Icc_subset_uIcc ht)).finish
    exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (aff_neg hd.1.sliced hd.2) two_pos)) (hw t ht)
  have h0 := left_mem_Icc.mpr hP.le
  refine intervalIntegral.integral_pos hP ?_
    (fun t ht => (hp t (Ioc_subset_Icc_self ht)).le) ⟨0, h0, hp 0 h0⟩
  exact (he.continuous_actionRate (fun _ ht =>
    (cd_varMet (k := 1) (hc _ ht).cd 1).continuousAt)).mono Icc_subset_uIcc

lemma Device.Armed.read_action [DeviceAPI] (hd : D.Armed (G x) P 1 U)
    (hc : ∀ z ∈ interior U, FamilyAt 2 G (x,z)) :
    ((D.state (G x) P).2 ⬝ᵥ D.dir) * deriv (fun t => D.read (G t) P) x =
      action (G x) (varMet G x 1) 0 (D.state (G x) P) P := by
  let e := D.state (G x) P
  have he := hd.path_state.lives
  have ha : Along (G x) 0 e P (fun z => FamilyAt 2 G (x,z)) :=
    fun _ ht => hc _ (hd.path_state.mem _ ht)
  rw [deriv, hd.fderiv_read (P := fun _ => P) (fun _ h => (hc _ h).sliced_near)
    (fun _ h => (hc _ h).cd) contDiffAt_const]
  have cd : ContDiffAt ℝ 1 (fun t => ray (G t) 0 e P) x :=
    (he.cd_param le_rfl (by decide) ha).comp (f := fun t => (t, 0, e, P)) x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hv := Lives.variation_curve (a := id) (e := fun _ => e) he ha
    (hasDerivAt_id x) (hasDerivAt_const x 0) (hasDerivAt_const x e) (hasDerivAt_const x P)
    ((hasDerivAt_const x P).tx
      (cd.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt.fst)
  simp only [id_eq, show ray (G x) 0 e P = _ from hd.endpoint_state,
    dot_tx, cov, sp_wav, mul_zero, zero_add, Prod.fst_zero, dotProduct_zero] at hv
  exact hv

lemma Device.Centered.deriv_neg [DeviceAPI] (hd : D.Centered (G x) P U e)
    (hP : 0 < P) (hc : ∀ z ∈ interior U, FamilyAt 2 G (x,z))
    (hw : Warmer G x P e) :
    deriv (fun t => D.read (G t) P) x < 0 := by
  rw [← hd.state_eq] at hw
  have hp := hw.action_pos hP hd.path_state.lives
    (fun _ ht => hc _ (hd.path_state.mem _ ht))
  rw [← hd.read_action hc] at hp
  by_contra! h
  exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hd.sign_state.le h)

/-! ## Insulation by availability of clear metrics

A narrow perturbation, proportional to the squared lapse, avoids any
cutoffs. Positive action shows it moves through a tangency in the
clearing direction.
-/

namespace Narrow

open Geometry

def tip (M : Mat 4 4) : Mat 4 4 :=
  sliceLapse M ^ 2 • Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1)

def family (g : Met) (t : ℝ) : Met := fun z => g z + t • tip (g z)

lemma zero : family g 0 = g := by funext; simp [family]

lemma period (hp : shift P g = g) (t : ℝ) : shift P (family g t) = family g t := by
  change family (shift P g) t = _
  rw [hp]

variable {z : V 4} {t a b : ℝ}

lemma form_tip (M : Mat 4 4) (v : V 4) :
    bil (tip M) v v = sliceLapse M ^ 2 * (v 0)^2 := by
  simp [tip, smul_bil, bil_vecMulVec, sq]

lemma form (v : V 4) : bil (family g t z) v v =
    bil (g z) v v + t * (sliceLapse (g z) ^ 2 * (v 0)^2) := by
  rw [family, add_bil, smul_bil, form_tip]

lemma sliced (hs : Sliced (g z)) (ht : t < 1) : Sliced (family g t z) := by
  refine sliced_of_pos (u := sliceFlow (g z))
    (hs.isSymm.add (Matrix.IsSymm.smul (Matrix.IsSymm.smul ?_ _) _)) ?_ ?_
  · ext i j
    exact mul_comm ..
  · rw [form, hs.bil_sliceFlow, hs.sliceFlow_zero, mul_one, one_pow, mul_one]
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_neg.mpr (mul_lt_of_lt_one_left (pow_pos hs.lapse_pos _) ht)
  · intro v hv hn
    rw [form, hv, sq 0, mul_zero, mul_zero, mul_zero, add_zero]
    exact (sliced_iff_pos.mp hs).2 v hv hn

lemma radial (hs : Sliced (g z)) (hr : RadialAt g z) (ht : t ∈ Ico 0 1) :
    RadialAt (family g t) z := by
  intro v hv
  obtain ⟨hv, hv0⟩ := (sliced hs ht.2).causal_iff.mp hv
  rw [form] at hv
  exact hr v (hs.causal_iff.mpr ⟨(le_add_of_nonneg_right (mul_nonneg ht.1
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))).trans hv, hv0⟩)

lemma joint_cd (hz : Regular g z) : ContDiffAt ℝ 2 (Function.uncurry (family g)) (t,z) := by
  have hm := hz.cd.comp (t,z) (f := Prod.snd) contDiffAt_snd
  exact hm.add (contDiffAt_fst.smul (((hm.sliceLapse hz.sliced).pow 2).smul contDiffAt_const))

lemma regular (hz : Regular g z) (ht : t < 1) : Regular (family g t) z where
  cd := (joint_cd hz).comp z (contDiffAt_const.prodMk contDiffAt_id)
  sliced_near := hz.sliced_near.mono fun _ hs => sliced hs ht

lemma setup (hs : Geometry.Setup g a b) (ht : t ∈ Ico 0 1) :
    Geometry.Setup (family g t) a b where
  inner_nonneg := hs.inner_nonneg
  lt := hs.lt
  reg _ hz := regular (hs.reg _ hz) ht.2
  inflow ha _ hz he := radial (hs.reg _ hz).sliced (hs.inflow ha _ hz he) ht
  outflow _ hz he := radial (hs.reg _ hz).sliced (hs.outflow _ hz he) ht

lemma var : varMet (family g) 0 1 z = tip (g z) := by
  change deriv (fun t => family g t z) 0 = _
  have hd := (((hasDerivAt_id (0:ℝ)).smul_const (tip (g z))).const_add (g z)).deriv
  rw [one_smul] at hd
  exact hd

lemma warmer (he : Trapped g K e) : Warmer (family g) 0 P e := by
  intro t _
  dsimp only
  rw [var, zero, form_tip, tang, tx_zero, one_pow, mul_one]
  exact pow_pos (he.goes t).finish.1.sliced.lapse_pos _

lemma positive_family (hz : Regular g z) : FamilyAt 2 (family g) (0,z) where
  cd := joint_cd hz
  sliced_near := by
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds zero_lt_one),
      continuousAt_snd.eventually hz.sliced_near] with _ ht hs
    exact sliced hs ht

lemma tends {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l (𝓝 0))
    (hz : Regular g z) :
    TendsCAt 2 l (fun i => family g (t i)) g z := by
  conv => arg 4; rw [← zero (g := g)]
  exact ((tendsCAt_const ht).prodMk tendsCAt_id).andThen (joint_cd hz).tendsCAt

lemma pin_setup (hs : Pin.Setup g P K) (ht : t < 1) : Pin.Setup (family g t) P K where
  pos := hs.pos
  period := period hs.period _
  compact := hs.compact
  regular _ hz := regular (hs.regular _ hz) ht

lemma clear [DeviceAPI] [SignAPI]
    (hs : Pin.Setup g P K) (he : Tangency g P K e) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ¬∃ f, Trapped (family g t) K f := by
  obtain ⟨D, hd⟩ := he.device
  have hd' := hd
  rw [← zero (g := g)] at hd'
  have hn := hd'.deriv_neg hs.pos
    (fun _ hz => positive_family (hs.regular _ (interior_subset hz))) (warmer he.toTrapped)
  have hn' : ∀ᶠ t in 𝓝[>] (0 : ℝ), D.read (family g t) P < 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsGT_le_nhdsNE _
      ((differentiableAt_of_deriv_ne_zero hn.ne).hasDerivAt.tendsto_slope_zero.eventually
        (gt_mem_nhds hn))] with t (ht : 0 < t) hl
    simpa only [zero_add, hd'.read_zero, sub_zero, smul_eq_mul,
      inv_mul_lt_iff₀ ht, mul_zero] using hl
  suffices h : ∀ᶠ t in 𝓝 (0 : ℝ), D.Signed (family g t) P K by
    filter_upwards [hn', h.filter_mono nhdsWithin_le_nhds] with _ hn hs
    exact hs.neg hn
  refine eventually_iff_near.mpr fun t ht => ?_
  have ht' : Ev (t < 1) := ht.mem (Iio_mem_nhds zero_lt_one)
  have ho : IsOpen {z | Regular g z} := isOpen_iff_mem_nhds.mpr fun _ hz => Regular.eventually hz
  refine hd.signed hs he (ht'.mono fun h => pin_setup hs h) tendsto_const_nhds
    (U := {z | Regular g z}) (fun _ hz => hs.regular _ hz)
    (edge_strong ho (fun _ hz => tends ht.tendsto hz)
      (fun _ hz => Regular.sliced hz) ?_)
  filter_upwards [ht'] with _ h
  exact fun _ hz => sliced (Regular.sliced hz) h

end Narrow

open Geometry

lemma trapped_at_zero {t : ℝ} (he : ∀ u, Through g (cage K) t e u) :
    Trapped g K (pRay g t e 0) :=
  ⟨(he 0).lives.rad_pRay, fun u => (he 0).p_iff.mpr (he u)⟩

theorem isolation_api [DeviceAPI] [SignAPI] :
    IsolationAPI where
  widen_shell ht hs hP hp hc hca hbd hr := by
    have hb := ht.here
    exact (Shoulders.extension ⟨hs, hP, hp, hc, hca, hb.1.trans hb.2, hbd, hr⟩).tangency ht
  pinned {g a b P} _ ht hs hP hp := by
    constructor
    · intro t f hf
      have he := ht.uniq _ (trapped_at_zero hf)
      rw [← he, (hf 0).lives.p_comp (hf t).lives, pRay_self]; rfl
    · have hs' : Pin.Setup g P (ring3 a b) :=
        ⟨hP, hp, ring3_compact .., hs.regular⟩
      have hp' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ico 0 1 := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact ⟨ht.1.le, ht.2⟩
      obtain ⟨t, ht, hn⟩ := exists_seq_forall_of_frequently
        (hp'.and (Narrow.clear hs' ht)).frequently
      refine ⟨fun n => Narrow.family g (t n), fun x hx => ?_, fun n =>
        ⟨Narrow.setup hs (hn n).1, fun _ => congrFun (Narrow.period hp _) _,
         fun _ _ h => (hn n).2 ⟨_, trapped_at_zero h⟩⟩⟩
      have hr := hs.regular x hx
      refine (Narrow.tends (ht.mono_right nhdsWithin_le_nhds) hr).tendsto.cone_ofSlice hr.sliced ?_
      filter_upwards [tendsto_snd.eventually hr.sliced_near] with z hz
      exact (Narrow.sliced hz (hn z.1).1.2).isSymm

end Pin
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Pin.isolation_api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
