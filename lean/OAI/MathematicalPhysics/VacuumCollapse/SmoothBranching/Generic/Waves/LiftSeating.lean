module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.LiftHem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.GenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Actual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericMusicHigh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Wardrobe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Entrance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingPrime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld

/-!
# Geometry and setup for the generic probe lift

Prepares deployments, cap, windows and narrow pair data with a
fixed observation range. See Cd3, Cf.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Set Filter Ultra Stab Cal Stab.Laser Stab.Laser.Ray Wedge
open Packet
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Weyl.Fast

sb_fix_matrix

open Metric

/-! ## Single interaction

The core task: turn a linked model wave over a single pair, with
its two packets and the geometric preparations, into a probe with
exact signal profile. We specify it now to separate this from the
finite selections needed to serve all interactions.
-/

/-- Pair data. -/
structure Seat where
  arena : Arena
  p : Page
  c : Choir
  M : Mold
  e : V 4
  r : ℝ
  δ : ℝ
  α : ℝ
  l : Pose
  l' : Pose
  d : Deployment
  d' : Deployment
  g : DuoSet c
  g' : DuoSet c
  i : Fin 2
  i' : Fin 2
  sig : PairSignal
  f : Hy Field
  df : Variations c

def Guard (u : Arena) (p : Page) (δ : ℝ) (l : Pose) :=
  let s := u.star p
  ∀ n ∈ u.env.circuit.nodes, ∀ t ∈ Icc 0 s.P,
    s.site.program.bridgePoint s.site.shell.i n t ∉ l.tube s.site.shell δ

namespace Seat

variable (t : Seat)

abbrev env := t.arena.env
abbrev θ := t.env.θ
abbrev shot := t.arena.star t.p
abbrev s := t.shot.toShow
abbrev τ := t.shot.toTake
abbrev sh := t.s.site.shell
abbrev h := t.arena.panel
abbrev U := ball t.e t.r
abbrev Ω := ball t.e (t.r / 4)
abbrev S := hush t.sh t.δ t.l t.l'

abbrev a : Hy Single := t.g.single t.i
abbrev b : Hy Single := t.g'.single t.i'
abbrev da := t.g.variation t.i
abbrev db := t.g'.variation t.i'

/-- Released square, formed from just the two page pulses. -/
def q : HC (Params t.arena.B) :=
  rz t.arena.a (t.p, 0) t.a.1 t.b.1

def play : HC (Shot t.θ t.arena.n t.arena.B) :=
  t.arena.a.play t.q

abbrev σ : HC (Take t.θ) := t.play.toTake
abbrev change : HC (V t.arena.n) := t.play.delta - t.shot.delta
abbrev cols : Fin t.arena.n → Page := fun i => t.arena.a.recipe.wires i

variable [Tracks]

abbrev mode := t.c.metric t.τ
abbrev synth : HC (Sample → Mat 4 4) :=
  t.sig.synthetic t.c.r t.g.carrier t.g'.carrier t.τ.I t.mode t.i t.i'

abbrev ink : HC (Body t.θ) := model t.τ t.a t.b t.f

abbrev vocalInk (j : Fin t.c.n) (w : ℂ) : HC (Body t.θ) :=
  modeModel t.τ (t.c.voice j) w (t.da j) (t.db j) (t.df j)

/-- One side of a pair. -/
structure Side (l : Pose) (d : Deployment) (g : DuoSet t.c) (i : Fin 2) : Prop where
  valid : d.Valid t.env true t.s l
  tree : Packet.tree t.s l d t.α ⊆ l.tube t.sh t.δ
  guard : Guard t.arena t.p t.δ l
  page : PageOK t.arena.R (g.single i).1
  stamp : Stamp t.s t.M (Packet.tree t.s l d t.α) (g.single i).2
  backs : Backs t.s t.M t.c (Packet.tree t.s l d t.α) t.U
    (g.carrier.signal t.c.r i) (g.single i).2 (g.variation i)
  exit : Exit t.s t.M l d t.α (g.single i).2
  active : ∀ x ∈ t.U, g.carrier.Active x

/-- Setup for the single interaction. -/
structure Ready [Cut] [Stadium] : Prop where
  arena : t.arena.Good
  page : t.arena.Has t.p
  choir : t.c.OK t.τ
  built : t.M.Built t.s.ref
  narrow : Extension.Narrow t.M
  separate : Extension.Separate t.M t.d t.d' t.α
  pos : 0 < t.r
  diam : 2*t.r ≤ t.s.P
  gap : ∀ x ∈ t.U, t.sh.sheet.gap x < 0
  left : t.Side t.l t.d t.g t.i
  right : t.Side t.l' t.d' t.g' t.i'
  link : Link t.s t.M t.c t.α t.l t.l' t.d t.d' t.U t.g t.g' t.sig t.i t.i' t.f t.df
  active : ∀ x ∈ t.U, t.sig.Active x

/-- Realization goal for each seat. The wave trial may differ from
the actual dress play, but only by a tiny error (including through
the mixed interaction coefficient). -/
def Realized :=
  Path (t.p, 0) t.q ∧
  ∃ v : HC (t.h.Space × Tensor 0 t.h.M),
    t.h.Extra t.arena.G (t.arena.choir t.c) t.p t.q v ∧
    Ev (OnCube duo (v.1.2 = (t.arena.G (t.p, 0)).2)) ∧
    Tube duo t.τ.I t.S (t.h.metric v.1) ∧
    Tube duo t.mode t.S (unmask v.2) ∧
    Ev (OnCube duo (∀ x ∈ t.Ω,
      t.h.metric v.1 x = t.synth (0, x) ∧
      unmask v.2 x = K ^ t.c.r • fderiv ℝ t.synth (0, x) (1, 0)))

end Seat

/-! ## Preparations -/

variable {u : Arena} {p : Page} {c : Choir} {e : V 4}
private abbrev host (u : Arena) (p : Page) := (u.star p).toShow
private abbrev scene (u : Arena) (p : Page) := (u.star p).site.shell
local notation "stage" => host u p
local notation "shell₀" => scene u p

lemma presented [Stage] [Stadium] [Costumer] [Cusp.Engine] [Tracks] [Gear.Climate]
    [Wardrobe] [PrimedAPI] (hu : u.Good) (hp : u.Has p) :
    Rendered u.env true (u.star p).toShow :=
  (hu.dress.primed hp).rendered

open Deployment

private structure Launch (u : Arena) (p : Page) (l : Pose) (d : Deployment) : Prop where
  valid : d.Valid u.env true (u.star p).toShow l
  page : (d.fleet (u.star p).toShow l).page (u.star p).toTake 0 ⊆ Page.box u.R

section

variable [Stadium] [SiteCore] [SiteData] [Entrance] (hu : u.Good) (hp : u.Has p)
  {l : Pose} {d : Deployment} {fr : Fin 2 → V 4}

include hu hp

private lemma base106 (x : V 4) (hx : rad (sp x) < 0.106) :
    (stage).I x = (stage).site.i x := (hu.chamber hp (hx.le.trans (by norm_num))).symm

private lemma launch [Stage] [DeployAPI] (hs : Rendered u.env true stage)
    (hl : Eligible u p e l fr) : ∃ d, Launch u p l d := by
  obtain ⟨_, d⟩ := DeployAPI.any hs hl.valid
  have h : Page.box u.R ∈ 𝓝 (address stage l) := by
    rw [←d.address_copy (stage).I (base106 hu hp)]
    exact mem_interior_iff_mem_nhds.mp (hu.label hp (subset_closure hl.gallery)).box
  obtain ⟨_, d', -, r⟩ := DeployAPI.deploy hs hl.valid h zero_lt_one
  exact ⟨_, d', subset_trans subset_closure r⟩

private lemma tag_eq (hd : Launch u p l d) :
    u.tag p c l.e (sp (l.q shell₀ l.e)) =
      c.symbol (address stage l) (grad (d.ink stage l) (address stage l)) := by
  have h := hd.valid.ink_event (stage).I (base106 hu hp)
  have e₀ : u.label p l.e (sp (l.q shell₀ l.e)) =
      (address stage l, grad (d.ink stage l) (address stage l)) := by
    have h' := Classical.epsilon_spec (Exists.intro _ h)
    exact tendsto_nhds_unique h'.tendsto h.tendsto
  simp only [Arena.tag, e₀]

end

private lemma narrow [Stadium] [SiteCore] [SiteData] [Entrance] [HeaderFace]
    (hu : u.Good) (hp : u.Has p) {M : Mold} {δ : ℝ}
    (h : M.Tight (stage).ref δ) (hδ : δ ≤ 0.004) :
    Extension.Narrow M := by
  intro x hx
  have b := ((hu.site hp).header.front.band (x 0) (angle (sp x))).2
  have g : rad (sp x) - (shell₀).sheet.r (x 0) (angle (sp x)) < δ :=
    h.thin (show M.f x < 2 from hx).le
  change (shell₀).sheet.r _ _ < _ at b
  exact (sub_lt_iff_lt_add.mp g).trans ((add_lt_add_of_le_of_lt hδ b).trans (by norm_num))

private lemma ev_music [Stadium] [SiteCore] [SiteData] [Entrance] [Tracks] [MusicAPI]
    (hu : u.Good) (hp : u.Has p) (hc : c.OK (stage).toTake) :
    ∀ᶠ lo in atBot, ∀ M : Mold, M.lo = lo → Packet.Music stage M c := by
  obtain ⟨R, r⟩ := MusicAPI.plays hu hp
  filter_upwards [clears_eventually r.pos (hu.story hp).aligned.valid.weights] with lo hl
  rintro M rfl
  exact ⟨hc, fun i => (r.ordinary (hc i) hp).wind, fun i w =>
    let sing := r.ordinary (hc i) hp
    sing.input (fun _ => hl.self_of_nhds _ (sing.support _)) _⟩

variable {ι : Type} {l : ι → Pose} {d : ι → Deployment}
  {fr : ι → Fin 2 → V 4}

private lemma mold [Finite ι] [Stadium] [SiteCore] [SiteData] [Entrance] [Tracks]
    [Stage] [MusicAPI] [HeaderFace] [Cusp.Engine] [Gear.Climate] [StageAPI]
    (hu : u.Good) (hp : u.Has p) (hs : Rendered u.env true stage)
    (hc : c.OK (stage).toTake) (hd : ∀ i, Launch u p (l i) (d i)) :
    ∃ M : Mold, Vocal stage (stage).toTake M ∧ Extension.Narrow M ∧
      Packet.Music stage M c ∧ ∀ i, Setup u.env true stage M (l i) (d i) := by
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 0.004 ∧ ∀ i, δ < (d i).ε :=
    eventually_nhdsWithin_of_eventually_nhds ((eventually_le_nhds (by norm_num)).and
      (eventually_all.mpr fun i => eventually_lt_nhds (hd i).valid.positive))
  have hh : ∀ᶠ hi in atTop, ∀ i, (d i).cost < hi := eventually_all.mpr fun _ => eventually_gt_atTop _
  have hl : ∀ᶠ lo in atBot, ∀ i, lo < -(d i).cost := eventually_all.mpr fun _ => eventually_lt_atBot _
  obtain ⟨hi, hv, high⟩ := (hs.exists_vocal.and hh).exists
  obtain ⟨lo, ⟨hw, low⟩, mu⟩ := ((hv.and hl).and (ev_music hu hp hc)).exists
  obtain ⟨δ, ⟨hδ, e⟩, pos⟩ := (he.and self_mem_nhdsWithin).exists
  obtain ⟨M, v, rfl, rfl, b, -, t, -⟩ := hw δ pos
  exact ⟨M, v, narrow hu hp t hδ, mu _ rfl, fun i =>
    ⟨(hd i).valid, b.trans (e i), high i, low i⟩⟩

variable {M : Mold} {r δ α : ℝ}

lemma deep {θ : Turf} {s : Show θ} (b : M.Built s.ref) {x : V 4}
    (hx : s.site.shell.sheet.gap x ≤ 0) : x ∈ M.cap (-1) := by
  obtain ⟨_, hp, h⟩ := b.margin
  exact (h _ (hx.trans hp.le)).trans (by norm_num)

private lemma look_shrink {l : Pose} {s : Shell} {w : Window} {U : Set (V 4)}
    (h : w.Ready s l 2) (ho : IsOpen U) (he : l.e ∈ U) (hs : U ⊆ w.cloud) :
    Window.Ready s l 2 {w with cloud := U} := by
  refine ⟨ho, fun hx => h.cd (hs hx), fun hx => h.wav (hs hx), h.rate, ?_, h.emits, h.value, h.grad⟩
  rintro x (rfl|⟨_, _, a, b⟩)
  · exact he
  exact absurd (a.trans b) (by norm_num)

private lemma windows [Finite ι] (hd : ∀ i, Launch u p (l i) (d i))
    (b : M.Built (stage).ref) (hl : ∀ i, Eligible u p e (l i) (fr i))
    (he : (shell₀).sheet.gap e < 0) {a : ℝ} (ha : 0 < a) :
    ∃ r > 0, 2*r ≤ (stage).P ∧ (∀ x ∈ ball e r, (shell₀).sheet.gap x < 0) ∧
      (∀ i, Cloud stage M (l i) (d i) (ball e r) a) ∧
      (∀ i, ∀ x ∈ closure (ball e r), x 0 < (l i).z 0) ∧
      ∃ w, Zone u p e l (ball e (r/4)) w ∧ (∀ i, (w i).phase = shaft stage (l i) (d i)) := by
  choose W hW using fun i => (hd i).valid.window b (by norm_num : (0:ℝ)<2) ha
  have P : 0 < (stage).P := b.ok.aligned.pos
  have h : ∀ᶠ x in 𝓝 e, (shell₀).sheet.gap x < 0 ∧
      ∀ i, x ∈ (W i).cloud ∧ x 0 < (l i).z 0 :=
    (b.ok.setting.valid.radGraph_reg.eventually_neg trivial he).and
      (eventually_all.mpr fun i =>
        ((hW i).ready.isOpen.eventually_mem (by rw [←(hl i).event]; exact (hW i).ready.event)).and
          ((continuous_apply 0).continuousAt.eventually (eventually_lt_nhds (hl i).before)))
  obtain ⟨r₀, p₀, h₀⟩ := nhds_basis_closedBall.eventually_iff.mp h
  let r := min r₀ ((stage).P / 2)
  have hr : 0 < r := lt_min p₀ (half_pos P)
  have sub : closure (ball e r) ⊆ closedBall e r₀ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left ..))
  have ev (i) : (l i).e ∈ ball e (r/4) := by
    rw [(hl i).event]; exact mem_ball_self (by positivity)
  have sb : ball e (r/4) ⊆ ball e r := ball_subset_ball (by linarith only [hr])
  have g : ∀ x ∈ ball e r, (shell₀).sheet.gap x < 0 :=
    fun _ hx => (h₀ (sub (subset_closure hx))).1
  refine ⟨r, hr, (le_div_iff₀' (by norm_num)).mp (min_le_right ..), g, fun i => ?_,
    fun i _ hx => ((h₀ (sub hx)).2 i).2, fun i => {(W i) with cloud := ball e (r/4)}, ?_, fun i => (hW i).phase⟩
  · obtain ⟨η, hη, v⟩ := (hW i).view
    exact ⟨isOpen_ball, by rw [closure_ball _ hr.ne']; exact isCompact_closedBall _ _,
      fun _ hx => deep b (h₀ (sub hx)).1.le, sb (ev i), η, hη,
      fun _ hx => v _ (subset_closure ((h₀ (sub hx)).2 i).1)⟩
  · exact ⟨mem_ball_self (by positivity), isOpen_ball, fun _ hx => g _ (sb hx), fun _ => rfl,
      fun i => look_shrink (hW i).ready isOpen_ball (ev i) fun _ hx =>
        ((h₀ (sub (subset_closure (sb hx)))).2 i).1⟩

private lemma guard_width [Finite ι] (hl : ∀ i, Eligible u p e (l i) (fr i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ i, Guard u p δ (l i) := by
  have h : ∀ᶠ δ in 𝓝 (0:ℝ), δ ≤ ε ∧ ∀ i, Guard u p δ (l i) := by
    refine (eventually_le_nhds hε).and (eventually_all.mpr fun i => ?_)
    obtain ⟨η, hη, g⟩ := (hl i).safe
    exact (eventually_le_nhds hη).mono fun _ h _ hn _ ht h' =>
      g _ hn _ ht ((l i).tube_mono _ h h')
  have h' : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ ε ∧ ∀ i, Guard u p δ (l i) :=
    Eventually.and self_mem_nhdsWithin (h.filter_mono nhdsWithin_le_nhds)
  exact h'.exists

private lemma aperture [Finite ι] [Stage] [Extension.API] (hs : Rendered u.env true stage)
    (hd : ∀ i, Launch u p (l i) (d i)) (b : M.Built (stage).ref) (hδ : 0 < δ) :
    ∃ α > 0, (∀ i, tree stage (l i) (d i) α ⊆ (l i).tube shell₀ δ) ∧
      (∀ i j, (l i).Pair shell₀ (l j) →
        (l i).SingleHit (cap true) shell₀ (l j) →
        Extension.Separate M (d i) (d j) α) := by
  refine Eventually.exists (f := 𝓝[>] (0:ℝ)) ?_
  refine Eventually.and self_mem_nhdsWithin (Eventually.and
    (eventually_all.mpr fun i => (hd i).valid.tree hδ)
    (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_))
  exact eventually_all.mpr fun h => eventually_all.mpr fun h' =>
    Extension.API.separate hs b (hd i).valid (hd j).valid h h'

private lemma hush_mono {ε : ℝ} (h : δ ≤ ε) (s : Shell) (l l' : Pose) :
    hush s ε l l' ⊆ hush s δ l l' := by
  rintro x (⟨g, hx⟩ | hx)
  · exact .inl ⟨g, fun e => hx (union_subset_union (l.tube_mono s h) (l'.tube_mono s h) e)⟩
  exact .inr hx

private lemma tube_mono {s : Finset ℕ} {g : Bichar.Met} {S S' : Set (V 4)} {v : HC Bichar.Met}
    (h : Tube s g S v) (hs : S' ⊆ S) : Tube s g S' v :=
  ⟨h.root, h.agrees.mono fun e _ hi _ hx => e hi _ (hs hx)⟩

private def axis (u : Arena) (p : Page) (g : DuoSet c) (T : M2) : Axis u :=
  ⟨fun i => u.a.release (p + step • (g.single i).1, u.a.solve (p, 0)), g.carrier, T⟩

private lemma left_axis (t : Seat) (T : M2) [UIdx] :
    vertex {0} t.q = (axis t.arena t.p t.g T).vertex t.i := by
  simp [Seat.q, rz, vertex, mark, axis, Seat.a]

private lemma right_axis (t : Seat) (T : M2) [UIdx] :
    vertex {1} t.q = (axis t.arena t.p t.g' T).vertex t.i' := by
  simp [Seat.q, rz, vertex, mark, axis, Seat.b]

/-- Reduction of generic probe generation to the individual realization
problem. Asks for all pairs of poses that have isolated interaction, at
one common width and with common choices for each participating pose.

Order matters: a window with phase description, **then** arbitrary
final narrowing. No attempt to take a limit of the realizations as
the width goes to zero is needed. The model carriers on each side give
all the required profiles. The path vertices on-axis depend only on their
own carrier; the synthetic fields (including even on-axis ones) are allowed
to depend on the pair. -/
theorem generate_of_realize [Cusp.Engine] [Gear.Climate] [Costumer] [Stage] [Tracks]
    [Cut] [Stadium] [SiteCore] [SiteData] [Entrance] [Wardrobe] [PrimedAPI]
    [HeaderFace] [StageAPI] [MusicAPI] [DeployAPI] [BeamAPI] [Extension.API]
    (play : ∀ t : Seat, t.Ready → t.Realized) : GenAPI := by
  constructor
  intro u p c ι _ e l fr hu hp hc he hl
  have hs := presented hu hp
  choose d hd using fun i => launch hu hp hs (hl i)
  obtain ⟨M, v, n, mu, setup⟩ := mold hu hp hs hc hd
  obtain ⟨_, ha, beam⟩ :=
    BeamAPI.generic hs v mu setup (fun i => (hl i).event) (fun i => (hl i).frame)
  obtain ⟨r, hr, diam, gap, cloud, before, w, z, shaft_eq⟩ := windows hd v.built hl he ha
  refine ⟨_, w, z, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, le, guard⟩ := guard_width hl hε
  obtain ⟨α, hα, trees, sep⟩ := aperture hs hd v.built hδ
  obtain ⟨G, hG⟩ := beam cloud before α hα
  choose T hT eq using fun i => (hG.single i).tag
  have sub : ball e (r/4) ⊆ ball e r := ball_subset_ball (by linarith only [hr])
  refine ⟨fun i => axis u p (G i) (T i), fun i => ?_, fun {i j} pair hit => ?_⟩
  · have s : (w i).cloud ⊆ ball e r := (z.cloud i).symm ▸ sub
    have b := hG.single i
    refine ⟨hT i, ?_, fun _ hx => b.active _ (s hx), ?_, ?_, (hl i).event ▸ b.flash⟩
    · rw [←(hl i).event, tag_eq hu hp (hd i)]
      exact eq i
    · rw [shaft_eq i]; exact fun _ hx => b.phase _ (s hx)
    · exact fun _ hx out => b.muted _ (s hx) fun h => out ((l i).tube_mono _ le (trees i h))
  obtain ⟨sig, s⟩ := hG.pair pair hit
  refine ⟨sig, fun _ hx => s.active _ (sub hx), fun _ hx out => s.muted _ (sub hx) (fun h =>
    out (.inl ((l i).tube_mono _ le (trees i h.1)))), (hl i).event ▸ s.flash, ?_⟩
  intro k k'
  obtain ⟨f, df, link⟩ := s.link k k'
  let t : Seat :=
    ⟨u, p, c, M, e, r, δ, α, l i, l j, d i, d j, G i, G j, k, k', sig, f, df⟩
  have side (i k) : t.Side (l i) (d i) (G i) k :=
    let b := hG.single i
    let a := b.good k
    ⟨(hd i).valid, trees i, guard i, ⟨a.size, a.page.mono fun h => h.trans (hd i).page⟩,
      a.stamp, b.backs k, b.exit k, b.active⟩
  obtain ⟨path, y, extra, same, h1, h2, h3⟩ := play t
    ⟨hu, hp, hc, v.built, n, sep _ _ pair hit, hr, diam, gap, side i k, side j k', link, s.active⟩
  have h := hush_mono le (u.star p).site.shell (l i) (l j)
  exact ⟨t.q, y, path, left_axis t (T i), right_axis t (T j), extra, same, tube_mono h1 h, tube_mono h2 h, h3⟩

end

/-! ## Chart and geometry of a seat -/

namespace Seat

open Set Filter Ultra Stab Cal Wedge Packet
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Weyl.Fast

sb_fix_matrix

variable [Cut] [Stadium] [Tracks] [Stage] [Cusp.Engine] [SiteCore] [SiteData] [Costumer] [Gear.Climate]

/-- Background facts and letter. -/
structure Live (t : Seat) : Prop extends t.Ready where
  story : Story t.env true t.s
  site : SiteGood t.env true t.s.site
  keyed : Keyed t.env t.s.site t.shot.cmd
  rendered : Rendered t.env true t.s
  dress : Attired t.env t.arena.a t.arena.s t.arena.R t.arena.U t.arena.V
  letter : Letter t.arena.a t.arena.U (t.p, 0) t.a t.b t.q

lemma Ready.live [Wardrobe] [PrimedAPI] [Entrance] [ActualAPI] {t : Seat}
    (h : t.Ready) : t.Live :=
  ⟨h, h.arena.story h.page, h.arena.site h.page, h.arena.keyed h.page,
    presented h.arena h.page, h.arena.dress,
    ActualAPI.letter h.arena.dress.chart h.page h.left.page h.right.page⟩

namespace Live
open scoped Ultra.UPar

variable {t : Seat} (h : t.Live)
include h

lemma on : t.τ.On := (h.dress.chart.air h.page).on
lemma turf : t.θ.Valid := h.on.valid
lemma stable : t.τ.Stable := h.dress.stable h.page
lemma tuned : t.τ.Tuned t.shot.cmd.rack := h.dress.tuned h.page

lemma path : Path (t.p, 0) t.q where
  root := h.letter.root
  page n _ hs := by
    obtain ⟨_, e, b⟩ := (h.letter.boxed.fst n).coeff (.of_forall (fun [_] => hs))
    exact Budget.Bound.trans (.of_le (.of_forall (apply_nonneg _ _)) e) b
  r := Probe.regular h.letter.boxed.snd

lemma fixed : Ev (OnCube duo ((t.arena.G t.q).2 = (t.arena.G (t.p, 0)).2)) :=
  h.letter.z.mono fun he _ hs => (he hs).trans (h.dress.chart.z _ h.page).symm

lemma cast : Cast t.τ t.a t.b t.cols t.σ t.change := h.letter.cast

lemma job : t.h.j = t.shot.cmd.job := (h.dress.chart.cast _ h.page).job.symm
lemma kit : t.h.kit = t.shot.cmd.kit := (h.dress.chart.cast _ h.page).kit.symm

lemma env : t.h.j = t.env.job t.sh.P := h.job.trans h.keyed.job
lemma circuit : t.h.j.c = t.env.circuit := by rw [h.env]; rfl
lemma period : t.h.j.P = t.τ.P := by rw [h.env]; exact h.story.period.symm

lemma depth : t.h.M = t.θ.J + 4*t.θ.a + 150 + 20 := by
  rw [Panel.M, h.env]
  change t.env.design.J + _ + _ + _ = _
  rw [h.story.legit.depth]
  rfl

lemma headroom : t.h.M + 1 ≤ t.θ.xt / 10000 := by
  rw [h.depth, Turf.xt]
  upar at h.turf.tower

lemma precise : t.h.M ≤ precision t.θ := by
  have hh := h.headroom
  unfold precision
  unfold Turf.xt at hh
  omega

lemma red_gap {x : V 4} (e : sp x = (t.sh.red (x 0)).1) :
    t.sh.sheet.gap x = 0 :=
  (show t.sh.sheet.pt (x 0) (t.sh.src (x 0)) = x by
    change tx _ (t.sh.red (x 0)).1 = x
    rw [←e, tx_sp]) ▸ h.built.ok.setting.valid.gap_pt _ _

lemma gap_s {x : V 4} (hx : x ∈ t.S) : t.sh.sheet.gap x ≤ 0 :=
  hx.elim And.left (fun e => (h.red_gap e).le)

lemma cap_s : t.S ⊆ t.M.cap (-1) :=
  fun _ hx => deep h.built (h.gap_s hx)

lemma cap_u : t.U ⊆ t.M.cap (-1) :=
  fun _ hx => deep h.built (h.gap _ hx).le

lemma periodic [HeaderFace] (x : V 4) : x ∈ t.S ↔ x + tx t.τ.P 0 ∈ t.S := by
  rw [show t.τ.P = t.sh.P from h.story.period]
  have p : t.sh.sheet.shift t.sh.P = t.sh.sheet := h.site.header.setting.periodic.sheet
  have g : t.sh.sheet.gap (x + tx t.sh.P 0) = t.sh.sheet.gap x := by
    refine Eq.trans ?_ (congrArg (fun h => h.gap x) p)
    simp only [Geometry.Sheet.gap, RadGraph.gap, RadGraph.base, sp_add, sp_tx,
      add_zero, Pi.add_apply, tx_zero]
    rfl
  have red : t.sh.red (x 0 + t.sh.P) = t.sh.red (x 0) := by
    have e : t.sh.src (x 0 + t.sh.P) = t.sh.src (x 0) := h.site.header.periodic_src _
    rw [Shell.red, e]
    exact congrArg (fun h => h.phase (x 0) (t.sh.src (x 0))) p
  have tube (l : Pose) : x + tx t.sh.P 0 ∈ l.tube t.sh t.δ ↔ x ∈ l.tube t.sh t.δ := by
    rw [show tx t.sh.P 0 = Pose.step t.sh 1 by simp [Pose.step]]
    exact ⟨fun hx => by simpa using Pose.add_mem_tube hx (-1), fun hx => Pose.add_mem_tube hx 1⟩
  simp only [S, hush, mem_union, mem_ofPred, g, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero, red, tube]

lemma tight {x : V 4} (hx : x ∈ t.M.cap (-1)) : rad (sp x) < 0.112 :=
  h.narrow ((show t.M.f x < -1 from hx).trans (by norm_num))

private lemma agrees (z : V 4) (hz : z ∈ t.M.cap (-1)) :
    t.τ.I =ᶠ[𝓝 z] t.sh.i :=
  ((continuous_rad.comp continuous_sp).continuousAt.eventually
    (eventually_lt_nhds (h.tight hz))).mono fun _ h' =>
      (h.story.mantle.i _ (h'.le.trans (by norm_num))).symm

lemma bridge [SiteAssets] {n : Code.Node} (hn : n ∈ t.h.j.c.nodes)
    {u : ℝ} (hu : u ∈ Icc 0 t.h.j.P) :
    t.s.site.program.bridgePoint t.τ.I n u ∈ t.S := by
  rw [h.circuit] at hn
  rw [h.period] at hu
  have ha : u ∈ Icc 0 t.s.site.P := h.story.period ▸ hu
  have th : Bichar.Through t.sh.i (t.M.cap (-1)) 0 (t.s.site.program.bridge n) u :=
    ⟨(h.site.dag.bridge _ hn).lives.sub (Icc_subset_uIcc ha), fun v _ =>
      deep h.built (h.site.dag.inside _ hn v).le⟩
  have eq : t.s.site.program.bridgePoint t.τ.I n u = t.s.site.program.bridgePoint t.sh.i n u :=
    congrArg (fun x : Bichar.Phase => tx u x.1) (th.congr h.agrees).2
  rw [eq]
  exact .inl ⟨(h.site.dag.inside _ hn u).le,
    fun hx => hx.elim (h.left.guard _ hn _ hu) (h.right.guard _ hn _ hu)⟩

lemma closure_Ω : closure t.Ω ⊆ t.U :=
  Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith only [h.pos]))

lemma Ω_sub : t.Ω ⊆ t.U := subset_closure.trans h.closure_Ω

lemma wind [MusicAPI] (j : Fin t.c.n) :
    t.τ.Wind (t.c.voice j).z ((t.c.voice j).tag t.θ t.τ.tape) ((t.c.voice j).song t.τ) := by
  obtain ⟨_, m⟩ := MusicAPI.plays h.arena h.page
  exact (m.ordinary (h.choir j) h.page).wind

lemma windCube [MusicAPI] (j : Fin t.c.n) :
    WindCube t.τ (t.c.voice j) t.σ := by
  obtain ⟨_, m⟩ := MusicAPI.plays h.arena h.page
  have b := m.cube (h.choir j) h.path
  exact ⟨⟨_, h.choir j⟩, h.letter.mem.mono
    (fun e _ hi => (m.ordinary (h.choir j) (e hi)).wind), b.body, b.slice⟩

end Live

end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves
