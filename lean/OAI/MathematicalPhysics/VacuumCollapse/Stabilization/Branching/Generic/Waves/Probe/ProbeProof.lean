module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Probe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Probe.Bass
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DressingChanging
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Probe

open scoped Names

open_stabilization_methods

/-!
# Assembly of the two-parameter probes

* Prepare wedges, families of private beams, and normalized weight
  vectors, keeping the replica count independent of the poses, and
  the windows independent of the narrowing (`troupe`).
* Read off two-jet and high-jet conclusions on the played grid from
  field estimates through the wedge and from the matching.
* On an observation cloud the winning replica is alone; pass the
  demodulated signal there, including bounded jets, from the model
  beam to actual probes (`Troupe.report`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Set Filter Topology Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Cal
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast

sb_fix_matrix
open Packet

/-! ## Preparation -/

section
variable [Tracks] [Stage] [Cut] [Cusp.Engine] [Gear.Climate]

structure Troupe (e : Env) (s : Console e.θ) {N : ℕ} (v : Stack N)
    (w : Fin N → Bool → Window) (ε : ℝ) where
  valid : v.Valid e.farm (cap false) s.site.shell
  n : ℕ
  B : Finset Meter
  R : ℝ
  M : Mold
  a : Atelier e.θ n B
  kit : Kit e s R a M
  -- geometry
  d : Fin N → Bool → Deployment
  width : ℝ
  placed (j c) : (d j c).Placed s.toShow (v.pose j c) M v.δ width (w j c)
  ap : ℝ
  cover (j c) : tree s.toShow (v.pose j c) (d j c) ap ⊆ v.region s.site.shell ε
  alone {i j : Fin N} : i ≠ j → ∀ b c, ∀ x ∈ (w i b).cloud,
    x ∉ tree s.toShow (v.pose j c) (d j c) ap
  -- individual model packets
  g : Hy (Fin N → Bool → Bool → Single)
  k : Fin N → Bool → Ten ℝ
  lock (j c) :
    PBH.Lock s.toShow M ap (v.pose j c) (d j c) (v.target j c)
      c (w j c).cloud (fun b => g j c b) (k j c)
  f : Hy (Fin N → Bool → Bool → Field)
  contact (j) :
    PBH.Contact s.toShow M ap (v.pose j false) (v.pose j true) (d j false) (d j true)
      (v.pose j false).e (w j false).cloud (w j true).cloud
      (fun b => g j false b) (fun c => g j true c) (k j false) (k j true)
      (fun b c => f j b c)
  -- weights and winner
  h : Hy (Bool → Fin N → ℝ)
  i : Fin N
  wins :
    Wins R s.toTake M a
      (fun b j => g j false b) (fun c j => g j true c) (fun b c j => f j b c)
      (h false) (h true) i

end

section
variable {θ : Turf} {s : Show θ} {l l' : Pose} {d d' : Deployment} {M : Mold}
  {δ a b : ℝ} {w : Window}

lemma cloud (h : d.Placed s l M δ a w) (hle : a ≤ b) :
    Cloud s M l d w.cloud b where
  isOpen := h.ready.isOpen
  compact := h.compact
  inside _ hx := (show M.f _ < _ from (h.inside hx).1).trans (by norm_num)
  event := h.ready.event
  seen := by
    obtain ⟨η,hη,hv⟩ := h.view
    refine ⟨η,hη,fun _ hx => ?_⟩
    obtain ⟨_,hu,hz,q⟩ := hv _ hx
    exact ⟨_,hu,hz.trans_le hle,q⟩

def Apart (s : Show θ) (l l' : Pose) (d d' : Deployment) (a : ℝ) : Prop :=
  tree s l d a ∩ tree s l' d' a ∩ {x | rad (sp x) ≤ 0.1335} = ∅

lemma private_window (h : d.Placed s l M δ a w)
    (ha : Apart s l l' d d' a) (hb : b ≤ a) :
    ∀ x ∈ w.cloud, x ∉ tree s l' d' b := by
  obtain ⟨_,_,hv⟩ := h.view
  intro x hx hx'
  apply notMem_empty x
  rw [← ha]
  have hw := (hv _ (subset_closure hx)).wing
  exact ⟨⟨(d.fleet s l).skin_tree _ ((d.fleet s l).wing_skin _ hw),
    (d'.fleet s l').tree_mono hb hx'⟩, (h.small (subset_closure hx)).le.trans (by norm_num)⟩

end

variable {e : Env} {s : Console e.θ} {N : ℕ} {v : Stack N}
section
variable [Tracks] [Stage] [Cut] [Cusp.Engine] [Gear.Climate]
variable {n : ℕ} {B : Finset Meter} {R : ℝ} {a : Atelier e.θ n B} {M : Mold}
  {d : Fin N → Bool → Deployment}
variable (hv : v.Valid e.farm (cap false) s.site.shell)
  (hn : Enough s n B N)
include hv hn

lemma troupe_packets
    (kit : Kit e s R a M)
    (hd : ∀ j c, Setup e false s.toShow M (v.pose j c) (d j c))
    (hR : ∀ j c, (d j c).cost < R)
    {ap ε width : ℝ} {w : Fin N → Bool → Window}
    (hw : ∀ j c, (d j c).Placed s.toShow (v.pose j c) M v.δ width (w j c))
    (hc : ∀ j c, tree s.toShow (v.pose j c) (d j c) ap ⊆ v.region s.site.shell ε)
    (hp : ∀ {i j}, i ≠ j → ∀ b c, ∀ x ∈ (w i b).cloud,
      x ∉ tree s.toShow (v.pose j c) (d j c) ap)
    {g k}
    (packets : PBH.Family s.toShow M ap (Function.uncurry v.pose) (Function.uncurry d)
      (Function.uncurry v.target) Prod.snd (fun p => (w p.1 p.2).cloud) g k) :
    Nonempty (Troupe e s v w ε) := by
  have single j c := packets.packet (j,c)
  choose f hf using fun j => packets.pair (i := (j,false)) (j := (j,true))
    rfl rfl (hv.pair j) (hv.event j)
  let l : Bool → Hy (Bool → Fin N → Single) := fun c ↦ (fun b j => g (j,c) b)
  have page c b j : PageOK R (l c b j).1 := by
    have good := (single j c).good b
    have tail := (hd j c).valid.tail
    exact ⟨good.size, good.page.mono fun h _ hx =>
      Page.box_mono ((by norm_num : (0:ℝ) < 10).trans tail.cost)
        (hR _ _).le ((tail.paged _).box (subset_closure (h hx)))⟩
  obtain ⟨x,y,i,wins⟩ := hn kit.chart kit.room.built
    (l := l false) (r := l true) (f := fun b c j => f j b c)
    (page false) (page true) (fun _ _ j => (hf j).joined _ _)
    (fun b c i j ne => by
      obtain ⟨pair,apart⟩ := hv.privacy ne false true
      exact packets.apart (i := (i,false)) (j := (j,true)) pair apart b c)
  exact ⟨hv,n,B,R,M,a,kit,d,width,hw,ap,hc,hp,fun j c b => g (j,c) b,Function.curry k,
    single,fun j b c => f j b c,hf,fun c => if c then y else x,i,wins⟩

variable [BeamAPI] [DeployAPI]

lemma troupe_windows
    (kit : Kit e s R a M)
    (hd : ∀ j c, Setup e false s.toShow M (v.pose j c) (d j c))
    (hR : ∀ j c, (d j c).cost < R) :
    ∃ w, v.Ready s.site.shell w ∧ ∀ ε > 0, Nonempty (Troupe e s v w ε) := by
  obtain ⟨w₀,h₀,get⟩ := BeamAPI.pbh
    (l := Function.uncurry v.pose) (d := Function.uncurry d)
    (t := Function.uncurry v.target) Prod.snd kit.rendered kit.room
    (fun _ => hd _ _) (fun _ => hv.target _ _)
  have apart : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → ∀ b c,
      Apart s.toShow (v.pose i b) (v.pose j c) (d i b) (d j c) t := by
    simp only [eventually_all]
    intro i j ne b c
    obtain ⟨pair,apr⟩ := hv.privacy ne b c
    exact DeployAPI.apart kit.rendered (hd i b).valid (hd j c).valid pair apr
  obtain ⟨t,ht,sep⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT h₀)).and apart).exists
  choose w hw using fun j c => (hd j c).valid.window kit.room.built hv.pos ht.1
  refine ⟨w,fun j c => (hw j c).ready, fun ε hε => ?_⟩
  have covers : ∀ᶠ ap in 𝓝[>] (0:ℝ), ∀ j c,
      tree s.toShow (v.pose j c) (d j c) ap ⊆ v.region s.site.shell ε :=
    eventually_all.mpr fun j => eventually_all.mpr fun c =>
      ((hd j c).valid.tree hε).mono fun _ h _ hx => ⟨j,c,h hx⟩
  obtain ⟨ap,ha,hc⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ht.1)).and covers).exists
  obtain ⟨g,k,packets⟩ := get (U := fun p => (w p.1 p.2).cloud)
    (fun _ => cloud (hw _ _) ht.2) ap ha.1
  exact troupe_packets hv hn kit hd hR hw hc
    (fun ne b c => private_window (hw _ _) (sep _ _ ne b c) ha.2) packets

lemma troupe [Wedge.StageAPI]
    (hs : Rendered e false s.toShow) (ht : s.Tuned s.cmd.rack)
    (chairs : ∀ R > 0, ∃ (a : Atelier e.θ n B) (U W : Set (Stab.View B)), a.Chart s R U W ∧
      ∀ p : Hy Page, Near (𝓝 0) p → Port.Nudge e s.toShow (send a p).toShow) :
    ∃ w, v.Ready s.site.shell w ∧ ∀ ε > 0, Nonempty (Troupe e s v w ε) := by
  choose d hd using fun j c => DeployAPI.any hs (hv.valid j c)
  have costs : ∀ᶠ R in atTop, ∀ j c, (d j c).cost < R :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨R,hR,hc⟩ := ((eventually_gt_atTop 0).and costs).exists
  have eps : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ j c, δ < (d j c).ε :=
    eventually_all.mpr fun j => eventually_all.mpr fun c =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hd j c).positive)
  obtain ⟨δ,hδ,small⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and eps).exists
  obtain ⟨a,U,W,chart,nud⟩ := chairs R hR
  obtain ⟨hi,high,next⟩ := (costs.and (makeKit hs ht chart nud)).exists
  obtain ⟨lo,low,choose⟩ := ((eventually_lt_atBot (-R)).and next).exists
  obtain ⟨M,⟨k⟩,rfl,rfl,rad,-⟩ := choose δ hδ
  exact troupe_windows hv hn k (fun j c => ⟨hd j c, rad.trans (small j c),
    high j c, low.trans (neg_lt_neg (hc j c))⟩) hc

end

/-! ## Isolation on a face -/

lemma stamp {θ : Turf} {s : Show θ} {M : Mold} {S : Set (V 4)} {f}
    (hs : Stamp s M S f) {y : Hy (V 4)} (hy : Inside M y)
    (h : Ev (sp y = (s.site.shell.red (y 0)).1 ∨ y ∉ S)) :
    Still (precision θ) f.uncurry y := by
  obtain ⟨_,hu,hi⟩ := hy
  have cap : Ev (y ∈ M.cap 1) := hi.mono fun he => (show M.f _ < _ from he).trans hu.2
  by_cases hr : Ev (sp y = (s.site.shell.red (y 0)).1)
  · refine still_iff.mpr ⟨(hs.jet cap trivial).cd,?_⟩
    have e : Ev (jnorm (precision θ) f.uncurry y = 0) := by
      filter_upwards [cap,hr,hs.red] with i hc hr h0 using h0 y hc hr
    ugrow [e]
  · apply Still.zero.congr
    filter_upwards [ev_not.mpr hr,h,cap,hs.support] with i nr h hc s
    exact s _ hc nr (h.resolve_left nr)

/-- With weight one on the winner, and other summands negligible, the
sum agrees with the winner. -/
lemma isolate {x : Hy (V 4)} {i : Fin N} {k : ℕ}
    {c : Hy (Fin N → ℝ)} {f : Hy (Fin N → Field)}
    (h : ∀ j, c j ≲[poly] 1) (hi : Ev (c i = 1))
    (hf : ∀ j, j ≠ i → Still k (f j).uncurry x) :
    Still k ((∑ j, c j • f j).uncurry - (f i).uncurry) x := by
  have g : Still k (∑ j ∈ Finset.univ.erase i, c j • (f j).uncurry) x :=
    still_sum fun j hj => (hf j (Finset.mem_erase.mp hj).1).smul (h j)
  apply g.congr
  filter_upwards [hi] with u he
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), he, one_smul]
  exact Eventually.of_forall fun y => by simp [Ground.uncurry, Finset.sum_apply]

variable {w : Fin N → Bool → Window} {ε : ℝ}

namespace Troupe

variable [Tracks] [Stage] [Cut] [Cusp.Engine] [Gear.Climate]
variable (p : Troupe e s v w ε)

def mono [UIdx] (side b : Bool) : Single :=
  wave (fun j => p.g j side b) (p.h side)

def mix [UIdx] (b c : Bool) : Field :=
  face (fun j => p.f j b c) (p.h false) (p.h true)

lemma hit (b c) :
    Hit p.R s.toTake p.M p.a (p.mono false b) (p.mono true c) (p.mix b c) :=
  p.wins.hit b c

def segment [UIdx] (b c : Bool) (t : Finset ℕ) : Field :=
  part t (p.mono false b) (p.mono true c) (p.mix b c)

def voice [UIdx] (b c : Bool) (t : Finset ℕ) (j : Fin N) : Field :=
  part t (p.g j false b) (p.g j true c) (p.f j b c)

def weight [UIdx] (t : Finset ℕ) (j : Fin N) : ℝ :=
  if t = {0} then p.h false j else if t = {1} then p.h true j
  else p.h true j * p.h false j

lemma segment_eq [UIdx] (b c t) :
    p.segment b c t = ∑ j, p.weight t j • p.voice b c t j := by
  simp only [segment, weight, voice, part, mono, wave, mix, face, Recipe.columns_apply,
    Prod.snd_sum, Prod.smul_snd]
  split_ifs <;> simp only [mul_smul]

lemma bounded (b j) : p.h b j ≲[poly] 1 := by
  have m : Modest (p.h b j) := by
    cases b
    · exact (p.wins.x_small.apply j).modest
    · exact (p.wins.y_small.apply j).modest
  unfold Modest at m; ugrow [m]

lemma playback {y : Hy (V 4)} {b c t}
    (hv : ∀ j, j ≠ p.i → Still (precision e.θ) (p.voice b c t j).uncurry y) :
    Still (precision e.θ) ((p.segment b c t).uncurry - (p.voice b c t p.i).uncurry) y := by
  simp only [segment_eq]
  refine isolate (fun j => ?_) ?_ hv
  · unfold weight
    split_ifs
    · exact p.bounded _ _
    · exact p.bounded _ _
    · ugrow [p.bounded true j, p.bounded false j]
  · filter_upwards [p.wins.one] with u h
    simp only [weight,h.1,h.2,mul_one,ite_self]

/-- Observation away from a given replica, or on red. -/
def Mute (y : V 4) (j : Fin N) : Prop :=
  sp y = (s.site.shell.red (y 0)).1 ∨
  ∀ side, y ∉ tree s.toShow (v.pose j side) (p.d j side) p.ap

variable {y : Hy (V 4)}

lemma mute (hy : Inside p.M y) {j} (hj : Ev (p.Mute y j)) (b c t) :
    Still (precision e.θ) (p.voice b c t j).uncurry y := by
  unfold voice part
  split_ifs
  · exact stamp ((p.lock j false).good b).stamp hy
      (hj.mono fun h => h.imp_right (· false))
  · exact stamp ((p.lock j true).good c).stamp hy
      (hj.mono fun h => h.imp_right (· true))
  · exact stamp ((p.contact j).stamp b c) hy
      (hj.mono fun h => h.imp_right fun hm z => hm false z.1)

lemma silent (hy : Inside p.M y)
    (he : Ev (sp y = (s.site.shell.red (y 0)).1 ∨ y ∉ v.region s.site.shell ε))
    (b c t) :
    Still (precision e.θ) (p.segment b c t).uncurry y :=
  have hm := fun j => p.mute hy (j := j)
    (he.mono fun h => h.imp_right fun hn side hj => hn (p.cover j side hj)) b c t
  ((p.playback (fun j _ => hm j)).add (hm p.i)).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm))

lemma loud (hy : Inside p.M y) {side} (he : Ev (y ∈ (w p.i side).cloud)) (b c t) :
    Still (precision e.θ) ((p.segment b c t).uncurry - (p.voice b c t p.i).uncurry) y :=
  p.playback fun _ ne => p.mute hy
    (he.mono fun h => .inr fun col => p.alone (Ne.symm ne) side col _ h) b c t

end Troupe

/-! ## Grid of actual probes -/

open SmoothBranching.Stab.Port Branching.Stab.Port SmoothBranching.Distr

namespace Troupe

variable [Tracks] [Stage] [Cut] [Cusp.Engine] [Gear.Climate]
variable (p : Troupe e s v w ε)

def push [UIdx] (side : Bool) : Option Bool → Page
  | none => 0
  | some b => step • (p.mono side b).1

def grid [UIdx] : Grid (Show e.θ) :=
  fun i j => (send p.a (p.push false i + p.push true j)).toShow

lemma cube [UIdx] (b c) [CIdx] :
    Grid.cube b c p.grid = sample p.a (p.mono false b) (p.mono true c) := by
  simp only [Grid.cube,grid,sample,pages,blend,zero_add,smul_zero,add_zero,mark]
  split_ifs <;> simp only [push, zero_smul]

lemma site [UIdx] (b c t) :
    Grid.coef t b c (siteGrid p.grid) =
    coef t (film p.a (p.mono false b) (p.mono true c)) := by
  unfold Grid.coef
  apply coef_congr
  intro z _
  exact congrArg (fun q : Show e.θ => q.site.i) (p.cube b c)

lemma base : Ev (Grid.base p.grid = s.toShow) := .of_forall <| by
  intro
  unfold Grid.base grid
  rw [push,push,zero_add,p.kit.zero]

lemma near (i j) : Near (𝓝 0) (p.push false i + p.push true j) := by
  have h side u : Near (𝓝 0) (p.push side u) := by
    cases u with
    | none => exact .const 0
    | some b =>
      cases side
      · exact (p.hit b b).left.near step_tiny
      · exact (p.hit b b).right.near step_tiny
  simpa only [zero_add] using (h false i).add (h true j)

lemma nudge (i j) : Nudge e s.toShow (p.grid i j) := p.kit.nudge _ (p.near i j)

lemma fixed : Ev (∀ i j, (p.grid i j).rates = s.rates) := by
  rw [Ev,eventually_all]
  intro i
  rw [eventually_all]
  intro j
  exact (p.kit.rows (p.near i j)).mono fun h => h.rates

lemma board [FamiliarAPI] [LoaderAPI] [Take.Loom] [StateAPI] (b c) :
    Take.Board poly s.P (box Grid.axes) (Grid.cube b c p.grid).toTake e.θ.roof := by
  simp only [cube]
  exact p.kit.board _ (pages_message (p.hit b c).left (p.hit b c).right)

variable {x : V 4} {side : Bool}

lemma in_cap (hx : s.site.shell.sheet.gap x ≤ 0) : x ∈ p.M.cap 0 :=
  let ⟨_,hp,h⟩ := p.kit.room.built.margin
  (h x (hx.trans hp.le)).trans (by norm_num)

lemma open_cap : IsOpen (p.M.cap 0) :=
  isOpen_lt p.kit.room.built.smooth.continuous continuous_const

lemma enlarge :
    p.M.D s.view (-2) (-2) ⊆ p.M.D s.view 2 2 :=
  p.M.D_subset p.kit.weights (by norm_num) (by norm_num)

lemma in_cloud (hx : x ∈ (w p.i side).cloud) :
    x ∈ p.M.D s.view 2 2 ∧ x ∈ p.M.cap 0 :=
  have h := (p.placed p.i side).inside (subset_closure hx)
  ⟨p.enlarge h, (show p.M.f x < _ from h.1).trans (by norm_num)⟩

section
variable [SiteCore] [SiteData] [StoryAPI] [HeaderFace]
include p

lemma red_gap (t) : s.site.shell.sheet.gap (tx t (s.site.shell.red t).1) = 0 :=
  let header := (StoryAPI.story p.kit.rendered.bare).posture.header
  header.setting.valid.gap_pt t (s.site.shell.src t)

variable [Frame.ReadingAPI]

lemma red_slot (t) : (s.frame t).X 0 = (s.site.shell.red t).1 := by
  have story := StoryAPI.story p.kit.rendered.bare
  have hr := story.aligned.facts.pRay_eq t
  rw [story.seam] at hr
  exact congrArg Prod.fst (hr.trans (story.posture.header.pRay_red 0 t))

lemma in_D (hx : s.site.shell.sheet.gap x ≤ 0)
    (hsp : sp x ≠ (s.site.shell.red (x 0)).1) :
    x ∈ p.M.D s.view 2 2 := by
  refine p.enlarge (p.kit.room.built.covers x hx fun hz => hsp ?_)
  change (s.frame (x 0)).inv (sp x) = 0 at hz
  rw [← p.red_slot, ← hz]
  exact ((p.kit.slot_ok _).X_inv _).symm

end

variable {j : ℕ} {t : Finset ℕ}

lemma frame_quiet (hj : j ≤ e.θ.a + 30) (y : Hy ℝ) :
    Grid.Quiet j (frameGrid p.grid) y := by
  intro t ht hn b c
  refine (still_iff.mp (Still.of_le ?_ (hj.trans p.kit.precision_ge))).2
  refine ((p.hit b c).frame ht hn y).congr (.of_forall ?_)
  intro
  have he : Grid.coef t b c (frameGrid p.grid) =
      coef t (sample p.a (p.mono false b) (p.mono true c)).frame :=
    coef_congr (fun _ _ => congrArg (fun q : Show e.θ => q.frame) (p.cube b c))
  rw [he]

variable {y : Hy (V 4)}

lemma inside (hy : Ev (y ∈ p.M.cap 0)) : Inside p.M y :=
  ⟨0,⟨by norm_num, by norm_num⟩,hy⟩

variable [PortableAPI] [Wedge.StageAPI]

lemma low (hy : Ev (rad (sp y) < 0.12)) : Grid.Low (e.θ.a + 30) (siteGrid p.grid) y := by
  intro _ ht _ b c
  simp only [site]
  have h := p.kit.film_low (p.hit b c).left (p.hit b c).right ht
    (hy.mono fun h => h.trans (by norm_num))
  exact (h.of_le (.of_forall p.kit.precision_ge)).bound

lemma still (hj : j ≤ e.θ.a + 30) (hy : Ev (y ∈ p.M.cap 0))
    (he : Ev (sp y = (s.site.shell.red (y 0)).1 ∨ y ∉ v.region s.site.shell ε))
    (ht : t ⊆ two) (hn : t.Nonempty) (b c) :
    Still j (Grid.coef t b c (siteGrid p.grid)) y := by
  simp only [site]
  exact (p.kit.film_still (p.hit b c) (p.inside hy)
    (fun _ _ _ => p.silent (p.inside hy) he _ _ _) t ht hn).of_le (hj.trans p.kit.precision_ge)

lemma red [SiteCore] [SiteData] [StoryAPI] [HeaderFace] (u : Hy ℝ) :
    Grid.Quiet (e.θ.a + 10) (siteGrid p.grid) (tx u (s.site.shell.red u).1) := by
  intro _ ht hn b c
  exact (still_iff.mp (p.still (by omega) (.of_forall (p.in_cap (p.red_gap u).le))
    (.of_forall (.inl (by simp))) ht hn b c)).2

variable [RegularityAPI]

lemma nice (hx : x ∈ p.M.D s.view 2 2) (hy : Near (𝓝 x) y)
    (ht : t ⊆ two) (b c) :
    Nice poly (Grid.coef t b c (siteGrid p.grid)) y := by
  simp only [site]
  exact p.kit.film_nice (p.hit b c).left (p.hit b c).right ht hx hy

variable [SiteCore] [SiteData] [StoryAPI] [HeaderFace] [Frame.ReadingAPI]

lemma soft (hx : s.site.shell.sheet.gap x ≤ 0) (hsp : sp x ≠ (s.site.shell.red (x 0)).1) :
    Beat.Soft (siteGrid p.grid) x :=
  fun _ ht b c => nice_CB (p.kit.open_D.mem_nhds (p.in_D hx hsp))
    (fun _ h _ hy => p.nice h hy ht b c)

lemma cb_silent (hx : s.site.shell.sheet.gap x ≤ 0)
    (hsp : sp x ≠ (s.site.shell.red (x 0)).1)
    (he : x ∉ closure (v.region s.site.shell ε))
    (ht : t ⊆ two) (hn : t.Nonempty) (b c) :
    ∃ d : Hy ℝ, d ≺[poly] 1 ∧ CB poly (Grid.coef t b c (siteGrid p.grid)) x d := by
  refine nice_silent (inter_mem (p.kit.open_D.mem_nhds (p.in_D hx hsp))
    (inter_mem (p.open_cap.mem_nhds (p.in_cap hx))
      (isClosed_closure.isOpen_compl.mem_nhds he))) ?_
  intro z hz y hy
  exact ⟨p.nice hz.1 hy ht b c, (p.still le_rfl (hy.open p.open_cap hz.2.1)
    ((hy.open isClosed_closure.isOpen_compl hz.2.2).mono
      (fun h => .inr (fun he => h (subset_closure he)))) ht hn b c).val⟩

theorem deform [FamiliarAPI] [LoaderAPI] [Take.Loom] [StateAPI] :
    Deform e s.toShow p.grid where
  base := p.base
  nudge := p.nudge
  board := p.board
  soft _ := p.soft
  low _ := p.low
  frame t _ ht hn b c := (p.frame_quiet le_rfl t _ ht hn b c).bound
  fixed := p.fixed
  red := p.red
  quiet := p.frame_quiet (by omega)

end Troupe

/-! ## Transfer of demodulated estimates

Value matching first, then interpolation against a bounded-jet model.
-/

section
variable {y : Hy (V 4)}

lemma nice_I : Nice poly (fun _ => Complex.I) y :=
  ⟨.of_forall contDiffAt_const,.const (.const _)⟩

lemma nice_neg {f : Hy (V 4 → ℝ)} (h : Nice poly f y) : Nice poly (-f) y :=
  ⟨h.smooth.mono (fun h => h.neg),h.jet.neg⟩

lemma osc_add (a b) : osc (a+b) = osc a * osc b := by
  simp only [osc,Complex.ofReal_add,neg_add,add_mul,Complex.exp_add]

lemma osc_unit (a) : ‖osc a‖ = 1 := by simp [osc, Complex.norm_exp]

lemma osc_smooth : ContDiff ℝ ∞ osc :=
  (Complex.ofRealCLM.contDiff.neg.mul contDiff_const).cexp

lemma osc_jet (u : Hy ℝ) : AllJetAt poly 1 osc u := by
  have h : AllJetAt poly 1 (fun t => osc (-u + t)) u :=
    .comp_add_left (-u) (.of_near osc_smooth.contDiffAt (by
      simp only [neg_add_cancel]
      exact .const 0))
  have g : AllJetAt poly 1 (fun _ => osc u) u := .const (by simp only [osc_unit]; exact .rfl)
  simpa only [one_mul, ← osc_add, add_neg_cancel_left] using g.mul h

lemma Nice.oscillate {φ : Hy (V 4 → ℝ)} (h : Nice poly φ y) :
    Nice poly (fun x => osc (K * φ x)) y where
  smooth := h.smooth.mono fun he =>
    osc_smooth.comp_contDiffAt y (contDiffAt_const.mul he)
  jet := by
    have g := h.jet.const_smul K_poly
    simp only [one_mul, smul_eq_mul] at g
    exact g.comp_left (osc_jet _)

def liftTen : Ten ℝ →L[ℝ] Ten ℂ :=
  ContinuousLinearMap.pi (fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))

structure Caught (y : Hy (V 4)) (f g : Hy (V 4 → Ten ℂ)) : Prop where
  nice : Nice poly f y
  eq : Generic.Close (f y) (g y)

namespace Caught

variable {f g f' g' : Hy (V 4 → Ten ℂ)}

lemma add (h : Caught y f g) (h' : Caught y f' g') : Caught y (f+f') (g+g') :=
  ⟨h.nice.add h'.nice,h.eq.add h'.eq⟩

lemma sub (h : Caught y f g) (h' : Caught y f' g') : Caught y (f-f') (g-g') :=
  ⟨h.nice.sub h'.nice,h.eq.sub h'.eq⟩

lemma smul {c : Hy (V 4 → ℂ)} (h : Caught y f g) (hc : Nice poly c y) :
    Caught y (fun x => c x • f x) (fun x => c x • g x) where
  nice := ⟨(hc.smooth.and h.nice.smooth).mono (fun h => h.1.smul h.2), by
    simpa only [one_mul, ContinuousLinearMap.lsmul_apply] using
      hc.jet.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) h.nice.jet⟩
  eq := by
    have he := h.eq
    unfold Generic.Close at *
    simp only [← smul_sub,norm_smul]
    ugrow [hc.jet.val,he]

lemma cb {U : Set (V 4)} (ho : IsOpen U) (hg : PBH.regular U g)
    (h : ∀ x ∈ U, ∀ y : Hy (V 4), Near (𝓝 x) y → Caught y f g)
    {x} (hx : x ∈ U) : CB .base f x 1 :=
  nice_transfer (ho.mem_nhds hx) fun _ hx _ hy =>
    ⟨(h _ hx _ hy).nice,hg _ (hy.open ho hx),(h _ hx _ hy).eq⟩

lemma leading {x : V 4} {k} (h : Caught x f g) (hg : Stack.leading g x k) :
    Stack.leading f x k := by
  have he := h.eq
  unfold Generic.Close at he
  unfold Stack.leading at *
  have hle : Ev (‖f x - liftTen k‖ ≤ ‖f x - g x‖ + ‖g x - liftTen k‖) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  change ‖g x - liftTen k‖ ≺ 1 at hg
  change ‖f x - liftTen k‖ ≺ 1
  ugrow [he,hg,hle]

end Caught
end

namespace Troupe

variable [Tracks] [Stage] [Cut] [Cusp.Engine] [Gear.Climate]
variable (p : Troupe e s v w ε)
open EAlg.Reduced

variable {side : Bool} {t : Finset ℕ} {x : V 4} {y : Hy (V 4)}

def recording [UIdx] (b c : Bool) (t : Finset ℕ) (x : V 4) : Ten ℂ :=
  Grid.coef t b c (fun i j => liftTen (encode (siteGrid p.grid i j x)))

def fieldCoef [UIdx] (b c : Bool) (t : Finset ℕ) : V 4 → Ten ℝ :=
  coef t (sound p.a (p.mono false b) (p.mono true c))

lemma sound_accurate (hy : Inside p.M y) (he : Ev (y ∈ (w p.i side).cloud))
    (ht : t ⊆ two) (hn : t.Nonempty) (b c) :
    Generic.Close (p.fieldCoef b c t y) ((p.voice b c t p.i).uncurry y) :=
  Close.trans (y := (p.segment b c t).uncurry y)
    ((p.hit b c).residual ht hn hy).val (p.loud hy he b c t).val

variable [PortableAPI] [Wedge.StageAPI]

lemma recorded (hy : Ev (West y)) (b c t) :
    Ev (p.recording b c t =ᶠ[𝓝 y] fun z => liftTen (p.fieldCoef b c t z)) := by
  have h := p.kit.west (p.hit b c).left (p.hit b c).right
  filter_upwards [h,hy] with u hw hy
  filter_upwards [west_nhds hy] with z hz
  rw [fieldCoef, coef_app,← coef_map]
  refine coef_congr (fun _ _ => ?_)
  change liftTen (encode ((Grid.cube b c p.grid).site.i z)) = _
  rw [p.cube]
  change liftTen (encode (film _ _ _ z)) = _
  rw [(hw z hz).1, encode_decode (hw z hz).2]

omit [PortableAPI] [Wedge.StageAPI] in
lemma nice_phase (hx : x ∈ (w p.i side).cloud) (hy : Near (𝓝 x) y) :
    Nice poly (w p.i side).phase y :=
  have ready := (p.placed p.i side).ready
  ⟨(hy.open ready.isOpen hx).mono (fun hz => ready.cd hz),.of_near (ready.cd hx) hy⟩

variable [RegularityAPI]

lemma caught (hx : x ∈ (w p.i side).cloud) (hy : Near (𝓝 x) y)
    (ht : t ⊆ two) (hn : t.Nonempty) (b c) :
    Caught y (p.recording b c t) (fun z => liftTen ((p.voice b c t p.i).uncurry z)) := by
  obtain ⟨hxD,hx0⟩ := p.in_cloud hx
  have hi := p.inside (hy.open p.open_cap hx0)
  have ng : Nice poly (p.fieldCoef b c t) y :=
    p.kit.sound_nice (p.hit b c).left (p.hit b c).right ht hxD hy
  have r := p.recorded (p.kit.inside_west hi) b c t
  have s := p.sound_accurate hi (hy.open (p.placed _ _).ready.isOpen hx) ht hn b c
  exact ⟨(ng.map liftTen).congr r,
    (Close.of_ev (r.mono fun hz => hz.eq_of_nhds)).trans
      (Close.app_right (.const liftTen) s)⟩

def targetPhase (side : Bool) := shaft s.toShow (v.pose p.i side) (p.d p.i side)

omit [PortableAPI] [Wedge.StageAPI] [RegularityAPI] in
lemma phase_eq (side) : p.targetPhase side = (w p.i side).phase :=
  (p.placed p.i side).phase.symm

lemma solo (hx : x ∈ (w p.i side).cloud) (hy : Near (𝓝 x) y) :
    Caught y (Stack.single side (w p.i side) (siteGrid p.grid))
      (PBH.solo (p.targetPhase side) side (fun b => p.g p.i side b)) := by
  rw [p.phase_eq]
  let t : Finset ℕ := if side then {1} else {0}
  have caught := p.caught hx hy (t := t) (by cases side <;> decide) (by cases side <;> decide)
  have f := (caught false false).add ((caught true true).smul nice_I)
  have q := p.nice_phase hx hy
  cases side
  · exact f.smul q.oscillate
  · exact f.smul (nice_neg q).oscillate

lemma beat (hx : x ∈ (w p.i false).cloud ∩ (w p.i true).cloud)
    (hy : Near (𝓝 x) y) :
    Caught y (Stack.beat (w p.i) (siteGrid p.grid))
      (PBH.beat (p.targetPhase false) (p.targetPhase true) (fun b c => p.f p.i b c)) := by
  rw [p.phase_eq,p.phase_eq]
  have h := p.caught hx.1 hy Subset.rfl (by decide)
  have q := (p.nice_phase hx.1 hy).sub (p.nice_phase hx.2 hy)
  exact (((h false false).sub (h true true)).add
    (((h false true).add (h true false)).smul nice_I)).smul q.oscillate

theorem report [SiteCore] [SiteData] [StoryAPI] [HeaderFace] [Frame.ReadingAPI] :
    v.Report s.site.shell w ε (siteGrid p.grid) p.i where
  quiet hx _ ht hn b c := still_iff.mp (p.still (j := 2) (by omega)
    (hx.mono fun h => p.in_cap h.1) (hx.mono fun h => .inr h.2) ht hn b c)
  silent hx hsp he _ ht hn := p.cb_silent hx hsp he ht hn
  single side _ hx :=
    Caught.cb (p.placed p.i side).ready.isOpen (p.lock p.i side).regular
      (fun _ h _ => p.solo h) hx
  beat hx :=
    Caught.cb ((p.placed p.i false).ready.isOpen.inter (p.placed p.i true).ready.isOpen)
      (p.contact p.i).regular (fun _ h _ => p.beat h) ⟨hx _,hx _⟩
  limit := by
    dsimp only
    have ev side : (v.pose p.i false).e = (v.pose p.i side).e := by
      cases side; rfl; exact p.valid.event p.i
    have mem side := (p.placed p.i side).ready.event
    refine ⟨p.k p.i,fun side => (p.lock p.i side).hit, fun side => ?_,
      (p.beat ⟨mem false,(ev true).symm ▸ mem true⟩ (.const _)).leading (p.contact p.i).limit⟩
    rw [ev side]
    exact (p.solo (mem side) (.const _)).leading (p.lock p.i side).limit

end Troupe

theorem makeProbeAPI
    [Tracks] [Stage] [Cut] [Cusp.Engine] [Gear.Climate]
    [SiteCore] [SiteData] [StoryAPI] [HeaderFace] [Frame.ReadingAPI]
    [PortableAPI] [Wedge.StageAPI] [RegularityAPI]
    [FamiliarAPI] [LoaderAPI] [Take.Loom] [StateAPI]
    [Changing] [LatchAPI] [PaletteAPI] [PaletteGearAPI]
    [CutAPI] [CompareAPI] [DeployAPI] [BeamAPI] :
    ProbeAPI where
  reports {e s} hs := by
    obtain ⟨c,n,B,hk,chairs⟩ := Changing.changeable hs
    obtain ⟨N,hn⟩ := enough (s := ⟨s,c⟩) hs n B
    refine ⟨N,fun v hv => ?_⟩
    obtain ⟨w,hw,get⟩ := troupe hv hn hs (LatchAPI.fitted hs.bare hk).latch.tuned chairs
    refine ⟨w,hw,fun ε hε => ?_⟩
    obtain ⟨p⟩ := get ε hε
    exact ⟨p.grid,p.i,p.deform,p.report⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Generic.Waves.Probe.makeProbeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Probe
