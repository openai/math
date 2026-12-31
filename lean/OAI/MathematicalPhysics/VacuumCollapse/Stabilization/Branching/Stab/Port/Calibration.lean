module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Motor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoomRepeat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tester
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Day
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Gallery
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

/-!
# Repeating and refitting a scope

Tools for the persistence analysis (`Day`). Here too we conclude the
macro theory, incorporating repetition.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Scope
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Bichar SmoothBranching.Geometry
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Env} {n : ℕ} {b : Scope e n}

/-! ## Conclusion of macro estimates -/

section
variable [SiteCore] [Tracks] [Cusp.Engine] [SiteData] [Stage] [StoryAPI] [LatchAPI] [PaletteAPI]
variable [Take.LoomRepeat]

lemma OK.reprise (h : b.OK) {m : ℕ} (hm : 0 < m) :
    b.τ.Reprise (b.τ.rep m) m :=
  let a := h.render.bare
  let c := (h.render.rep hm).bare
  Take.LoomRepeat.rep hm a.golden.toBasic a.ready c.golden.toBasic c.ready

open Branching.Wedge SmoothBranching.Wedge

theorem macroTheory [GeometryAPI] [HutAPI] [Gear.Climate] [StageAPI] [RegularityAPI]
    [StationTailAPI] [Sheet.ZoomGentleAPI] [Sheet.LabelAPI] [Sheet.RayAPI] [Frame.ComoveAPI]
    [MoldAPI] [LawAPI] [Sky.ReadAPI] [StateAPI] [Green.Cold] [Green.Dichotomy]
    [TransportAPI] [MotionAPI] [Ground.RegAPI] :
    MacroAPI where
  macros h := h.pod.macro_of_lights (h.pod.spire h).lights fun hm _ hp ht hr =>
    let r := h.reprise hm
    ⟨r.plays hp ht hr, (r.accel hp.1 ht hr).2 _⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Scope.macroTheory

end

/-! ## Invariance with repetition -/

def echo (b : Scope e n) (m : ℕ) : Scope e n :=
  ⟨b.s.rep m, b.η, b.r, Take.encore b.f m⟩

variable {m : ℕ}

lemma echo_eligible : (b.echo m).eligible = b.eligible :=
  Set.ext fun _ => and_congr Iff.rfl sight_rep

lemma echo_O : (b.echo m).O = b.O :=
  Set.ext fun _ => and_congr Iff.rfl beam_rep

lemma echo_region : (b.echo m).region = b.region := by funext side; cases side <;> rfl

lemma echo_sweeps {z ψ r} (h : b.Sweeps ψ z r) : (b.echo m).Sweeps ψ z r :=
  ⟨h.sm, h.finite, h.limit⟩

lemma echo_segment : (b.echo m).Segment = b.Segment := by
  funext z t
  exact propext ⟨fun s => ⟨s.pos,s.ne,s.through,s.outside,s.sm⟩,
    fun s => ⟨s.pos,s.ne,s.through,s.outside,s.sm⟩⟩

lemma echo_sends : (b.echo m).Sends = b.Sends := by
  unfold Sends
  rw [echo_segment]
  rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Continued.of_echo {side a g γ}
    (h : Continued (b.echo m) side a g γ) : Continued b side a g γ where
  base := h.base
  metric := h.metric
  fine hz := h.fine (by rwa [echo_region])
  black hz he := h.black (by rwa [echo_region]) (by rwa [echo_eligible])
  exterior := h.exterior
  fades e z hz r hr hp ψ sw := h.fades e z hz r hr hp ψ (echo_sweeps sw)

structure Echoes [Tracks] (b : Scope e n) (m : ℕ) : Prop where
  mode : (b.echo m).mode = b.mode
  testerB : (b.echo m).testerB = b.testerB

namespace Echoes

variable [Tracks] (c : b.Echoes m)
include c

lemma hSend : (b.echo m).hSend = b.hSend := by unfold Scope.hSend; rw [c.testerB]; rfl

lemma ySend : (b.echo m).ySend = b.ySend := by unfold Scope.ySend; rw [echo_sends, c.hSend]

lemma shade : (b.echo m).shade = b.shade := by
  funext side v
  cases side
  · unfold Scope.shade hRecv yRecv; rw [c.mode]; rfl
  · unfold Scope.shade; rw [c.hSend, c.ySend]; rfl

lemma C : (b.echo m).C = b.C := by unfold Scope.C; rw [c.mode]; rfl
lemma S : (b.echo m).S = b.S := by unfold Scope.S; rw [c.ySend]

lemma listen : (b.echo m).Listen = b.Listen := by unfold Listen; rw [echo_O, c.C]; rfl

lemma dark : (b.echo m).Dark = b.Dark := by unfold Dark; rw [echo_O, c.C, c.S]; rfl

lemma darkSpace : (b.echo m).darkSpace = b.darkSpace := by unfold Scope.darkSpace; rw [c.dark]

lemma best [Stage] (ok : (b.echo m).OK) {side} (h : b.Best side) : (b.echo m).Best side where
  ok := ok
  listen := by rw [c.listen]; exact h.listen
  min d := by rw [c.darkSpace]; exact h.min d

end Echoes

section
variable [SiteCore] [Tracks] [Cusp.Engine] [SiteData] [Stage] [StoryAPI] [LatchAPI] [PaletteAPI]
variable [GeometryAPI] [HutAPI]

open SmoothBranching.Distr

lemma OK.brief_extend [SupportAPI] (h : b.OK) {w} (hw : Test w univ) :
    Brief (b.extend w) := by
  obtain ⟨f, hf, e⟩ := h.support.extend hw
  have a : ∃ y, Brief y ∧ EqOn y.uncurry w b.closedInside :=
    ⟨f,hf,fun _ hx => e ((h.pod.hut.radius hx).le.trans (by norm_num))⟩
  exact (Classical.epsilon_spec a).1

variable [Take.LoomRepeat] [StateAPI] [Green.Cold] [Green.Dichotomy] [RepriseAPI]

lemma OK.echo_ok (h : b.OK) (hm : 0 < m) : (b.echo m).OK :=
  let r := h.render.rep hm
  let v := r.bare.ready
  let a := (h.reprise hm).deck h.pod.deck v
  let d := (h.reprise hm).deck h.pod.deck' v
  ⟨r, h.fast, h.slack, h.rate, a.gap, d.gap, a.frames, d.frames⟩

lemma OK.echoes [MotionAPI] [Ground.RegAPI] [SupportAPI]
    (h : b.OK) (hm : 0 < m) : b.Echoes m := by
  have r := h.reprise hm
  have v := (h.echo_ok hm).pod.ready
  have eq (f) (hf : Brief f) : (b.echo m).B f = b.B f :=
    r.cue h.pod.deck v ((hf.full _).heard h.pod.pos) hf.ret.early
  refine ⟨r.slow h.pod.deck v, ?_⟩
  funext u
  unfold testerB tester dotRealize
  apply congrArg reg
  apply congrArg Classical.epsilon
  funext a
  refine propext (and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun hw => ?_)
  dsimp only
  rw [← eq _ (h.brief_extend hw)]; rfl

end
/-! ## Refitting

Transport to nearby shows using tuned frames.
-/

open SmoothBranching.Generic

lemma apart {X : Type} [TopologicalSpace X] [T2Space X] {x y : X} {u v : Hy X}
    (hx : Near (𝓝 x) u) (hy : Near (𝓝 y) v) (hne : x ≠ y) : Ev (u ≠ v) :=
  (hx.tendsto.prodMk_nhds hy.tendsto).eventually
    ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)

variable [SiteCore] [Tracks] [Cusp.Engine] [Stage]

def refit (b : Scope e n) (s : Show e.θ) : Scope e n :=
  ⟨s,b.η,b.r,b.τ.tuneFrame (-b.η) b.f s.toTake⟩

omit [SiteCore] [Cusp.Engine] [Stage] in
lemma refit_self (b : Scope e n) : b.refit b.s = b := by
  unfold refit
  rw [Take.tuneFrame_self]

def Persists {X : Type} [TopologicalSpace X] (s : Set X) (t : Hy (Set X)) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y : Hy X⦄, Near (𝓝 x) y → Ev (y ∈ t)

/-- Input for geometric persistence. -/
structure Adjust (b : Scope e n) (c : Hy (Scope e n)) : Prop where
  ok : b.OK
  ok' : Ev c.OK
  pod : b.Pod
  pod' : Ev c.Pod
  nudge : Nudge e b.s c.s
  rate [UIdx] : c.r = b.r
  deck : b.τ.NearDeck b.r b.f c.τ c.f

/-- Nearby fitted scope with regions persisting.
No claim of high regularity uniformly at the corners here. -/
structure Refit (b : Scope e n) (c : Hy (Scope e n)) : Prop extends Adjust b c where
  exterior : Persists b.exterior c.exterior
  punctured : Persists b.punctured c.punctured
  recv : Persists b.recv c.recv
  send : Persists b.send c.send
  eligible : Persists b.eligible c.eligible
  O : Persists b.O c.O
  spire : b.Spire
  spire' : Ev c.Spire

def shows (σ : Grid (Scope e n)) : Grid (Show e.θ) := fun i j => (σ i j).s

structure Weave (b : Scope e n) (σ : Hy (Grid (Scope e n))) : Prop where
  base : Ev (Grid.base σ = b)
  refit (i j) : Refit b (σ i j)
  deform : Deform e b.s (shows σ)
  deck (i j) : Take.DeckBox b.P b.r poly (box Grid.axes) (Grid.cube i j σ).τ (Grid.cube i j σ).f

namespace Adjust

variable {c : Hy (Scope e n)} (h : Adjust b c)
include h

lemma period : Ev (c.P = b.P) := h.nudge.limit.priced.period

section
open scoped SmoothBranching.Ultra.UPar
variable [HeaderStrong]

lemma face : FaceConvergence e.farm uf (fun i => (@c i).shell) b.shell :=
  h.pod.hut.header.faceConvergence' h.nudge.strong

lemma gap {x} {y : Hy (V 4)} (hx : sp x ≠ 0) (hy : Near (𝓝 x) y) :
    Near (𝓝 (b.sheet.gap x)) (c.sheet.gap y) :=
  (hy.map ((continuous_rad.comp continuous_sp).tendsto _)).sub
    ((h.face.sheet (RadGraph.base x) (rad_angle _)).near
      (hy.map (RadGraph.cd_base (k := 0) hx).continuousAt)).fst

lemma punctured : Persists b.punctured c.punctured := by
  intro x hx y hy
  have a := (h.face.red _ (mem_univ _)).near (hy.map ((continuous_apply 0).tendsto _))
  exact apart (hy.map (continuous_sp.tendsto _)) a.fst hx

lemma inside [HeaderFace] : Persists b.inside c.inside := by
  intro x hx y hy
  by_cases hs : sp x = 0
  · have ny : Ev (rad (sp y) < 0.0995) :=
      (hy.map ((continuous_rad.comp continuous_sp).tendsto _)).ev
        (gt_mem_nhds (show rad (sp x) < 0.0995 from by rw [hs]; norm_num))
    exact (h.pod'.and ny).mono fun a =>
      sub_neg.mpr <| a.2.trans (a.1.hut.header.front.band _ _).1
  · exact (h.gap hs hy).ev (gt_mem_nhds hx)

lemma exterior [HeaderFace] : Persists b.exterior c.exterior := by
  intro x hx y hy
  have hs : 0.0995 < rad (sp x) :=
    (h.pod.hut.header.front.band _ _).1.trans (sub_pos.mp hx)
  exact (h.gap (rad_pos_iff.mp (lt_trans (by norm_num) hs)) hy).ev (lt_mem_nhds hx)

lemma high : ∃ ξ, Sheet.High c.sheet c.g b.sheet b.g ξ room := by
  obtain ⟨ξ,l⟩ := h.pod.hut.matched.labeling
  have r t x : b.sheet.pt t x ∈ room :=
    h.pod.hut.radius (h.pod.hut.sheet.gap_pt t x).le
  exact ⟨ξ,{
    labeling := ⟨_,l⟩
    target := ⟨_,(h.pod'.and h.period).mono fun a => ⟨_,a.2.le,a.1.hut.matched.labeling⟩⟩
    inside := fun t x _ => r t x
    base := {
      op := room_open
      regular := fun _ => h.pod.hut.regular
      eventually_regular := by
        intro x hx
        filter_upwards [tendsto_fst.eventually h.pod', tendsto_snd.eventually (room_open.eventually_mem hx)]
          with y p m
        exact p.hut.regular m
      metric := fun _ hx => (h.nudge.west _ hx).of_le (by simp)
    }
    metric := fun _ hx => (h.nudge.west _ hx).of_le (by exact_mod_cast show 2 ≤ e.θ.a+30 by omega)
    better := fun t x => (h.nudge.west _ (r t x)).of_le (by exact_mod_cast show 3 ≤ e.θ.a+30 by omega)
    sheet := fun _ hx => (h.face.sheet _ hx).of_le (by
      exact_mod_cast show 1 ≤ e.θ.G by upar at h.pod.valid.tower)
  }⟩

lemma recv [HeaderFace] [Sheet.GentleHighAPI] : Persists b.recv c.recv := by
  intro z hz y hy
  have here : Sheet.RayHere b.sheet b.g room z.t z.phase :=
    ⟨hz.2.2.1, fun _ ht => h.pod.hut.radius
      (h.pod.geom.inside_heart (h.pod.geom.recv_past hz ht).1).1⟩
  obtain ⟨_,high⟩ := h.high
  have t := hy.map (Sky.continuous_t.tendsto _)
  have e := hy.map (Sky.continuous_phase.tendsto _)
  have lab := (Sheet.GentleHighAPI.label high here).near (t.tendsto.prodMk_nhds e.tendsto)
  exact (h.inside hz.1 hy.fst).and <|
    Ev.and (hy.snd.tendsto.eventually_ne hz.2.1) <|
    (Sheet.GentleHighAPI.approaches high here t e).and <|
    (apart lab ((h.face.src _ (mem_univ _)).near t) hz.2.2.2.1).and
      (apart lab ((h.face.sink _ (mem_univ _)).near t) hz.2.2.2.2)

lemma send [HeaderFace] : Persists b.send c.send := by
  intro z hz y hy
  obtain ⟨nz,t,le,s,endpt⟩ := hz
  obtain ⟨_,high⟩ := h.high
  have lt := lite_of_tends high.base (fun _ hp => (high.metric _ hp).of_le (by decide))
  have a := hy.map (Sky.continuous_t.tendsto _)
  have d := hy.map (Sky.continuous_phase.tendsto _)
  let u : Hy ℝ := max y.t t
  have r : Near (𝓝 t) u := max_eq_right le ▸ a.tendsto.max (tendsto_const_nhds (x := t))
  have through := s.mono inter_subset_right
  have ev := lt.eventually_through_sets (W := fun i => (@c i).punctured ∩ room) through
    (fun k m => (eventually_prod_near (fun x => x ∈ c.punctured ∩ room)).mpr fun _ n =>
      (h.punctured (s.mem k m).1 n).and (n.ev (room_open.mem_nhds (s.mem k m).2)))
  have ev' : Ev (Through c.g (c.punctured ∩ room) y.t y.phase u) :=
    (tendsto_id.prodMk ((a.prodMk (d.prodMk r)).tendsto)).eventually ev
  have q := ((txCLE 3).continuous.tendsto _).comp (r.tendsto.prodMk_nhds
    (lt.tendsto_ray through a d r).fst_nhds)
  have ee : Ev ((y.atTime c.g u).1 ∈ c.exterior) := h.exterior endpt q
  filter_upwards [hy.snd.tendsto.eventually_ne nz, ev', ee] with i ny t e
  exact ⟨ny,_,le_max_left ..,t,e⟩

end

variable [BeamAPI] [HeaderWeak] [PortAPI]

lemma eligible : Persists b.eligible c.eligible := by
  intro z hz y hy
  have ht := h.pod.hut.header
  have vi := (BeamAPI.laws ht).visionI hz.2
  have lim := (ht.strongLimit h.nudge.strong).ports
  have w := hy.fst.ev (h.pod.geom.patch_open.eventually_mem hz.1)
  have sight := lim.sight hz.2
    (Reserves.of_disjoint h.nudge.dirt (disjoint_left.mpr fun _ hx => vi.clean hx.1))
    hy.fst hy.snd (w.mono fun a => (h.pod.hut.patch_radius a).le)
  filter_upwards [w,h.nudge.locus,sight] with i p l s
  exact ⟨⟨p.1,fun a => p.2 (l a)⟩,s⟩

lemma O : Persists b.O c.O := by
  intro z hz y hy
  have lim := (h.pod.hut.header.strongLimit h.nudge.strong).ports
  have el := h.eligible (h.pod.geom.O_eligible hz) hy
  exact (el.mono (fun m => m.1)).and
    (lim.beam hz.2 (el.mono (fun m => m.2)) hy.fst hy.snd)

end Adjust

section

variable [SiteData] [StoryAPI] [LatchAPI] [PaletteAPI] [GeometryAPI] [HutAPI]
variable [TransportAPI]

lemma OK.adjust {s : Hy (Show e.θ)} (h : b.OK) (ng : Nudge e b.s s) :
    b.Adjust (b.refit s) := by
  have p := h.pod
  have n := TransportAPI.nearDeck ng.limit h.slack.le p.deck p.deck'
  have m := TransportAPI.nearDeck ng.limit le_rfl p.deck' p.deck'
  have ok : Ev (b.refit s).OK := by
    have g : Near (𝓝 b.τ.γ) s.γ := ng.rates.fst.tendsto.const_mul (e.θ.α ^ 9)
    filter_upwards [ng.render, n.deck, m.deck,
      (g.tendsto.const_mul (-6)).eventually (gt_mem_nhds h.fast),
      (g.tendsto.const_mul 4).eventually (gt_mem_nhds h.rate)] with i r d d' f g
    exact ⟨r, f, h.slack, g, d.gap, d'.gap, d.frames, d'.frames⟩
  exact ⟨h,ok,p,ok.mono (fun o => o.pod),ng,rfl,n⟩

end

structure Helm (b : Scope e n) : Prop where
  ok : b.OK
  fit {s : Hy (Show e.θ)} : Nudge e b.s s → b.Refit (b.refit s)

lemma OK.helm [Gear.Climate] [Wedge.StageAPI] [Wedge.RegularityAPI] [Wedge.StationTailAPI]
    [Sheet.ZoomGentleAPI] [Sheet.LabelAPI] [Sheet.RayAPI] [Frame.ComoveAPI]
    [Wedge.MoldAPI] [LawAPI]
    [SiteData] [StoryAPI] [LatchAPI] [PaletteAPI] [GeometryAPI] [HutAPI]
    [HeaderFace] [HeaderStrong] [Sheet.GentleHighAPI] [BeamAPI] [HeaderWeak] [PortAPI]
    [TransportAPI]
    (h : b.OK) : b.Helm where
  ok := h
  fit ng :=
    let a := h.adjust ng
    ⟨a,a.exterior,a.punctured,a.recv,a.send,a.eligible,a.O,
      a.pod.spire h,a.ok'.mono (fun o => o.pod.spire o)⟩

omit [SiteCore] [Cusp.Engine] [Stage] in
lemma limit_congr {θ} {s : Take θ} {x y : Hy (Take θ)}
    (l : s.Limit x) (eq : Ev (x = y)) : s.Limit y := by
  have p : Ev (y.P = s.P) := by
    filter_upwards [l.priced.period,eq] with i h e
    rwa [← e]
  exact {
    ready := l.ready
    priced := {
      period := p
      venue := by filter_upwards [l.priced.venue,eq] with i h e; rwa [← e]
      desk := by
        intro fb a z j R lt ha hj hR
        obtain ⟨M,b,h⟩ := l.priced.desk (fb := fb) lt
          (by filter_upwards [ha,eq] with i h e; rwa [e]) hj hR
        exact ⟨M,b,by filter_upwards [h,eq] with i h e; rwa [← e]⟩
      ice := by
        obtain ⟨H,M,b,h⟩ := l.priced.ice
        exact ⟨H,M,b,by filter_upwards [h,eq] with i h e; rwa [← e]⟩
    }
    close := {
      period := p
      rub := by
        intro fb a z j R lt ha ha' hj hR
        obtain ⟨ε,b,h⟩ := l.close.rub lt ha
          (by filter_upwards [ha',eq] with i h e; rwa [e]) hj hR
        exact ⟨ε,b,by filter_upwards [h,eq] with i h e; rwa [← e]⟩
    }
    gamma := by
      intro ε h
      filter_upwards [l.gamma h,eq] with i a e
      rwa [← e]
  }

omit [SiteCore] [Tracks] [Cusp.Engine] [Stage] in
lemma pin {α : Type} [Finite α] (u : Hy α) : ∃ v : α, Ev (u = v) := by
  by_contra! h
  have e : Ev (∀ v, u ≠ v) := eventually_all.mpr fun v => ev_not.mpr (h v)
  obtain ⟨i,hi⟩ := e.exists
  exact hi _ rfl

omit [SiteCore] [Cusp.Engine] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Deform.organ {s : Show e.θ} {g : Hy (Grid (Show e.θ))}
    (d : Deform e s g) (i j) :
    s.toTake.Organ poly (box Grid.axes) (Grid.cube i j g).toTake where
  board := d.board i j
  limit v _ := by
    obtain ⟨p,a⟩ := pin (if 0 ∈ v then some i else none)
    obtain ⟨q,b⟩ := pin (if 1 ∈ v then some j else none)
    refine limit_congr (d.nudge p q).limit ?_
    filter_upwards [a,b] with r a b
    rw [← a, ← b]
    rfl

def weave (b : Scope e n) (g : Grid (Show e.θ)) : Grid (Scope e n) :=
  fun i j => b.refit (g i j)

lemma Helm.lace [TransportAPI] (h : b.Helm) {g : Hy (Grid (Show e.θ))}
    (d : Deform e b.s g) :
    b.Weave (b.weave g) where
  refit i j := h.fit (d.nudge i j)
  base := by
    change Ev (b.refit (Grid.base g) = b)
    filter_upwards [d.base] with _ e
    rw [e,b.refit_self]
  deform := d
  deck i j :=
    let p := (h.fit (d.nudge none none)).pod
    TransportAPI.deckBox (d.organ i j) p.slack.le p.deck p.deck'

end Scope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
