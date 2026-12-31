module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Music
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Globe
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Album.Film
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RankOcclusion
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.BoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Album

open scoped Names

open_stabilization_methods

/-!
# Holding the modulation inputs fixed

Choose base columns for the laser campaign. The real beam is linear in
the finite-dimensional inputs (by joint rank); the columns for unit twists
can be taken uniformly bounded, with no continuity required, by the atlas
from rank persistence. Likewise we reserve one sufficiently large box
for these controls and for seam control over the whole circle.

This is the column choice in Hl2.3 (also the detuning rows).
-/

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra Filter Set Cal
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

/-! ## Real columns -/

variable {θ : Turf} [Tracks]

/-- Album data for the joint-rank test. -/
def audition : Album θ →ₗ[ℝ] Entry × Song θ × Ground (EAlg.Ten ℝ) :=
  ((Band.tape.comp band).prod (xi.prod knobs)).prod ((Band.song.comp band).prod v)

def Pass (s : Run θ) (c : Cmd) (a : Album θ) : Prop :=
  s.Hit c (audition a).1 (audition a).2.1 (audition a).2.2

section

variable {s : Run θ} {c : Cmd}

def players (hp : s.Poised c) : Submodule ℝ (Album θ) where
  carrier := {a | Pass s c a}
  zero_mem' := by
    show Pass _ _ _
    rw [Pass, map_zero]
    exact hp.hit_zero
  add_mem' {a b} ha hb := by
    show Pass _ _ _
    rw [Pass, map_add]
    exact Run.Hit.add ha hb hp
  smul_mem' r a h := by
    show Pass _ _ _
    rw [Pass, map_smul]
    exact Run.Hit.smul h hp r

theorem represent {i g d} (h : s.Hit c i g d) :
    ∀ᶠ R in atTop, ∃ a : Album θ, audition a = (i, g, d) ∧
      Function.support a.band.page ⊆ Page.box R := by
  rcases i with ⟨_, ξ, k⟩
  obtain ⟨r, hr, p, hs, ht⟩ := h.tape
  dsimp at ht
  subst ht
  filter_upwards [eventually_ge_atTop r] with R hR
  refine ⟨mk (Band.mk 0 p g.body) ξ d k, Prod.ext rfl (Prod.ext ?_ rfl),
    hs.trans (Page.box_mono hr hR)⟩
  exact Song.ext h.loop.1.symm rfl

end

omit [Tracks] in
theorem lift_in {E X : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X]
    (f : E →ₗ[ℝ] X) (P : ℝ → Submodule ℝ E)
    (h : ∀ x, ∀ᶠ r in atTop, ∃ a ∈ P r, f a = x) :
    ∀ᶠ r in atTop, ∃ g : X →ₗ[ℝ] E, ∀ x, g x ∈ P r ∧ f (g x) = x := by
  let b := Module.finBasis ℝ X
  filter_upwards [eventually_all.mpr (fun i => h (b i))] with r hr
  have htop : (f.domRestrict (P r)).range = ⊤ := by
    refine top_unique ?_
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha, hx⟩ := hr i
    exact ⟨⟨a, ha⟩, hx⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ htop
  exact ⟨(P r).subtype.comp g, fun x => ⟨(g x).property, DFunLike.congr_fun hg x⟩⟩

abbrev Board (s : Run θ) (c : Cmd) :=
  (c.rack.nodes → ℝ) × Volts (s.board c)

theorem board_lift {s : Run θ} {c : Cmd} (hp : s.Poised c) (hj : s.Joint c) :
    ∀ᶠ R in atTop, ∃ g : Board s c →ₗ[ℝ] Album θ,
      ∀ x, (Pass s c (g x) ∧ Function.support (g x).band.page ⊆ Page.box R) ∧
        s.hitMap c (audition (g x)) = x := by
  refine lift_in ((s.hitMap c).comp audition) (fun R =>
    players hp ⊓ (Page.supported (Page.box R)).comap (Band.page.comp band)) ?_
  rintro ⟨x, y⟩
  obtain ⟨i, g, d, h, ht, ho⟩ := hj x (fun j => if h : j ∈ s.board c then y ⟨_, h⟩ else 0)
  filter_upwards [represent h] with R hR
  obtain ⟨a, he, hs⟩ := hR
  refine ⟨a, ⟨?_, hs⟩, ?_⟩
  · show Pass s c a
    rw [Pass, he]; exact h
  · rw [LinearMap.comp_apply, he]
    refine Prod.ext ((h.dtune_eq hp).symm.trans ht) (funext fun j => ?_)
    exact ((h.doutputs_eq hp j.property).symm.trans (ho _ j.property)).trans (dite_eq_left j.property)

open Port.Control.Base (show0)
open Optics.Booth (cmd)
open Keys

section

variable [Port.Control.Base] [Optics.Booth] [Keys] [Keys.Index] (e : Env)

abbrev Tail := V (Keys.d e) × V (Keys.o e) × V (Keys.b e)

def preset (m : Meter) : Tail e →ₗ[ℝ] ℝ :=
  if h : m ∈ bn e then
    (LinearMap.proj ((bkey e).symm ⟨m, h⟩)).comp ((LinearMap.snd ..).comp (LinearMap.snd ..))
  else
    match m with
    | .alloc i =>
      if h : i ∈ onodes e then
        (LinearMap.proj ((okey e).symm ⟨i, h⟩)).comp ((LinearMap.fst ..).comp (LinearMap.snd ..))
      else 0
    | _ => 0

def set : Tail e →ₗ[ℝ] Board (show0 e).toRun (cmd e) :=
  (LinearMap.pi fun j => (LinearMap.proj ((dkey e).symm j)).comp (LinearMap.fst ..)).prod
    (LinearMap.pi fun i : (show0 e).board (cmd e) => preset e i)

structure Beam (R : ℝ) (g : Cue e →ₗ[ℝ] Album e.θ) : Prop where
  rest (h : Pole.Pot e.n) : g (h, 0, 0, 0) = 0
  box (p) : Function.support (g p).band.page ⊆ Page.box R
  pass (p) : Pass (show0 e).toRun (cmd e) (g p)
  d (p) (i) : (show0 e).dtune (cmd e).rack (g p).band.u (dkey e i) = p.2.1 i
  o (p) (i) : meter e (g p) (.alloc (okey e i)) = p.2.2.1 i
  b (p) (i) : meter e (g p) (bkey e i) = p.2.2.2 i

theorem beam (hp : (show0 e).Poised (cmd e)) (hj : (show0 e).Joint (cmd e)) :
    ∀ᶠ R in atTop, ∃ g, Beam e R g := by
  filter_upwards [board_lift hp hj] with R hR
  obtain ⟨f, hf⟩ := hR
  let g := (f.comp (set e)).comp (LinearMap.snd ℝ (Pole.Pot e.n) _)
  have x (p : Cue e) := (hf (set e p.2)).2
  have H (p : Cue e) := (hf (set e p.2)).1
  have meterEq (p : Cue e) i (hi : i ∈ (show0 e).board (cmd e)) :
      meter e (g p) i = preset e i p.2 :=
    (Run.Hit.doutputs_eq (H p).1 hp hi).trans
      (congrArg (fun a => a.2 ⟨i, hi⟩) (x p))
  refine ⟨g, ?_, fun p => (H p).2, fun p => (H p).1, ?_, ?_, ?_⟩
  · exact fun _ => map_zero (f.comp (set e))
  · intro p i
    refine congrFun ((Run.Hit.dtune_eq (H p).1 hp).trans (congrArg Prod.fst (x p)))
      (dkey e i) |>.trans ?_
    change p.2.1 ((dkey e).symm _) = _
    rw [Equiv.symm_apply_apply]
  · intro p i
    rw [meterEq p _ (Run.mem_board_alloc (okey e i).2)]
    simp [preset, bn, (okey e i).property]
  · intro p i
    have hi := (bkey e i).property
    rw [meterEq]
    · simp [preset, hi]
    generalize ((bkey e i).val) = m at hi ⊢
    cases m <;> simp [bn, Run.board] at hi ⊢ <;> exact hi

end

section
omit [Tracks]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] {p : Gauge F}
    (hp : p.Valid) (f : E →ₗ[ℝ] F) (hf : ∀ x, p.mem (f x))

include hp hf

theorem cost : (Gauge.ofNorm.op p).mem f := by
  let g : E →ₗ[ℝ] hp.Space := f.codRestrict hp.dom hf
  let G : E →L[ℝ] hp.Space := ⟨g, g.continuous_of_finiteDimensional⟩
  exact ⟨‖G‖, norm_nonneg _, fun x _ hx =>
    hp.mono (G x).ball ((G.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))⟩

theorem fee {x : Hy E} (hx : ‖x‖ ≲ 1) : f x ≲g[p] 1 := by
  obtain ⟨M, hM⟩ := cost hp f hf
  exact ⟨M * ‖x‖, .of_forall (hM.2 (le_refl _)), Budget.base.of_bound (hx.const_mul _)⟩

end

omit [Tracks] in
theorem priced (k) (p : Page) : (Page.gauge k).mem p := ⟨_, le_refl _⟩

section

variable [Port.Control.Base] [Optics.Booth] [Keys] [Keys.Index] {e : Env}
    {R : ℝ} {g : Cue e →ₗ[ℝ] Album e.θ}

theorem Beam.voice [StateAPI] (h : Beam e R g) (p : Hy (Cue e)) (hp : ‖p‖ ≲ 1) :
    Band.Voice (show0 e).toTake R (g p).band where
  loop := .of_forall (Run.Hit.loop (h.pass _))
  melody := {
    box := .of_forall (fun hx => h.box _ hx)
    page _ := fee (Page.gauge_valid _) (Band.page.comp (band.comp g))
      (fun _ => priced ..) hp
    slice := fee st_valid (((show0 e).slice 0).comp (Band.song.comp (band.comp g)))
      (fun _ => (Run.Hit.loop (h.pass _)).2.2.2) hp }

theorem Beam.scene (h : Beam e R g) (p) : Scene (show0 e).toRun (g p) :=
  ⟨Run.Hit.valid (h.pass _), Run.Hit.periodic (h.pass _), Run.Hit.east (h.pass _)⟩

theorem Beam.steady (h : Beam e R g) (hs : (show0 e).Poised (cmd e))
    (p : Hy (Cue e)) (hp : ‖p‖ ≲ 1) : Steady (g p) :=
  ⟨fee Ground.Iso_valid (v.comp g) (fun _ => (h.scene _).east.smooth) hp,
    fee Run.slotsGauge_valid (xi.comp g)
      (fun _ => Run.slots_mem hs.east (h.scene _).valid) hp⟩

end

/-! ## Echo columns -/

section
variable [Port.Control.Base] [Optics.Booth] [Keys] [Keys.Index] (e : Env)

structure Voice (R M : ℝ) (C : ℕ → ℝ) (z : ℂ) (i : OKey e) (a : Cx (Album e.θ)) : Prop where
  turns : (show0 e).Wind z (Cx.map Band.tape (Cx.map band a)) (Band.wind z (Cx.map band a))
  box (w : ℂ) : Function.support (a w).band.page ⊆ Page.box R
  page (k : ℕ) (w : ℂ) : Page.gauge k (a w).band.page (C k * ‖w‖)
  slice (w : ℂ) : stGauge e.θ e.θ.mid
    ((show0 e).slice 0 (Band.wind z (Cx.map band a) w)) (M * ‖w‖)
  iso (w : ℂ) : Ground.Iso (e.θ.xt / 20) univ (a w).v (M * ‖w‖)
  slots (w : ℂ) : rollGauge (a w).xi (M * ‖w‖)
  reel : Reel (show0 e).toRun z a
  alloc (j : OKey e) (w : ℂ) :
    meter e (a w) (.alloc (okey e j)) = if j = i then w.re else 0

def Echo (R : ℝ) (g : ℂ → OKey e → Cx (Album e.θ)) : Prop :=
  ∃ M C, ∀ z : ℂ, ‖z‖ = 1 → ∀ i, Voice e R M C z i (g z i)

variable {e} {R : ℝ} {g : ℂ → OKey e → Cx (Album e.θ)}

theorem Echo.choir (h : Echo e R g) (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Band.Choir (show0 e).toTake R z (Cx.map band (g z i)) := by
  obtain ⟨M, C, h⟩ := h
  have h : Ev (Voice e R M C z i (g z i)) := hz.mono fun hz => h _ hz _
  refine ⟨hz, h.mono (fun h => h.turns), fun w hw => ?_⟩
  exact ⟨h.mono fun h => h.box _,
    fun k => ⟨_, h.mono fun h => h.page k _, Budget.base.of_bound (hw.const_mul _)⟩,
    ⟨_, h.mono fun h => h.slice _, Budget.base.of_bound (hw.const_mul _)⟩⟩

theorem Echo.steady (h : Echo e R g) (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e)
    (w : Hy ℂ) (hw : ‖w‖ ≲ 1) : Steady (g z i w) := by
  obtain ⟨M, C, h⟩ := h
  have h : Ev (Voice e R M C z i (g z i)) := hz.mono fun hz => h _ hz _
  exact ⟨⟨_, h.mono fun h => h.iso _, Budget.base.of_bound (hw.const_mul _)⟩,
    ⟨_, h.mono fun h => h.slots _, Budget.base.of_bound (hw.const_mul _)⟩⟩

def sample (q : Cx Page) (u : Cx (Song e.θ))
    (d : Cx (Ground (EAlg.Ten ℝ))) (ξ : Cx (Ha.Slots ℝ)) : Cx (Album e.θ) :=
  Cx.ofLinear <| ((LinearMap.prod 0 (q.prod (Song.body.comp u)))).prod (ξ.prod (d.prod 0))

theorem echo [SiteCore] [SiteData] [Cusp.Engine] [OcclusionAPI]
    (hl : Latch e false ⟨show0 e, cmd e⟩) :
    ∀ᶠ R in atTop, ∃ g, Echo e R g := by
  obtain ⟨M, hM, K, hK, hs, h⟩ := hl.atlas
  choose C hC using fun k : ℕ => hK.bddAbove_image (Weyl.size_continuous k).continuousOn
  filter_upwards [eventually_ge_atTop M] with R hR
  have chooseVoice (z : ℂ) (hz : ‖z‖ = 1) (i : OKey e) :
      ∃ a, Voice e R M (fun k => C k + C k) z i a := by
    obtain ⟨q, u, d, ξ, hu, ho, qr, qi, hslice, -, hd, hx⟩ :=
      h z hz (fun j => if j = (okey e i).val then 1 else 0) (by intros; split <;> simp)
    have hw : Band.wind z (Cx.map band (sample (e := e) q u d ξ)) = u :=
      Cx.ext (fun w => Song.ext (congrArg (· w) hu.wind.1.symm) rfl)
    refine ⟨sample q u d ξ, ?_, ?_, ?_, ?_, Gauge.cx_apply hd, Gauge.cx_apply hx,
      ⟨hu.valid, hu.shift, hu.east⟩, ?_⟩
    · rw [hw]; exact hu.wind
    · have hh : q ∈ Cx.subspace (Page.supported (Page.box M)) :=
        Cx.mem_subspace_iff.mpr ⟨hs _ qr, hs _ qi⟩
      exact fun w => subset_trans (hh w) (Page.box_mono hM hR)
    · intro k
      apply Gauge.cx_apply (x := q)
      rw [← Cx.pair_self q]
      exact (Page.gauge_valid k).cx_pair (hC k (mem_image_of_mem _ qr))
        (hC k (mem_image_of_mem _ qi))
    · rw [hw]; exact Gauge.cx_apply hslice
    · intro j w
      refine (ho w _ (okey e j).property).trans ?_
      simp only [Subtype.val_inj, Equiv.apply_eq_iff_eq]
      split <;> simp
  choose! g h using chooseVoice
  exact ⟨g, _, _, h⟩

end

/-! ## Seam radius and page box -/

theorem ctrl [CircleAPI] [StateAPI] {τ : Take θ} (hv : τ.Ready) (hc : τ.Circle) :
    ∀ᶠ R in atTop, Ctrl τ R := by
  obtain ⟨n, S, D, hD⟩ := CircleAPI.chart hc hv
  obtain ⟨M, hM⟩ := hD.uniform hv
  filter_upwards [eventually_ge_atTop S] with R hR
  rintro b z hz y ⟨c, hy, hc⟩
  have H : Ev (∃ x a, (stGauge θ θ.mid).cx x (M*c) ∧ Gauge.ofNorm.cx a (M*c) ∧
      τ.fault z x (Drive.wind z (Cx.map (Page.long θ).toLinearMap (Cx.map D a))) = y) := by
    filter_upwards [hz, hy] with _ hz hy
    exact (hM _ hz).solve hy
  obtain ⟨x, hx⟩ := ev_exists.mp H
  obtain ⟨a, ha⟩ := ev_exists.mp hx
  have hMc := (Budget.Bound.const M).mul_left hc
  refine ⟨x, Cx.map D a, ⟨_, ha.mono (fun h => h.1), hMc⟩,
    .of_forall (fun _ => (hD.support _).trans (Page.box_mono hD.pos hR)), ?_,
    ha.mono (fun h => h.2.2)⟩
  intro k
  obtain ⟨K, hK⟩ := cost (Page.gauge_valid k) D (fun _ => priced ..)
  have hh := (Gauge.ofNorm_valid.cx_op (Page.gauge_valid k) D).mpr hK
  exact ⟨_, ha.mono (fun h => hh.2 h.2.1), (Budget.Bound.const K).mul_left hMc⟩

theorem high [StateAPI] [Green.Fast] {τ : Take θ} (hv : τ.Ready) (b : ℝ) :
    ∃ R > max 1 b, τ.Un (Real.log R / τ.P) = ⊥ := by
  obtain ⟨r, hr, h⟩ := hv.huge (Real.log (max 1 b) / τ.P)
  refine ⟨Real.exp (r * τ.P), (Real.log_lt_iff_lt_exp (by positivity)).mp
    ((div_lt_iff₀ hv.pos).mp hr), ?_⟩
  rwa [Real.log_exp, mul_div_cancel_right₀ _ hv.pos.ne']

omit [Tracks] in
theorem introStem (s : Show θ) (c : Cmd) (h : Page.Built θ s.tape) :
    ∀ᶠ R in atTop, ∃ a : Album θ,
      a.run s.toRun = s.toRun ∧ a.band.source = 0 ∧
      Function.support a.band.page ⊆ Page.box R ∧ a.knobs = c.knobs := by
  obtain ⟨S, hS, p, hs, ht⟩ := h
  filter_upwards [eventually_ge_atTop S] with R hR
  refine ⟨mk (Band.stem s.toTake p) s.xi s.v c.knobs, ?_, rfl,
    hs.trans (Page.box_mono hS hR), rfl⟩
  exact congrArg (fun t => {s.toRun with tape := t}) ht.symm

/-! ## Choose once -/

variable [Requested] [Port.Control.Base] [Optics.Booth] [Keys] [Keys.Index] [Ray.Layout]
variable [SiteCore] [SiteData] [Cusp.Engine] [Stage]
variable [Port.Control.RenderBaseAPI] [StoryAPI] [Optics.BoothAPI] [LatchAPI] [PaletteAPI]
variable [ActAPI] [OcclusionAPI] [StateAPI] [CircleAPI] [Green.Fast]

open Port.Control.Base (radius)

public section

theorem choose_all : ∃ _b : Base, Film ∧ Media ∧ Disc := by
  have H (e : Env) (he : Requested.valid e) :
      ∃ a : Album e.θ, ∃ f g r R,
        (show0 e).Poised (cmd e) ∧
        (a.run (show0 e).toRun = (show0 e).toRun ∧ a.band.source = 0 ∧
          Function.support a.band.page ⊆ Page.box r ∧ a.knobs = (cmd e).knobs) ∧
        Beam e r f ∧ Echo e r g ∧ Ctrl (show0 e).toTake r ∧
        Ray.Layout.cost e + 2 < r ∧ max 1 (radius e) < R ∧
        2 * Pole.sun (show0 e).P < R ∧
        (show0 e).Un (Real.log R / (show0 e).P) = ⊥ := by
    have hr := Port.Control.RenderBaseAPI.rendered he
    have hl := (hr.bare.fitted (Optics.BoothAPI.keyed he)).latch
    have hb := beam e hl.poised hl.playable.joint
    obtain ⟨R, hR, hu⟩ := high hl.ready (max (radius e) (2 * Pole.sun (show0 e).P))
    rw [← max_assoc, gt_iff_lt, max_lt_iff] at hR
    have ha := introStem (show0 e) (cmd e) hr.built
    have hc := ctrl hl.ready hl.playable.circle
    have hd := eventually_gt_atTop (Ray.Layout.cost e + 2)
    obtain ⟨r, ⟨a, ha⟩, ⟨f, hf⟩, ⟨g, hg⟩, hc, hd⟩ :=
      (ha.and (hb.and ((echo hl).and (hc.and hd)))).exists
    exact ⟨a, f, g, r, R, hl.poised, ha, hf, hg, hc, hd, hR.1, hR.2, hu⟩
  choose! a f g r R h using H
  let : Base := ⟨a, f, g, r, R⟩
  refine ⟨inferInstance, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro e he
    obtain ⟨hp, -, hf, hg, -⟩ := h e he
    obtain ⟨_, _, hvo⟩ := hg
    exact ⟨hf.scene, fun z hz i => (hvo z hz i).reel, hf.steady hp,
      Echo.steady ⟨_, _, hvo⟩⟩
  · intro e he
    obtain ⟨-, ⟨h1, h2, h3, -⟩, hf, hg, hc, hd, hR, hs, hu⟩ := h e he
    exact ⟨h1, h2, h3, hf.rest, hf.voice, hg.choir, hc, hR, hs, hd, hu⟩
  · intro e he
    obtain ⟨-, ha, hf, ⟨_, _, hg⟩, -⟩ := h e he
    exact ⟨ha.2.2.2, fun p => Run.Hit.knobs (hf.pass p), hf.d, hf.o, hf.b,
      fun z hz i => (hg z hz i).alloc⟩

@[instance_reducible, expose]
def makeBase : Base :=
  choose_all.choose

theorem makeMedia : @Media _ _ makeBase _ _ _ := choose_all.choose_spec.2.1

theorem makeFilm : @Film _ makeBase _ _ := choose_all.choose_spec.1

theorem makeDisc : @Disc _ _ _ _ makeBase _ := choose_all.choose_spec.2.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Album.makeBase
  Stabilization.Branching.Stab.Laser.Album.makeMedia
  Stabilization.Branching.Stab.Laser.Album.makeFilm
  Stabilization.Branching.Stab.Laser.Album.makeDisc

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Album
