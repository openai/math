module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Kiln
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Modifying the pulses

This is Mm3.1. For a given kiln, we take a delay and an effective
external perturbation from the potential. We pull back the pulse
by the emission-coordinate shift and add the flat polarization
correction applied to its rough part.

Here we give the exact formulas (including eikonal identity),
echo properties, and patching of the formulas (tube support, local
validity even with nil parameters, family continuity). We also give
the derivative estimates for the shift and correction matrix. The
comparison against the actual external perturbation, and estimates
on the resulting modified fields, are treated later.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.EAlg _root_.Filter
open SmoothBranching.Cyl hiding back
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
  SmoothBranching.FastInstances.Elementwise Topology _root_.ContDiff

sb_fix_matrix

local macro:max "H" : term => `(Ten ℝ)
local macro:max "X" : term => `(V 4)

/-! ## The modification -/

open _root_.Matrix

def listening (w : V 3) : H →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun m := bil (mat m) (ray w) (ray w)
    map_add' _ _ := by rw [bil, bil, bil, map_add, add_mulVec, dotProduct_add]
    map_smul' _ _ := by rw [bil, bil, map_smul, smul_mulVec, dotProduct_smul]; rfl
  }

lemma listening_cd {n : ℕ∞ω} {w : V 3} :
    ContDiffAt ℝ n listening w :=
  Slot.clm_cd fun m =>
    (ray_cd contDiffAt_id).dotProduct
      ((contDiffAt_const (c := mat m)).matrix_mulVec (ray_cd contDiffAt_id))

variable [Zoom] [Depth] [Bench]

/-- Scalar delay D. -/
def delay : Hy (Kit → Lift → Half → Fabric → X → ℝ) :=
  fun d i h p x => listening (sky d i h x) (p (back d i x))

/-- Scaled physical centering correction δ to κ. -/
def tug : Hy (Kit → Lift → Half → Fabric → X → X) :=
  fun d i h p x =>
    (pitch d i h x)⁻¹ • ((mount d i x)ᵀ *ᵥ slope (delay d i h p) x)

/-- Effective external perturbation B in frame slots. -/
def replacement : Hy (Kit → Lift → Half → Fabric → Fabric) :=
  fun d i h p x =>
    (temper d i h x)⁻¹ • fderiv ℝ p (back d i x) (ray (sky d i h x))

/-- N of Mm3.1. -/
def pen : Hy (Kit → Lift → Half → Fabric → X → Mat 10 10) :=
  fun d i h p x =>
    polarize (sky d i h x) (replacement d i h p x, tug d i h p x)

/-- Shifted synthetic argument. -/
def slip : Hy (Kit → Lift → Half → Fabric → X → X) :=
  fun d i h p x => back d i x + (r * delay d i h p x) • e₀

/-- Corresponding physical point. -/
def replay : Hy (Kit → Lift → Half → Fabric → X → X) :=
  fun d i h p x => (chart d i).ψ (slip d i h p x)

def post : Hy (Kit → Lift → Half → Fabric → X → Mat 10 10) :=
  fun d i h p x => project d i x * (r • pen d i h p x)

/-- The formula on the cone, on input pulse f in synthetic coordinates. -/
def play : Hy (Kit → Lift → Half → Fabric → Fabric → Fabric) :=
  fun d i h p f x =>
    project d i x *ᵥ f (slip d i h p x) +
      post d i h p x *ᵥ rough h f (slip d i h p x)

/-- We disable the modification if the shift is too large; this
never occurs for good inputs but lets us keep support even for bad
inputs (e.g. nil parameter far from zero). -/
def Enable : Hy (Kit → Lift → Half → Fabric → X → Prop) :=
  fun d i h p x => View d i x ∧ Cone d i h x ∧ |r * delay d i h p x| < b

open scoped Classical in
def relay : Hy (Kit → Suite → Kiln → Relay) :=
  fun d s K v i x =>
    if e : ∃ h, Enable d i h (K v i h) x then
      play d i e.choose (K v i e.choose) (original d s i) x
    else s.h i x

/-! ## Echo -/

section Internal
variable [UIdx] {d : Kit} {s : Suite} {K : Kiln} {i : Lift} {h : Half} {x : X} {v : Fabric}

lemma relay_on (he : Enable d i h (K v i h) x) :
    relay d s K v i x = play d i h (K v i h) (original d s i) x := by
  unfold relay
  split
  · rename_i e; rw [e.choose_spec.2.1.unique he.2.1]
  · rename_i ne; exact (ne ⟨h, he⟩).elim

lemma relay_off (he : ¬∃ h, Enable d i h (K v i h) x) :
    relay d s K v i x = s.h i x := by
  rw [relay, dite_eq_right he]

lemma relay_zero (hz : s.h = 0) : relay d s K v = 0 := by
  funext i x
  unfold relay
  split <;> simp only [play, rough, jump, original, framed, hz, Pi.zero_apply, mulVec_zero,
    sub_zero, add_zero]

namespace Repeat

variable (u : Repeat d i) (h : Half) (p : Fabric)
include u

lemma delay_echo :
    recenter period (delay d (bump i) h p) = delay d i h p := by
  funext x; change delay d (bump i) _ _ (dy period x) = _
  rw [delay, delay, sky, sky, u.inv]

lemma enable_echo :
    Enable d (bump i) h p (dy period x) ↔ Enable d i h p x := by
  have e : delay d (bump i) h p (dy period x) = delay d i h p x := congrFun (u.delay_echo h p) x
  unfold Enable View Cone
  rw [u.screen, u.inv, e]

lemma pen_echo :
    pen d (bump i) h p (dy period x) = pen d i h p x := by
  have e : slope (delay d (bump i) h p) (dy period x) = slope (delay d i h p) x := by
    funext j
    rw [slope_apply, slope_apply, ← u.delay_echo, rpd_recenter]; rfl
  unfold pen replacement tug sky
  rw [u.inv, u.pitch_echo, u.temper_echo, u.mount_echo, e]

lemma play_echo (f : Fabric) :
    play d (bump i) h p f (dy period x) = play d i h p f x := by
  have e : delay d (bump i) h p (dy period x) = delay d i h p x := congrFun (u.delay_echo h p) x
  unfold play post project slip
  rw [u.pen_echo, u.mount_echo, u.inv, e]

lemma original_echo (hb : OnBeat period s.h) :
    original d s (bump i) = original d s i := by
  funext z
  unfold original framed
  rw [u.M, u.ψ, Function.comp_apply, hb i]

end Repeat

lemma relay_echo (hb : OnBeat period s.h) (hr : d.has i → Repeat d i)
    (ho : d.has i → ∀ h, K v (bump i) h = K (recenter period v) i h) :
    relay d s K v (bump i) (dy period x) = relay d s K (recenter period v) i x := by
  have e (h) : Enable d (bump i) h (K v (bump i) h) (dy period x) ↔
      Enable d i h (K (recenter period v) i h) x := by
    by_cases hi : d.has i
    · rw [ho hi, (hr hi).enable_echo]
    exact iff_of_false (fun g => hi g.1.1) (fun g => hi g.1.1)
  by_cases he : ∃ h, Enable d i h (K (recenter period v) i h) x
  · obtain ⟨h, he⟩ := he
    have hi := he.1.1
    rw [relay_on ((e h).mpr he), relay_on he, ho hi, (hr hi).play_echo, (hr hi).original_echo hb]
  · rw [relay_off ((exists_congr e).not.mpr he), relay_off he, hb]

end Internal

/-! ## The setting at a spot -/

structure Piece (d : Hy Kit) (k : Hy Keys) (s : Hy Suite) (K : Hy Kiln) : Prop extends
    Choir d k s, Oven d s K where
  hw : weak = false

structure Recital (d : Hy Kit) (k : Hy Keys) (s : Hy Suite) (K : Hy Kiln)
    (v : Hy (Nil H)) : Prop extends Piece d k s K where
  canvas : Canvas v

structure Stand (d : Hy Kit) (k : Hy Keys) (s : Hy Suite) (K : Hy Kiln)
    (v : Hy (Nil H)) (i : Hy Lift) (x : Hy X) : Prop extends
    Recital d k s K v, Sight d i x where
  view : Ev (View d i x)

structure Active (d : Hy Kit) (k : Hy Keys) (s : Hy Suite) (K : Hy Kiln)
    (v : Hy (Nil H)) (i : Hy Lift) (h : Hy Half) (x : Hy X) : Prop extends
    Stand d k s K v i x where
  gate_here : Ev (Gate h (back d i x))

variable {d : Hy Kit} {k : Hy Keys} {s : Hy Suite} {K : Hy Kiln} {v : Hy (Nil H)}
  {i : Hy Lift} {h : Hy Half} {x : Hy X}

local macro:max "music" : term => `(answer (relay d s K) v)
local macro:max "pot" : term => `(fun t => K (v t) i h)

variable [Early] [Brief]

lemma Recital.stand (p : Recital d k s K v) (hx : Ev (View d i x)) :
    Stand d k s K v i x :=
  ⟨p, p.venue.sight hx, hx⟩

namespace Piece

variable (p : Piece d k s K)
include p

lemma covariance :
    Ev (∀ v i x, relay d s K v (bump i) (dy period x) =
      relay d s K (recenter period v) i x) := by
  have hr : Ev (∀ i, d.has i → Repeat d i) :=
    ev_forall.mpr fun i => ev_imp.mpr p.venue.repeat_site
  filter_upwards [hr, p.echo, p.singer.voice.beat] with _ hr he hb v i x
    using relay_echo hb (hr i) (fun hi h => he _ _ h hi)

lemma beat {u : Hy Fabric} (hu : Ev (Echo period u)) :
    Ev (OnBeat period (relay d s K u)) := by
  filter_upwards [p.covariance, hu] with _ e h i x
  rw [e, show recenter period u = u from funext h]

lemma tilt :
    Ev (∀ v z, Tilt period z v → Tilt period z (gust (answer (relay d s K) v))) := by
  filter_upwards [p.covariance] with _ e v z h
  refine tilt_chorus (k := answer _ _) fun i t x => ?_
  rw [answer, answer, e, show recenter period (v t) = _ from funext (h t)]

end Piece

variable [Slow]

/-- In some half the narrow kilning zone is active. -/
def Hot : Hy (X → Prop) :=
  fun z => ∃ h, Gate h z

omit [Bench] [Early] [Slow] [Brief] in
lemma hot_closed : Ev (IsClosed {z | Hot z}) := by
  filter_upwards [gate_closed .past, gate_closed .future] with _ g h
  refine Eq.mp (congrArg IsClosed ?_) (g.union h)
  ext z
  exact ⟨Or.rec (fun a => ⟨.past, a⟩) (fun a => ⟨.future, a⟩),
    fun | ⟨.past, a⟩ => .inl a | ⟨.future, a⟩ => .inr a⟩

lemma Sight.cont_back (p : Sight d i x) : Ev (ContinuousAt (back d i) x) :=
  (p.solo_back.cd p.ageMeter.nz 0).mono ContDiffAt.continuousAt

namespace Piece

variable (p : Piece d k s K) {v : Hy Fabric}
include p

lemma enabled_cold (he : Ev (Enable d i h (K v i h) x)) (hg : Ev (¬Gate h (back d i x))) :
    Ev (relay d s K v i x = s.h i x) := by
  have q := p.venue.sight (he.mono And.left)
  filter_upwards [he, hg, q.of_framed (s.h i), q.cont_back, p.gate, gate_closed h]
    with _ he hg hc hb k g
  have z : K v i h =ᶠ[𝓝 (back d i x)] (fun _ => 0) :=
    (g.isOpen_compl.eventually_mem hg).mono fun _ e => k _ _ _ _ e
  have dz : delay d i h (K v i h) =ᶠ[𝓝 x] (fun _ => 0) :=
    (hb.eventually z).mono fun _ e => by rw [delay, e, map_zero]
  rw [relay_on he, play, slip, dz.self_of_nhds, mul_zero, zero_smul, add_zero,
    post, pen, tug, slope_congr dz, slope_zero, mulVec_zero, smul_zero,
    replacement, z.fderiv_eq, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, smul_zero,
    Prod.mk_zero_zero, map_zero, smul_zero, mul_zero, zero_mulVec, add_zero]
  exact hc

lemma cases_play :
    Ev (relay d s K v i x = s.h i x) ∨ ∃ h : Hy Half,
      Ev (Enable d i h (K v i h) x) ∧ Ev (Gate h (back d i x)) := by
  by_cases he : Ev (∃ h, Enable d i h (K v i h) x)
  · obtain ⟨h, he⟩ := ev_exists.mp he
    by_cases hg : Ev (Gate h (back d i x))
    · exact .inr ⟨h, he, hg⟩
    · exact .inl (p.enabled_cold he (ev_not.mpr hg))
  · exact .inl ((ev_not.mpr he).mono fun h => relay_off h)

lemma cold :
    Ev (∀ i x, ¬Hot (back d i x) → ∀ v, relay d s K v i x = s.h i x) := by
  refine ev_forall.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun h => ev_forall.mpr fun v => ?_
  refine p.cases_play.resolve_right ?_
  rintro ⟨h', _, hg⟩
  exact ev_not.mp h (hg.mono fun g => ⟨h', g⟩)

end Piece

/-! ## Tube support -/

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma vertical_diff (h : Half) (z : X) (u : ℝ) :
    setS h z u - z = (u - Pulse.s h z) • e₀ := by
  funext i
  cases i using Fin.cases
  · simp [setS, e₀, Pulse.s]; ring
  · simp [setS, e₀, sp]

section
omit [Early] [Slow] [Brief]
variable [UIdx] {d : Kit} {i : Lift} {h : Half} {x : X} (p : Fabric)

lemma slip_set :
    slip d i h p x =
      setS h (back d i x) (label d i h x + r * delay d i h p x) := by
  rw [slip, sub_eq_iff_eq_add'.mp (vertical_diff h (back d i x) _), label, add_sub_cancel_left]

end

lemma Sight.central_delta (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    ‖setS h (back d i x) 0 - back d i x‖ ≲ thin d i x := by
  simp only [vertical_diff, norm_smul]
  ugrow [cone_sizes r_pos hc, p.ticks]

namespace Piece

variable (p : Piece d k s K) (hx : Ev (¬Screen (3 / 2) d i x))
include p hx

lemma fade {y : Hy X} (hy : ‖x - y‖ ≺[subp] rad y ∨ Ev (x = y)) :
    Ev (s.h i y = 0) := by
  by_contra g
  have e := venue_voice p.venue (by norm_num) p.singer.voice
    ((ev_not.mpr g).mono fun h => subset_tsupport _ h)
  have q := p.venue.sight e
  apply ev_not.mp hx
  apply q.margin le_rfl (by norm_num) (by norm_num) e
  refine hy.elim id fun he => ?_
  have z : Ev (‖x - y‖=0) := he.mono fun h => by rw [h, sub_self, norm_zero]
  ugrow [z, q.ticks]

lemma faded (hi : Ev (View d i x)) {z : Hy X}
    (hz : ‖z - back d i x‖ ≺[subp] 1) :
    Ev (original d s i z = 0) := by
  have q := p.venue.sight hi
  have hy := (q.room (z := z) hi (by ugrow [hz, mac_subp])).2
  have e : Ev (s.h i ((chart d i).ψ z) = 0) := by
    apply p.fade hx
    left
    have eq : Ev (‖x - (chart d i).ψ z‖ = ‖(chart d i).ψ z - x‖) := .of_forall (norm_sub_rev ..)
    ugrow [q.rates, radius_diff x ((chart d i).ψ z), hz, hy, eq]
  exact e.mono fun h => by rw [original, framed, h, mulVec_zero]

lemma tail (v : Hy Fabric) : Ev (relay d s K v i x = 0) := by
  rcases p.cases_play (v := v) (i := i) (x := x) with he | ⟨h, he, hg⟩
  · exact (he.and (p.fade hx (.inr (.of_forall rfl)))).mono fun t => t.1.trans t.2
  have hi := he.mono And.left
  have q := p.venue.sight hi
  have g := gate_cone hg
  have z := p.faded hx hi (z := slip d i h (K v i h) x) (by
    simp only [slip, add_sub_cancel_left, norm_smul]
    ugrow [he.mono (fun e => e.2.2), b_tick])
  have z0 := p.faded hx hi (z := setS h (back d i x) 0) (by
    ugrow [q.central_delta g.1, g.2, q.ticks])
  filter_upwards [he, z, z0] with _ he z z0
  rw [relay_on he, play, z, rough, jump, z, slip_set, setS_setS, z0, sub_self,
    mulVec_zero, mulVec_zero, mulVec_zero, add_zero]

omit hx

lemma music_plays : PlaysNil d music := by
  refine ev_forall.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have h : Ev (∀ᶠ y in 𝓝 x, ¬Screen (3 / 2) d i y) := by
    by_cases hi : Ev (d.has i)
    · filter_upwards [screen_closure (t := 3 / 2) (u := 2) (p.venue.prism hi) hi
        (.of_forall (by intro; norm_num)) (.of_forall (by intro; norm_num)), hx]
        with _ he hx
      exact (isClosed_closure.isOpen_compl.eventually_mem (fun h => hx (he h))).mono
        fun y hy e => hy (subset_closure e)
    · exact (ev_not.mpr hi).mono fun h => .of_forall fun _ e => h e.1
  have g : Ev (∀ y, ¬Screen (3 / 2) d i y → ∀ t, music i t y = 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hy => ev_forall.mpr fun _ => p.tail hy _
  exact (h.and g).mono fun e => e.1.mono e.2

lemma single_plays (u : Hy Fabric) : Plays d (relay d s K u) :=
  (p.music_plays (v := fun _ => u)).fixed 0

end Piece

/-! ## Where the modification acts -/

namespace Stand

variable (p : Stand d k s K v i x)
include p

lemma cold_eq (hz : Ev (¬Hot (back d i x))) :
    Here x (fun t y => music i t y = s.h i y) := by
  filter_upwards [p.cold, p.cont_back, hot_closed, hz] with _ e f g hz
  filter_upwards [continuous_snd.continuousAt.eventually
    (f.eventually (g.isOpen_compl.eventually_mem hz))] with z hz using e _ _ hz _

omit [Early] [Slow] [Brief] in
lemma cases_hot :
    (∃ h : Hy Half, Active d k s K v i h x) ∨ Ev (¬Hot (back d i x)) := by
  by_cases hz : Ev (Hot (back d i x))
  · obtain ⟨h, g⟩ := ev_exists.mp hz
    exact .inl ⟨h, p, g⟩
  · exact .inr (ev_not.mpr hz)

lemma view_open :
    Ev (∀ᶠ y in 𝓝 x, View d i y) :=
  p.eventually_screen (.of_forall (by intro; norm_num)) p.view

end Stand

namespace Sight

variable (p : Sight d i x)
include p

lemma sky_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : Ev (Cone d i h x)) {f : V 3 → E} (hf : ∀ y, ContDiffAt ℝ ∞ f y) :
    Solo subp 1 (age d i x * rad x) (fun y => f (sky d i h y)) x :=
  ((p.solo_sky hc).joint.then_left
    (.of_compact (isCompact_rad_eq 1) (fun y _ => hf y) (sky_unit hc))).solo

lemma thin_nz : Ev (thin d i x ≠ 0) := by ugrow [p.ticks]

lemma inv_delta :
    AtScale subp x (thin d i x) (thin d i x) (fun _ y => back d i y - back d i x) :=
  (p.back_diff (by ugrow [p.ticks])).joint

lemma at_back {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : Budget} {A : Hy ℝ} {f : Hy (Nil E)} (hb : subp ≤ β)
    (hf : Joint β A (thin d i x) f (back d i x)) :
    AtScale β x (thin d i x) A (fun t y => f t (back d i y)) :=
  hf.comp (w := fun _ => back d i) p.thin_nz (p.inv_delta.mono_budget hb) (.of_forall rfl)

end Sight

namespace Active

variable (p : Active d k s K v i h x)
include p

omit [Slow] [Brief] in
lemma cone : Ev (Cone d i h x) := (gate_cone p.gate_here).1

omit [Slow] [Brief] in
lemma narrow : thin d i x ≺[subp] age d i x := (gate_cone p.gate_here).2

omit [Slow] [Brief] in
lemma fire : Fired d i h x pot (fun t => stream s.h (v t) i) :=
  p.fired p.canvas p.view p.cone

lemma delayed :
    AtScale subp x (thin d i x) 1 (fun t => delay d i h (pot t)) :=
  (p.regular (p.sky_reg p.cone fun _ => listening_cd)).act_one (p.at_back le_rfl p.fire.base)

lemma delayed_size :
    AtScale poly x (thin d i x) (age d i x) (fun t => delay d i h (pot t)) :=
  ((p.regular (p.sky_reg p.cone fun _ => listening_cd)).mono_budget subp_poly).act_one
    (p.at_back subp_poly p.fire.size)

lemma slip_delta :
    AtScale subp x (thin d i x) r (fun t y => slip d i h (pot t) y - back d i y) := by
  simp only [slip, add_sub_cancel_left]
  pjet [p.delayed]

lemma slip_near :
    ‖slip d i h (pot 0) x - back d i x‖ ≲[subp] r := p.slip_delta.val

lemma slip_local :
    Ev (slip d i h (pot 0) x ∈ Ω d i ∧
      Window d i (replay d i h (pot 0) x) ∧
      back d i (replay d i h (pot 0) x) = slip d i h (pot 0) x) :=
  (p.room p.view (by ugrow [p.slip_near, p.narrow, p.ticks, mac_subp])).1

lemma cone_slip : Ev (OnCone h r (slip d i h (pot 0) x)) :=
  cone_near r_pos (by ugrow [p.narrow]) p.cone (by ugrow [p.slip_near, p.narrow, p.ticks])

variable [Deep]

lemma enabled :
    Ev (|r * delay d i h (pot 0) x| < b) := by
  ugrow [p.delayed.val, r_poly, b_tick, subp_poly]

lemma formula :
    Here x (fun t y => music i t y =
      play d i h (pot t) (original d s i) y) := by
  filter_upwards [p.enabled, p.view_open, p.eventually_cone p.cone, p.delayed.cd p.thinMeter.nz 0]
    with _ e a g d
  filter_upwards [((continuousAt_const (y := r)).mul d.continuousAt).abs.eventually_lt
    (continuousAt_const (y := b)) e, continuous_snd.continuousAt.eventually (a.and g)]
    with z ez cz
  exact relay_on ⟨cz.1, cz.2, ez⟩

end Active

/-! ## Family continuity -/

section
variable {a : Hy Lot} {s : Hy Songs} {q : Hy Param} {z : Hy X}

namespace Listen

variable (l : Listen a q i)
include l

section
omit [Early] [Slow] [Brief]

lemma arr_original (m : Tour a s) (hz : Ev (z ∈ Ω (a.d q) i)) :
    Arrives a.K (fun t => original (a.d t) (s.row t) i) q z :=
  ((l.arr_M hz).smooth action (.of_forall (smooth_action contDiffWithinAt_id))).mv
    ((l.arr_ψ hz).andThen (m.arrives l.hq
      (Sight.at_ψ ((l.stage.venue l.hq).prism l.hi) l.hi hz).ne i))

lemma arr_rough (m : Tour a s) (hz : Ev (z ∈ Ω (a.d q) i)) (hc : Ev (OnCone h r z)) :
    Arrives a.K (fun t => rough h (original (a.d t) (s.row t) i)) q z := by
  have b : Arrives a.K (fun _ => bearing h) q z :=
    .fixed fun _ => hc.mono fun g => smooth_bearing _ g.pos
  have g : Arrives a.K (fun _ y => setS h y 0) q z := by
    simp only [sub_eq_iff_eq_add'.mp (vertical_diff ..)]
    exact .add .id (.smul (.sub (.constant _) (.fixed fun _ => hc.mono fun g => smooth_s _ g.pos))
      (.constant _))
  exact (b.smooth tt (.of_forall (smooth_tt contDiffWithinAt_id))).mv
    ((l.arr_original m hz).sub (g.andThen (l.arr_original m (Ω_vertical hz hc (by ugrow [])))))

end

variable (p : Sight (a.d q) i x) (hc : Ev (Cone (a.d q) i h x))
  {f : Hy (Param → Fabric)} (hf : Arrives a.K f q (back (a.d q) i x))
include p hc hf

omit [Early] [Slow] [Brief] in
lemma arr_delay :
    Arrives a.K (fun t => delay (a.d t) i h (f t)) q x :=
  ((l.dir p hc).smooth listening (.of_forall listening_cd)).clm_apply ((l.inv p).andThen hf)

lemma arr_pen :
    Arrives a.K (fun t => pen (a.d t) i h (f t)) q x := by
  have v := l.stage.venue l.hq
  apply ((l.dir p hc).smooth polarize (.of_forall (polarize_cd contDiffAt_id))).clm_apply
  apply Arrives.prodMk
  · exact ((l.arr_temper p hc).inv (by ugrow [p.temper_unit v hc])).smul
      (((l.inv p).andThen hf.fderiv).clm_apply
        ((l.dir p hc).smooth ray (.of_forall (ray_cd contDiffAt_id))))
  · exact ((l.arr_pitch p hc).inv (by ugrow [p.pitch_unit (v.lift_length l.hi) hc])).smul
      ((l.mat p).transpose.mv (arrives_rj1 p.ne (l.arr_delay p hc hf)).snd)

lemma arr_play (m : Tour a s)
    (hz : Ev (slip (a.d q) i h (f q) x ∈ Ω (a.d q) i))
    (hz' : Ev (OnCone h r (slip (a.d q) i h (f q) x))) :
    Arrives a.K (fun t => play (a.d t) i h (f t) (original (a.d t) (s.row t) i)) q x := by
  have g : Arrives a.K (fun t => slip (a.d t) i h (f t)) q x :=
    (l.inv p).add (.smul (.mul (.constant _) (l.arr_delay p hc hf)) (.constant _))
  have j : Arrives a.K (fun t => project (a.d t) i) q x :=
    ((l.mat p).minv p.here.mdet).smooth action (.of_forall (smooth_action contDiffWithinAt_id))
  exact (j.mv (g.andThen (l.arr_original m hz))).add
    ((j.mm (.smul (.constant _) (l.arr_pen p hc hf))).mv (g.andThen (l.arr_rough m hz hz')))

end Listen

/-- A strong-family placement with given potentials. -/
structure Concert (a : Hy Lot) (s : Hy Songs) (K : Hy (Param → Kiln)) : Prop extends
    Tour a s, Forge a s K where
  hw : weak = false

namespace Concert

variable {K : Hy (Param → Kiln)} (c : Concert a s K)
include c

omit [Early] [Slow] [Brief] in
lemma piece (hq : Ev (q ∈ a.K)) : Piece (a.d q) s.k (s.row q) (K q) :=
  ⟨c.choir hq, c.oven hq, c.hw⟩

variable [Deep] {v : Hy (Param → Fabric)} (hv : Scroll a v)
include hv

lemma local_music (hq : Ev (q ∈ a.K)) (hx : Ev (View (a.d q) i x)) :
    Arrives a.K (fun t => relay (a.d t) (s.row t) (K t) (v t) i) q x := by
  have p : Stand (a.d q) s.k (s.row q) (K q) (fun _ => v q) i x :=
    Recital.stand ⟨c.piece hq, hv.const hq⟩ hx
  have l : Listen a q i := ⟨c.sweep.stage, hq, p.has⟩
  rcases p.cases_hot with ⟨h, g⟩ | g
  · have hf := c.toForge.arrives hv hq hx g.cone
    apply (l.arr_play p.toSight g.cone hf c.toTour (g.slip_local.mono And.left) g.cone_slip).congr hq
    filter_upwards [g.enabled, (l.arr_delay p.toSight g.cone hf).tends, l.stage.stable hq (by norm_num)
      (by norm_num) hx, (l.inv p.toSight).tends, g.cone] with _ e u a t g
    filter_upwards [(tendsto_const_nhds.mul u).abs.eventually_lt tendsto_const_nhds e,
      a, t.eventually g.eventually] with z ez az gz
    exact (relay_on ⟨az, gz, ez⟩).symm
  · have e : Ev (∀ t ∈ a.K, ∀ i x, ¬Hot (back (a.d t) i x) →
        ∀ v, relay (a.d t) (s.row t) (K t) v i x = (s.row t).h i x) :=
      ev_forall.mpr fun t => ev_imp.mpr fun ht => (c.piece ht).cold
    apply (c.toTour.arrives hq p.ne i).congr hq
    filter_upwards [e, (l.inv p.toSight).tends, g, hot_closed] with _ e t g h
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
      t.eventually (h.isOpen_compl.eventually_mem g)] with z hz gz
    exact (e _ hz _ _ gz _).symm

lemma carols : Carols a (fun t => relay (a.d t) (s.row t) (K t) (v t)) := by
  apply carols_of_arrives c.sweep (fun ht => (c.piece ht).single_plays _)
    (fun ht => (c.piece ht).beat (hv.echo ht))
  intro t i x ht _ _
  by_cases hx : Ev (View (a.d t) i x)
  · exact c.local_music hv ht hx
  have e : Ev (∀ t ∈ a.K, ∀ i x, ¬Lit (a.d t) i x →
      relay (a.d t) (s.row t) (K t) (v t) i x = 0) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => ((c.piece ht).single_plays _).point
  apply Arrives.zero.congr ht
  filter_upwards [e, c.sweep.stage.stable_off ht (s := 2) (.of_forall (by intro;norm_num))
    (.of_forall (by intro;norm_num)) (ev_not.mpr hx)] with _ e h
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin, h] with z hz gz using (e _ hz _ _ gz).symm

end Concert
end

/-! ## Exact eikonal -/

section
omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]

lemma dot_slope (f : X → ℝ) (x u : X) :
    u ⬝ᵥ slope f x = fderiv ℝ f x (rad x • u) := by
  rw [map_smul, fderiv_apply_eq_sum_pd]
  simp only [dotProduct, slope_apply, rpd, Finset.mul_sum, smul_eq_mul, mul_left_comm (rad x)]

lemma listening_ray {z : X} (h : Half) (hz : 0 < ρ z)
    {f : Fabric} (hf : DifferentiableAt ℝ f z) :
    let w := bearing h z
    let g := fun y => listening (bearing h y) (f y)
    DifferentiableAt ℝ g z ∧ fderiv ℝ g z (ray w) = listening w (fderiv ℝ f z (ray w)) := by
  intro w g
  have dg : DifferentiableAt ℝ g z :=
    ((listening_cd.comp z (smooth_bearing (n := 1) h hz)).differentiableAt one_ne_zero).clm_apply hf
  refine ⟨dg, ?_⟩
  have dp := deriv_put_ρ h (Pulse.s h z) (ρ z) w
  have d₁ := dg.hasFDerivAt.comp_hasDerivAt_of_eq _ dp (put_s ..).symm
  have d₂ := (listening w).hasFDerivAt.comp_hasDerivAt _
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq _ dp (put_s ..).symm)
  apply smul_right_injective ℝ (show h.sign ≠ 0 by cases h <;> simp [Half.sign])
  dsimp only
  rw [← map_smul, ← map_smul, ← map_smul]
  apply d₁.unique (d₂.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_gt_nhds hz] with t ht
  simp only [g, Function.comp_apply, bearing_put ht (show rad w = 1 from rad_bearing h hz)]

end

def Tuned : Hy (Kit → Lift → Half → Fabric → X → Prop) :=
  fun d i h f x =>
    let n := ray (sky d i h x)
    bil (mat (replacement d i h f x)) n n = -2 * (n ⬝ᵥ tug d i h f x)

namespace Sight

variable (p : Sight d i x) (hd : Venue d) (hc : Ev (Cone d i h x))
include p hd hc

lemma tuning :
    Ev (∀ f, DifferentiableAt ℝ f (back d i x) → Tuned d i h f x) := by
  have hl := hd.lift_length p.has
  have hp : Ev (pitch d i h x ≠ 0 ∧ pace d i h x ≠ 0) := by
    ugrow [p.pitch_unit hl hc, p.pace_unit hl hc]
  filter_upwards [hp, p.invert, hc, p.ray_physical hl hc, p.here.jdet] with _ hp hi hc hr hj f hf
  let w := sky d i h x
  let n := Pulse.ray w
  let u := rad x • (mount d i x *ᵥ n)
  let v := pace d i h x
  have db : fderiv ℝ (back d i) x (v • u) = n := by
    rw [hi.2.fderiv]
    change _⁻¹ *ᵥ (pace d i h x • rad x • (mount d i x *ᵥ tx 1 (sky d i h x))) = _
    rw [smul_comm, smul_smul, ← hr, mulVec_mulVec,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hj), one_mulVec]
    rfl
  have e : fderiv ℝ (delay d i h f) x (v • u) =
      listening w (fderiv ℝ f (back d i x) n) := by
    have z := listening_ray h hc.pos hf
    change fderiv ℝ ((fun y => listening (bearing h y) (f y)) ∘ back d i) _ _ = _
    rw [fderiv_comp x z.1 hi.2.differentiableAt, ContinuousLinearMap.comp_apply, db]
    exact z.2
  change listening w ((temper d i h x)⁻¹ • fderiv ℝ f (back d i x) n) =
    -2 * (n ⬝ᵥ tug d i h f x)
  rw [map_smul, ←e, map_smul, tug, dotProduct_smul, dotProduct_mulVec,
    vecMul_transpose, dot_slope]
  dsimp only [smul_eq_mul, v, u, temper]
  field_simp [hp.1, hp.2]

lemma nearby_tuning :
    Ev (∀ᶠ y in 𝓝 x, ∀ f, DifferentiableAt ℝ f (back d i y) → Tuned d i h f y) := by
  have e : Ev (∀ᶠ y in 𝓝 x, Cone d i h y →
      ∀ f, DifferentiableAt ℝ f (back d i y) → Tuned d i h f y) :=
    p.around fun _ q => ev_imp.mpr (q.tuning hd)
  filter_upwards [e, p.eventually_cone hc] with _ e g using g.mp e

end Sight

section
omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : Budget} {A l : Hy ℝ}

lemma Joint.pull {u : Hy (Nil X)} (hu : Joint β A l u x) (hl : Ev (l ≠ 0))
    {P : Hy (Nil Prop)} (hp : Here (u 0 x) P) :
    Here x (fun t y => P t (u t y)) := by
  filter_upwards [hu.cd hl 0, hp] with _ h g
  exact (continuous_fst.continuousAt.prodMk h.continuousAt).eventually g

lemma Joint.diff_here {u : Hy (Nil E)} (hu : Joint β A l u x) (hl : Ev (l ≠ 0)) :
    Here x (fun t y => DifferentiableAt ℝ (u t) y) :=
  (hu.cd2 hl).imp fun _ _ g => g.differentiableAt (by decide)

end

namespace Active

variable (p : Active d k s K v i h x)
include p

lemma pot_cd :
    Here x (fun t y => ContDiffAt ℝ 2 (pot t) (back d i y)) :=
  p.solo_back.joint.pull p.ageMeter.nz (p.fire.base.cd2 p.thin_nz)

lemma tuned :
    Here x (fun t y => Tuned d i h (pot t) y) := by
  filter_upwards [p.nearby_tuning p.venue p.cone, p.pot_cd] with _ e g
  filter_upwards [continuous_snd.continuousAt.eventually e, g] with u eu gu
    using eu _ (gu.differentiableAt (by decide))

end Active

/-! ## Derivative costs of the modification -/

section
omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]

lemma Here.step {p q : Hy (Nil Prop)} (hp : Here x p) (h : Here x (fun t y => p t y → q t y)) :
    Here x q :=
  (hp.both h).imp fun _ _ a => a.2 a.1

/-- Like filter_upwards on Here. -/
scoped macro "near_here " "[" gs:term,* "]" : tactic => do
  let ts ← gs.getElems.reverse.mapM fun g => `(tactic| refine Here.step $g ?_)
  `(tactic| ($ts:tactic*; apply Here.all))

lemma Here.halo {p : Hy (Nil Prop)} (hp : Here x p) :
    Here x (fun t y => ∀ᶠ z in 𝓝 y, p t z) := by
  filter_upwards [hp] with _ h
  filter_upwards [h.eventually_nhds] with u hu
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hu

end

/-- Sharp ratio cost for one derivative relative to an already
differentiated delay. At least q / R in cylindrical units. -/
def fare : Hy (Kit → Lift → X → ℝ) :=
  fun d i x => cost d i x / glint d i x / age d i x

local macro:max "R₀" : term => `(age d i x)
local macro:max "d₀" : term => `(thin d i x)
local macro:max "q₀" : term => `(glint d i x)
local macro:max "M₀" : term => `(cost d i x)
local macro:max "L₀" : term => `(fare d i x)
local macro:max "J₀" : term => `(AtScale poly x d₀)

section
omit [Early] [Slow] [Brief]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jets with one derivative at cost no worse than fare. -/
structure Fine (d : Hy Kit) (i : Hy Lift) (x : Hy X) (A : Hy ℝ) (f : Hy (Nil E)) : Prop where
  meter : Meter poly x (thin d i x)
  jet : AtScale poly x (thin d i x) A f
  der (j : Fin 4) : AtScale poly x (thin d i x) (A * fare d i x / rad x)
    (fun t => pd j (f t))

namespace Fine

variable {f g : Hy (Nil E)} {A B : Hy ℝ} (u : Fine d i x A f)
include u

lemma mono (h : A ≲[poly] B) : Fine d i x B f :=
  ⟨u.meter, u.jet.mono h, fun j => (u.der j).mono (by ugrow [h])⟩

lemma diff : Here x (fun t y => DifferentiableAt ℝ (f t) y) :=
  (u.jet.cd2 u.meter.nz).imp fun _ _ g => g.differentiableAt (by decide)

lemma congr (e : Here x (fun t y => g t y = f t y)) : Fine d i x A g :=
  ⟨u.meter, u.jet.transport e, fun j =>
    (u.der j).transport (e.halo.imp fun _ _ h => Filter.EventuallyEq.pd_eq h)⟩

lemma add (v : Fine d i x A g) : Fine d i x A (fun t y => f t y + g t y) :=
  ⟨u.meter, u.jet.add v.jet, fun j =>
    ((u.der j).add (v.der j)).transport
      ((u.diff.both v.diff).imp fun _ _ h => pd_fun_add h.1 h.2)⟩

lemma pair {g : Hy (Nil F)} (v : Fine d i x A g) :
    Fine d i x A (fun t y => (f t y, g t y)) :=
  ⟨u.meter, u.jet.prodMk v.jet, fun j =>
    ((u.der j).prodMk (v.der j)).transport
      ((u.diff.both v.diff).imp fun _ _ h => pd_prodMk h.1 h.2)⟩

lemma map (M : E →L[ℝ] F) : Fine d i x A (fun t y => M (f t y)) :=
  ⟨u.meter, u.jet.map M, fun j =>
    ((u.der j).map M).transport (u.diff.imp fun _ _ h => pd_clm_comp M h)⟩

omit u

lemma act {g : Hy (Nil (E →L[ℝ] F))} (v : Fine d i x B g) (u : Fine d i x A f) :
    Fine d i x (B * A) (fun t y => g t y (f t y)) := by
  refine ⟨v.meter, v.jet.act u.jet, fun j => ?_⟩
  apply ((((v.der j).act u.jet).mono (by ugrow [])).add
    ((v.jet.act (u.der j)).mono (by ugrow []))).transport
  near_here [v.diff, u.diff]
  exact fun _ _ a b => pd_clm_apply a b

lemma smul {s : Hy (Nil ℝ)} (hs : Fine d i x B s) (u : Fine d i x A f) :
    Fine d i x (B * A) (fun t y => s t y • f t y) :=
  (hs.map (ContinuousLinearMap.lsmul ℝ ℝ)).act u

lemma pi {f : Hy (Nil (Fin 4 → E))} (h : ∀ j, Fine d i x A (fun t y => f t y j)) :
    Fine d i x A f := by
  have q : J₀ A f := Joint.pi fun j => (h j).jet
  refine ⟨(h 0).meter, q, fun k => Joint.pi fun j => ?_⟩
  exact ((h j).der k).transport ((q.cd2 (h 0).meter.nz).imp fun _ _ g =>
    (pd_apply (g.differentiableAt (by decide)) j).symm)

include u

protected lemma slope : J₀ (A * L₀) (fun t => slope (f t)) :=
  Joint.pi fun j => (u.meter.rad_jet.smul (u.der j)).mono (by ugrow [])

protected lemma bend : J₀ (A * L₀ / d₀) (fun t => bend (f t)) := by
  refine Joint.pi fun i => Joint.pi fun j => ?_
  simp only [bend_apply]
  pjet [u.meter.rad_jet, (u.der j).pd u.meter.nz i]

end Fine
end

namespace Stand

variable (p : Stand d k s K v i x)
include p

lemma fare_rate : Ev (0 < L₀ ∧ L₀ = M₀ / q₀ / R₀) ∧ q₀ / R₀ ≲ L₀ ∧ L₀ ≲ 1 / d₀ := by
  unfold fare; ugrow [p.rates, p.cost_rate p.venue]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Hy ℝ}

lemma fine {f : Hy (X → E)} (hf : Solo subp A (R₀ * rad x) f x) :
    Fine d i x A (fun _ => f) :=
  ⟨p.thinMeter.loosen subp_poly, (p.regular hf).mono_budget subp_poly, fun j=>
    ((p.regular (hf.pd p.ageMeter.nz j)).mono (by ugrow [p.fare_rate, p.rates])).mono_budget subp_poly⟩

lemma fine_fetch {f : Hy (Nil E)} {B : Hy ℝ}
    (hf : Joint poly A d₀ f (back d i x))
    (hg : Joint poly B d₀ (fun t => fderiv ℝ (f t)) (back d i x))
    (hb : B ≲[poly] A * L₀) :
    Fine d i x A (fun t y => f t (back d i y)) := by
  refine ⟨p.thinMeter.loosen subp_poly, p.at_back subp_poly hf, fun j => ?_⟩
  apply (((p.at_back subp_poly hg).act
    ((p.regular (p.solo_back.pd p.ageMeter.nz j)).mono_budget subp_poly)).mono (by ugrow [hb])).transport

  near_here [p.solo_back.joint.pull p.ageMeter.nz (hf.diff_here p.thin_nz),
    (p.fine p.solo_back).diff]
  exact fun _ _ a b => pd_fun_comp a b

lemma fine_rad : Fine d i x (rad x) (fun _ => rad) :=
  p.fine p.ageMeter.rad_jet.solo

lemma fine_const (c : Hy E) : Fine d i x ‖c‖ (fun _ _ => c) :=
  p.fine (AllJetAt.const (.refl _))

end Stand

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
lemma Solo.inv_unit {β : Budget} {l : Hy ℝ} {f : Hy (X → ℝ)} (hf : Solo β 1 l f x)
    (hx : f x ≐[β] 1) :
    Solo β 1 l (fun y => (f y)⁻¹) x := by
  have g : f (x + l • (0 : X)) ≐[β] 1 := by simpa only [smul_zero, add_zero] using hx
  pjet [hf, g]

namespace Active

variable (p : Active d k s K v i h x)
include p

lemma pot_read : Fine d i x R₀ (fun t y => pot t (back d i y)) :=
  p.fine_fetch p.fire.size p.fire.grad (by ugrow [p.rates, p.fare_rate])

lemma pot_grad : Fine d i x q₀ (fun t y => fderiv ℝ (pot t) (back d i y)) :=
  p.fine_fetch p.fire.grad p.fire.hess (by ugrow [p.rates, p.fare_rate])

lemma pot_pd (j : Fin 4) :
    Fine d i x (q₀ / rad x) (fun t => pd j (fun y => pot t (back d i y))) := by
  apply ((p.pot_grad.act (p.fine (p.solo_back.pd p.ageMeter.nz j))).mono (by ugrow [])).congr
  near_here [p.pot_cd, (p.fine p.solo_back).diff]
  exact fun _ _ a b => pd_fun_comp (a.differentiableAt (by decide)) b

lemma delay_pd (j : Fin 4) :
    Fine d i x (q₀ / rad x) (fun t => pd j (delay d i h (pot t))) := by
  have g := p.sky_reg p.cone (fun _ => listening_cd)
  apply ((((p.fine (g.pd p.ageMeter.nz j)).act p.pot_read).mono (by ugrow [p.rates])).add
    (((p.fine g).act (p.pot_pd j)).mono (by ugrow []))).congr
  near_here [(p.fine g).diff, p.pot_read.diff]
  exact fun _ _ a b => pd_clm_apply a b

lemma delay_slope : Fine d i x q₀ (fun t => slope (delay d i h (pot t))) :=
  .pi fun j => (p.fine_rad.smul (p.delay_pd j)).mono (by ugrow [])

lemma delay_bend : J₀ (M₀ / R₀) (fun t => bend (delay d i h (pot t))) := by
  refine Joint.pi fun j => Joint.pi fun k => ?_
  simp only [bend_apply]
  pjet [p.fine_rad.jet, (p.delay_pd k).der j, p.fare_rate]

lemma tug_fine : Fine d i x q₀ (fun t => tug d i h (pot t)) := by
  have hm : Solo subp 1 (R₀ * rad x) (fun y => (mount d i y)ᵀ) x := by pjet [p.solo_mount]
  have hp := (p.solo_pitch p.cone).inv_unit (p.pitch_unit (p.venue.lift_length p.has) p.cone)
  exact ((p.fine hp).smul (((p.fine hm).map mulVecB).act p.delay_slope)).mono (by ugrow [])

lemma replacement_fine : Fine d i x q₀ (fun t => replacement d i h (pot t)) := by
  have ht := (p.solo_temper p.cone).inv_unit (p.temper_unit p.venue p.cone)
  exact ((p.fine ht).smul (p.pot_grad.act
    (p.fine (p.sky_reg p.cone fun _ => ray_cd contDiffAt_id)))).mono (by ugrow [])

lemma pen_fine : Fine d i x q₀ (fun t => pen d i h (pot t)) :=
  ((p.fine (p.sky_reg p.cone fun _ => polarize_cd contDiffAt_id)).act
    (p.replacement_fine.pair p.tug_fine)).mono (by ugrow [])

lemma post_fine : Fine d i x (r * q₀) (fun t => post d i h (pot t)) :=
  (((p.fine p.solo_project).map matrixMulB).act
    ((p.fine_const r).smul p.pen_fine)).mono (by ugrow [])

end Active

/-! ## The two-derivative cost of shifting -/

section
omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : X} {f g : X → E}

lemma slope_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    slope (fun y => f y + g y) x = slope f x + slope g x :=
  congrArg (fun j => j.1.2) (Slot.rj2_add hf hg)

lemma bend_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    bend (fun y => f y + g y) x = bend f x + bend g x :=
  congrArg Prod.snd (Slot.rj2_add hf hg)

lemma slope_left (c : ℝ) (g : X → ℝ) :
    slope (fun y => c * g y) x = c • slope g x := by
  funext i
  change rad x • pd i (c • g) x = c • (rad x • pd i g x)
  rw [pd_const_smul, smul_comm]

lemma veer_pd {g : X → ℝ} (c : ℝ) (v : E) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    pd i (fun y => (c * g y) • v) x = (c * pd i g x) • v := by
  have h : DifferentiableAt ℝ (fun y => c * g y) x := (differentiableAt_const _).mul hg
  rw [pd_smul_const h]
  congr 1
  exact pd_const_smul c

lemma veer_both {g : X → ℝ} (c : ℝ) (v : E)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    let τ := fun y => f y + (c * g y) • v
    slope τ x - slope f x = (fun i => (c * slope g x i) • v) ∧
    bend τ x - bend f x = (fun i j => (c * bend g x i j) • v) := by
  have h : ContDiffAt ℝ 2 (fun y => (c * g y) • v) x :=
    (contDiffAt_const.mul hg).smul contDiffAt_const
  dsimp only
  rw [slope_add hf h, bend_add hf h, add_sub_cancel_left, add_sub_cancel_left]
  constructor
  · funext i
    rw [slope_apply, slope_apply, rpd, rpd, veer_pd c v (hg.differentiableAt (by decide)),
      smul_smul, mul_left_comm]; rfl
  · funext i j
    have e : pd j (fun y => (c * g y) • v) =ᶠ[𝓝 x] (fun y => (c * pd j g y) • v) :=
      (d2_near hg).mono fun _ hy => veer_pd c v hy j
    rw [bend_apply, bend_apply, e.pd_eq, veer_pd c v (d2_pd hg j), smul_smul, mul_left_comm]; rfl

end

namespace Active

variable (p : Active d k s K v i h x)
include p

lemma slip_compare :
    J₀ (r * q₀)
      (fun t y => slope (slip d i h (pot t)) y - slope (back d i) y) ∧
    J₀ (r * M₀ / R₀)
      (fun t y => bend (slip d i h (pot t)) y - bend (back d i) y) := by
  have g : Here x (fun t y=>
      slope (slip d i h (pot t)) y - slope (back d i) y =
        (fun j => (r * slope (delay d i h (pot t)) y j) • e₀) ∧
      bend (slip d i h (pot t)) y - bend (back d i) y =
        (fun j k => (r * bend (delay d i h (pot t)) y j k) • e₀)) := by
    near_here [p.solo_back.joint.cd2 p.ageMeter.nz, p.delayed.cd2 p.thinMeter.nz]
    exact fun _ _ => veer_both _ _
  constructor
  · refine Joint.transport ?_ (g.imp fun _ _ => And.left)
    exact Joint.pi fun j => by pjet [p.delay_slope.jet]
  · refine Joint.transport ?_ (g.imp fun _ _ => And.right)
    exact Joint.pi fun j => Joint.pi fun k => by pjet [p.delay_bend]

end Active

/-- Shifted reed, from differentiating s after `slip`. -/
def reedNew : Hy (Kit → Lift → Half → Fabric → X → X) :=
  fun d i h f => slope (fun y => Pulse.s h (slip d i h f y))

lemma Sight.conic {P : Hy (X → Prop)} (p : Sight d i x) (hc : Ev (Cone d i h x))
    (g : ∀ y : Hy X, Sight d i y → Ev (Cone d i h y) → Ev (P y)) :
    Here x (fun _ y => P y) := by
  have e : Ev (∀ᶠ y in 𝓝 x, Cone d i h y → P y) :=
    p.around fun y q => ev_imp.mpr (g y q)
  filter_upwards [e, p.eventually_cone hc] with _ e h
    using continuous_snd.continuousAt.eventually (h.mp e)

namespace Active

variable (p : Active d k s K v i h x)
include p

lemma reedNew_eq :
    Here x (fun t y => reedNew d i h (pot t) y =
      reed d i h y + r • slope (delay d i h (pot t)) y) := by
  near_here [(p.solo_label p.cone).joint.cd2 p.ageMeter.nz, p.delayed.cd2 p.thinMeter.nz]
  intro _ t y a g
  simp only [reedNew, slip_set, s_setS]
  rw [slope_add a (contDiffAt_const.mul g), slope_left]; rfl

lemma reed_change :
    J₀ (r * q₀) (fun t y => reedNew d i h (pot t) y - reed d i h y) :=
  (p.delay_slope.jet.const_smul (.refl _)).transport
    (p.reedNew_eq.imp fun _ _ e => by rw [e, add_sub_cancel_left])

lemma reedNew_frame :
    Here x (fun t y=>
      (mount d i y)ᵀ *ᵥ reedNew d i h (pot t) y =
        pitch d i h y • (wick (sky d i h y) + r • tug d i h (pot t) y)) := by
  have e : Here x (fun _ y=>
      (mount d i y)ᵀ *ᵥ reed d i h y = pitch d i h y • wick (sky d i h y) ∧
        pitch d i h y ≠ 0) := by
    have hl := p.venue.lift_length p.has
    exact p.conic p.cone fun _ q hc => (q.reed_frame hl hc).and (by ugrow [q.pitch_unit hl hc])
  near_here [p.reedNew_eq, e]
  rintro _ t y g ⟨f, n⟩
  rw [g, mulVec_add, f, mulVec_smul, tug, smul_add, smul_comm _ r, smul_inv_smul₀ n]

end Active

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
