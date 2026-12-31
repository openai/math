module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Recital.Concert
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Recital

open scoped Names

open_stabilization_methods

/-!
# Rehearsal with the wave residual

At a tiny probe, `Trial` applies. The clipped and local equations
agree: we can use the smaller safety zone on-axis because even
after adding the singular terms we still see the same limiting state.
At other probes we exploit the clip; we've changed the field so we
might not be in the safe set any more.

This puts both model equations in range of the peeling iteration.
Thus `Setup.onstage` and `ShowcaseAPI`, giving our main regularity
theorem. We also deduce estimates on independent probes including
the leading term, and preview estimates for provisional variations.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
section
open SmoothBranching SmoothBranching.Wedge
open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Weyl Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast
sb_fix_matrix

open Stagecraft Branching.Stab SmoothBranching.Stab
open scoped Cusp.Fast

variable {θ : Turf}
local notation "FF" => V 4 → Ten ℝ
local notation "Field" => Ground (Ten ℝ)

variable [Engine] [Gear.Climate] [Tracks]
variable {s : Show θ} {τ : Hy (Take θ)} {M : Mold} {γ : ℕ}
  {B : Budget} {A : Hy (ℝ → ℝ)} {z : Hy (Song θ)}

open Stagecraft.Ledger
local notation "Pack" => Capsule.Packet θ

omit [Engine] [Gear.Climate] [Tracks] in
lemma pass {q : Hy (Ten ℝ)} {y : Ten ℝ} (hy : Near (𝓝 y) q)
    (hg : 0 < γ) (hq : Ev (Ha.Safe (γ - 1) q)) : Ha.Safe γ y := by
  refine lt_of_lt_of_le ?_ ((Near.const _).le (hy.map (Metric.continuous_infEDist.tendsto y)) (hq.mono fun h => h.le))
  rw [ENNReal.inv_lt_inv]
  exact_mod_cast show γ - 1 + 1 < γ + 1 by omega

abbrev bandstand (τ : Take θ) (M : Mold) := still (lead τ M)
abbrev floorPlan (τ : Take θ) (M : Mold) (w : ℝ) := (club τ M w).S
abbrev Check (τ : Hy (Take θ)) (M : Mold) (w : Hy ℝ) :=
  Beat (X := ℝ) .base univ (club τ M w)

/-- Run the Stagecraft calculus on this sector. Smooth primer data, dummy parameter. -/
structure Venue (s : Show θ) (τ : Hy (Take θ)) (M : Mold) (γ : ℕ) (w : Hy ℝ) : Prop extends
    LiveSet .base univ (club τ M w) (bandstand τ M) where
  setup : Setup s τ M γ
  level_w : Ev (|w| ≤ 2)

variable {w : Hy ℝ}
lemma Setup.venue (h : Setup s τ M γ) (hw : Ev (|w| ≤ 2)) : Venue s τ M γ w :=
  ⟨h.live_lead .base hw, h, hw⟩

namespace Venue

variable (h : Venue s τ M γ w)
include h

lemma ray (t : Hy ℝ) : Ev (Ha.Safe (γ - 1) (floorSound τ M (τ.tip.tip t))) := by
  filter_upwards [h.setup.backdrop.safe.2, h.setup.theatre, h.setup.twin] with _ hs he hw
  rw [show floorSound τ M (τ.tip.tip t) = τ.u.uncurry (τ.tip.tip t) from congrArg Prod.snd (hw.jet t).value,
    ← enter_tip]
  exact hs _ _ (he.axis (by simp))

lemma limit (d : Check τ M w) {a} (hg : d.r.Live a (bandstand τ M)) :
    Ha.Safe γ a.2.1.1 := by
  refine pass ?_ h.setup.backdrop.safe.1 (h.ray d.hour)
  have hn : Near (𝓝 a.2.1.1) (floorSound τ M (enter τ d.x)) :=
    hg.byState.near.map continuousAt_id.snd.fst.fst
  rw [Near, Metric.tendsto_nhds]
  intro ε he
  have e := half_pos he
  obtain ⟨C, hC, hL⟩ := spLip (fun x => h.setup.smooth x (.of_forall trivial)) d.hour
  filter_upwards [hn.mem (Metric.ball_mem_nhds _ e), hL,
    h.tip_dist d.hp (d.near hg.tiny) (div_pos e hC)] with _ hd hl hδ
  rw [← add_halves ε]
  refine lt_of_le_of_lt (dist_triangle _ (floorSound τ M (enter τ d.x)) _) (add_lt_add_of_le_of_lt ?_ hd)
  rw [dist_comm]
  exact (hl _ _).trans ((mul_comm C _).le.trans ((le_div_iff₀ hC).mp hδ))

end Venue

abbrev channelAt (τ : Take θ) (u : FF) := still (pull τ (channel τ.tip.env u))
abbrev lineAt (τ : Take θ) (u : FF) := still (pull τ (channel 0 u))

variable {f k : Hy FF} {l : Hy ℝ} {r : Hy (Capsule.Packet θ)}

section
variable [Ha.ClipAPI]

section
omit [Engine] [Gear.Climate] [Tracks]

variable {u v : Hy FF} {a : Hy ℝ} {d : Check τ M w} (hu : d.r.Cost 1 0 (channelAt τ u))
include hu

lemma cost_mic : AllJetAt d.r.B 1 (mic γ) (channelAt τ u d.p d.x) := by
  obtain ⟨_, h⟩ := Shell.limit (Budget.bound_base.mp hu.val0)
  exact .of_near (Ha.ClipAPI.resid_cd γ).contDiffAt h

lemma cost_dry : d.r.Cost 1 0 (still (pull τ (dry γ τ u))) :=
  hu.post (cost_mic hu)

lemma cost_dryD (hv : d.r.Cost a 0 (lineAt τ v)) :
    d.r.Cost a 0 (still (pull τ (dryD γ τ u v))) :=
  (hu.post (cost_mic (γ := γ) hu).fderiv).apply₀ hv

end

abbrev Duet (τ : Hy (Take θ)) (M : Mold) (w : Hy ℝ) (A : Hy (ℝ → ℝ)) (l : Hy ℝ) (r : Hy Pack) :=
  LivePart .base univ (club τ M w) A l (bandstand τ M) (still r)

namespace Venue

variable (h : Venue s τ M γ w)
include h

omit [Ha.ClipAPI] in
/-- Low purity + high estimate on tiny scales ⇒ high purity. -/
lemma turn_up {b : ℝ} (hf : WPure .base (floorPlan τ M w) A 0 f)
    (hp : ∀ d : Check τ M w, d.Tiny → d.r.Cost (A d.hour) b (still f)) :
    WPure .base (floorPlan τ M w) A b f := by
  have q : JointPure .base univ (floorPlan τ M w) A 0 (still f) := .of_const hf
  refine JointPure.slice (f := still f) ⟨Beat.band h.sector ?_, q.lower⟩ zero_mem
  intro d
  by_cases hd : d.Tiny
  · exact hp d hd
  · exact (d.cost q).far hd

omit [Ha.ClipAPI] in
lemma floor (d : Check τ M w) : d.r.Cost 1 0 (channelAt τ (floorSound τ M)) :=
  (h.gauge _ d.hp d.zone).cost

variable [EmitAPI] [FlashAPI] [TransportAPI]

section
variable (hf : WPure .base (floorPlan τ M w) 1 (bass θ) f)
include hf

omit [Ha.ClipAPI] in
lemma chant : Tint .base univ (club τ M w) (bandstand τ M) (still (sing τ M f)) :=
  h.tint (.of_const hf)

omit [Ha.ClipAPI] in
lemma sung (d : Check τ M w) : d.r.Cost 1 0 (channelAt τ (sing τ M f)) := by
  have i := (h.tint_state (h.chant hf) d).level (by upar [h.turf])
  simp only [state, patch_eq] at i
  exact (h.floor d).absorb i

lemma crude : WPure .base (floorPlan τ M w) 1 0 (riff τ M γ f) := by
  refine JointPure.slice (f := still _) ⟨Beat.band h.sector ?_, ?_⟩ zero_mem
  · exact fun d => (cost_dry (h.sung hf d)).sub (cost_dry (h.floor d))
  · filter_upwards [h.tint_mute (h.chant hf)] with _ he p hp x hx
    exact sub_eq_zero.mpr (congrArg (fun j => mic γ (_, j)) (j2_congr (he p hp x hx)))

lemma crudeD (hr : Duet τ M w A l r) (hk : WPure .base (floorPlan τ M w) A (bass θ) k) :
    WPure .base (floorPlan τ M w) A 0 (riffD τ M γ r f k) := by
  have hv : Tinted .base univ (club τ M w) A (bandstand τ M) (still r) (still (acc τ M r k)) :=
    h.tintForm hr.toPart (.of_const hk)
  refine JointPure.slice (f := still _) ⟨Beat.band h.sector ?_, ?_⟩ zero_mem
  · intro d
    have hi := (h.tint_tilt hr.toScroll hv (still (sing τ M f)) d).cost
    simp only [ds, patch_eq] at hi
    exact (cost_dryD (h.sung hf d) hi).sub (cost_dryD (h.floor d) (h.tilt d.r d.hp d.zone hr.toScroll).cost)
  · filter_upwards [h.tint_mute (h.chant hf), h.tint_mute hv] with _ he he' p hp x hx
    exact sub_eq_zero.mpr (congrArg₂ (fun i j => fderiv ℝ (mic γ) (_, i) (0, j))
      (j2_congr (he p hp x hx)) (j2_congr (he' p hp x hx)))

variable (d : Check τ M w) (hd : d.Tiny)
include hd

lemma unclipped : d.r.Here (fun p x =>
    mic γ =ᶠ[𝓝 (channelAt τ (sing τ M f) p x)] Reduced.form.resid ∧
    mic γ =ᶠ[𝓝 (channelAt τ (floorSound τ M) p x)] Reduced.form.resid) := by
  obtain ⟨a, hg⟩ := h.live d.r d.hp d.zone hd
  have hm := (h.tint_live (h.chant hf) d hg).byState
  simp only [state, patch_eq] at hm
  have e : ∀ᶠ y in 𝓝 a, mic γ =ᶠ[𝓝 y] Reduced.form.resid :=
    (continuousAt_id.snd.fst.fst.eventually ((Ha.ClipAPI.isOpen_safe γ).eventually_mem (h.limit d hg))).mono
      fun _ hy => Ha.ClipAPI.resid_eq hy
  work_here [hm.here e, hg.byState.here e] with z h₁ h₂
  exact ⟨h₁, h₂⟩

lemma delta_here : d.r.Here (fun p x =>
    delta (bandstand τ M) (still (note τ M)) (still f) p x = riff τ M γ f x) := by
  work_here [h.unclipped hf d hd] with z he
  exact (congrArg₂ (· - ·) he.1.self_of_nhds he.2.self_of_nhds).symm

lemma flow_here (r : Hy Pack) (k : Hy FF) : d.r.Here (fun p x =>
    flow (bandstand τ M) (still r) (still (note τ M)) (still (answer τ M r)) (still f) (still k) p x =
      riffD τ M γ r f k x) := by
  work_here [h.unclipped hf d hd] with z he
  exact (congrArg₂ (· - ·) (DFunLike.congr_fun he.1.fderiv_eq _) (DFunLike.congr_fun he.2.fderiv_eq _)).symm

end

variable [Reduced.ReducedAPI] [JointInterpAPI] [PrismAPI]

/-- Zero-tail test: playback cancels to high order. -/
lemma start : WPure .base (floorPlan τ M w) 1 (high θ - 1) (riff τ M γ 0) := by
  refine h.turn_up (h.crude .zero) fun d hd => ?_
  refine (((h.trial d hd).defect .zero).relax (by unfold high; upar [h.turf])).congr ?_
  work_here [h.delta_here .zero d hd] with z e
  symm
  change _ - applyLC (seed τ M).alc 0 z.2 = _
  rw [applyLC_zero, Pi.zero_apply, sub_zero]
  exact e

variable [AlignAPI] [LocatorAPI] [RollAPI]

section
omit [Ha.ClipAPI] [EmitAPI] [FlashAPI] [TransportAPI] [JointInterpAPI] [PrismAPI]

lemma action {b : ℝ} (hf : WPure .base (floorPlan τ M w) A b f) :
    WPure .base (floorPlan τ M w) A (b - 1) (applyLC (seed τ M).alc f) :=
  (h.opPure (.of_const hf)).slice zero_mem

lemma mild (hf : WPure .base (floorPlan τ M w) A (bass θ) f) :
    WPure .base (floorPlan τ M w) A 0 (applyLC (seed τ M).alc f) :=
  (h.action hf).mono_b h.sector (by upar [h.turf])

end

/-- Effect of changing the tail by `k`, to within a weight gain. -/
lemma increment {b : ℝ} (hb : Ev (bass θ ≤ b))
    (hf : WPure .base (floorPlan τ M w) 1 (bass θ) f)
    (hk : WPure .base (floorPlan τ M w) 1 b k) :
    WPure .base (floorPlan τ M w) 1 (b - 1 + changeStep θ)
      (riff τ M γ (f + k) - riff τ M γ f - applyLC (seed τ M).alc k) := by
  have hk' := hk.mono_b h.sector hb
  have ha := hf.add hk'
  refine h.turn_up (((h.crude ha).sub (h.crude hf)).sub (h.mild hk')) fun d hd => ?_
  have j := (h.trial d hd).step hb (d.cost (.of_const hf)) (d.cost (.of_const hk))
  refine (j.relax (by unfold changeStep; upar [h.turf])).congr ?_
  work_here [h.delta_here ha d hd, h.delta_here hf d hd] with z e e'
  simp only [still, Pi.sub_apply]
  rw [← e, ← e']
  rfl

variable (hr : Duet τ M w A l r)
include hr

/-- High cancellation with prescribed base and song tails. In particular handles
the zero-tail test at an actual rough base that's already been through the
model argument. No fixed-rates requirement on the song.

At tiny zooms: Taylor triangle (`flow_inc`) with two leading terms.
On song tail use aligned wave operator (one weight). On base tail,
operator variation before alignment (budget two weights). -/
lemma full_volume {b : ℝ} (hl : Ev (bass θ ≤ b)) (hb : Ev (b - 1 ≤ high θ - 2))
    (hf : WPure .base (floorPlan τ M w) 1 (high θ) f)
    (hk : WPure .base (floorPlan τ M w) A b k) :
    WPure .base (floorPlan τ M w) A (b - 1) (riffD τ M γ r f k) := by
  have hh := hf.mono_b h.sector (show Ev (bass θ ≤ high θ) by unfold high; upar [h.turf])
  have hj := hk.mono_b h.sector hl
  refine h.turn_up (h.crudeD hh hr hj) fun d hd => ?_
  have t := h.trialD hr d hd
  have e := t.flow_inc (d.cost (.of_const hh)) (d.cost (.of_const hj))
  have j := t.gauge.deop (t.gauge.dlc_cost t.variation)
    (t.gauge.undo (d.cost (.of_const hf)))
  have i : d.r.Cost (A d.hour) (b - 1) (op (bandstand τ M) (still k)) := d.cost (.of_const (h.action hk))
  have sum := (e.relax (show Ev (b - 1 ≤ treble θ) by unfold high at hb; unfold treble; upar [hb])).add
    (i.add (j.relax hb))
  simp only [sub_add_cancel] at sum
  refine sum.congr ?_
  work_here [h.flow_here hh d hd r k] with z he
  exact he.symm

lemma incrementD {b : ℝ} (hb : Ev (bass θ ≤ b)) {v : Hy FF}
    (hf : WPure .base (floorPlan τ M w) 1 (bass θ) f)
    (hk : WPure .base (floorPlan τ M w) A (bass θ) k)
    (hv : WPure .base (floorPlan τ M w) A b v) :
    WPure .base (floorPlan τ M w) A (b - 1 + changeStep θ)
      (riffD τ M γ r f (k + v) - riffD τ M γ r f k - applyLC (seed τ M).alc v) := by
  have hv' := hv.mono_b h.sector hb
  refine h.turn_up (((h.crudeD hf hr (hk.add hv')).sub
    (h.crudeD hf hr hk)).sub (h.mild hv')) fun d hd => ?_
  have j := (h.trialD hr d hd).step (d.cost (.of_const hf)) (d.cost (.of_const hk))
    (d.cost (.of_const hv))
  refine (j.relax (by unfold changeStep; upar [h.turf])).congr ?_
  work_here [h.flow_here hf d hd r (k + v), h.flow_here hf d hd r k] with z e e'
  simp only [still, Pi.sub_apply]
  rw [← e, ← e']
  rfl

end Venue

/-! ## Local solve → station regularity -/

namespace Setup

variable (h : Setup s τ M γ)
include h

omit [Ha.ClipAPI] in
lemma notes : Ev (bass θ ≤ high θ) ∧ Ev (bass θ ≤ mid θ) ∧
    Ev (mid θ - 1 ≤ high θ - 2) ∧
    (θ.S : ℝ) + 1 ≤ high θ ∧ (θ.S : ℝ) + 1 ≤ mid θ := by
  unfold high mid
  refine ⟨?_, ?_, ?_, ev_const.mp ?_, ev_const.mp ?_⟩ <;> upar [h.turf]

omit [Ha.ClipAPI] in
lemma rising {b : ℝ} (hb : Ev (bass θ ≤ b)) (n : ℕ) : Ev (bass θ ≤ b + n * changeStep θ) := by
  have hd : Ev (0 ≤ changeStep θ) := by unfold changeStep; upar [h.turf]
  filter_upwards [hb, hd] with _ hb hd using le_add_of_le_of_nonneg hb (by positivity)

end Setup

variable [EmitAPI] [FlashAPI] [TransportAPI] [Reduced.ReducedAPI] [JointInterpAPI] [PrismAPI]
  [AlignAPI] [LocatorAPI] [RollAPI]
  [LiftAPI] [ZoomAPI]

namespace Setup

variable (h : Setup s τ M γ)
include h

lemma ready : Peel.Ready .base (stage τ M) (changeStep θ) (seed τ M).alc 1 (high θ)
    (riff τ M γ) := by
  have hb := h.notes.1
  have v := h.venue (.of_forall level)
  exact ⟨h.gap (.one (h.on.mono fun h => h.reg.bright.valid.κ_pos.le)) h.notes.2.2.2.1, v.start,
    fun n _ _ hf hk => v.increment (h.rising hb n) (hf.mono_b v.sector hb) hk⟩

lemma readyD (hb : SoloBase τ M) (hz : Cue .base τ M z A) :
    Peel.Ready .base (stage τ M) (changeStep θ) (seed τ M).alc A (mid θ)
      (riffD τ M γ (solo τ M z) (encore τ M)) := by
  obtain ⟨he, hl, hn, _, hm⟩ := h.notes
  have v := h.venue (.of_forall level)
  have d := h.live_song hz 2
  exact ⟨h.gap hz.breath hm, v.full_volume d hl hn hb.full .zero,
    fun n _ _ hk hv => v.incrementD d (h.rising hl n)
      (hb.full.mono_b v.sector he) (hk.mono_b v.sector hl) hv⟩

end Setup

variable [IndicialAPI] [BorelAPI] [MoldStencilAPI]

/-- Apply peeling twice. In between, the second global step for the base:
replace the model tail by the *actual* tail. -/
lemma Setup.onstage (h : Setup s τ M γ) : Showcase s τ M γ := by
  obtain ⟨_, hf, hn⟩ := h.ready.solve
  have hb := h.from_local hf hn
  refine h.showcase hb (fun hz => ?_)
  obtain ⟨_, hk, hd⟩ := (h.readyD hb hz).solve
  exact h.from_local_song hb hz hk hd
end

class ShowcaseAPI : Prop where
  abundance : Abundance

theorem makeShowcaseAPI [Global.BaseAPI] [Ha.ClipAPI] [MoldAPI] [VocalGeometryAPI] [MoldStencilAPI]
    [EmitAPI] [TransportAPI] [FlashAPI] [Reduced.ReducedAPI] [JointInterpAPI] [AlignAPI] [LocatorAPI]
    [LiftAPI] [RollAPI] [PrismAPI] [ZoomAPI] [IndicialAPI] [BorelAPI] : ShowcaseAPI where
  abundance hv := (exists_concert hv).imp fun _ h => h.dressed.setup.onstage

theorem makeRegularityAPI [Global.BaseAPI] [ShowcaseAPI] : RegularityAPI :=
  ShowcaseAPI.abundance.regularity

theorem makePrimerAPI [ShowcaseAPI] : PrimerAPI := ShowcaseAPI.abundance.primer

/-! ## Independent probes -/

/-- For perturbation theory forget the leading term. -/
lemma Performance.punch (h : Concert s τ M γ) {u ν u₀ : Hy Field} {b : Hy ℝ} {l : ℝ}
    (p : Performance B τ M A b l u ν u₀) (hw : Ev (|w| ≤ 2)) :
    WPure B (floorPlan τ M w) A (bass θ) (pull τ (u.uncurry - u₀.uncurry)) := by
  have i := (p.full.mono_b h.hall (by upar [p.high, p.below])).add p.pure
  refine ((i.mono_b h.hall ?_).congr h.hall ?_).core h.hall (hw.mono fun h => (le_abs_self _).trans h)
  · upar [h.turf, p.low]
  · exact .of_forall fun _ => (sub_add_cancel ..).symm

abbrev voice (τ : Take θ) := still τ.u.uncurry
abbrev harmony (z : Song θ) := still z.u.uncurry

namespace Showcase

variable (h : Showcase s τ M γ)
include h

lemma tint (B : Budget) (hw : Ev (|w| ≤ 2)) :
    Tint B univ (club τ M w) (bandstand τ M) (voice τ) :=
  JointPure.of_const ((h.solo.punch h.toConcert hw).mono_budget B.base_le)

lemma tintD (hw : Ev (|w| ≤ 2)) (hz : WInput B τ M.lo z A) :
    Tinted B univ (club τ M w) A (bandstand τ M) (still (Recital.solo τ M z)) (harmony z) :=
  JointPure.of_const ((h.part hz).2.punch h.toConcert hw)

lemma tint_safe (B : Budget) (hw : Ev (|w| ≤ 2)) :
    SafeTint B univ (club τ M w) (bandstand τ M) (voice τ) :=
  fun d => (h.loft (mainTape τ) hw).safe _ d.hp _ (d.domain.mono fun x => .inl x)

end Showcase

local notation "Tape" => ℤ → Page

abbrev chair (τ : Take θ) (M : Mold) (z : Song θ) := part (sprout τ M z)

variable {p dp : Hy Tape} {ν : Hy ℝ}
/-- Independent probing done through the primer. -/
abbrev hearPlay (τ : Take θ) (M : Mold) (p : Tape) := (club τ M 2).cusp (host τ M p)
abbrev hearBase (τ : Take θ) (M : Mold) (p : Tape) := pull τ (hearPlay τ M p)
abbrev hearPart (τ : Take θ) (M : Mold) (z : Song θ) (p dp : Tape) :=
  (club τ M 2).dcusp (host τ M p) (chair τ M z dp)
abbrev hearTrack (τ : Take θ) (M : Mold) (z : Song θ) (p dp : Tape) :=
  (club τ M 2).followCusp (host τ M p) (chair τ M z dp)
abbrev hearHead (τ : Take θ) (M : Mold) (p : Tape) := Shell.head (club τ M 2) (host τ M p)
abbrev hearDHead (τ : Take θ) (M : Mold) (z : Song θ) (p dp : Tape) :=
  Shell.dhead (club τ M 2) (host τ M p) (chair τ M z dp)

open Probe

section
omit [Engine] [Gear.Climate] [Tracks]
variable (τ : Take θ) (M : Mold) (p : Tape)

lemma reach (x : V 4) :
    reached τ p x ↔ Shell.hit (club τ M 2) p (leave τ x) :=
  by simp only [reached, Shell.hit, Shell.sp_unroll]; rfl

end

namespace Showcase

variable (h : Showcase s τ M γ)
include h

lemma play : Ev (Probe.play τ p = hearPlay τ M p) := by
  filter_upwards [h.stats] with _ hs
  unfold Probe.play
  rw [← hs.play]

lemma pull_play : Ev (aligned τ p = hearBase τ M p) := by
  filter_upwards [h.play (p := p)] with _ he
  rw [aligned, he]

lemma head : Ev (Probe.head τ p = hearHead τ M p) := by
  filter_upwards [h.twin] with _ he
  unfold Probe.head Input.J
  rw [← he.view]
  rfl

section
variable (hz : WInput B τ M.lo z A)
include hz

lemma dplay : Ev (Probe.dplay τ z p dp = hearPart τ M z p dp) := by
  filter_upwards [(h.part hz).1.stats] with _ hs
  unfold Probe.dplay
  rw [← hs.dplay]

lemma follow : Ev (Probe.follow τ z p dp = hearTrack τ M z p dp) := by
  filter_upwards [h.play (p := p), h.dplay (p := p) (dp := dp) hz] with _ he he'
  unfold Probe.follow
  rw [he, he']
  rfl

lemma dhead : Ev (Probe.dhead τ z p dp = hearDHead τ M z p dp) := by
  filter_upwards [h.twin, (h.part hz).1.twin] with _ he hv
  unfold Probe.dhead Input.J Input.dJ
  rw [← he.view, ← he.dview hv]
  rfl
end

lemma pair (hdp : Taped B τ.rates M.lo (fun j _ => A (j * τ.P)) dp)
    (hz : WInput B τ M.lo z A) (hr : Ev (z.rates = 0))
    (hn : Ev (-(0.01 * θ.α) ≤ ν ∧ ν ≤ θ.B)) (ha : Ev (∀ t, A t = Real.exp (ν * τ.rates.κ * t)))
    (p : Hy Tape) :
    LivePart B univ (club τ M 2) A (max 0 ν) (still (host τ M p)) (still (chair τ M z dp)) ∧
    Shell.Fixed univ (still (chair τ M z dp)) := by
  have c := (h.part hz).1
  have hb : Ev (|ν| ≤ θ.B) := by
    have : Ev (-(θ.B : ℝ) ≤ ν ∧ ν ≤ θ.B) := by upar [hn, h.turf]
    exact this.mono fun h => abs_le.mpr h
  have hk := h.on.mono fun h => h.reg.bright.valid.κ_pos.le
  have he : Shell.Fixed univ (still (chair τ M z dp)) := hr.mono fun h _ _ => h
  refine ⟨⟨⟨c.scroll _, Shell.debit ?_ ha hk ?_ hdp,
    hn.mono fun h => ⟨le_max_left .., max_le (Nat.cast_nonneg _) h.2⟩, .inl he⟩, (h.live_song c 2).law⟩, he⟩
  · exact (Bound.of_abs_le (hb.mono fun h => h.trans (le_abs_self _))).trans (.const _)
  · filter_upwards [hb, hk, h.tab_fits] with _ b k f using (mul_le_mul_of_nonneg_right b k).trans f

variable [EmitAPI] [FlashAPI] [TransportAPI] [Reduced.ReducedAPI] [JointInterpAPI] [PrismAPI]
  [AlignAPI] [LocatorAPI] [RollAPI]

/-- Playback shell estimates apply. For wave cancellation at actual field
(in tip settings), perturb the coefficients (`player_tint`). -/
lemma probe (hp : Taped B τ.rates M.lo 1 p) : Estimates B τ M p := by
  have g := h.live (.of_forall level) hp
  have pu := h.play (p := p)
  have pa := h.pull_play (p := p)
  have ph := h.head (p := p)
  constructor
  · obtain ⟨_, _, hl⟩ := g.air.base.load
    filter_upwards [pu, g.air.at_param zero_mem, hl] with _ e h l x hx
    rw [e]
    contrapose!
    rw [reach τ M]
    intro hn
    have hz := h.vanish (x := (still (host τ M p) 0).inv x) (l 0 trivial).fed
      (by rw [h.chart_inv]; exact lt_of_le_of_lt hx (by norm_num)) hn
    rw [h.chart_inv] at hz
    exact hz
  · intro x hx hv
    exact (jet_slice (g.air.away zero_mem (by upar [hx]) hv)).congr (pu.mono fun e => by rw [e])
  · exact (g.sound_pure.slice zero_mem).congr h.hall (pa.mono fun e => by rw [e]; exact eqOn_refl _ _)
  · refine (((g.air.sound .error).slice zero_mem).mono_b h.hall ?_).congr h.hall ?_
    · change Ev (τ.rates.m + _ ≤ τ.rates.m + 0.47 * θ.α)
      upar [h.turf]
    · filter_upwards [pa, ph] with _ pa ph
      rw [pa, ph]
      exact eqOn_refl _ _
  · have q := g.player_tint (h.tint B (.of_forall level)) (h.tint_safe B (.of_forall level))
    refine ((q.slice zero_mem).mono_b h.hall (by upar [h.turf])).congr h.hall ?_
    filter_upwards [pa] with _ pa
    rw [pa]
    exact eqOn_refl _ _

lemma probe_song (hp : Taped B τ.rates M.lo 1 p)
    (hdp : Taped B τ.rates M.lo (fun j _ => A (j * τ.P)) dp)
    (hz : WInput B τ M.lo z A) (hr : Ev (z.rates = 0))
    (hn : Ev (-(0.01 * θ.α) ≤ ν ∧ ν ≤ θ.B)) (ha : Ev (∀ t, A t = Real.exp (ν * τ.rates.κ * t))) :
    DEstimates B τ M A ν z p dp := by
  have g := h.live (.of_forall level) hp
  obtain ⟨v, hf⟩ := h.pair hdp hz hr hn ha p
  have w := g.wind v.toPart
  have pa := h.pull_play (p := p)
  have pd := h.dplay (p := p) (dp := dp) hz
  have pt := h.follow (p := p) (dp := dp) hz
  have ph := h.dhead (p := p) (dp := dp) hz
  constructor
  · obtain ⟨_, _, hl⟩ := g.air.base.load
    obtain ⟨_, _, hl'⟩ := v.fund.load
    filter_upwards [pd, g.air.at_param zero_mem, hl, hl'] with _ e h l l' x hx
    rw [e, reach τ M, reach τ M]
    contrapose!
    rintro ⟨hn, hn'⟩
    have hz := (h.dvanish (x := (still (host τ M p) 0).inv x) (v := chair τ M z dp)
      (l 0 trivial).fed (l' 0 trivial).fed (by rw [h.chart_inv]; exact lt_of_le_of_lt hx (by norm_num)) hn hn').1
    rw [h.chart_inv] at hz
    exact hz
  · intro x hx hv
    exact (jet_slice (g.air.away_d zero_mem w (by upar [v.bound, h.turf]) (by upar [hx]) hv)).congr
      (pd.mono fun e => by rw [e])
  · exact ((g.track_pure v.toPart).slice zero_mem).congr h.hall (pt.mono fun e => by rw [e]; exact eqOn_refl _ _)
  · refine (((g.air.dsound w .error (fun _ => hf)).slice zero_mem).mono_b h.hall ?_).congr h.hall ?_
    · have i : Ev (max 0 ν ≤ ν + 0.01 * θ.α) := by
        have : Ev (0 ≤ ν + 0.01 * θ.α ∧ ν ≤ ν + 0.01 * θ.α) := by upar [hn, h.turf]
        exact this.mono fun h => max_le h.1 h.2
      change Ev (_ ≤ τ.rates.m + 0.47 * θ.α - max 0 ν)
      upar [i, h.turf]
    · filter_upwards [pt, ph] with _ pt ph
      rw [pt, ph]
      exact eqOn_refl _ _
  · have q := g.playerD_tint v hf (h.tint B (.of_forall level))
      (h.tint_safe B (.of_forall level)) (h.tintD (.of_forall level) hz)
    refine ((q.slice zero_mem).mono_b h.hall (by upar [h.turf])).congr h.hall ?_
    filter_upwards [pa, pt] with _ pa pt
    rw [pa, pt]
    exact eqOn_refl _ _

omit h in
theorem makeProbeAPI [ShowcaseAPI] : ProbeAPI where
  probe h := by
    obtain ⟨_, h⟩ := ShowcaseAPI.abundance h
    exact h.probe
  probe_song h := by
    obtain ⟨_, h⟩ := ShowcaseAPI.abundance h
    exact h.probe_song

end Showcase

/-! ## Preview

For a proposed variation we make a smooth local stand-in by extending its
lower data. It will generate exactly the desired playback term. This puts
us back within reach of `full_volume`.
-/

omit [Engine] [Gear.Climate] [Tracks] in
lemma apron : ∃ (χ : V 3 → ℝ) (D : ℝ), ContDiff ℝ ∞ χ ∧ (∀ x, ‖x‖ ≤ 1 → χ x = 1) ∧
    (∀ x, D ≤ ‖x‖ → χ x = 0) := by
  obtain ⟨φ, hc, ho, he⟩ := Correct.exists_cutoff 1
  obtain ⟨d, hd, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (he zero_lt_one)
  refine ⟨fun x => φ (d • x), 1 / d, hc.comp (by change ContDiff _ _ (fun x : V 3 => d • x); fun_prop),
    fun x hx => h ?_, fun x hx => ho _ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul_of_nonneg hd.le]
    exact mul_le_of_le_one_right hd.le hx
  · rw [norm_smul_of_nonneg hd.le, mul_comm]
    exact (div_le_iff₀ hd).mp hx

namespace Venue

variable (h : Venue s τ M γ w)
include h

/-- Globalize smooth aligned data: switch charts, cutting off. -/
lemma to_global {g : Hy FF} (hg : WSmooth .base univ A g) :
    ∃ u : Hy Field, WSmooth .base univ A u.uncurry ∧ Ev (EqOn (pull τ u.uncurry) g (floorPlan τ M w).domain) := by
  obtain ⟨χ, D, hc, he, ho⟩ := apron
  refine ⟨Ground.curry (fun x => χ (sp x) • g (leave τ x)), ?_⟩
  simp only [Ground.uncurry_curry]
  constructor
  · intro x _
    by_cases hl : Ev (‖sp x‖ ≤ D)
    · have hx := (Bound.of_le (.of_forall (norm_nonneg _)) hl).trans (.const _)
      have b : Shell.Step .base (leave τ) x :=
        h.setup.through (a := fun z => z.1.inv z.2) hx (fun _ h => Slot.cd_inv contDiffAt_fst contDiffAt_snd h)
      obtain ⟨_, hn⟩ := Shell.limit hx
      have spStep : Shell.Step .base sp x := .map (spCLM 3) .id
      simpa only [one_mul] using! (spStep.run (.of_near hc.contDiffAt hn)).smul (b.run (hg _ (.of_forall trivial)))
    · refine AllJetAt.zero.congr ?_
      filter_upwards [ev_not.mpr hl] with _ hl
      filter_upwards [((spCLM 3).continuous.norm.tendsto x).eventually (lt_mem_nhds (lt_of_not_ge hl))] with y hy
      rw [ho (sp y) hy.le, zero_smul]
  · filter_upwards [h.setup.theatre, h.central] with _ ht hcen x hx
    change χ _ • g _ = _
    rw [ht.out, he (sp (enter τ x)) ((hcen 0 trivial x hx).le.trans (by norm_num)), one_smul]

lemma extend_lower [LowerAPI] (ha : Steady A)
    {g : Hy FF} (hg : WSmooth .base (floorPlan τ M w).lower A g) :
    ∃ u : Hy Field, WSmooth .base univ A u.uncurry ∧ Ev (EqOn (pull τ u.uncurry) g (floorPlan τ M w).lower) := by
  have e := hg.extend h.sector (ha.cont.mono fun h => h.continuousOn)
  obtain ⟨u, hu, he⟩ := h.to_global (fun x _ => e x (show Ev (x 0 ∈ (floorPlan τ M w).time) from .of_forall trivial))
  refine ⟨u, hu, ?_⟩
  filter_upwards [he, h.sector.valid] with _ e hs x hx using
    (e (hs.lower_subset hx)).trans ((floorPlan τ M w).extend_eqOn _ hx)
end Venue

abbrev low (θ : Turf) : ℝ := 0.9 * (θ.S : ℝ)
abbrev shadow (τ : Take θ) (v : Input θ) := (Preview.cusp τ v).uncurry

structure Stand (τ : Hy (Take θ)) (M : Mold) (w : Hy ℝ) (A : Hy (ℝ → ℝ)) (v : Hy (Input θ)) (r : Hy Pack) : Prop where
  smooth : WSmooth .base univ A r.stem
  agrees : Ev (EqOn (pull τ r.stem) (pull τ v.u.uncurry) (floorPlan τ M w).lower)
  twin : Ev (Twin r.i v τ.tip.tip)
  part (w' : Hy ℝ) : Stagecraft.Part .base univ (club τ M w') A 0 (still r)
  echo : Ev (answer τ M r = shadow τ v)

namespace Venue

abbrev double (v : Input θ) (u : Field) : Input θ := (v.r, 0, u, v.q)

lemma stand [LowerAPI] [EmitAPI]
    {τ : Take θ} {w : ℝ} {A : ℝ → ℝ} (h : Venue s τ M γ w)
    {v : Input θ} (hv : Preview.Variation τ A v)
    (hg : WSmooth .base (floorPlan τ M w).lower A (pull τ v.u.uncurry)) :
    ∃ r : Hy Pack, Stand τ M w A v r := by
  obtain ⟨u, hu, he⟩ := h.extend_lower hv.breath.toSteady hg
  have ht : Ev (Twin (double v u) v τ.tip.tip) := by
    filter_upwards [h.setup.theatre, h.level_w, he, classy hu (buffer θ)] with _ hh hw he hu
    exact hh.twin hw ⟨Ground.Class.zero, hu⟩ ⟨hv.settings.symm ▸ Ground.Class.zero, hv.low⟩
      rfl rfl hv.settings.symm he
  refine ⟨part (double v u) 0, hu, he, ht, fun w' => ?_, ?_⟩
  · refine ⟨scroll (v := double v u) hv.breath.toSteady hu (.of_forall rfl) hv.slots ?_ _,
      Shell.credit (.const _) (.of_forall le_rfl) (.of_forall (by intro; norm_num)) Taped.zero,
      .of_forall ⟨le_rfl, Nat.cast_nonneg _⟩, .inl (.of_forall fun _ _ => hv.rates)⟩
    intro t
    change ‖v.r‖ ≲[.base] _
    rw [hv.rates, norm_zero]
    exact .zero
  · filter_upwards [h.setup.on, h.setup.twin, ht] with _ hon hg ht
    unfold shadow Preview.cusp
    rw [← hg.dplay ht (lt_of_lt_of_le zero_lt_one hon.one) hon.reg.toWell]

end Venue

abbrev rangeMax (θ : Turf) : ℝ := θ.prominence
abbrev finishAt (θ : Turf) := rangeMax θ - 3

variable {v : Hy (Input θ)}
namespace Venue

variable (h : Venue s τ M γ w)
include h

variable [EmitAPI] [FlashAPI] [TransportAPI]

lemma double_voice (hr : Stand τ M w A v r) :
    Away .base τ M A (shadow τ v) ∧ WPure .base (floorPlan τ M w) A (low θ) (pull τ (shadow τ v)) := by
  obtain ⟨hu, hp⟩ := h.setup.heard hr.echo (hr.part 2)
  refine ⟨h.setup.away ⟨hu, hp.field⟩ (by upar [h.setup.turf]), ?_⟩
  refine (hp.mono_b h.setup.hall ?_).core h.setup.hall (h.level_w.mono fun hw => (le_abs_self _).trans hw)
  unfold low
  upar [h.setup.turf]

/-- Decompose provisional variation: smooth stand-in + playback + pure tail. -/
lemma portion (hr : Stand τ M w A v r)
    (hv : WField .base (floorPlan τ M w) A (rangeMax θ) (pull τ (v.u.uncurry - shadow τ v))) :
    ∃ k : Hy FF, WPure .base (floorPlan τ M w) A (rangeMax θ) k ∧
      Ev (acc τ M r k = v.u.uncurry) := by
  refine ⟨pull τ (v.u.uncurry - shadow τ v) - pull τ r.stem,
    (hv.sub (h.setup.load_all hr.smooth h.level_w).field).pure h.sector (.const _) ?_, ?_⟩
  · filter_upwards [hr.agrees, (h.double_voice hr).2.lower] with _ he hu x hx
    rw [Pi.sub_apply, he hx]
    change pull τ v.u.uncurry x - pull τ (shadow τ v) x - _ = _
    rw [hu hx]
    simp
  · filter_upwards [hr.echo, h.setup.theatre] with _ he t
    funext x
    simp only [acc, line, he, Pi.add_apply, Function.comp_apply, Pi.sub_apply, pull, t.back]
    abel

end Venue

namespace Venue

variable (h : Venue s τ M γ w)
include h
variable {x : Hy (V 4)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma seat (hx : Ev (x ∈ (floorPlan τ M w).domain)) : Ev (enter τ x ∈ gate τ M) := by
  filter_upwards [h.setup.theatre, h.level_w, hx] with _ t l x using t.sent' l x

lemma in_step (hx : Ev (x ∈ (floorPlan τ M w).domain)) : Shell.Step B (enter τ) x :=
  h.setup.through (a := fun z => z.1.X z.2) (h.sector.sp_bound hx)
    (fun _ _ => Slot.cd_X contDiffAt_fst contDiffAt_snd)

lemma far_field {f : Hy (V 4 → E)} {b : Hy ℝ}
    (hf : WField B (floorPlan τ M w) A b (pull τ f)) (hb : Ev (0 ≤ b))
    (hx : Ev (x ∈ (floorPlan τ M w).domain)) (hn : ¬Red τ (enter τ x)) :
    AllJetAt B (A (x 0)) f (enter τ x) := by
  have hy : Ev (leave τ (enter τ x) ∈ (floorPlan τ M w).domain) := by
    filter_upwards [h.setup.theatre, hx] with _ t hx; rwa [t.out]
  intro k
  exact h.setup.unpull (h.seat hx) (Daylight.far_field h.sector hf hb hy (not_not.mp hn) k)

variable [Ha.ClipAPI]

abbrev responseAt (γ : ℕ) (τ : Take θ) (e : V 4 → Reduced.Param) (v : FF) :=
  whisper γ e 0 τ.u.uncurry v

/-- In the wave claim switching tip ↔ actual settings costs a smooth error. -/
lemma wash (hb : SoloBase τ M)
    (hv : WField .base (floorPlan τ M w) A (low θ) (pull τ f)) :
    WSmooth .base (floorPlan τ M w).domain A
      (pull τ (responseAt γ τ (wet τ) f) - pull τ (responseAt γ τ τ.tip.env f)) := by
  intro x hx
  apply (h.in_step hx).run (g := responseAt γ τ (wet τ) f - responseAt γ τ τ.tip.env f)
  by_cases hr : Red τ (enter τ x)
  · refine AllJetAt.zero.congr ?_
    filter_upwards [h.setup.flashed hr] with _ he
    filter_upwards [he] with y hy
    simp [responseAt, whisper, channel, hy]
  · have a := hb.voice _ (h.seat hx) hr
    have b := h.far_field hv (by unfold low; upar [h.setup.turf]) hx hr
    exact (jet_whisper (h.setup.backdrop.env _ (.of_forall trivial)) a .zero b).sub
      (jet_whisper (h.setup.env _ (.of_forall trivial)) a .zero b)

lemma singer_safe : Ev (∀ x ∈ (floorPlan τ M w).domain, Ha.Safe γ (τ.u.uncurry (enter τ x))) := by
  filter_upwards [h.setup.backdrop.safe.2, h.setup.theatre, h.level_w] with _ hs t hw x hx
  exact Ha.ClipAPI.safe_mono (hs _ _ (t.ki (t.sent' hw hx))) (Nat.sub_le ..)

omit h [Engine] [Tracks] [Gear.Climate] [Ha.ClipAPI] in
lemma active_lc (τ : Take θ) (y : V 4) :
    τ.active y = Reduced.form.lin (channel (wet τ) τ.u.uncurry y) := by
  unfold channel
  rw [← joint]
  rfl

omit h [Engine] [Tracks] [Gear.Climate] in
lemma respond {τ : Take θ} {y} (hs : Ha.Safe γ (τ.u.uncurry y)) (e) (f : FF) :
    (Reduced.form.lin (channel e τ.u.uncurry y)).resid (j2 f y) = responseAt γ τ e f y := by
  have hz : Ha.Safe γ (channel e τ.u.uncurry y).2.1.1 := hs
  rw [Reduced.lin_resid (Ha.ClipAPI.safe_good hz), ← (Ha.ClipAPI.resid_eq hz).fderiv_eq]
  rfl

lemma close (hb : SoloBase τ M)
    (hv : WField .base (floorPlan τ M w) A (low θ) (pull τ f)) {b : Hy ℝ}
    (hr : WField .base (floorPlan τ M w) A b (pull τ (responseAt γ τ τ.tip.env f))) :
    WField .base (floorPlan τ M w) A b (pull τ (applyLC τ.tip.lc f)) ∧
      WField .base (floorPlan τ M w) A b (pull τ (applyLC τ.active f)) := by
  have i := (h.wash hb hv).field.add hr
  simp only [sub_add_cancel] at i
  refine ⟨hr.congr h.sector ?_, i.congr h.sector ?_⟩
  · filter_upwards [h.singer_safe] with _ hs x hx using respond (hs x hx) _ f
  · filter_upwards [h.singer_safe] with _ hs x hx
    change (τ.active _).resid _ = _
    rw [active_lc]
    exact respond (hs x hx) _ f

end Venue

namespace Showcase

variable [EmitAPI] [FlashAPI] [TransportAPI] [Reduced.ReducedAPI] [JointInterpAPI] [PrismAPI]
  [AlignAPI] [LocatorAPI] [RollAPI]
variable [Ha.ClipAPI]

lemma wave (h : Showcase s τ M γ) (hw : Ev (|w| ≤ 2)) (hr : Stand τ M w A v r)
    (hd : Ev (τ.tip.DLaw v univ))
    (hv : WField .base (floorPlan τ M w) A (low θ) (pull τ v.u.uncurry))
    (hs : WField .base (floorPlan τ M w) A (rangeMax θ) (pull τ (v.u.uncurry - shadow τ v))) :
    WField .base (floorPlan τ M w) A (finishAt θ) (pull τ (applyLC τ.tip.lc v.u.uncurry)) ∧
      WField .base (floorPlan τ M w) A (finishAt θ) (pull τ (applyLC τ.active v.u.uncurry)) := by
  have g := h.venue hw
  have d : Duet τ M w A 0 r := by
    refine ⟨hr.part w, ?_⟩
    filter_upwards [h.twin, hr.twin, hd] with _ ht hv hd _ _ using ht.dlaw hv hd
  obtain ⟨k, hk, he⟩ := g.portion hr hs
  have i := g.full_volume d (by unfold rangeMax; upar [h.turf]) (by unfold rangeMax high; upar)
    (f := encore τ M) (h.solo.full.core h.hall (hw.mono fun h => (le_abs_self _).trans h)) hk
  have high := (i.mono_b g.sector (show Ev (finishAt θ ≤ rangeMax θ - 1) by unfold finishAt; upar)).field
  have e := high.add (h.floor_lowD hr.smooth hw).field
  unfold riffD at e
  simp only [sub_add_cancel] at e
  refine g.close h.solo hv (e.congr g.sector ?_)
  filter_upwards [h.play_encore, he] with _ h he
  rw [h, he]
  exact eqOn_refl _ _

lemma preview [LowerAPI] {τ : Take θ} (h : Showcase s τ M γ) {w : ℝ} (hw : |w| ≤ 2) :
    Preview.Results τ M w := by
  have g := h.venue (.of_forall hw)
  constructor
  · intro A v hv hu
    obtain ⟨_, hr⟩ := g.stand hv hu
    exact g.double_voice hr
  · intro A v hv hd hu hs
    obtain ⟨_, hr⟩ := g.stand hv (WField.lower hu g.sector)
    exact h.wave (.of_forall hw) hr (.of_forall hd) hu hs
end Showcase

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.Recital.makeShowcaseAPI Stabilization.Branching.Wedge.Recital.makeRegularityAPI
  Stabilization.Branching.Wedge.Recital.makePrimerAPI Stabilization.Branching.Wedge.Recital.Showcase.makeProbeAPI

/-!
# Wave windows for the lead, tangent and constraint channels

For actual stations we have a smooth-settings choice: wet keeps the actual
background settings (even for the primer), dry uses tip settings.
`Symbol` factors both LC formulas over the same state, with principal
part independent of that choice. So even the constraint channel with
active settings is zoomable by the same pure perturbation argument.
-/

section
open SmoothBranching SmoothBranching.Wedge
open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Weyl Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast
sb_fix_matrix

open Stagecraft Branching.Stab SmoothBranching.Stab
open scoped Cusp.Fast

variable {θ : Turf}
local notation "FF" => V 4 → Ten ℝ
local notation "Field" => Ground (Ten ℝ)

open Stagecraft.Ledger

abbrev Port (ι : Type) := Capsule.Packet.State → LC ι ℝ
abbrev leadPort : Port SymIx := Reduced.form.lin
abbrev sidePort : Port Ix := fun z => Reduced.cw (z.1, z.2.1)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Symbol (L : Port ι) : Prop where
  principal (z) : (L z).a = Reduced.psym z.2.1.1
  cd (z) : Reduced.Good z.2.1.1 → ContDiffAt ℝ ∞ L z

lemma lead_port [Reduced.ReducedAPI] : Symbol leadPort :=
  ⟨fun _ => rfl, fun _ => Reduced.lin_cd⟩

lemma side_port : Symbol sidePort :=
  ⟨fun _ => rfl, fun _ h => Reduced.cw_cd (contDiffAt_fst.prodMk contDiffAt_snd.fst) h⟩

abbrev Settings := V 4 → Reduced.Param

abbrev tune (L : Port ι) (τ : Take θ) (e : Settings) (u : FF) :=
  τ.tip.al (L ∘ channel e u)

variable {L : Port ι}

lemma Symbol.beat (h : Symbol L) (τ : Take θ) (M : Mold) (e : Settings) (x) :
    (tune L τ e (floorSound τ M) x).a = ((seed τ M).alc x).a := by
  change _ * (L _).a * _ = _
  rw [h.principal]
  rfl

lemma Symbol.pattern (h : Symbol L) {τ : Take θ} {M : Mold} (e : Settings)
    {t} (hp : Pattern θ.a τ.rates (seed τ M).alc t) :
    Pattern θ.a τ.rates (tune L τ e (floorSound τ M)) t := by
  constructor
  · simpa only [h.beat] using hp.toTargets
  · simpa only [h.beat] using hp.symm

/-- Keep the primer parameters too; important is just the Good test. -/
abbrev Annotated := Capsule.Packet.State × (Reduced.Param × Jet2 (V 4))

abbrev payload (L : Port ι) (z : Annotated) := (L (z.2.1, z.1.2), z.2.2)
abbrev pusher (a : LC ι ℝ × Jet2 (V 4)) := a.1.push a.2
abbrev decode (L : Port ι) := pusher ∘ payload L

lemma Symbol.decode_cd (h : Symbol L) (z : Annotated) (hz : Reduced.Good z.1.2.1.1) :
    ContDiffAt ℝ ∞ (decode L) z := by
  let state := fun z : Annotated => (z.2.1, z.1.2)
  have p : ContDiffAt ℝ ∞ state z := contDiffAt_snd.fst.prodMk contDiffAt_fst.snd
  have q : ContDiffAt ℝ ∞ (payload L) z := ((h.cd (state z) hz).comp z p).prodMk contDiffAt_snd.snd
  have c : ContDiff ℝ ∞ (pusher (ι := ι)) := LC.push_cd
  exact c.contDiffAt.comp z q

abbrev overlay (τ : Take θ) (e : Settings) :=
  pull τ (fun y => (e y, Capsule.Packet.skip (j2 (leave τ) y)))
abbrev sample (τ : Take θ) (e : Settings) (u : FF) (x : V 4) : Annotated :=
  (channel τ.tip.env u (enter τ x), overlay τ e x)

omit [Fintype ι] in
lemma decode_sample (τ : Take θ) (e : Settings) (u : FF) (x : V 4) :
    decode L (sample τ e u x) = tune L τ e u x := rfl

variable [Engine] [Gear.Climate] [Tracks]
variable {s : Show θ} {τ : Hy (Take θ)} {M : Mold} {γ : ℕ}
  {B : Budget} {A : Hy (ℝ → ℝ)} {z : Hy (Song θ)}

variable {w : Hy ℝ} {e : Hy Settings}
abbrev Tuning (e : Hy Settings) :=
  WSmooth .base univ 1 e

section
omit [Engine] [Tracks] [Gear.Climate]

lemma gauge_overlay {r : Ledger ℝ} (he : Tuning e) (hb : r.B = .base)
    (hp : r.Perch (bandstand τ M)) :
    r.Cost 1 0 (still (overlay τ e)) := by
  refine Cost.prod (Cost.of_jet ?_) (Cost.of_jet ?_)
  · rw [hb]
    exact (hp.chart _).run (he _ (.of_forall trivial))
  · rw [hb]
    exact hp.back

lemma locate {r : Ledger ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : Hy (ℝ → V 4 → E)} (hb : r.B = .base) (hf : r.Cost 1 0 f) : ∃ z, r.By z f := by
  have i := hf.val0
  rw [hb] at i
  obtain ⟨z, hz⟩ := Shell.limit (Budget.bound_base.mp i)
  exact ⟨z, hf, hz⟩

lemma Symbol.cost {r : Ledger ℝ} (h : Symbol L) {u : Hy FF}
    (hb : r.B = .base)
    (hg : r.Cost 1 0 (channelAt τ u))
    (hs : SafeValue (u (enter τ r.x)))
    (ho : r.Cost 1 0 (still (overlay τ e))) :
    r.Cost 1 0 (still (tune L τ e u)) := by
  obtain ⟨a, ha⟩ := locate hb hg
  obtain ⟨b, hy⟩ := locate hb ho
  let z : Annotated := (a, b)
  have hz : r.By z (still (sample τ e u)) := ha.prod hy
  have good : Reduced.Good z.1.2.1.1 := by
    obtain ⟨a, hn, ha⟩ := hs
    rwa [hz.near.fst.snd.fst.fst.unique hn]
  refine (hz.post (h.decode_cd z good)).cost.congr ?_
  exact .of_forall (.of_forall fun _ => (decode_sample ..).symm)

lemma Symbol.change {r : Ledger ℝ} (h : Symbol L) {u v : Hy FF}
    (hb : r.B = .base)
    {z} (hz : Reduced.Good (Prod.fst (Prod.fst (Prod.snd z))))
    (hu : r.By z (channelAt τ u)) (hv : r.By z (channelAt τ v))
    (ho : r.Cost 1 0 (still (overlay τ e)))
    (hf : r.Cost 1 2 (channelAt τ u - channelAt τ v)) :
    r.Cost 1 2 (still (tune L τ e u - tune L τ e v)) := by
  obtain ⟨b, hy⟩ := locate hb ho
  have cu : r.By ((z, b) : Annotated) (still (sample τ e u)) := hu.prod hy
  have cv : r.By ((z, b) : Annotated) (still (sample τ e v)) := hv.prod hy
  have hc : r.Cost 1 2 (still (sample τ e u) - still (sample τ e v)) := by
    apply (hf.prod Cost.zero).congr
    exact .of_forall (.of_forall fun _ => Prod.ext rfl (sub_self _))
  refine (cu.diff cv (h.decode_cd _ hz) hc).congr ?_
  exact .of_forall (.of_forall fun _ => congrArg₂ (·-·) (decode_sample ..).symm (decode_sample ..).symm)

end

omit [Engine] [Tracks] [Gear.Climate] [Fintype ι] in
lemma vary_key {τ : Take θ} {e e' : Settings} {u v : FF} {x : V 4}
    (he : e (enter τ x) = e' (enter τ x))
    (hj : j2 u (enter τ x) = j2 v (enter τ x)) :
    tune L τ e u x = tune L τ e' v x := by
  change (L (e (enter τ x), j2 u (enter τ x))).push _ = _
  rw [he, hj]
  rfl

namespace Venue

variable (h : Venue s τ M γ w) (p : Symbol L) (he : Tuning e)
include h p he

/-- Operator at primer: zoom prerequisites, since alignment only tests the principal part. -/
lemma pitch [LocatorAPI] [AlignAPI] :
    Console θ (floorPlan τ M w) .base univ 1 (still (tune L τ e (floorSound τ M))) := by
  refine ⟨h.valid, h.sector, h.bright.ev.mono (fun h => h.valid), Steady.one, ?_, ?_⟩
  · exact (h.slices zero_mem).mono fun g _ _ _ => p.pattern _ ((g _).pattern)
  · intro t ht x hx
    have hg := h.gauge (full .base t x) ht hx
    exact (p.cost rfl hg.cost (h.seatSafe ht hx) (gauge_overlay he rfl hg.toPerch)).jet_full

/-- Pure change in coefficients given pure change in field. -/
lemma adjust {u : Hy FF} (hu : Tint .base univ (club τ M w) (bandstand τ M) (still u))
    (hs : SafeTint .base univ (club τ M w) (bandstand τ M) (still u)) :
    JointPure .base univ (floorPlan τ M w) 1 2
      (still (tune L τ e u - tune L τ e (floorSound τ M))) := by
  constructor
  · refine Beat.band h.sector fun d => ?_
    have hg := h.gauge d.r d.hp d.zone
    have ho := gauge_overlay he rfl hg.toPerch
    have i : d.r.Cost 1 2 (channelAt τ u - channelAt τ (floorSound τ M)) := by
      have i := h.tint_state hu d
      simp only [state, patch_eq] at i
      exact i.relax (by upar [h.turf])
    by_cases hd : d.Tiny
    · obtain ⟨z, l⟩ := h.live d.r d.hp d.zone hd
      have b := (h.tint_live hu d l).byState
      simp only [state, patch_eq] at b
      exact p.change rfl l.good b l.byState ho i
    · have c : d.r.Cost 1 0 (channelAt τ (floorSound τ M)) := hg.cost
      have cu := c.absorb (i.level (by upar))
      exact ((p.cost rfl cu (hs d) ho).sub
        (p.cost rfl c (h.seatSafe d.hp d.zone) ho)).far hd
  · filter_upwards [h.tint_mute hu] with _ hm t ht x hx
    have e := j2_congr (hm t ht x hx)
    apply sub_eq_zero.mpr
    exact vary_key rfl e

end Venue

abbrev ConeLC (ι : Type) := V 4 → LC ι ℝ

omit [Engine] [Tracks] [Gear.Climate] in
lemma retune {l l' : Hy (ConeLC ι)}
    (hs : WValid (floorPlan τ M w)) (ht : θ.Valid)
    (hz : GoodZoom θ (floorPlan τ M w) B univ A (still l))
    (hp : JointPure B univ (floorPlan τ M w) A 2 (still (l' - l)))
    (he : Ev (redLC l' = redLC l)) :
    Zoom B (floorPlan τ M w) A (changeStep θ) l' :=
  let hu : Ev (IsOpen (univ : Set ℝ)) := .of_forall isOpen_univ
  ((hz.perturb (l' := still l') ht hs hu ⟨hp,
    (he.mono fun h _ _ t => sub_eq_zero.mpr (congrFun h t))⟩).out ht hs).slice _ zero_mem

abbrev responseLC (i v : Input θ) := i.dalc v
abbrev ClearLC (l : ConeLC SymIx) := ∀ t, ContinuousAt (fun x => l (tx t x)) 0

section
omit [Gear.Climate] [Tracks]
lemma clear [AlignAPI] [LocatorAPI] {i v : Input θ}
    (ht : θ.Valid) (hm : i.Motion univ) (hd : i.DMotion v univ) :
    ClearLC (responseLC i v) := fun _ =>
  (AlignAPI.daligned ht (hm.lamp ht) (hd.dlamp hm.toBase ht) trivial).cd.continuousAt

omit [Engine] in
lemma ray_of_clear {S : Sector} (h : S.Valid) (ht : S.time = univ)
    {l l' : ConeLC SymIx} (hl : ClearLC l) (hl' : ClearLC l') (he : EqOn (l - l') 0 S.lower) :
    redLC l = redLC l' := by
  funext t
  have ts : t ∈ S.time := by rw [ht]; trivial
  have hc : Tendsto sp (𝓝 (tx t (0 : V 3))) (𝓝 0) := (spCLM 3).continuous.tendsto _
  refine tendsto_nhds_unique_of_frequently_eq ((hl t).tendsto.comp hc) ((hl' t).tendsto.comp hc) ?_
  exact (often_lower h ts).mono fun _ hx => sub_eq_zero.mp (he ⟨ts, hx.2⟩)
end

namespace Showcase

variable (h : Showcase s τ M γ)
include h

lemma motion_full : Ev (τ.tip.Motion univ) :=
  (h.on.and h.stats).mono fun h => ⟨h.1.reg.baseReg, h.1.law, h.2.motion.qclass⟩

lemma movement_full (hz : WInput B τ M.lo z A) : Ev (τ.tip.DMotion (songTip z) univ) := by
  obtain ⟨d, hd⟩ := Pullback.exists_larger B
  have c := h.curtain (hz.enlarge hd.1 hd.2)
  have hu : Ev (z.u.Class (buffer θ) univ) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun _ => ev_forall.mpr fun _ =>
      (c.fieldJets _).cd.mono fun h' => h'.of_le (by exact_mod_cast (levels h.valid).2.2.2.1.le)
  filter_upwards [hu, c.law, (h.part hz).1.stats] with _ u l s using ⟨⟨Ground.Class.zero, u⟩, l, s.motion.qclass⟩

/-- Linearized zoom: start from primer zoom; perturb. Check unchanged
ray coefficients by low-order regularity + agreement below. -/
lemma tangent [Reduced.ReducedAPI] [LocatorAPI] [AlignAPI] [RollAPI]
    (hw : Ev (|w| ≤ 2)) (hz : WInput B τ M.lo z A) (hr : Ev (z.rates = 0)) :
    Zoom B (floorPlan τ M w) A (changeStep θ) (responseLC τ.tip (songTip z)) := by
  have c := (h.part hz).1
  have g := h.live_lead B hw
  have p := h.live_song c w
  have i : JointPure B univ (floorPlan τ M w) A 2 (still
      (responseLC τ.tip (songTip z) - responseLC (seed τ M) (sprout τ M z))) :=
    (g.tint_dalc (h.tint B hw) (h.tint_safe B hw) p.toScroll (h.tintD hw hz)).mono_b
      g.sector (by upar [h.turf])
  refine retune g.sector h.valid (g.goodD p (hr.mono fun h _ _ => h)) i ?_
  filter_upwards [g.sector.valid, h.motion_full, h.movement_full hz, h.stats, c.stats, i.lower]
    with _ hs m d hm hd he
  exact ray_of_clear hs rfl (clear h.valid m d) (clear h.valid hm.motion hd.motion) (he 0 trivial)
end Showcase

abbrev original (L : Port ι) (τ : Take θ) (e : Settings) := tune L τ e τ.u.uncurry
abbrev testTone (L : Port ι) (τ : Take θ) (M : Mold) := tune L τ τ.tip.env (floorSound τ M)

namespace Showcase

variable (h : Showcase s τ M γ)
include h

omit [Fintype ι] in
lemma original_red {e e' : Hy Settings} (hseed : Ev (∀ t, e (τ.tip.tip t) = e' (τ.tip.tip t))) :
    Ev (redLC (original L τ e) = redLC (tune L τ e' (floorSound τ M))) := by
  have l := levels h.valid
  have b : 2 ≤ buffer θ := by omega
  filter_upwards [h.twin, hseed] with _ w he
  funext t
  apply vary_key <;> rw [enter_tip]
  · exact he t
  · have j := (w.jet t).snd.symm
    exact Prod.ext (Prod.ext j.value (funext fun i => j.pds_eq (l := [i]) (Nat.le_trans (by simp) b)))
      (funext fun i => funext fun k => j.pds_eq (l := [i, k]) b)

lemma map_zoom [LocatorAPI] [AlignAPI] [RollAPI] (hw : Ev (|w| ≤ 2)) (p : Symbol L) (he : Tuning e) :
    Zoom .base (floorPlan τ M w) 1 (changeStep θ) (original L τ e) := by
  have g := h.venue hw
  exact retune g.sector h.valid ((g.pitch p he).good g.region)
    (g.adjust p he (h.tint .base hw) (h.tint_safe .base hw)) (h.original_red (.of_forall fun _ => rfl))

end Showcase

lemma Venue.side_growth [LocatorAPI] [AlignAPI] [TransportAPI] [LiftAPI]
    (h : Venue s τ M γ w) :
    Growth (floorPlan τ M w) (-1) (testTone sidePort τ M) :=
  h.growthCW zero_mem h.setup.anchor (h.unit zero_mem)

/-! ## Periodicity, gap, windows -/

section
omit [Engine] [Gear.Climate] [Tracks]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {d : V 4} {c : E}

def Shifted (f : V 4 → E) (d : V 4) (c : E) := ∀ x, f (x + d) = f x + c

omit [NormedSpace ℝ E] in
lemma shift_periodic (h : Function.Periodic f d) : Shifted f d 0 :=
  fun x => (h x).trans (add_zero _).symm

lemma shifted_pd (h : Shifted f d c) (i) : Function.Periodic (pd i f) d := by
  intro x
  rw [← pd_add_const (x := x) c]
  unfold pd
  rw [← fderiv_comp_add_right d, funext h]

lemma period_two (h : Function.Periodic f d) : Function.Periodic (j2 f) d :=
  let p := shifted_pd (shift_periodic h)
  fun _ => Prod.ext (Prod.ext (h _) (funext fun i => p i _))
    (funext fun i => funext fun j => shifted_pd (shift_periodic (p j)) i _)

lemma shift_back {f : V 4 → V 4} (h : Shifted f d d) :
    Function.Periodic (fun x => Capsule.Packet.skip (j2 f x)) d :=
  let p := shifted_pd h
  fun _ => Prod.ext (Prod.ext rfl (funext fun i => p i _))
    (funext fun i => funext fun j => shifted_pd (shift_periodic (p j)) i _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma period_bulk {f : Ground E} {P} (h : Function.Periodic f P) :
    Function.Periodic f.uncurry (tx P 0) := by
  intro x
  unfold Ground.uncurry
  rw [sp_add, sp_tx, add_zero, Pi.add_apply]
  exact congrFun (h _) _
end

section
omit [Engine] [Gear.Climate] [Tracks]
variable {τ : Take θ} (hp : τ.tip.Periodic τ.P)
include hp

lemma dry_period : Function.Periodic τ.tip.env (tx τ.P 0) :=
  fun x =>
    let e := congrArg Prod.fst (period_two (period_bulk hp.s) x)
    Prod.ext e rfl

lemma shift_chart (z : Slot θ.a → V 3 → V 3) :
    Shifted (fun x => tx (x 0) (z (τ.frame (x 0)) (sp x))) (tx τ.P 0) (tx τ.P 0) := by
  have hc : Function.Periodic τ.frame τ.P := fun t => congrArg Prod.fst (hp.q t)
  intro x
  dsimp only
  rw [sp_add, sp_tx, add_zero, Pi.add_apply]
  change tx (x 0 + τ.P) (z (τ.frame (x 0 + τ.P)) _) = _
  rw [hc _, ← tx_add, add_zero]

omit [Fintype ι] in
lemma channel_period {e : Settings} (he : Function.Periodic e (tx τ.P 0)) :
    Function.Periodic (original L τ e) (tx τ.P 0) := by
  intro x
  have eh : Shifted (enter τ) _ _ := shift_chart hp Slot.X
  have ep := period_two (period_bulk hp.u)
  have eb := shift_back (f := leave τ) (shift_chart hp Slot.inv)
  let tone := fun y => (L (channel e τ.u.uncurry y)).push (Capsule.Packet.skip (j2 (leave τ) y))
  change tone (enter τ _) = tone (enter τ x)
  rw [eh]
  unfold tone channel
  rw [he, show τ.u = τ.tip.u from rfl, ep]
  exact congrArg _ (eb _)
end

structure Preset (τ : Hy (Take θ)) (e : Hy Settings) : Prop where
  tuning : Tuning e
  seed : Ev (∀ t, e (τ.tip.tip t) = τ.tip.env (τ.tip.tip t))
  periodic : Ev (Function.Periodic e (tx τ.P 0))

namespace Showcase

variable (h : Showcase s τ M γ)
include h

lemma dry_preset : Preset τ τ.tip.env :=
  ⟨h.env, .of_forall fun _ => rfl, h.on.mono fun h => dry_period h.periodic⟩

lemma wet_preset : Preset τ (wet τ) := by
  refine ⟨h.backdrop.env, ev_forall.mpr (fun t => ?_), ?_⟩
  · have hr : Red τ (τ.tip.tip t) := by
      refine near_zero_iff.mp ((Near.const _).congr ?_)
      filter_upwards [h.theatre] with _ he
      rw [← enter_tip, he.out]
      simp
    exact (h.flashed hr).mono fun e => e.self_of_nhds
  · exact h.on.mono fun h => period_bulk (h.studio.periodic.env _ h.periodic.u)

variable [LocatorAPI] [AlignAPI] [RollAPI] [ZoomAPI]

/-- Pass growth estimates from primer (tip settings) to actual field
with chosen settings: ray coefficients unchanged. -/
lemma channel_window (hw : Ev (|w| ≤ 2)) (p : Symbol L) (he : Preset τ e) {m : Hy ℝ}
    (hg : Growth (floorPlan τ M w) m (testTone L τ M))
    {b : ℝ} (hb : Ev (m + 0.1 + 0.1 ≤ b)) :
    WWindow τ (floorPlan τ M w) b (original L τ e) := by
  have hz := h.map_zoom hw p he.tuning
  have g := hg.congr (h.original_red he.seed)
  refine ⟨?_, hz, fun ha => g.gap hz (.of_forall rfl) ha.toSteady (.const _) ha.past
    (e := 0.1) (by norm_num) hb⟩
  filter_upwards [h.on, he.periodic] with _ ht he t y
  simpa only [← tx_add, add_zero] using channel_period (L := L) ht.periodic he (tx t y)

variable [TransportAPI] [LiftAPI]

lemma side_window (hw : Ev (|w| ≤ 2)) (he : Preset τ e) :
    WWindow τ (floorPlan τ M w) 0 (original sidePort τ e) :=
  h.channel_window hw side_port he (h.venue hw).side_growth (by upar)

variable [Reduced.ReducedAPI]

lemma lead_window (hw : Ev (|w| ≤ 2)) (he : Preset τ e) :
    WWindow τ (floorPlan τ M w) (θ.S + 1) (original leadPort τ e) :=
  h.channel_window hw lead_port he (h.growth hw) (by upar [h.turf])

lemma active_window (hw : Ev (|w| ≤ 2)) :
    WWindow τ (floorPlan τ M w) (θ.S + 1) τ.activeAl := by
  have e (τ : Take θ) : τ.activeAl = original leadPort τ (wet τ) :=
    congrArg (τ.tip.al) (funext (Venue.active_lc τ))
  simp only [e]
  exact h.lead_window hw h.wet_preset

lemma windows (hw : Ev (|w| ≤ 2)) : WWindows τ M w :=
  ⟨h.lead_window hw h.dry_preset, h.active_window hw,
    h.side_window hw h.dry_preset, h.side_window hw h.wet_preset,
    fun hz => h.tangent hw hz⟩

end Showcase

theorem makeStationAPI [ShowcaseAPI] [LocatorAPI] [AlignAPI] [RollAPI] [ZoomAPI]
    [TransportAPI] [LiftAPI] [Reduced.ReducedAPI]
    [EmitAPI] [FlashAPI] [PrismAPI] [JointInterpAPI] [Ha.ClipAPI] [LowerAPI] : StationAPI where
  windows hv _ hw := by
    obtain ⟨_, h⟩ := ShowcaseAPI.abundance hv
    exact h.windows hw
  preview hv _ hw := by
    obtain ⟨_, h⟩ := ShowcaseAPI.abundance hv
    exact h.preview hw

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.Recital.makeStationAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Recital
