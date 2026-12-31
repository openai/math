module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build.Costs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.ArrayShellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.DelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreExit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticBackdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.GravityAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build

/-!
# Pictures for the patch, phase families and readings

Here we reach `Finish` by sending appropriate views of the cap patch
to the solver and to the optical lemmas; also take the weak readings
of the solved field. The assumptions still to be established at this
stage are `WeakPatch` / `StrongPatch` on the lot.

* `reading`: the weak read follows from reports on the array term,
  together with a solved remainder as in `Split`.
* `choose_strong`, `choose_weak`: phase choices from single-pulse
  models; in the strong family also the end phases.
* `finish_strong`, `finish_weak`: use a patch family to get `Finish`.
* `strong_panel`, `weak_panel`: from array data obtain a panel,
  packaging the hypotheses involving only the metric (not stress /
  residual). Includes escape, shell and read hypotheses.
* `StrongPanel.patch`, `WeakPanel.patch`: how this supplies a patch
  given closure hypotheses, to be handled by the seam calculation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render SmoothBranching.Cyl Solve Branching.Ultra SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Filter Dome Optic
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
  SmoothBranching.FastInstances.Normed ContDiff Topology Solve.Quick Shortcut

sb_fix_matrix

section

/-! ## Frame views -/

def here (r : ℝ) (v : Vertex) (z : V 4) := v.x + (v.L * r) • (v.E *ᵥ z)

lemma show_here (r : ℝ) (v : Vertex) (w : Tensor) (z : V 4) :
    inFrame r v w z = Pulse.action v.E *ᵥ w (here r v z) := rfl

lemma frame_add (r : ℝ) (v : Vertex) (w u : Tensor) :
    inFrame r v (w + u) = inFrame r v w + inFrame r v u := by
  ext1
  exact Matrix.mulVec_add ..

variable [Zoom] [Depth] [Bench]

structure ScreenAt (v : Hy Vertex) (z : Hy (V 4)) : Prop where
  ready : ∃ g : Hy Tensor, Ev (Rig.Ready cap budget g v)
  window : ‖z‖ ≲[mac] 1

namespace ScreenAt
open scoped SmoothBranching.Rig.Pulse.PJ

variable {v : Hy Vertex} {z : Hy (V 4)}

omit [Zoom] [Depth] in
private lemma ticks [Brief] (h : ScreenAt v z) :
    rad v.x ≐[mac] 1 ∧ v.L ≐[mac] 1 ∧ ‖v.E‖ ≲[mac] 1 := by
  obtain ⟨_, e⟩ := h.ready
  ugrow [budget_tick, e.mono fun e => And.intro e.rad.1 (And.intro e.rad.2
    (And.intro e.length.1 (And.intro e.length.2 e.frame)))]

variable [Brief]

private lemma drift (h : ScreenAt v z) :
    AllJetAt mac r (fun y => here r v y - v.x) z := by
  simp only [here, add_sub_cancel_left]
  pjet [h.ticks.2.1, h.ticks.2.2, h.window, Budget.Bound.refl (b := mac) r]

lemma near (h : ScreenAt v z) : ‖here r v z - v.x‖ ≲[mac] r := h.drift.val

variable [Early] [Slow]

lemma pos (h : ScreenAt v z) :
    Ev (0 < rad (here r v z)) ∧ rad (here r v z) ≐[mac] 1 :=
  let ⟨p, b⟩ := radius_near (show ‖here r v z - v.x‖ ≺[mac] rad v.x from
    by tempoR [h.near, h.ticks.1])
  ⟨p.mono And.right, by ugrow [b, h.ticks.1]⟩

lemma mem (h : ScreenAt v z) : Ev (here r v z ∈ X) := h.pos.1.mono fun p => rad_pos_iff.mp p

lemma before (h : ScreenAt v z) : Ev (lat (here r v z) ≤ cap) := by
  obtain ⟨_, e⟩ := h.ready
  have p : Ev (0 < rad v.x) := e.mono fun e => rad_pos_iff.mpr e.mem
  have l : Ev (lat (here r v z) - lat v.x ≤ 2 / budget) := by
    tempoR [p, h.near, h.ticks.1, budget_tick, lat_diff (y := here r v z) p]
  exact filter_all _ => sub_le_iff_le_add'.mp ¡l |>.trans (le_sub_iff_add_le.mp (¡e).lat)

variable {A B : Hy ℝ} {w : Hy Tensor}

lemma frame (h : ScreenAt v z)
    (hw : RawJet poly A r w (here r v z)) : AllJetAt poly A (inFrame r v w) z := by
  have hp := mac_subp.trans subp_poly
  have p : AllJetAt poly A (fun y => w (here r v y)) z := by
    refine Solo.plot hw (by ugrow [r_pos, h.pos.1]) ?_ (.of_forall rfl)
    have j := h.drift.sub (.const h.near)
    simp only [sub_sub_sub_cancel_right] at j
    exact (j.mono (by ugrow [h.pos.2])).mono_budget hp
  unfold inFrame
  change AllJetAt poly A (fun y => Pulse.action v.E *ᵥ w (here r v y)) z
  pjet [p, action_all (z := z) (.const (h.ticks.2.2.mono hp))]

lemma error (h : ScreenAt v z) (hw : Remainder poly A B w) :
    AllJetAt poly A (inFrame r v w) z :=
  h.frame (hw.jet _ h.mem)

lemma adjust {d : Hy Kit} (h : ScreenAt v z) (hw : Adjust d w) :
    AllJetAt poly (r^4) (inFrame r v w) z :=
  h.frame ((Solo.narrow (hw.jet h.mem)
    (by ugrow [h.pos.1]) (by ugrow [r_pos, r_lt])).mono_budget (mac_subp.trans subp_poly))

end ScreenAt

variable {d : Hy Kit} {z : Hy (V 4)}

/-! ## Reading -/

section

lemma red (hd : Post d) (hw : weak = true) (hf : Ev (d.cap < 1)) (hz : ‖z‖ ≲[mac] 1) :
    ScreenAt d.red z :=
  ⟨⟨d.g, filter_all _ => (¡(hd.cap_eq)) ▸ (¡(hd.weakTests hw)).redReady ¡hf⟩, hz⟩

private lemma tiny {i : Hy ℕ} (hd : Post d) (hi : Ev (i ∈ d.tiny)) (hz : ‖z‖ ≲[mac] 1) :
    ScreenAt (d.v i) z :=
  ⟨⟨_, filter_all _ => (¡(hd.ready)) _ ((¡(hd.tiny)) ¡hi)⟩, hz⟩

abbrev LitWave : Hy (Kit → Tensor) :=
  fun d => flashSize r d • (d.flash1.wave + d.flash2.wave)

variable [Early] [Slow] [Brief]

lemma Light.report {q : Hy Pack} (h : Light d q) (hd : Post d) (hw : weak = true)
    (hf : Ev (d.cap < 1)) (hz : ‖z‖ ≲[mac] 1) :
    AllJetAt poly (r ^ (1.46805 : ℝ)) (inFrame r d.red q.1 - LitWave d) z := by
  have hc : Ev (Bench.cap < 1) := filter_all _ => (¡(hd.cap_eq)).symm.trans_lt ¡hf
  obtain ⟨u, hu, e⟩ := h.focused hc
  have s := red hd hw hf hz
  refine (((hu.read z hz).const_smul (flash_size hd)).mono (by ugrow [r_pos])).congr ?_
  filter_upwards [s.mem, s.before, banded, e] with _ hm hb b e
  have hc : Continuous (here r d.red) := by unfold here; fun_prop
  filter_upwards [(hc.tendsto z).eventually (b.before hm hb).2.1] with y hy
  rw [Pi.sub_apply, Pi.sub_apply, show_here, show_here, e, Pi.smul_apply,
    Pi.smul_apply', hy, Pi.one_apply, one_smul, Matrix.mulVec_smul, smul_sub]
  rfl

/-- Approximate readings on the array component. -/
structure Reports (d : Hy Kit) (h : Hy Tensor) : Prop where
  tiny {i : Hy ℕ} (hi : Ev (i ∈ d.tiny)) {z : Hy (V 4)} (hz : ‖z‖ ≲[mac] 1) :
    AllJetAt poly (r ^ (1.47 : ℝ)) (inFrame r (d.v i) h - tinyKey d i) z
  red (hf : Ev (d.cap < 1)) {z : Hy (V 4)} (hz : ‖z‖ ≲[mac] 1) :
    AllJetAt poly (r ^ (1.47 : ℝ)) (inFrame r d.red h) z

variable [Deep] [Spaces.CylAPI] {h w G u : Hy Tensor}
  (hd : Post d) (hw : weak = true) (hr : Reports d h)
  (hs : Split d w) (e : Ev (G = d.g + h + w)) (hu : Adjust d u)

include hd hr hs e hu

private lemma tiny_report {i : Hy ℕ} (hi : Ev (i ∈ d.tiny)) (hz : ‖z‖ ≲[mac] 1) :
    AllJetAt poly (r ^ (1.465 : ℝ))
      (inFrame r (d.v i) (G+u-d.g) - tinyKey d i) z := by
  have s := tiny hd hi hz
  refine ((((hr.tiny hi hz).mono ?_).add (s.error (hs.error hd))).add
    ((s.adjust hu).mono ?_)).congr ?_
  · ugrow [r_pos, r_lt]
  · ugrow [r_pos, r_lt]
  exact e.mono fun e => .of_forall fun y => by
    rw [e, add_assoc, add_assoc, add_sub_cancel_left, frame_add, frame_add]
    simp only [Pi.sub_apply, Pi.add_apply]
    abel

include hw

private lemma red_report (hf : Ev (d.cap < 1)) (hz : ‖z‖ ≲[mac] 1) :
    AllJetAt poly (r ^ (1.46805 : ℝ)) (inFrame r d.red (G+u-d.g) - LitWave d) z := by
  have s := red hd hw hf hz
  obtain ⟨q, l, dark⟩ := hs.strip hd
  refine (((l.report hd hw hf hz).add (((hr.red hf hz).add (s.error dark)).mono ?_)).add
    ((s.adjust hu).mono ?_)).congr ?_
  · ugrow [r_pos, r_lt]
  · ugrow [r_pos, r_lt]
  exact e.mono fun e => .of_forall fun y => by
    rw [show G + u - d.g = q.1 + (h + (w - q.1)) + u from by rw [e]; abel,
      frame_add, frame_add, frame_add]
    simp only [Pi.sub_apply, Pi.add_apply]
    abel

/-- Compare the two readouts.

* Tiny signal: scale r^1.463; total solved remainder, including
  focus, is already smaller.
* Focus (red) signal: scale r^1.468; must separate out the beam
  summand of that remainder, and use the better estimate on what
  remains.
-/
lemma reading {W : Hy ℝ} (hW : W ≲[mac] 1) (J : ℕ) :
    Ev (Placement.Reading J W b r d (G+u)) := by
  refine filter_all _ => ⟨¡?tiny, ¡?red⟩
  case tiny =>
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_forall.mpr fun z =>
      ev_imp.mpr fun hz => ?_
    change Ev (jnorm J (inFrame r _ _ - tinyKey d i) z ≤ _)
    tempo [(tiny_report hd hr hs e hu hi (z := z) (by ugrow [hz, hW]) J).bound]
  case red =>
    refine ev_imp.mpr fun hf => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    change Ev (jnorm J (inFrame r _ _ - LitWave d) z ≤ _)
    tempo [(red_report hd hw hr hs e hu hf (z := z) (by ugrow [hz, hW]) J).bound]

end

/-! ## Phase choices -/

def Spans (d : Hy Kit) (k : Hy Pulse.Keys) (H : Hy Phases) : Prop :=
  ∀ i : Hy ℕ, Ev (i ∈ d.slots) →
    Phase.Strong (d.profile i) (d.strongAmp b i) (strongModel d k i) (H i)

structure Spool (a : Hy Lot) (k : Hy Pulse.Keys) (H : Hy (Param → Phases)) : Prop where
  tracks (J : ℕ) : Ev (Placement.TracksEnds J a H)
  spans {t : Hy Param} (ht : Ev (t ∈ a.K)) : Spans (a.d t) k (H t)

section

omit [Zoom] [Depth] [Bench] in
private lemma bound_congr {β : Budget} {x y z : Hy ℝ} (h : x ≲[β] y)
    (e : Ev (z = x)) : z ≲[β] y := by ugrow [h, e]

omit [Depth] [Bench] in
private lemma phase_congr {p q : Hy Profile} {A : Hy ℝ} {k k' : Hy Tensor}
    {H H' : Hy HalfPhase} (h : Phase.Strong p A k H)
    (e : Ev (q = p ∧ k' = k ∧ H' = H)) : Phase.Strong q A k' H' where
  cd j := filter_all _ => (¡e).2.2.symm ▸ ¡(h.cd j)
  zero := filter_all _ => (¡e).2.2.symm ▸ ¡(h.zero)
  flat := filter_all _ => (¡e).2.2.symm ▸ ¡(h.flat)
  endPhase j _ ht := by
    filter_upwards [e, h.endPhase j ht] with _ e g
    rwa [e.1, e.2.2]
  size hw := (h.size hw).congr (e.mono fun e => by rw [e.2.1])
  small hn _ _ hz hw := (h.small hn hz hw).congr (e.mono fun e => by rw [e.2.2])
  value hn _ _ hz hw := bound_congr (h.value hn hz hw) (e.mono fun e => by rw [e.2.2])
  error hn _ _ hz hw j := (h.error hn hz hw j).congr (e.mono fun e => by rw [e.2.1, e.2.2])
  angle hn hm _ _ hz hw := bound_congr (h.angle hn hm hz hw) (e.mono fun e => by rw [e.2.2])
  jump hn _ hf hp hw :=
    let g := h.jump hn hf hp hw
    ⟨bound_congr g.1 (e.mono fun e => by rw [e.1]),
      bound_congr g.2 (e.mono fun e => by rw [e.1, e.2.2])⟩

variable [Early] {a : Hy Lot} {s : Hy Pulse.Songs}

omit [Depth] [Bench] [Early] in
private lemma follow (ha : Ev (a.Steady 0))
    (hb : Ev (∀ i ∈ a.slots, ∀ t ∈ a.K, (a.d t).strongAmp b i ∈ Phase.box b))
    {p : Hy Profile} {k : Hy (ℝ → Tensor)} {H : Hy (ℝ → HalfPhase)} (h : Phase.Family p k H)
    (J : ℕ) :
    Ev (Placement.TracksEnds J a (fun t i => H ((a.d t).strongAmp b i))) := by
  filter_upwards [ha, hb, h.tends (J+1)] with _ ha hb h i hi w t ht n hn z
  have c : ContinuousOn (fun t => (a.d t).strongAmp b i) a.K :=
    continuousOn_const.mul (ha.amp i hi)
  exact (h w _ (hb i hi t ht) n hn z).reindex
    (((c t ht).tendsto_nhdsWithin (fun _ ht => hb i hi _ ht)).prodMap tendsto_id)

omit [Zoom] [Depth] [Bench] [Early] in
private lemma tracks_pick {J : ℕ} {a : Lot} {G H : Param → Phases}
    (g : Placement.TracksEnds J a G) (h : Placement.TracksEnds J a H) :
    Placement.TracksEnds J a (fun t i => if a.quiet i = Half.past then G t i else H t i) := by
  intro i hi
  dsimp only
  split_ifs
  · exact g i hi
  · exact h i hi

omit [Early] in
private lemma samp (hd : Post d) {i : Hy ℕ} (hi : Ev (i ∈ d.slots)) :
    d.strongAmp b i ≲[mac] √b := by
  unfold Kit.strongAmp
  ugrow [hd.amplitude hi]

private lemma samps (ha : Sweep a) :
    Ev (∀ i ∈ a.slots, ∀ t ∈ a.K, (a.d t).strongAmp b i ∈ Phase.box b) := by
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  change Ev (|_| ≤ (_ : ℝ))
  tempoB [samp (ha.spot ht).toPost ((ha.has_iff ht (i := (i,0))).mpr hi)]

omit [Zoom] [Depth] [Bench] [Early] in
private lemma halves {x : Hy Half} : Ev (x = Half.past) ∨ Ev (x = Half.future) := by
  apply ev_or.mp
  exact .of_forall (by intro; cases x <;> simp)

private lemma spool (hw : weak = false) (ha : Sweep a) {p : Hy Profile}
    (hp : Ev (∀ t ∈ a.K, ∀ i ∈ (a.d t).slots, (a.d t).profile i = p)) {k : Hy Pulse.Keys}
    {G H : Hy (ℝ → HalfPhase)} (h₁ : Phase.Family p (k .past) G)
    (h₂ : Phase.Family p (k .future) H) : ∃ F, Spool a k F := by
  have g := ha.steady 0
  refine ⟨fun t i => if a.quiet i = Half.past then G ((a.d t).strongAmp b i)
    else H ((a.d t).strongAmp b i),
    fun j => filter_all _ => tracks_pick ¡(follow g (samps ha) h₁ j) ¡(follow g (samps ha) h₂ j),
    fun {t} ht i hi => ?_⟩
  have h := (samp (ha.spot ht).toPost hi).mono mac_subp
  rcases halves (x := a.quiet i) with e|e
  · apply phase_congr (h₁.strong _ h)
    filter_upwards [e, g, ht, hi, hp] with _ e g ht hi hp
    simp [hp t ht i hi, strongModel, amp, hw, g.quiet t ht, e]
  · apply phase_congr (h₂.strong _ h)
    filter_upwards [e, g, ht, hi, hp] with _ e g ht hi hp
    simp [hp t ht i hi, strongModel, amp, hw, g.quiet t ht, e]

variable [Phase.Theory]

/-- Phases in the strong array. Pick amplitude families for each of
the two quiet choices. -/
lemma choose_strong (hw : weak = false) (ha : Sweep a) (hs : Pulse.Singly a s) :
    ∃ H, Spool a s.k H := by
  by_cases h : ∃ (t : Hy Param) (_ht : Ev (t ∈ a.K)) (i : Hy ℕ), Ev (i ∈ (a.d t).slots)
  · obtain ⟨t,ht,i,hi⟩ := h
    have hp := ((hs.row ht).score hi).input hw
    obtain ⟨_, h₁⟩ := Phase.Theory.strong (hp Half.past)
    obtain ⟨_, h₂⟩ := Phase.Theory.strong (hp Half.future)
    refine spool hw ha ?_ h₁ h₂
    obtain ⟨_, _, g⟩ := ha.strong hw
    filter_upwards [g, ht, hi] with _ g ht hi y hy j hj
    rw [(g.2 y hy).profile j hj, (g.2 t ht).profile i hi]
  · refine ⟨0, fun _ => ?_, fun ht i hi => (h ⟨_,ht,i,hi⟩).elim⟩
    unfold Placement.TracksEnds
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ev_forall.mpr fun _ => ev_forall.mpr fun t =>
      ev_imp.mpr fun ht => (h ⟨_,ht,i,(ha.has_iff ht (i := (i,0))).mpr hi⟩).elim

lemma choose_weak [Slow] (hw : weak = true) (hd : Post d)
    {k : Hy Pulse.Keys} {v : Hy Pulse.Suite} (hs : Pulse.Soloist d k v) :
    ∃ H : Hy Phases, ∀ i : Hy ℕ, Ev (i ∈ d.slots) →
      Phase.Weak (d.profile i) (d.weakAmp r i) (weakModel d v i) (H i) := by
  obtain ⟨mk, h⟩ := Phase.Theory.weak
  refine ⟨fun i => mk (d.profile i) (v.k₂ i) (d.weakAmp r i), fun i hi =>
    ?_⟩
  simp only [weakModel, amp, hw, ↓reduceIte]
  apply h ((hs.score hi).base hw)
  simpa only [amp, hw, ↓reduceIte] using (hd.amp_weak hw hi).mono mac_subp

end

/-! ## From an adequate patch to a finished placement -/

variable {a : Hy Lot}

def StrongPicture (d : Hy Kit) (k : Hy Pulse.Keys) (g y : Hy Tensor) : Prop :=
  ∃ h : Hy Tensor, Ev (y = g + h) ∧ StrongShell d h (strongModel d k) ∧ StrongGraze d h

/-- What is needed on a strong patch.

* `x` is the whole patch pack (metric, stress, gauge source).
* `g` is its macroscopic part in the metric.
-/
structure StrongPatch (d : Hy Kit) (k : Hy Pulse.Keys) (g : Hy Tensor) (x : Hy Pack) : Prop
    extends Prepared d g x where
  error : Target g (res (panelField d) x) (r^2)
  sharp : Sharp d g
  firm : Firm g
  zero : Ev (d.zero → g = d.g)
  picture : StrongPicture d k g x.1

abbrev LensError (w : Hy Tensor) :=
  Remainder poly (r ^ (1.46 : ℝ)) (r ^ (1.96 : ℝ)) w

def WeakPicture (d : Hy Kit) (s : Hy Pulse.Suite) (y : Hy Tensor) : Prop :=
  ∃ h u : Hy Tensor, Ev (y = d.g + h) ∧
    Reports d h ∧ WeakShell d u (weakModel d s) ∧ LensError (h - u)

/-- Weak patch; the solver will also have to use the preliminary. -/
structure WeakPatch (d : Hy Kit) (s : Hy Pulse.Suite) (x : Hy Pack) (f : Hy Force) : Prop
    extends WeakPrepared d x f where
  picture : WeakPicture d s x.1

section

variable {G U V' : Hy Tensor} {χ : Hy Scalar}

lemma Exact.reg_kit (h : Exact d G) (hd : Post d) :
    Ev (Render.Reg d.cap d.period G) := by
  filter_upwards [h.reg, hd.cap_eq, hd.period_eq] with _ hg hc hp
  rwa [hc, hp]

private lemma Exact.place (h : Exact d G) (hd : Post d)
    (us : Slick U) (vs : Slick V') (ue : Ev (Echo period U)) (ve : Ev (Echo period V'))
    (he : Ev (Echo d.period χ)) (z : Ev (d.zero → U = d.f ∧ V' = d.g)) :
    Ev (Placement.Placed S b d G (U + χ • (G - V'))) := by
  filter_upwards [h.reg_kit hd, h.damped, h.small, us.at_zero, vs.at_zero, ue, ve,
    hd.period_eq, he, z, h.anchor] with _ g dm s u v ue ve p he z a
  refine ⟨g, dm, s, ?_, ?_, fun h => ⟨a h, ?_⟩⟩
  · rw [← p] at ue ve
    intro x
    rw [Pi.add_apply, Pi.smul_apply', Pi.sub_apply, ue, he, ve, g.echo]
    rfl
  · rw [Pi.add_apply, Pi.smul_apply', Pi.sub_apply, u, v, g.cd.at_zero,
      sub_self, smul_zero, add_zero]
  · rw [(z h).1, (z h).2, a h, sub_self, smul_zero, add_zero]

lemma Exact.placed [EAlg.GeometryAPI] (h : Exact d G) (hd : Post d) : Placed d G :=
  ⟨(h.reg_kit hd).mono Reg.echo, (h.reg_kit hd).mono ricFlat_of_reg⟩

end

private lemma result {G U V' : Hy (Param → Tensor)} {χ : Hy (Param → Scalar)}
    (ha : Sweep a) (hg : Tune a.K G) (hu : Tune a.K U) (hv : Tune a.K V')
    {n : ℕ} (ht : Ev (Tracks n a.K χ))
    (hp : ∀ t : Hy Param, Ev (t ∈ a.K) →
      Exact (a.d t) (G t) ∧ Ev (Echo (a.d t).period (χ t)) ∧
        Ev ((a.d t).zero → U t = (a.d t).f ∧ V' t = (a.d t).g)) :
    Ev (Placement.Result n S b a G (fun t => U t + χ t • (G t - V' t))) := by
  refine filter_all _ => ⟨¡?_, ¡(hg.tracks n), fun t h z hz =>
    ((¡(hu.tracks n)) t h z hz).add (((¡ht) t h z hz).smul ((¡((hg.sub hv).tracks n)) t h z hz))⟩
  refine ev_forall.mpr fun t => ev_imp.mpr fun h => ?_
  obtain ⟨e,c,a⟩ := hp t h
  exact e.place (ha.spot h).toPost (hu.slick h) (hv.slick h) (hu.echo h) (hv.echo h) c a

omit [Bench] in
private lemma perturb {h : Hy Tensor} (hu : Adjust d h) : Perturb d h :=
  ⟨hu.echo, fun _ => hu.jet⟩

variable [Early]

lemma Spans.ends {k : Hy Pulse.Keys} {H : Hy Phases}
    (h : Spans d k H) (hd : Foundation d) (j : ℕ) :
    Ev (Placement.Ends j b d H) :=
  ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).endPhase j
    (hd.temporal (i := (i,0)) hi)

variable [Slow] [Deep] [Spaces.CylAPI] [Optic.Theory] [EAlg.GeometryAPI]

lemma StrongPatch.power {k : Hy Pulse.Keys} {g G u : Hy Tensor} {x : Hy Pack}
    {Ph : ℕ} {H : Hy Phases} {W τ : Hy ℝ} {χ : Hy Scalar}
    (p : StrongPatch d k g x) (hw : weak = false) (hd : Post d) (s : Spans d k H)
    (c : Carve d Ph τ χ)
    (hg : Exact d G) (hc : Cost far (Test.x g) (G - x.1) (r^2))
    (hu : Adjust d u) (j : ℕ) (hp : Ev (1 ≤ W)) (hw' : W ≲[mac] 1) :
    Ev (Power j Ph W b r d (G+u) (g + χ • (G-g) + u) H) := by
  obtain ⟨_,e,sh,gr⟩ := p.picture
  refine Optic.Theory.power ⟨hd.strongBase hw, c, p.sharp, sh, gr, hc.strong_error p.firm,
    hg.placed hd, ?_, .of_forall (fun _ => rfl), fun i hi => s i.1 (hi.mono And.left)⟩
    (perturb hu) j W hp hw'
  filter_upwards [e] with _ e
  rw [← e, add_sub_cancel]
  exact Set.eqOn_refl ..

variable [Brief]

lemma WeakPatch.tests [Phase.Theory] {k : Hy Pulse.Keys} {s : Hy Pulse.Suite}
    {x : Hy Pack} {f : Hy Force} {G u : Hy Tensor} {W : Hy ℝ}
    (p : WeakPatch d s x f) (hw : weak = true) (hd : Post d) (hs : Pulse.Soloist d k s)
    (hg : Exact d G) (hc : Split d (G - x.1))
    (hu : Adjust d u) (j : ℕ) (hp : Ev (1 ≤ W)) (hw' : W ≲[mac] 1) :
    Ev (Placement.WeakTests j W b r d (G+u) (d.f + d.mask • (G-d.g) + u)) := by
  obtain ⟨h,v,e,re,sh,er⟩ := p.picture
  obtain ⟨H,ph⟩ := choose_weak hw hd hs
  have w : LensError (G - x.1) :=
    (hc.error hd).mono (by ugrow [r_pos, r_lt]) (by ugrow [r_pos, r_lt])
  have eq : Ev (G = d.g + h + (G - x.1)) := e.mono fun e => by rw [← e, add_sub_cancel]
  refine filter_all _ => ⟨¡(reading hd hw re hc eq hu hw' j), ¡?_⟩
  refine Optic.Theory.lens ⟨hd.weakBase hw, sh, er.add w, hg.placed hd, ?_,
    .of_forall (fun _ => rfl), fun i hi => ph i.1 (hi.mono And.left)⟩
    (perturb hu) j W hp hw'
  filter_upwards [eq] with _ e
  rw [add_assoc, ← add_assoc v, add_sub_cancel, ← add_assoc, ← e]
  exact Set.eqOn_refl ..

variable [Gravity.API] [CorrectionAPI]

omit [Brief] in
lemma finish_strong {k : Hy Pulse.Keys} {H : Hy (Param → Phases)}
    {g : Hy (Param → Tensor)} {x : Hy (Param → Pack)}
    (hw : weak = false) (ha : Sweep a) (hf : Floor a) (s : Spool a k H)
    (hg : Tune a.K g) (hx : Tune a.K x)
    (hp : ∀ t : Hy Param, Ev (t ∈ a.K) → StrongPatch (a.d t) k (g t) (x t)) :
    Finish a := by
  obtain ⟨G, h, e⟩ := correct_strong ha hf hg hx fun t ht =>
    ⟨(hp t ht).toPrepared, (hp t ht).error⟩
  intro Ph
  obtain ⟨_,χ,hχ,c⟩ := Optic.Theory.carve a Ph (ha.steady 0)
    (ha.period_eq.mono fun h => ⟨_,h⟩) fun _ ht => (ha.spot ht).strongBase hw
  exact ⟨G, _, H, {
    result n := result ha h hg hg (hχ.mono fun h => h n) fun t ht =>
      ⟨(e t ht).1, (c t ht).echo, filter_all _ => fun hz =>
        let z := (¡((hp t ht).zero)) hz
        ⟨z.trans (¡((ha.spot ht).fake_eq hw)).symm, z⟩⟩
    tracksEnds _ := s.tracks
    ends _ j := ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
      (s.spans ht).ends (ha.spot ht).foundation j
    power _ t ht _ hu _ hW g j :=
      (hp t ht).power hw (ha.spot ht).toPost (s.spans ht) (c t ht)
        (e t ht).1 (e t ht).2 hu j hW g
    masked hb := by simp [hw] at hb
    tests hb := by simp [hw] at hb }⟩

lemma finish_weak [Phase.Theory] [WeakAPI] [FocusAPI] [MacroAPI]
    {s : Hy Pulse.Songs} {x : Hy (Param → Pack)} {f : Hy (Param → Force)}
    (hw : weak = true) (ha : Sweep a) (hf : Floor a) (hs : Pulse.Singly a s)
    (hx : Tune a.K x) (hF : Tune a.K f)
    (hp : ∀ t : Hy Param, Ev (t ∈ a.K) → WeakPatch (a.d t) (s.row t) (x t) (f t)) :
    Finish a := by
  obtain ⟨G, h, e⟩ := correct_weak hw ha hf hx hF fun t ht => (hp t ht).toWeakPrepared
  have v : Tune a.K (fun t => (a.d t).f) :=
    .of_tracks (fun n => (ha.steady n).mono fun h => h.f)
      (ev_forall.mpr fun _ => ev_imp.mpr fun ht => (ha.spot ht).fake.mono fun h => h.echo)
      (ev_forall.mpr fun _ => ev_imp.mpr fun ht => (ha.spot ht).fake.mono fun h => h.zero)
  exact fun _ => ⟨G, _, 0, {
    result n := result ha h v (tune_base ha) ((ha.steady n).mono fun h => h.mask) fun t ht =>
      ⟨(e t ht).1, ((ha.spot ht).weakBase hw).echo, .of_forall fun _ => ⟨rfl,rfl⟩⟩
    masked _ := .of_forall fun _ _ _ => rfl
    tests _ t ht _ hu _ hW g j :=
      (hp t ht).tests hw (ha.spot ht).toPost (hs.row ht) (e t ht).1 (e t ht).2 hu j hW g
    tracksEnds hb := by simp [hw] at hb
    ends hb := by simp [hw] at hb
    power hb := by simp [hw] at hb }⟩

end

/-! ## Helpers for choosing reference metrics -/

variable [Zoom] [Depth] {g : Hy Tensor} {d : Hy Kit}

structure Reference (d : Hy Kit) (g : Hy Tensor) : Prop where
  firm : Firm g
  close : Wide poly (g - d.g) r

lemma reference [Bench] (hd : Post d) : Reference d d.g :=
  ⟨firm hd, by simpa only [sub_self] using (Cost.zero : Wide poly (0 : Hy Tensor) r)⟩

abbrev DoseOne (w : Hy Tensor) :=
  Dose subp .one (r / b ^ (1.1 : ℝ)) (fun j z => ‖w (dy j z)‖)

variable {u v : Hy Tensor}

lemma add_dose (hu : DoseOne u) (hv : DoseOne v) : DoseOne (u+v) :=
  (hu.add hv).of_le (.of_forall fun _ _ _ => norm_add_le ..)

lemma Reference.sharp [Bench] (hg : Reference d g) (hd : Post d) (hu : DoseOne (g - d.g))
    (he : Ev (Echo period g)) : Sharp d g where
  echo := filter_all _ => (¡(hd.period_eq)).symm ▸ ¡he
  jet _ hz := hg.close.jets hz
  dose := hu

variable [Early]

lemma dose_wide (hu : Wide subp u r) : DoseOne u := by
  refine Dose.of_bounded fun j z hz => (hu.val ?_).trans (by tempoB [])
  filter_upwards [hz] with _ h
  simpa using rad_pos_iff.mp ((by norm_num : (0:ℝ) < 1/128).trans_le h.1)

variable [Slow]

lemma Reference.good {θ : Hy ℝ} (hg : Reference d g)
    (h : Spaces.Shield (met g) (u - g) θ) (hs : θ ≺[subp] 1) :
    Ev (Good u) := by
  refine Spaces.good_of_close hg.firm.metric fun x hx => ?_
  have b := h.sup hx
  simp only [Pi.sub_apply] at b
  simp only [dist_eq_norm]
  tempoB [b, hs]

variable [Deep]

lemma Reference.plus (hg : Reference d g) (hu : Wide poly u r) : Reference d (g + u) :=
  ⟨hg.firm.plus_poly hu, by simpa only [add_sub_right_comm] using! hg.close.add hu⟩

lemma Reference.nearby (hg : Reference d g) : Nearby d.g g :=
  (hg.close.trade (fun _ h => by tempo [h])).bounds

/-! ## Moving an escape conclusion between equal periods -/

omit [Depth] [Early] [Slow] [Deep] in
private lemma cert_period {p q : Hy ℕ} (e : Ev (p = q)) {B δ W a f}
    (h : Exit.Certificate B δ p g W a f) :
    Exit.Certificate B δ q g W a f where
  echo := filter_all _ => ¡e ▸ ¡(h.echo)
  escape := filter_all _ => ¡e ▸ ¡(h.escape)
  local_escape := filter_all _ => ¡e ▸ ¡(h.local_escape)
  patch := h.patch

omit [Early] [Slow] [Deep] in
lemma safe_period {p q : Hy ℕ} (e : Ev (p = q)) (h : Exit.Safe p g u) :
    Exit.Safe q g u where
  smooth := let ⟨_,_,c⟩ := h.smooth; ⟨_,_,cert_period e c⟩
  rough ht he := let ⟨_,_,_,c,t⟩ := h.rough ht (filter_all _ => (¡e).symm ▸ ¡he)
    ⟨_,_,_,cert_period e c,t⟩

/-! ## Weak array at read points

Tiny report will be part of ShellAPI. For the red report need
clearance of the focus from all vertices; use the focus flight test
at the emission point.
-/

section
omit [Zoom] [Depth] [Early] [Slow] [Deep]

open SmoothBranching.Bichar

private lemma clear_red {t : Kit} {S : ℕ} {B : ℝ} (b : 0 < B)
    (h : Placement.Weak S B t) (hf : t.cap < 1) (i : Lift) (hi : t.has i) :
    ¬ Around B⁻¹ (t.vertex i).x t.red.x := by
  have g := h.tests.redReady hf
  have frame := WaveFrame.of_eta (h.reg.good _ g.mem) zero_lt_one
    (g.pull.trans (one_smul ℝ _).symm) g.future
  have n := rad_dir (h.flash1 hf).freq
  let k := sp (t.red.k (dir t.flash1.ξ))
  have hk : k ≠ 0 := by
    have p := frame.push_ne (neg_ne_zero.mpr (rad_pos_iff.mp (n.symm ▸ zero_lt_one)))
    rwa [WaveFrame.push, WaveFrame.wav_eta, rad_neg, n] at p
  have r := rad_pos_iff.mpr g.mem
  have hp : rad ((rad t.red.x)⁻¹ • dir k) * rad t.red.x = 1 := by
    rw [rad_smul, rad_dir hk, mul_one, abs_of_pos (inv_pos.mpr r), inv_mul_cancel₀ r.ne']
  obtain ⟨f,c⟩ := h.tests.focus1 hf _ hp (by
    rw [dir_smul (inv_pos.mpr r), dir_dir, sub_self, norm_zero]; positivity) .past
  have p := (c _ (f.past rfl _ le_rfl)).1 i hi
  rwa [Flight.pos, ray_self, tx_sp] at p

end

variable [Bench] [Brief] {z : Hy (V 4)} {f : Hy (Fans (V 10))}

omit [Deep] in
lemma red_far (hd : Post d) (hw : weak = true) (hf : Ev (d.cap < 1)) (hz : ‖z‖ ≲[mac] 1)
    (i : Hy Lift) (hi : Ev (d.has i)) :
    rad (here r d.red z) ≲[poly] ‖here r d.red z - (d.vertex i).x‖ := by
  have p := red hd hw hf hz
  have c : Ev (budget⁻¹ * rad (d.vertex i).x < ‖d.red.x - (d.vertex i).x‖) :=
    filter_all _ => not_le.mp (clear_red (zero_lt_one.trans_le ¡budget_one)
      ¡(hd.request hw) ¡hf _ ¡hi)
  have l : Ev (‖d.red.x - (d.vertex i).x‖ ≤
      ‖here r d.red z - d.red.x‖ + ‖here r d.red z - (d.vertex i).x‖) :=
    .of_forall (by intro; rw [norm_sub_rev _ d.red.x]; exact norm_sub_le_norm_sub_add_norm_sub ..)
  tempoR [budget_tick, p.near, p.pos, c, l,
    radius_tick (d.vertex i).x, radius_diff (d.vertex i).x (here r d.red z)]

omit [Deep] in
lemma red_mold (hd : Spot d) (hw : weak = true) (hm : Mold d √r f)
    (hf : Ev (d.cap < 1)) (hz : ‖z‖ ≲[mac] 1) :
    AllJetAt poly (r ^ (1.47 : ℝ)) (inFrame r d.red (chorus f)) z :=
  have p := red hd.toPost hw hf hz
  (p.frame (hm.off_sites hd.venue p.mem (red_far hd.toPost hw hf hz))).mono
    (by ugrow [r_pos, r_lt])

/-! ## Assembly from array data: the metric part of the hypotheses -/

variable {θ : Hy ℝ}

omit [Bench] [Brief] [Slow] [Deep] in
lemma Reference.like (hg : Reference d g) : Like d g :=
  ⟨hg.firm.metric, fun hx => hg.close.jets hx⟩

/-- Metric-side hypotheses common to both patches. Here `y` is
the whole approximate metric; `g` the reference for the variable
norms. -/
structure Panel (d : Hy Kit) (g y : Hy Tensor) (θ : Hy ℝ) : Prop extends Reference d g where
  echo : Ev (Echo period g)
  shield : Spaces.Shield (met g) (y - g) θ
  grad (j : Hy ℤ) : intGrad Spaces.ringSet (recenter j (y - g)) ≲[subp] b ^ (0.01 : ℝ)
  safe : Exit.Safe period g y

structure StrongPanel (d : Hy Kit) (k : Hy Pulse.Keys) (g y : Hy Tensor) : Prop
    extends Panel d g y (b ^ (0.39 : ℝ)) where
  sharp : Sharp d g
  zero : Ev (d.zero → g = d.g)
  picture : StrongPicture d k g y

structure WeakPanel (d : Hy Kit) (s : Hy Pulse.Suite) (y : Hy Tensor) : Prop
    extends Panel d d.g y (r ^ (0.49 : ℝ)) where
  picture : WeakPicture d s y

omit [Brief] [Deep] in
lemma StrongPanel.good {k : Hy Pulse.Keys} {y : Hy Tensor} (p : StrongPanel d k g y) :
    Ev (Good y) :=
  p.toReference.good p.shield (by tempoB [])

omit [Brief] [Deep] in
lemma WeakPanel.good {s : Hy Pulse.Suite} {y : Hy Tensor} (p : WeakPanel d s y) :
    Ev (Good y) :=
  p.toReference.good p.shield (by tempoR [])

/-- Reference metric when delaying the array with macro increment `u`. -/
abbrev perch : Hy (Kit → ℝ → Tensor → Fans (V 10) → Tensor) :=
  fun d τ u f => d.g + u + skirt d τ f

section

variable {τ : Hy ℝ}

omit [Deep] in
lemma wide_skirt (hd : Spot d) (hs : SlitGood τ) (hf : Mold d √b f) :
    Wide poly (skirt d τ f) r := by
  refine Cost.of_solo ?_ fun hx => (hf.outside_slit hd.venue hs.pos hs.width hx).mono (by tempoB [])
  have a := hf.support
  exact filter_all _ => by
    rw [skirt, core, Pi.sub_apply, ¡(a.chorus_origin), ¡((a.slit τ).chorus_origin), sub_zero]

lemma perch_ref (hd : Spot d) (hs : SlitGood τ) (hf : Mold d √b f) (hu : Wide subp u r) :
    Reference d (perch d τ u f) :=
  ((reference hd.toPost).plus hu.to_poly).plus (wide_skirt hd hs hf)

lemma strong_panel [Exit.Supply] {k : Hy Pulse.Keys} {H : Hy Phases}
    (hw : weak = false) (hd : Spot d) (hs : SlitGood τ)
    (hf : Mold d √b f) (hu : Wide subp u r)
    (hi : StrongInset d f (strongModel d k)) (sp : Spans d k H)
    (he : Ev (Echo period (perch d τ u f))) (ec : Ev (Echo period (core d τ f)))
    (zero : Ev (d.zero → u = 0 ∧ f = 0)) :
    StrongPanel d k (perch d τ u f) (d.g + u + chorus f) := by
  have hg := perch_ref hd hs hf hu
  have h := hs.arms hd hf hi
  have sh := hg.sharp hd.toPost (by
    simpa only [DoseOne, perch, add_assoc, add_sub_cancel_left] using
      add_dose (dose_wide hu) h.dose) he
  suffices StrongPanel d k (perch d τ u f) (perch d τ u f + core d τ f) by
    simpa only [perch, skirt, add_assoc, sub_add_cancel] using this
  refine {
    toReference := hg
    echo := he
    shield := by simpa only [add_sub_cancel_left] using h.shield hg.like
    grad j := by simpa only [add_sub_cancel_left] using h.grad j
    safe := safe_period hd.period_eq (Exit.Supply.strong (hd.exit_strong hw) sh
      (filter_all _ => (¡(hd.period_eq)).symm ▸ ¡ec) h.shell h.outer sp)
    sharp := sh
    zero := ?_
    picture := ⟨_, .of_forall rfl, h.shell, h.graze⟩
  }
  filter_upwards [zero] with _ z e
  have eq : slit d τ f = f := by
    rw [(z e).2]
    exact funext fun _ => funext fun _ => smul_zero _
  rw [perch, skirt, core, eq, sub_self, (z e).1, add_zero, add_zero]

end

section

variable [Spaces.CylAPI] [ShellAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma tiny_error (hd : Spot d) (hf : WeakMold d f) (he : Ev (OnBeat period f)) :
    LensError (chorus f - chorus (largeSlots d f)) := by
  have hc : XCost d.g (chorus (smallSlots d f)) (r ^ (1.463 : ℝ) * r) := by
    refine ⟨slick_echo period_pos ?_ ?_, (ShellAPI.costs hd).x hd.like hf.small⟩
    · filter_upwards [he] with _ e
      apply OnBeat.chorus
      intro i x
      simp only [smallSlots, sectionOf, bump_fst, decide_eq_true_eq]
      split_ifs
      · exact e i x
      · rfl
    · intro n
      have h : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ n (chorus (smallSlots d f)) x) :=
        ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
          RawJet.cd (hf.small.size hd.venue hx).solo hx (r_pos.mono ne_of_gt) n
      exact filter_all _ => ⟨¡(hf.small.support.chorus_origin), (¡h) _⟩
  refine remainder_congr ((hc.x_error subp_poly (firm hd.toPost)).mono
    (by ugrow [r_pos, r_lt]) (by ugrow [r_pos, r_lt])) ?_
  exact (hf.mold.support.chorus_slots hd.venue).mono fun e => by rw [e, add_sub_cancel_left]

lemma weak_panel [Exit.Supply] {s : Hy Pulse.Suite}
    (hw : weak = true) (hd : Spot d) (hf : WeakMold d f)
    (hi : WeakInset d f (weakModel d s)) (he : Ev (OnBeat period f)) :
    WeakPanel d s (d.g + chorus f) := by
  have a := ShellAPI.weakArms hw hd hf hi
  refine {
    toReference := reference hd.toPost
    echo := hd.echo
    shield := by simpa only [add_sub_cancel_left] using a.shield
    grad j := by simpa only [add_sub_cancel_left] using a.grad j
    safe := safe_period hd.period_eq (Exit.Supply.weak (hd.exit_weak hw)
      (filter_all _ => (¡(hd.period_eq)).symm ▸ (¡he).chorus) (a.total hd.venue hf))
    picture := ⟨_, _, .of_forall rfl, ?_, a.shell, tiny_error hd hf he⟩
  }
  refine ⟨fun {i} hi {z} hz => ?_, fun hc {z} hz => red_mold hd hw hf.mold hc hz⟩
  simpa only [Kit.vertex_zero] using
    (a.tiny (i := (i,0)) hi (hz.mono (mac_subp.trans subp_poly))).mono
      (show r ^ 2 ≲[poly] r ^ (1.47 : ℝ) from by ugrow [r_pos, r_lt])

end

/-! ## Assembly: how much remains after panel -/

/-- Seam-side cap conclusions still needed. -/
structure Closes (d : Hy Kit) (x : Hy Pack) (σ : Hy ℝ) : Prop where
  slick : Slick x
  loop : Ev (Loops period x)
  cap : Ev (Cap cap x.2.1)
  collar : Collar Bench.cap d.g x σ

abbrev Rooted (d : Hy Kit) := StationPoint period cap d.g (panelField d)

variable {x : Hy Pack} {q : Hy Force}

omit [Brief] in
lemma StrongPanel.patch {k : Hy Pulse.Keys} {p : Hy Pack}
    (h : StrongPanel d k g x.1) (hw : weak = false) (hd : Rooted d)
    (hp : Wide subp p r) (he : Ev (Loops period p)) (hp' : Promise d q p)
    (hc : Closes d x 1) (hr : Rolls d g q p x)
    (hz : Ev (d.zero → x = base d)) :
    StrongPatch d k g x where
  ready := ⟨⟨hd, h.nearby, hc.slick, hc.cap, h.shield, hc.collar⟩, h.echo,
    hc.loop, h.safe, h.grad, hr.lifts hw hp he hp'.cap⟩
  anchor := hz
  error := hr.cancel hw hp he hp'
  sharp := h.sharp
  firm := h.firm
  zero := h.zero
  picture := h.picture

omit [Brief] in
lemma WeakPanel.patch [WeakAPI] {s : Hy Pulse.Suite}
    (h : WeakPanel d s x.1) (hw : weak = true) (hd : Rooted d)
    (hs : Start d q) (hb : RegTarget q (r^2)) (hc : Closes d x (√r))
    (he : Target d.g (res (panelField d) x - q) rate)
    (hz : Ev (d.zero → x = base d)) :
    WeakPatch d s x q := by
  have w : WeakProfile period cap d.g (panelField d) x :=
    ⟨hd, hc.slick, hc.cap, h.shield, hc.collar⟩
  have e := WeakAPI.base w
  exact {
    ready := ⟨e.1, h.echo, hc.loop, h.safe, h.grad, e.2⟩
    anchor := hz
    weakProfile := w
    start := hs
    budget := hb
    error := he.trans (rate_weak hw).1
    picture := h.picture
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build
