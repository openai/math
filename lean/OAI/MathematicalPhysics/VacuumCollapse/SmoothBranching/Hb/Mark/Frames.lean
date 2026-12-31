module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.FramesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.IntrinsicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.Reader
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.Reading
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Camera
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Frames at all gates, at write gates via parallel screen reading

Provider of `FramesAPI`. Also locality under agreement of
the metric along the source.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Matrix Code
open scoped Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix
lemma writer {c : Circuit} {a} (ha : a ∈ c.gates) (hw : a.kind = .write) :
    a ∈ c.writes :=
  c.mem_writes.mpr ⟨ha,hw⟩

lemma is_write {c : Circuit} {a} (ha : a ∈ c.writes) : a.kind = .write :=
  (c.mem_writes.mp ha).2

lemma is_logic {c : Circuit} {a} (ha : a ∈ c.emitters) : a.kind ≠ .write :=
  (c.mem_emitters.mp ha).2

lemma pilot_red : wav (eta 4) Spin.pilot = red := by
  rw [Spin.wav_pilot]
  ext i
  fin_cases i <;> simp [red]

lemma frame_col (g z e a) : (gateFrame g z e a).col 0 = (rawFrame z a).col 0 := by
  simp only [gateFrame]; split <;> simp [Spin.frame_zero, Spin.repair_col]

namespace Frames

variable [Frame.ReadingAPI]

lemma beam {g : Met} {e} {p μ} (hr : Frame.Present μ p g e) (t) :
    Spin.Beam (g (Frame.point g e t)) (ray g 0 e t).2 :=
  ⟨(hr.facts.lives _).finish.1.sliced, (hr.facts.lives _).finish.2⟩

section
variable [Frame.ZoomAPI] [CurvatureAPI]

lemma facts {j : Job} {g z e}
    (hr : Frame.Present j.a j.P g e)
    (_hs : ∀ a ∈ j.c.emitters, Sliced (g (logicEvent z a)))
    (h : FramesOK j g z e) :
    FramesFacts j g z e := by
  have seed : Spin.Pos (g (Frame.point g e (z .initTime))) (ray g 0 e (z .initTime)).2
      (seedScreen g z e) :=
    h.seed.2.pos (beam hr _).sliced h.seed.1
  have screen t : Spin.Pos (g (Frame.point g e t)) (ray g 0 e t).2 (redScreen g z e t) := by
    have lh := hr.facts.lives (z .initTime)
    have p := Spin.moved_pos (lh.changeStart (hr.facts.lives t)) seed
    rw [lh.comp (hr.facts.lives t)] at p
    exact p
  have camera a (ha : a ∈ j.c.gates) :
      Spin.Camera (g (gateAt g z e a)) (gateFrame g z e a) := by
    simp only [gateFrame]
    split
    · next hw =>
        have t := h.write _ (writer ha hw)
        rw [gateAt_write hw] at t ⊢
        exact (screen _).camera (beam hr _).sliced t
    · next hw => exact (h.logic _ (emitter ha hw)).camera
  have cv a (ha : a ∈ j.c.writes) :
      let k := cov g (z (.gateTime a)) (ray g 0 e (z (.gateTime a)))
      (gateFrame g z e a)ᵀ *ᵥ k = (k ⬝ᵥ (rawFrame z a).col 0) • red := by
    simp only [gateFrame, is_write ha, ↓reduceIte, gateAt_write (is_write ha), ← pilot_red]
    exact (beam hr _).frame_wav (screen _).toScreen _
  refine ⟨seed, screen, ?_, fun _ => frame_col .., ?_, ?_⟩
  · intro a ha
    rw [gateScale, ← frame_col g z e a]
    have h := camera a ha
    exact ⟨Spin.size_pos h.time,h.pull,h.time.2,h.det⟩
  · intro a ha
    have t := h.write _ ha
    rw [gateAt_write (is_write ha)] at t
    exact ⟨_, (beam hr _).wav_pos t, cv _ ha⟩
  · intro hg a ha
    have ht := (writePhase_facts hr hg (is_write ha) (h.write _ ha)).normalized
    rw [writePhase_grad, gateAt_write (is_write ha), (redOptical_facts hr hg).grad,
      smul_smul] at ht ⊢
    rw [smul_dotProduct, smul_eq_mul] at ht
    rw [mulVec_smul, cv a ha, smul_smul, ht, one_smul]

end

/-- Common convergence argument (weak via dummy and plot). -/
structure Trace {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Job) (n : ℕ) (l : Filter ι) (g : ι → E → Met) (g₀ : E → Met)
    (z : ι → E → Knob → ℝ) (z₀ : E → Knob → ℝ)
    (e : ι → E → Bichar.Phase) (e₀ : E → Bichar.Phase) (x : E) : Prop where
  hr : Frame.Present j.a j.P (g₀ x) (e₀ x)
  hz : TendsKnobsAt j n l z z₀ x
  hl : TendsLogicAt j n l g g₀ z z₀ x
  ok : FramesOK j (g₀ x) (z₀ x) (e₀ x)
  ray {t t₀} : TendsCAt n l t t₀ x →
    TendsCAt n l (fun i y => ray (g i y) 0 (e i y) (t i y))
      (fun y => ray (g₀ y) 0 (e₀ y) (t₀ y)) x
  met (t) : TendsCAt n l (fun i y => g i y.1 y.2) (fun y => g₀ y.1 y.2)
    (x, Frame.point (g₀ x) (e₀ x) t)
  move (r t w) : TendsCAt n l
    (fun i y => inputs (Spin.moved (g i y.1.1)) y.1.2 y.2)
    (fun y => inputs (Spin.moved (g₀ y.1.1)) y.1.2 y.2)
    ((x, r, Bichar.ray (g₀ x) 0 (e₀ x) r, t), w)

namespace Trace
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : Job} {n : ℕ} {l : Filter ι} {g : ι → E → Met} {g₀ : E → Met}
    {z : ι → E → Knob → ℝ} {z₀ : E → Knob → ℝ}
    {e : ι → E → Bichar.Phase} {e₀ : E → Bichar.Phase} {x : E}
    (h : Trace j n l g g₀ z z₀ e e₀ x)
include h

section
omit [Frame.ReadingAPI]

lemma point {t t₀} (ht : TendsCAt n l t t₀ x) :
    TendsCAt n l (fun i y => Frame.point (g i y) (e i y) (t i y))
      (fun y => Frame.point (g₀ y) (e₀ y) (t₀ y)) x :=
  tends_tx ht (h.ray ht).fst

lemma metric {t t₀} (ht : TendsCAt n l t t₀ x) :
    TendsCAt n l (fun i y => g i y (Frame.point (g i y) (e i y) (t i y)))
      (fun y => g₀ y (Frame.point (g₀ y) (e₀ y) (t₀ y))) x :=
  (tendsCAt_id.prodMk (h.point ht)).andThen (h.met _)

lemma initTime : TendsCAt n l (fun i y => z i y .initTime) (fun y => z₀ y .initTime) x :=
  h.hz _ ak_initTime

lemma init (k) : TendsCAt n l (fun i y => rawInit (z i y) k) (fun y => rawInit (z₀ y) k) x :=
  .pi fun i => h.hz _ (ak_init i k)

lemma time {a} (ha : a ∈ j.c.gates) :
    TendsCAt n l (fun i y => z i y (.gateTime a)) (fun y => z₀ y (.gateTime a)) x :=
  h.hz _ (ak_gateTime ha)

lemma raw {a} (ha : a ∈ j.c.gates) :
    TendsCAt n l (fun i y => rawFrame (z i y) a) (fun y => rawFrame (z₀ y) a) x :=
  TendsCAt.pi fun i => .pi fun k => h.hz _ (ak_frame ha i k)

lemma col {a} (ha : a ∈ j.c.gates) :
    TendsCAt n l (fun i y => (rawFrame (z i y) a).col 0)
      (fun y => (rawFrame (z₀ y) a).col 0) x :=
  .pi fun i => h.hz _ (ak_frame ha i 0)

lemma gate {a} (ha : a ∈ j.c.gates) :
    TendsCAt n l (fun i y => gateAt (g i y) (z i y) (e i y) a)
      (fun y => gateAt (g₀ y) (z₀ y) (e₀ y) a) x := by
  simp only [gateAt]
  split
  · exact h.point (h.time ha)
  · next hw => exact tends_logicEvent h.hz (emitter ha hw)

lemma gateG {a} (ha : a ∈ j.c.gates) :
    TendsCAt n l (fun i y => g i y (gateAt (g i y) (z i y) (e i y) a))
      (fun y => g₀ y (gateAt (g₀ y) (z₀ y) (e₀ y) a)) x := by
  simp only [gateAt]
  split
  · exact h.metric (h.time ha)
  · next hw => exact h.hl.eval (emitter ha hw)

lemma scale {a} (ha : a ∈ j.c.gates) :
    TendsCAt n l (fun i y => gateScale (g i y) (z i y) (e i y) a)
      (fun y => gateScale (g₀ y) (z₀ y) (e₀ y) a) x := by
  refine ((h.gateG ha).prodMk (h.col ha)).post (Spin.cd_size ?_)
  by_cases hw : a.kind = .write
  · exact h.ok.write _ (writer ha hw)
  · exact (h.ok.logic _ (emitter ha hw)).time

end

lemma seed :
    TendsCAt n l (fun i y => seedScreen (g i y) (z i y) (e i y))
      (fun y => seedScreen (g₀ y) (z₀ y) (e₀ y)) x :=
  ((h.metric h.initTime).prodMk ((h.ray h.initTime).snd.prodMk
    ((h.init 0).prodMk ((h.init 1).prodMk (h.init 2))))).post
    (h.ok.seed.2.cd (beam h.hr _).sliced h.ok.seed.1)

lemma screen (t) :
    TendsCAt n l (fun i y => redScreen (g i y.1) (z i y.1) (e i y.1) y.2)
      (fun y => redScreen (g₀ y.1) (z₀ y.1) (e₀ y.1) y.2) (x, t) :=
  ((tendsCAt_fst.prodMk (h.initTime.fst'.prodMk ((h.ray h.initTime).fst'.prodMk
    tendsCAt_snd))).prodMk h.seed.fst').andThen (h.move _ _ _)

lemma frame {a} (ha : a ∈ j.c.gates) :
    TendsCAt n l (fun i y => gateFrame (g i y) (z i y) (e i y) a)
      (fun y => gateFrame (g₀ y) (z₀ y) (e₀ y) a) x := by
  simp only [gateFrame]
  split
  · next hw =>
      have ho := h.ok.write _ (writer ha hw)
      have ht := h.time ha
      have sc := (tendsCAt_id.prodMk ht).andThen (h.screen _)
      simp only [gateAt_write hw] at ho ⊢
      exact ((h.metric ht).prodMk ((h.ray ht).snd.prodMk ((h.col ha).prodMk sc))).post
        ((beam h.hr _).cd_frame ho _)
  · next hw =>
      exact ((h.gateG ha).prodMk (h.raw ha)).post (h.ok.logic _ (emitter ha hw)).cd

lemma frameOK :
    ∀ᶠ y in 𝓝 x, FramesOK j (g₀ y) (z₀ y) (e₀ y) := by
  refine .of_forall (fun y => @FramesOK.mk j (g₀ y) (z₀ y) (e₀ y)) ⊙ₑ ?_ ⊙ₑ ?_ ⊙ₑ ?_
  · have G := (h.metric h.initTime).contDiffAt.continuousAt.tendsto
    have p := (h.ray h.initTime).snd.contDiffAt.continuousAt.tendsto
    have v k := (h.init k).contDiffAt.continuousAt.tendsto
    have ha := h.ok.seed
    exact (Spin.eventually_time ha.1 G (v 0)).and
      ((G.prodMk_nhds (p.prodMk_nhds ((v 0).prodMk_nhds ((v 1).prodMk_nhds (v 2))))).eventually
        (ha.2.eventually (beam h.hr _).sliced ha.1))
  · refine (Finset.eventually_all _).mpr fun a ha =>
      (h.ok.logic _ ha).eventually (h.gateG (at_logic ha)).contDiffAt.continuousAt.tendsto
        (h.raw (at_logic ha)).contDiffAt.continuousAt.tendsto ?_
    filter_upwards [h.hl.sliced ha] with y hy
    rw [gateAt, ite_eq_right (is_logic ha)]
    exact hy.isSymm
  · exact (Finset.eventually_all _).mpr fun a ha =>
      Spin.eventually_time (h.ok.write _ ha) (h.gateG (at_write ha)).contDiffAt.continuousAt.tendsto
        (h.col (at_write ha)).contDiffAt.continuousAt.tendsto

lemma eventually_frameOK :
    ∀ᶠ y in l ×ˢ 𝓝 x, FramesOK j (g y.1 y.2) (z y.1 y.2) (e y.1 y.2) := by
  refine .of_forall (fun y => @FramesOK.mk j (g y.1 y.2) (z y.1 y.2) (e y.1 y.2)) ⊙ₑ ?_ ⊙ₑ ?_ ⊙ₑ ?_
  · have G := (h.metric h.initTime).tendsto
    have p := (h.ray h.initTime).snd.tendsto
    have v k := (h.init k).tendsto
    have ha := h.ok.seed
    exact (Spin.eventually_time ha.1 G (v 0)).and
      ((G.prodMk_nhds (p.prodMk_nhds ((v 0).prodMk_nhds ((v 1).prodMk_nhds (v 2))))).eventually
        (ha.2.eventually (beam h.hr _).sliced ha.1))
  · refine (Finset.eventually_all _).mpr fun a ha =>
      (h.ok.logic _ ha).eventually (h.gateG (at_logic ha)).tendsto
        (h.raw (at_logic ha)).tendsto ?_
    filter_upwards [h.hl.eventually_sliced ha] with y hy
    rw [gateAt, ite_eq_right (is_logic ha)]
    exact hy.isSymm
  · exact (Finset.eventually_all _).mpr fun a ha =>
      Spin.eventually_time (h.ok.write _ ha) (h.gateG (at_write ha)).tendsto
        (h.col (at_write ha)).tendsto

lemma tends : TendsFramesAt j n l g g₀ z z₀ e e₀ x :=
  ⟨h.frameOK, h.eventually_frameOK, h.seed, h.screen, h.gate, h.scale, h.frame⟩

end Trace

lemma plot {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {j : Job} {k} {l : Filter ι} {g g₀ z z₀ e e₀} {x : E}
    (hf : Follows j (k + 2) l g g₀ e e₀ x)
    (hz : TendsKnobsAt j k l z z₀ x)
    (hl : TendsLogicAt j k l g g₀ z z₀ x)
    (h : FramesOK j (g₀ x) (z₀ x) (e₀ x)) :
    TendsFramesAt j k l g g₀ z z₀ e e₀ x := by
  have hm : 2 ≤ k+2 := by omega
  have hp := hf.facts hm
  refine Trace.tends ⟨hf.present, hz, hl, h, fun ht => hf.tends_ray hm (by omega) ht, ?_, ?_⟩
  · exact fun t => (hp.plot_all t).tends.of_le (Nat.cast_le.mpr (by omega))
  · intro r t w
    have L := hf.present.facts.lives
    refine (Spin.tends_moved_param (n := (k+1 : ℕ))
      ((L r).changeStart (L t)) (by simp) (by simp) ?_ w).of_le (by simp)
    intro u _
    simp only [event, (L r).comp (L u)]
    exact (hp.plot_all u).of_le (by push_cast; exact le_rfl)

lemma weak {ι : Type} {j : Job} {l : Filter ι} {U} {g : ι → Met} {g₀}
    {z : ι → Knob → ℝ} {z₀} {e e₀}
    (hr : Frame.Present j.a j.P g₀ e₀)
    (he : Tendsto e l (𝓝 e₀))
    (hu : ∀ t, Frame.point g₀ e₀ t ∈ U)
    (hl : Lite l g g₀ U)
    (hg : ∀ t, TendsCAt 1 l g g₀ (Frame.point g₀ e₀ t))
    (hz : TendsKnobs j l z z₀)
    (hs : ∀ a ∈ j.c.emitters, Sliced (g₀ (logicEvent z₀ a)) ∧
      (∀ᶠ i in l, Sliced (g i (logicEvent (z i) a))) ∧
      Tendsto (fun i => g i (logicEvent (z i) a)) l (𝓝 (g₀ (logicEvent z₀ a))))
    (h : FramesOK j g₀ z₀ e₀) :
    TendsFrames j l g g₀ z z₀ e e₀ := by
  have L := hr.facts.lives
  have through t : Through g₀ U 0 e₀ t := ⟨L t, fun _ _ => hu _⟩
  have H : Trace j 0 l (fun i _ => g i) (fun _ => g₀)
      (fun i _ => z i) (fun _ => z₀) (fun i _ => e i) (fun _ => e₀) (0 : ℝ) := by
    refine ⟨hr, hz.dummy _ _, ?_, h, ?_, ?_, ?_⟩
    · exact ⟨fun ha => .of_forall fun _ => (hs _ ha).1,
        fun ha => tendsto_fst.eventually (hs _ ha).2.1,
        fun ha => tendsCAt_const (hs _ ha).2.2⟩
    · intro t t₀ ht
      exact (tendsCAt_fixed.prodMk ((tendsCAt_const he).prodMk ht)).andThen
        (hl.flow _ (through _))
    · exact fun t => (hl.metric _ (hu t)).snd'
    · intro r t w
      refine (tendsCAt_fst.snd.prodMk tendsCAt_snd).andThen
        (x := (((0 : ℝ), r, ray g₀ 0 e₀ r, t), w))
        (Spin.tends_moved_low hl ((through r).changeStart (through t)) ?_ w)
      intro u _
      simp only [event, (L r).comp (L u)]
      exact hg u
  have b : Tendsto (fun _ => (0 : ℝ)) l (𝓝 0) := tendsto_const_nhds
  have c := tendsto_id.prodMk b
  exact ⟨c.eventually H.eventually_frameOK, H.seed.tendsto_apply b,
    fun {t t₀} ht => (H.screen t₀).tendsto_apply (y := fun i => (0,t i)) (b.prodMk_nhds ht),
    fun ha => (H.gate ha).tendsto_apply b,
    fun ha => (H.scale ha).tendsto_apply b,
    fun ha => (H.frame ha).tendsto_apply b⟩

theorem provider [Frame.ZoomAPI] [CurvatureAPI] : FramesAPI where
  facts := facts
  weak := weak
  plot := plot

end Frames

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Mark.Frames.provider

/-! ## Agreement along the red ray; change of reader and repetition -/

variable {j j' : Job} {g g' : Met} {z z' : Knob → ℝ} {e e' : Bichar.Phase}

lemma repeats_agrees {p} (hp : Function.Periodic g (tx p 0)) (hp' : Function.Periodic g' (tx p 0)) :
    Repeats p {y | g =ᶠ[𝓝 y] g'} := by
  let d := tx p (0 : V 3)
  intro y
  constructor <;> intro h
  · have t : Tendsto (· - d) (𝓝 (y+d)) (𝓝 y) :=
      by simpa using (tendsto_id (x := 𝓝 (y+d))).sub_const d
    exact (t.eventually h).mono fun z hz =>
      (hp.sub_eq z).symm.trans (hz.trans (hp'.sub_eq z))
  · have t : Tendsto (· + d) (𝓝 y) (𝓝 (y+d)) := (continuousAt_id.add continuousAt_const).tendsto
    exact (t.eventually h).mono fun z hz => (hp z).symm.trans (hz.trans (hp' z))

structure Twins (j j' : Job) (g g' : Met) (e e' : Bichar.Phase) : Prop where
  source : e = e'
  present : Frame.Present j.a j.P g e
  present' : Frame.Present j'.a j'.P g' e'
  along (t) : g =ᶠ[𝓝 (Frame.point g e t)] g'
  ray_eq : ray g 0 e = ray g' 0 e'
  red : Frame.read j.a j.P g e = Frame.read j'.a j'.P g' e'
  optical (ht : j.tier = .top) (t) :
    redOptical j g e =ᶠ[𝓝 (Frame.point g e t)] redOptical j' g' e'

namespace Twins

lemma refl (hr : Frame.Present j.a j.P g e) : Twins j j g g e e :=
  ⟨rfl, hr,hr, fun _ => .rfl,rfl,rfl,fun _ _ => .rfl⟩

section
variable [Frame.ReadingAPI]

lemma agree [Frame.IntrinsicAPI] (he : e = e') (h : Frame.Present j.a j.P g e)
    (hr : j.tier = .top → Frame.RayReg j.P g e j.loss)
    (hp : Function.Periodic g' (tx j.P 0))
    (hg : ∀ t ∈ Icc 0 j.P, g =ᶠ[𝓝 (Frame.point g e t)] g') :
    Twins j j g g' e e' := by
  subst e'
  have L := Frame.locality le_rfl h (Frame.agree_germ h (.inl le_rfl) hp hg)
  have R := L.red.facts
  refine ⟨rfl,h,R.present,?_,L.ray_eq.symm,R.read_eq.symm,?_⟩
  · exact fun t => (loop_through h.pos h.periodic (repeats_agrees h.periodic hp)
      ⟨h.lives,by rw [uIcc_of_le h.pos.le]; exact hg⟩ h.fixed t).finish
  · intro ht t
    have le : j.a+5 ≤ j.loss := by rw [Job.loss, ite_eq_left ht]; omega
    have L := Frame.locality (by omega) h (Frame.agree_germ h (.inr (hr ht)) hp hg)
    rw [redOptical, redOptical, R.read_eq]
    exact (L.coords_germ le hg Frame.unitNorms_OK t).mono fun _ h => congrFun h 0

lemma repeatP {n : ℕ} (hn : 0 < n) (h : Frame.Present j.a j.P g e)
    (hr : j.tier = .top → Frame.RayReg j.P g e j.loss) :
    Twins j (j.repeatP n) g g e e := by
  rw [Job.repeatP, ← nsmul_eq_mul]
  have R := (h.facts.nsmul hn).facts
  refine ⟨rfl,h,R.present,fun _ => .rfl,rfl,R.read_eq.symm,?_⟩
  intro ht t
  have le : j.a+2 ≤ j.loss := by rw [Job.loss, ite_eq_left ht]; omega
  obtain ⟨hs,he,hu⟩ := h.facts.slots ((hr ht).mono (Nat.cast_le.mpr le)) Frame.unitNorms_OK
  have hs := (hs.facts.nsmul hn).facts.readSlots_eq
  rw [he,hu] at hs
  simp only [redOptical, R.read_eq, hs]
  exact .rfl

end
end Twins

lemma KnobEq.rawInit (hz : KnobEq j z z') : Hb.rawInit z = Hb.rawInit z' :=
  funext fun _ => funext fun _ => hz.init ..

lemma KnobEq.rawFrame (hz : KnobEq j z z') {a} (ha : a ∈ j.c.gates) :
    Hb.rawFrame z a = Hb.rawFrame z' a :=
  Matrix.ext (hz.frame ha)

namespace Twins

variable (h : Twins j j' g g' e e') (hz : KnobEq j z z')
include h

lemma point : Frame.point g e = Frame.point g' e' := by
  funext t
  change tx t (ray g 0 e t).1 = _
  rw [h.ray_eq]; rfl

lemma at_point (t) : g (Frame.point g e t) = g' (Frame.point g' e' t) := by
  rw [← h.point]
  exact (h.along _).eq_of_nhds

include hz

lemma gate {a} (ha : a ∈ j.c.gates) : gateAt g z e a = gateAt g' z' e' a := by
  unfold gateAt
  split
  · rw [hz.gateTime ha, h.point]
  · next hw => exact hz.logic (emitter ha hw)

lemma event {w} (hw : w ∈ j.c.cords) : eventAt g z e w = eventAt g' z' e' w := by
  cases w with
  | arm => exact h.gate hz (at_arm (j.c.arm_mem_cords.mp hw))
  | link => exact hz.link (j.c.link_mem_cords.mp hw)

lemma seed : seedScreen g z e = seedScreen g' z' e' := by
  simp only [seedScreen, h.at_point, hz.initTime, hz.rawInit, h.ray_eq]

lemma screen [Frame.ReadingAPI] (t) :
    redScreen g z e t = redScreen g' z' e' t := by
  have T t : Through g {y | g =ᶠ[𝓝 y] g'} 0 e t :=
    ⟨h.present.facts.lives t, fun _ _ => h.along _⟩
  rw [redScreen, redScreen, h.seed hz, hz.initTime, ← h.ray_eq,
    Spin.moved_congr ((T _).changeStart (T t)) (fun _ hy => EventuallyEq.symm hy)]

lemma write (ht : j.tier = .top) {a} (ha : a ∈ j.c.writes) :
    writePhase j g z e a =ᶠ[𝓝 (gateAt g z e a)] writePhase j' g' z' e' a := by
  have hag := at_write ha
  have E : redOptical j g e =ᶠ[𝓝 (gateAt g z e a)] redOptical j' g' e' := by
    rw [gateAt_write (is_write ha)]
    exact h.optical ht _
  have D : writeDen j g z e a = writeDen j' g' z' e' a := by
    rw [writeDen, writeDen, grad_eq E, hz.rawFrame hag, h.gate hz hag]
  filter_upwards [E] with y hy
  rw [writePhase_eq, writePhase_eq, hy, D]

lemma gate_match [Frame.ReadingAPI] {a} (ha : a ∈ j.c.gates)
    (hg : g (gateAt g z e a) = g' (gateAt g' z' e' a)) :
    gateFrame g z e a = gateFrame g' z' e' a ∧ gateScale g z e a = gateScale g' z' e' a := by
  constructor
  · simp only [gateFrame, hg, hz.rawFrame ha, h.screen hz, h.ray_eq, hz.gateTime ha]
  · simp only [gateScale, hg, hz.rawFrame ha]

end Twins

structure Overlay (j j' : Job) (g g' : Met) (e e' : Bichar.Phase)
    (z z' : Knob → ℝ) : Prop extends Twins j j' g g' e e' where
  knob : KnobEq j z z'
  logic : ∀ a ∈ j.c.emitters, g =ᶠ[𝓝 (logicEvent z a)] g'

namespace Overlay

variable (h : Overlay j j' g g' e e' z z')
include h

lemma gate {a} (ha : a ∈ j.c.gates) : gateAt g z e a = gateAt g' z' e' a :=
  h.toTwins.gate h.knob ha

lemma event {w} (hw : w ∈ j.c.cords) : eventAt g z e w = eventAt g' z' e' w :=
  h.toTwins.event h.knob hw

lemma at_gate {a} (ha : a ∈ j.c.gates) : g =ᶠ[𝓝 (gateAt g z e a)] g' := by
  unfold gateAt
  split
  · exact h.along _
  · next hw => exact h.logic _ (emitter ha hw)

lemma at_gate_eq {a} (ha : a ∈ j.c.gates) :
    g (gateAt g z e a) = g' (gateAt g' z' e' a) := by
  rw [← h.gate ha]; exact (h.at_gate ha).eq_of_nhds

lemma ok (ho : FramesOK j g z e) : FramesOK j g' z' e' where
  seed := by
    have H := ho.seed
    simp only [h.knob.rawInit,h.knob.initTime,h.ray_eq,h.toTwins.at_point] at H
    exact H
  logic _ ha := by
    rw [← h.at_gate_eq (at_logic ha), ← h.knob.rawFrame (at_logic ha)]
    exact ho.logic _ ha
  write _ ha := by
    rw [← h.at_gate_eq (at_write ha), ← h.knob.rawFrame (at_write ha)]
    exact ho.write _ ha

lemma write (ht : j.tier = .top) {a} (ha : a ∈ j.c.writes) :
    writePhase j g z e a =ᶠ[𝓝 (gateAt g z e a)] writePhase j' g' z' e' a :=
  h.toTwins.write h.knob ht ha

variable [Frame.ReadingAPI]

lemma frame {a} (ha : a ∈ j.c.gates) : gateFrame g z e a = gateFrame g' z' e' a :=
  (h.toTwins.gate_match h.knob ha (h.at_gate_eq ha)).1

lemma scale {a} (ha : a ∈ j.c.gates) : gateScale g z e a = gateScale g' z' e' a :=
  (h.toTwins.gate_match h.knob ha (h.at_gate_eq ha)).2

end Overlay

variable [Frame.ReadingAPI] [Frame.IntrinsicAPI]

lemma write_local {j : Job} {r r' : Readout} {g g' z u u'}
    (_hj : j.Good)
    (h : r.Basic j g z u) (h' : r'.Basic j g' z u')
    (he : r.source = r'.source)
    (hr : j.tier = .top → Frame.RayReg j.P g r.source j.loss)
    (hg : ∀ t ∈ Icc 0 j.P, g =ᶠ[𝓝 (Frame.point g r.source t)] g') {a} (ha : a ∈ j.c.writes) :
    let s := r.sample j g z
    let s' := r'.sample j g' z
    s.gate a = s'.gate a ∧ s.frame a = s'.frame a ∧ s.scale a = s'.scale a ∧
      (j.tier = .top → s.v a =ᶠ[𝓝 (s.gate a)] s'.v a) := by
  have H := Twins.agree he h.red.choose_spec.facts.present hr h'.red.choose_spec.periodic hg
  have hz : KnobEq j z z := fun _ _ _ => rfl
  have hm := H.gate_match hz (at_write ha) (by
    rw [gateAt_write (is_write ha), gateAt_write (is_write ha)]
    exact H.at_point _)
  exact ⟨H.gate hz (at_write ha),hm.1,hm.2,fun ht => H.write hz ht ha⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark
