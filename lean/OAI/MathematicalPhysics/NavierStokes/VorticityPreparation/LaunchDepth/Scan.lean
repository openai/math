module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Tape.Solve
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Series
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.Analysis.AsymptoticField.FiberJet
import OAI.Analysis.AsymptoticField.Vacuum
import OAI.Analysis.AsymptoticField.Tropical.Matrix


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Metric Filter
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## Joining a tape in real time

Scenes on adjacent slots need not even be the same on an overlap: but
their *fit to the same chart* determines their right-hand sides there.
This propagates agreement at the seam to the overlap. One way to see
that is to carry agreement through Picard iterations; this doesn't
need another solution uniqueness argument.
-/

namespace Scene.FitsChart

variable {e : EvalParams} {k k' : Scene} {Y : Bool → AsymptoticVector3 → AsymptoticVector3}

-- The evaluation uses scene-specific fields, but in the
-- RHS only the chart matters, even in cutoff regions. This
-- includes the normalized-stress calculation because of the badge.
lemma rhs_eq [NearlyInternal.ColKernelTheory] (h : k.FitsChart e Y) (hk : k.OK e)
    (h' : k'.FitsChart e Y) (hk' : k'.OK e)
    {w : State} (hw : w.OK e) {F : Force} (hf : F.OK e)
    {B : Badge} {τ} (hb : B.OK e F τ) :
    k.rhs w F e = k'.rhs w F e := by
  funext b p
  have g := h.story hk hw
  have g' := h'.story hk' hw
  rw [rhs, rhs, h.gate, h'.gate, one_smul, one_smul, Prod.mk.injEq]
  constructor
  · by_cases hz : e.χ p = 0
    · rw [hz, zero_smul, zero_smul]
    have hp : p ∈ tube (4 / 5) := tube_mono (by norm_num) (e.supp hz)
    have det := h.1.det b ((hw.X_mem b (by norm_num)).2 (tube_mono (by norm_num) hp))
    rw [Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr det.isUnit)
      ((g.vel b p hp).symm.trans (g'.vel b p hp))]
  · by_cases hz : B.a b p = 0
    · rw [hb.off b p hz, zero_smul, zero_smul]
    have hp : p ∈ tube (4 / 5) := tube_mono (by norm_num) (hb.supp_a b hz)
    have hd : ∀ᶠ q in 𝓝 p, F.d b q = 0 :=
      ((continuousOn_univ.mp (hb.ba b).reg.continuousOn).continuousAt.eventually_ne hz).mono
        fun q hq => (hb.agrees b q hq).1
    rw [g.stress hf b hp hd, g'.stress hf b hp hd]

end Scene.FitsChart

namespace Shot

variable (s : Shot)

abbrev line := s.p.line
abbrev tape := s.p.tape

abbrev q (i : Hyper ℕ) (t : 𝓡) : Slot := (i, s.line.phase i t)

def path := s.tape.solve s.e s.r.F s.r.w s.u

/-- Current slot, with overlap allowed. -/
def Now (T : ℝ) (i : Hyper ℕ) (t : 𝓡) : Prop :=
  i < s.line.n ∧ t ∈ thicken T (s.line.seg i)

private def Joined (T : ℝ) (f : Slot → State) : Prop :=
  ∀ i, i + 1 < s.line.n → ∀ t, ‖t - s.line.t (i + 1)‖ < T →
    f (s.q i t) = f (s.q (i + 1) t)

variable {s} {W T : ℝ} {τ t : 𝓡} {i : Hyper ℕ}

lemma Now.mem (a : s.Now T i t) : t ∈ s.showtime T :=
  s.line.thicken_seg_subset a.1 a.2

lemma exists_now (ht : t ∈ s.showtime T) : ∃ i, s.Now T i t :=
  ⟨_, s.line.idx_lt _, s.line.thicken_idx ht⟩

private lemma seam_now (hi : i + 1 < s.line.n) (ht : ‖t - s.line.t (i + 1)‖ < T) :
    s.Now T i t ∧ s.Now T (i + 1) t :=
  have hi' : i < s.line.n := lt_trans (lt_add_one _) hi
  ⟨⟨hi', _, s.line.right_mem hi', ht⟩, hi, _, s.line.left_mem hi, ht⟩

namespace Ready

variable (h : s.Ready W T τ)
include h

lemma pos : 0 < T := h.playback.fits.pos

-- Canonical regime, so also uniform for plot arguments.
lemma run :
    s.tape.Run s.e (decide (s.e.R⁻¹ ^ 6 < ‖s.u‖)) s.r.F s.r.w s.u := by
  refine ⟨h.playback.tape_ok, fun _ => h.playback.physical, h.cassette.force, ?_, ?_⟩
  · exact ⟨h.cassette.state,
      fun big => h.fuel.resolve_left (of_decide_eq_true big).not_ge⟩
  · rcases lt_or_ge (s.e.R⁻¹ ^ 6) ‖s.u‖ with hu | hu
    · rw [decide_eq_true hu]
      exact h.clock.trans (one_le_pow₀ s.e.one_lt.le)
    · rw [decide_eq_false (not_lt_of_ge hu)]
      exact hu

lemma index (a : s.Now T i t) : i < s.tape.n :=
  h.playback.size ▸ a.1

lemma phase_mem (a : s.Now T i t) : s.line.phase i t ∈ collar :=
  thicken_mono (div_le_one_of_le₀ (h.playback.fits.le _ a.1) (norm_nonneg _))
    Subset.rfl (s.line.phase_thicken a.1 a.2)

lemma q_mem (a : s.Now T i t) : s.q i t ∈ s.tape.times :=
  ⟨(h.index a).le, h.phase_mem a⟩

lemma scene (a : s.Now T i t) : (s.p.step i t).OK s.e :=
  h.playback.tape_ok.scene ⟨h.index a, h.phase_mem a⟩

lemma fits (a : s.Now T i t) : (s.p.step i t).FitsChart s.e (s.p.chart t) :=
  h.playback.chart a.1 t a.2

variable {f g : Slot → State}

private lemma slot_deriv (d : s.tape.Trace s.r.w g (s.tape.slope s.e s.r.F s.u f))
    (a : s.Now T i t) (b p) :
    HasDerivAt (fun t => g (s.q i t) b p)
      (s.u • (s.p.step i t).rhs (f (s.q i t)) s.r.F s.e b p) t := by
  apply ((d.deriv (h.index a) (h.phase_mem a) b p).scomp t
    (((hasDerivAt_id' t).sub_const _).div_const _)).congr_deriv
  change (_ : 𝓡) • ((s.u * s.p.tape.gain i) • (_ : AsymptoticVector3 × AsymptoticVector3)) = _
  rw [smul_smul, ← h.playback.duration a.1, mul_comm s.u, ← mul_assoc, one_div,
      inv_mul_cancel₀ (s.line.dur_pos a.1).ne', one_mul]
  rfl

variable [NearlyInternal.ColKernelTheory]

-- If a Picard iterate already agrees in its two readings on an
-- overlap, the next iterate has the same derivative in both
-- readings and agrees at the seam itself.
private lemma joined_trace {big}
    (hf : s.tape.ValidPath s.e big f) (hg : s.tape.ValidPath s.e big g)
    (d : s.tape.Trace s.r.w g (s.tape.slope s.e s.r.F s.u f))
    (j : s.Joined T f) : s.Joined T g := by
  intro i hi t ht
  funext b p
  let I := uIcc (s.line.t (i + 1)) t
  have near {x} (hx : x ∈ I) : ‖x - s.line.t (i + 1)‖ < T :=
    (norm_le_norm_of_abs_le_abs (abs_sub_left_of_mem_uIcc hx)).trans_lt ht
  have a {x} (hx : x ∈ I) := seam_now hi (near hx)
  have ni (i) (ha : ∀ x ∈ I, s.Now T i x) : NearlyInternalOn (fun x => g (s.q i x) b p) I :=
    (hg.ni.at_point b p).comp
      ((NearlyInternalOn.const i).prod
        (s.line.niOn_phase (NearlyInternalOn.const i) NearlyInternalOn.id fun x hx => (ha x hx).1))
      fun x hx => h.q_mem (ha x hx)
  have eq := ((ni i fun _ hx => (a hx).1).sub (ni _ fun _ hx => (a hx).2)).eq_of_deriv_zero
    (fun x hx => by
      obtain ⟨l, r⟩ := a hx
      apply ((h.slot_deriv d l b p).sub (h.slot_deriv d r b p)).hasDerivWithinAt.congr_deriv
      rw [j i hi x (near hx), (h.fits l).rhs_eq (h.scene l) (h.fits r) (h.scene r)
        (hf.good (h.q_mem r)).ok h.cassette.force h.cassette.badge, sub_self])
  have l := (seam_now hi ht).1
  simp only [q, show s.line.phase i (s.line.t (i + 1)) = 1 from
    div_self (s.line.dur_pos l.1).ne', d.join (h.index l),
    show s.line.phase (i + 1) (s.line.t (i + 1)) = 0 by simp [Timeline.phase],
    sub_self, sub_eq_zero] at eq
  exact eq

private lemma joined : s.Joined T s.path := by
  have r := h.run
  let f := s.tape.iter s.e s.r.F s.r.w s.u
  have iter (n : ℕ) : s.Joined T (f n) := by
    induction n with
    | zero => exact fun _ _ _ _ => rfl
    | succ n ih =>
      have valid := r.iter_valid (n + 1)
      rw [Tape.iter_succ] at valid
      simp only [f, Tape.iter_succ]
      exact h.joined_trace (r.iter_valid n) valid (r.step_trace (r.iter_valid n)) ih
  intro i hi t ht
  funext b p
  change limUnder atTop (fun n => f n (s.q i t) b p) = _
  simp_rw [fun n => iter n i hi t ht]
  rfl

lemma slot (a : s.Now T i t) : (s.atTime t).w = s.path (s.q i t) :=
  h.playback.fits.glue_eq (f := fun i t => s.path (s.q i t)) h.joined a.1 a.2

/-- NI across the timeline. -/
lemma ni : State.NIFam (fun t => (s.atTime t).w) (s.showtime T) := by
  intro b
  apply s.line.niOn_idx_thicken (r := T) (s := Prod.fst)
    (f := fun i x => s.path (s.q i x.1) b x.2) (by fun_prop) (fun _ hx => hx.1)
  · have niPath : State.NIFam s.path s.tape.times := h.run.valid.ni
    refine (niPath b).comp (g := fun q : Slot × AsymptoticVector3 => s.path q.1 b q.2)
      (f := fun p : Hyper ℕ × 𝓡 × AsymptoticVector3 => (s.q p.1 p.2.1, p.2.2)) ?_ ?_
    · exact ((NearlyInternalOn.id.fst.prod
        (s.line.niOn_phase NearlyInternalOn.id.fst NearlyInternalOn.id.snd.fst
        fun _ hx => hx.1)).prod NearlyInternalOn.id.snd.snd)
    · exact fun _ hx => ⟨h.q_mem ⟨hx.1, hx.2.2⟩, trivial⟩
  · intro i hi x _ he
    rw [h.joined i hi x.1 (by simpa [he] using h.pos)]

lemma deriv (a : s.Now T i t) (b p) :
    HasDerivAt (fun t => (s.atTime t).w b p)
      (s.u • (s.p.step i t).rhs (s.atTime t).w s.r.F s.e b p) t := by
  rw [h.slot a]
  apply (h.slot_deriv h.run.trace a b p).congr_of_eventuallyEq
  filter_upwards [isOpen_thicken.mem_nhds a.2] with t ht
  rw [h.slot ⟨a.1, ht⟩]
  rfl

lemma start : s.atTime s.line.start = s.r := by
  have e := h.slot ⟨s.line.pos, subset_thicken h.pos (s.line.left_mem s.line.pos)⟩
  simp only [q, Timeline.phase, sub_self, zero_div] at e
  change ({ s.r with w := (s.atTime (s.line.t 0)).w } : Cassette) = _
  rw [e, path]
  exact congrArg (fun w => ({ s.r with w := w } : Cassette)) h.run.trace.zero

lemma stop : (s.atTime s.line.stop).w = s.tape.finish s.e s.r.F s.r.w s.u := by
  obtain ⟨i, ei⟩ : ∃ i, s.line.n = i + 1 := by
    have g := s.line.pos
    transfer k [g]
    exact Nat.exists_eq_succ_of_ne_zero g.ne'
  have hi : i < s.line.n := ei ▸ lt_add_one _
  rw [Timeline.stop, ei, h.slot ⟨hi, subset_thicken h.pos (s.line.right_mem hi)⟩,
    q, show s.line.phase _ _ = 1 from div_self (s.line.dur_pos hi).ne', path]
  have end_eq : s.tape.n = i + 1 := h.playback.size.symm.trans ei
  rw [Tape.finish, end_eq]
  exact h.run.trace.join (h.playback.size ▸ hi)

lemma deriv_x (a : s.Now T i t) (b) {p} (hp : p ∈ tube (5 / 8)) :
    HasDerivAt (fun t => (s.atTime t).w.x b p)
      (s.u • (s.p.step i t).drive (s.atTime t).w b p) t := by
  apply ((ContinuousLinearMap.fst 𝓡 AsymptoticVector3 AsymptoticVector3).hasFDerivAt.comp_hasDerivAt t
    (h.deriv a b p)).congr_deriv
  rw [Scene.rhs, (h.fits a).gate, one_smul, s.e.one hp, one_smul]
  rfl

lemma deriv_n (a : s.Now T i t) (b p) :
    HasDerivAt (fun t => s.n t b p)
      (s.u • s.r.F.a b p • (s.p.step i t).stress (s.atTime t).w s.r.F b p) t := by
  apply ((ContinuousLinearMap.snd 𝓡 AsymptoticVector3 AsymptoticVector3).hasFDerivAt.comp_hasDerivAt t
    (h.deriv a b p)).congr_deriv
  rw [Scene.rhs, (h.fits a).gate, one_smul]
  rfl

private lemma constant_N {b p} (hz : s.r.F.a b p = 0) (ht : t ∈ s.showtime T) :
    (s.atTime t).w.N b p = s.r.w.N b p := by
  have e {a c} (sub : uIcc a c ⊆ s.showtime T) :
      (s.atTime c).w.N b p = (s.atTime a).w.N b p := by
    apply (((h.ni.at_point b p).snd).mono sub).eq_of_deriv_zero
    intro x hx
    obtain ⟨i, g⟩ := exists_now (sub hx)
    apply (h.deriv_n g b p).hasDerivWithinAt.congr_deriv
    rw [hz, zero_smul, smul_zero]
  obtain ⟨y, hy, hty⟩ := ht
  rw [e (a := y) fun x hx => ⟨_, hy,
        (norm_le_norm_of_abs_le_abs (abs_sub_left_of_mem_uIcc hx)).trans_lt hty⟩,
      e (a := s.line.start) _, h.start]
  rw [uIcc_of_le hy.1]
  exact fun _ hx => subset_thicken h.pos ⟨hx.1, hx.2.trans hy.2⟩

lemma good {big} (g : s.tape.Run s.e big s.r.F s.r.w s.u)
    (ht : t ∈ s.showtime T) : (s.atTime t).w.Good s.e big := by
  obtain ⟨_, a⟩ := exists_now ht
  rw [h.slot a]
  exact g.valid.good (h.q_mem a)

lemma ok (ht : t ∈ s.showtime T) : (s.atTime t).OK s.e τ where
  state := (h.good h.run ht).ok
  force := h.cassette.force
  badge := h.cassette.badge
  supp_N b := .of_zero fun p hp =>
    (h.constant_N (h.cassette.badge.off b p
      ((h.cassette.badge.supp_a b).eq_zero hp)) ht).trans ((h.cassette.supp_N b).eq_zero hp)

lemma story (a : s.Now T i t) :
    Scene.FitStory s.e (s.p.step i t) (s.p.chart t) (s.atTime t).w :=
  (h.fits a).story (h.scene a) (h.ok a.mem).state

omit h [NearlyInternal.ColKernelTheory] in
lemma close_time {I : Set 𝓡} {t v z} (ht : t ∈ thicken T I)
    (hv : ‖v‖ ≤ T) (hz : ‖z‖ < 1) : t + z * v ∈ thicken T I := by
  apply mem_thicken_of_close ht
  rw [add_sub_cancel_left, norm_mul]
  have ⟨_, _, h⟩ := ht
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt h) hz)

/-- Full time width survives passage from slots to the timeline. -/
lemma time_plot (ht : t ∈ s.showtime T) {v : 𝓡} (hv : ‖v‖ ≤ T) :
    State.Plot (fun z => (s.atTime (t + z * v)).w) := by
  obtain ⟨i, a⟩ := exists_now ht
  let d := v / s.line.dur i
  have ed (z) : s.line.phase i t + z * d = s.line.phase i (t + z * v) := by
    rw [eq_comm, ← sub_eq_iff_eq_add', Timeline.phase_sub_phase, add_sub_cancel_left,
      mul_div_assoc]
  have hd : ‖d‖ ≤ 1 := by
    unfold d
    rw [norm_div]
    exact div_le_one_of_le₀ (hv.trans (h.playback.fits.le _ a.1)) (norm_nonneg _)
  refine (h.run.time_plot (h.index a) (h.phase_mem a) hd ?_).congr ?_
  · refine (h.playback.plot a.1 t a.2 v hv).congr ?_
    intro z _
    rw [ed, mul_comm v]
    rfl
  · intro z hz
    rw [ed, h.slot ⟨a.1, close_time a.2 hv hz⟩]
    rfl

omit [NearlyInternal.ColKernelTheory] in
lemma width : T ≤ 1 :=
  (h.playback.fits.le 0 s.line.pos).trans (by
    rw [h.playback.duration s.line.pos]
    exact h.playback.tape_ok.bound (h.playback.size ▸ s.line.pos))

end Ready
end Shot

namespace Cassette.Plot

variable [NearlyInternal.ColKernelTheory] {p : Playback} {e : EvalParams} {u : 𝓡}
  {W T : ℝ} {r : 𝓡 → Cassette}

lemma atTime (hr : Cassette.Plot r)
    (h : ∀ z, ‖z‖ < 1 → ∃ τ, (Shot.mk p e u (r z)).Ready W T τ)
    {t} (ht : t ∈ thicken T p.line.span) :
    Cassette.Plot (fun z => (Shot.mk p e u (r z)).atTime t) := by
  obtain ⟨i, a⟩ := Shot.exists_now (s := Shot.mk p e u (r 0)) ht
  refine ⟨⟨?_, hr.spool.2⟩, hr.badge⟩
  apply (Tape.disk (T := p.tape) (e := e) (big := decide (e.R⁻¹ ^ 6 < ‖u‖))
    (fun z hz => (h z hz).choose_spec.run) hr.spool.2 hr.spool.1 (.const u)
    ((h 0 (by simp)).choose_spec.q_mem a)).plot.congr
  intro z hz
  exact ((h z hz).choose_spec.slot a).symm

end Cassette.Plot

/-!
## Wide families of frames

We get these joint bandwidth hypotheses in two cases: when following the
film in time and when varying initial data on a disc. In both cases the
actual parcel coordinates still have full parameter width (no spatial
bandwidth loss). Having a common interface lets us give the passage to
Eulerian coordinates all at once in what follows.
-/

section

open Asymptotic.Wind

/-- Joint bandwidth assumptions in parameter and label. -/
structure Wide {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (S : Set 𝓡) (T r : ℝ) (f : 𝓡 → AsymptoticVector3 → X) (A : ℝ) : Prop where
  band {t} : t ∈ S → Band r (f t) A
  ni : NearlyInternalOn (Function.uncurry f) (S ×ˢ univ)
  line {t} : t ∈ S → ∀ {v : 𝓡}, ‖v‖ ≤ T → ∀ p, Disc (fun z => f (t + z * v) p)

namespace Wide

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  {S : Set 𝓡} {T r : ℝ} {f : 𝓡 → AsymptoticVector3 → X} {A : ℝ}

attribute [local instance low] ModelVectorSpace.ultraDist ModelVectorSpace.complete

omit [ModelVectorSpace X X₀] in
lemma bdisc (hf : Wide S T r f A) (hs : DiscRegion 𝓡 S (closedBall 0 T))
    {t} (ht : t ∈ S) {v : 𝓡} (hv : ‖v‖ ≤ T) (p) :
    BDisc (fun z => f (t + z * v) p) A :=
  (hf.line ht hv p).bdisc fun _ hz =>
    (hf.band (hs.add_smul ht (mem_closedBall_zero_iff.mpr hv) hz)).bound p

private lemma discMap (hf : Wide S T r f A)
    (hs : DiscRegion 𝓡 S (closedBall 0 T)) (hr : 0 < r) :
    DiscMap 𝓡 (S ×ˢ univ) (closedBall 0 T ×ˢ closedBall 0 r) (Function.uncurry f) A :=
  .of_separate hs (.univ_closedBall hr)
    (fun p _ _ ht _ hv => hf.bdisc hs ht (mem_closedBall_zero_iff.mp hv) p)
    (fun _ ht _ hp _ hv => (hf.band ht).discMap hp (mem_closedBall_zero_iff.mp hv))

lemma regOn (hf : Wide S T r f A)
    (hs : DiscRegion 𝓡 S (closedBall 0 T)) (hr : 0 < r) :
    RegularOn (Function.uncurry f) (S ×ˢ univ) :=
  (hf.discMap hs hr).regOn (hs.prod (.univ_closedBall hr)) hf.ni

lemma jet (hf : Wide S T r f A) (hs : DiscRegion 𝓡 S (closedBall 0 T))
    {t} (ht : t ∈ S) (p) :
    JetBound (closedBall 0 T ×ˢ closedBall 0 r) (Function.uncurry f) (t, p) A :=
  have hr := (hf.band ht).pos
  (hf.discMap hs hr).cjet (hs.prod (.univ_closedBall hr)) hf.ni ⟨ht, trivial⟩

-- The launch-parameter disc.
lemma discRegion_unit : DiscRegion 𝓡 {z : 𝓡 | ‖z‖ < 1} (closedBall 0 1) where
  nhds := closedBall_mem_nhds _ zero_lt_one
  add_smul x v hx hv t ht := by
    apply (IsUltrametricDist.norm_add_le_max x _).trans_lt
    rw [norm_smul]
    exact max_lt hx ((mul_le_of_le_one_right (norm_nonneg _)
      (mem_closedBall_zero_iff.mp hv)).trans_lt ht)

lemma of_disc (hf : ∀ z, ‖z‖ < 1 → Band r (f z) A)
    (hd : ∀ p, Disc (fun z => f z p)) :
    Wide {z | ‖z‖ < 1} 1 r f A where
  band hz := hf _ hz
  ni := BDisc.ni_joint (fun p _ => (hd p).bdisc fun z hz => (hf z hz).bound p)
    (fun z hz => (hf z hz).ni)
  line {t} ht {v} hv p := (hd p).compose_open ((Disc.const t).add (Disc.id.mul (.const v)))
    (fun _ hz => discRegion_unit.add_smul ht (mem_closedBall_zero_iff.mpr hv) hz)

omit [ModelVectorSpace X X₀] in
lemma const {g : AsymptoticVector3 → X} (hg : Band r g A) : Wide S T r (fun _ => g) A where
  band _ := hg
  ni := hg.ni.comp NearlyInternalOn.id.snd fun _ _ => trivial
  line {_} _ {_} _ _ := .const _

end Wide

/-- Wide family of snapshots, encompassing both parameter variation
and time variation. The full time/parameter width `T` costs no
spatial bandwidth; this is stated as a set of joint estimates. -/
structure Scan (e : EvalParams) (S : Set 𝓡) (T : ℝ) (F : 𝓡 → Still) : Prop where
  rate : e.L⁻¹ ≤ T
  region : DiscRegion 𝓡 S (closedBall 0 T)
  fine {t} : t ∈ S → (F t).Fine e
  Y (b) : Wide S T e.R⁻¹ (fun t => (F t).Y b) 1
  n (b) : Wide S T e.R⁻¹ (fun t => (F t).c.w.N b) e.R
  W (b) : Wide S T e.R⁻¹ (fun t => (F t).c.badge.W b) e.R
  a (b) : Wide S T e.R⁻¹ (fun t => (F t).c.badge.a b) e.R

namespace EvalParams

variable (e : EvalParams)

lemma inv_range : e.R⁻¹ ≤ e.L⁻¹ := inv_anti₀ e.L_pos e.L_le_R

lemma sixth : e.L⁻¹ ^ 6 ≤ e.L⁻¹ :=
  pow_le_of_le_one e.Linv_pos.le e.Linv_lt.le (by decide)

end EvalParams

namespace Shot

def still (s : Shot) (t : 𝓡) : Still := ⟨s.atTime t, s.motion t⟩

namespace Ready

variable {s : Shot} {W T : ℝ} {τ t : 𝓡} (h : s.Ready W T τ)
include h

/-! ### The nominal chart -/

lemma play :
    s.p.play.Good W h.playback.good.choose T s.e.L⁻¹ univ :=
  h.playback.good.choose_spec

lemma chart_norm (t b p) : ‖s.p.chart t b p‖ ≤ 1 := by
  rw [Playback.chart, ← max_eq_left_iff, (h.play.atAll t).norm]
  exact max_eq_left (h.playback.base b |>.bound p)

lemma chart_band (t b) : Band s.e.L⁻¹ (s.p.chart t b) 1 where
  pos := s.e.Linv_pos
  periodic p := congrArg (s.p.play.f t) ((h.playback.base b).periodic p)
  ni := h.play.ni_f.comp ((NearlyInternalOn.const t).prod (h.playback.base b).ni)
    fun _ _ => ⟨trivial, trivial⟩
  bound := h.chart_norm t b
  line p {v} hv := by
    have base := h.playback.base b
    have w : WDisc (s.p.base b p) (s.e.L⁻¹ * 1)
        (fun z => s.p.base b (p + z • v)) := by
      refine ⟨by simp, base.line p (hv.trans s.e.Linv_lt.le), fun z hz => ?_⟩
      apply (base.norm_sub_le _ _).trans
      rw [add_sub_cancel_left, norm_smul, div_one, mul_one, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans hv
    exact ((h.play.atAll t).on_f (base.bound p) zero_lt_one le_rfl
      (.const _ (by rw [mul_one]; exact h.pos.le)) w).disc

lemma chart_wide (b) :
    Wide univ T s.e.L⁻¹ (fun t => s.p.chart t b) 1 where
  band _ := h.chart_band _ b
  ni := h.play.ni_f.comp
    (NearlyInternalOn.id.fst.prod
      ((h.playback.base b).ni.comp NearlyInternalOn.id.snd fun _ _ => trivial))
    fun _ _ => ⟨trivial, trivial⟩
  line {t} _ {v} hv p :=
    ((h.play.atAll t).on_f ((h.playback.base b).bound p) zero_lt_one le_rfl
      (.line t (show ‖v‖ ≤ _ by rwa [mul_one]))
      (.const _ (by rw [mul_one]; exact s.e.Linv_pos.le))).disc

lemma chart_regular (b) : Regular (fun q : 𝓡 × AsymptoticVector3 => s.p.chart q.1 b q.2) := by
  have j := (h.chart_wide b).regOn (.univ_closedBall h.pos) s.e.Linv_pos
  rwa [univ_prod_univ] at j

lemma chart_sign (b) {p} (hp : p ∈ tube (17 / 20)) :
    0 < (jacobianWithin univ (s.p.chart t b) p).det := by
  have base := h.playback.base b
  rw [show s.p.chart t b = s.p.play.f t ∘ s.p.base b from rfl,
    det_jacobianWithin_comp_left ((h.play.atAll t).det _) (base.reg.diff.differentiableAt univ_mem)]
  exact h.playback.sign _ hp

/-! ### Passing to the actual chart -/

variable [NearlyInternal.ColKernelTheory]

lemma fine (ht : t ∈ s.showtime T) : (s.still t).Fine s.e := by
  obtain ⟨i, a⟩ := exists_now ht
  refine {
    chart := (h.story a).chart
    pos b p := h.chart_norm t b ((s.atTime t).w.X b p)
    jac b _ hp := (h.story a).jac b _ (tube_mono (by norm_num) hp)
    inv b _ hp := (h.story a).inv b _ (tube_mono (by norm_num) hp)
    sign := ?_
    valid := ⟨_, h.ok ht⟩
  }
  intro b p hp
  have hw := (h.ok ht).state
  change 0 < (jacobianWithin univ (Chart.motion (s.p.chart t) (s.atTime t).w b) p).det
  rw [(h.fits a).1.motion_jac hw, Matrix.det_mul, hw.X_jac]
  exact mul_pos (h.chart_sign b ((hw.X_mem b (by norm_num)).2
    (tube_mono (by norm_num) hp))) (MatRules.det_add_pos (hw.dx_small b p))

lemma motion_band (ht : t ∈ s.showtime T) (b) :
    Band s.e.R⁻¹ (s.motion t b) 1 where
  pos := inv_pos.mpr s.e.R_pos
  periodic := (h.fine ht).chart.periodic b
  ni := ((h.fine ht).chart.reg b).ni
  bound := (h.fine ht).pos b
  line p {v} hv := by
    have bx := (h.ok ht).state.bx b
    have g : BDisc (fun z => z • v + (s.atTime t).w.x b (p + z • v)) s.e.L⁻¹ :=
      ((Disc.id.smul (.const v)).add (bx.line p hv)).bdisc fun z hz =>
        um_add (by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans (hv.trans s.e.inv_range))
          ((bx.bound _).trans s.e.sixth)
    change Disc (fun z => s.p.chart t b (_ + _ + _))
    simp_rw [add_assoc p]
    exact ((h.chart_band t b).disc_eval p g).disc

/-- Time variation. The motion remains wide because the displacement
stays small in label coordinates. -/
lemma scan : Scan s.e (s.showtime T) T s.still where
  rate := h.playback.rate
  region := ⟨closedBall_mem_nhds _ h.pos, fun _ _ ht hv _ hz =>
    close_time ht (mem_closedBall_zero_iff.mp hv) hz⟩
  fine := h.fine
  n b := {
    band := fun ht => (h.ok ht).state.bN b
    ni := h.ni.N b
    line := fun {_} ht {_} hv p => (h.time_plot ht hv).N b p
  }
  W b := Wide.const (h.cassette.badge.bW b)
  a b := Wide.const (h.cassette.badge.ba b)
  Y b := {
    band := fun ht => h.motion_band ht b
    ni := by
      have ni := h.ni.x b
      have hn := (h.chart_wide b).ni
      have ni' := hn.comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.add ni))
        (fun _ _ => ⟨trivial, trivial⟩)
      exact ni'
    line := fun {t} ht {v} hv p => by
      have dx := ((h.time_plot ht hv).x b p).bdisc fun z hz =>
        ((h.ok (close_time ht hv hz)).state.bx b |>.bound p).trans s.e.sixth
      exact (Band.diag (fun z _ => h.chart_band (t + z * v) b)
        ((h.chart_wide b).line (mem_univ t) hv) p dx).disc
  }

end Ready

variable [NearlyInternal.ColKernelTheory]

/-- Parameter variation (standing at the same physical time). -/
lemma param_scan {p e u W T} {r : 𝓡 → Cassette} (hr : Cassette.Plot r)
    (h : ∀ z, ‖z‖ < 1 → ∃ τ, (Shot.mk p e u (r z)).Ready W T τ)
    {t} (ht : t ∈ thicken T p.line.span) :
    Scan e {z | ‖z‖ < 1} 1 (fun z => (Shot.mk p e u (r z)).still t) where
  rate := e.Linv_lt.le
  region := Wide.discRegion_unit
  fine hz := (h _ hz).choose_spec.fine ht
  n b := Wide.of_disc (fun z hz => ((h z hz).choose_spec.ok ht).state.bN b)
    ((hr.atTime h ht).spool.1.N b)
  W b := Wide.of_disc (f := fun z => (r z).badge.W b)
    (fun z hz => (h z hz).choose_spec.cassette.badge.bW b) (hr.badge.W b)
  a b := Wide.of_disc (f := fun z => (r z).badge.a b)
    (fun z hz => (h z hz).choose_spec.cassette.badge.ba b) (hr.badge.a b)
  Y b := by
    refine Wide.of_disc (fun z hz => (h z hz).choose_spec.motion_band ht b) fun x => ?_
    have bx := ((hr.atTime h ht).spool.1.x b x).bdisc fun z hz =>
      ((((h z hz).choose_spec.ok ht).state.bx b).bound x).trans e.sixth
    exact (((h 0 (by simp)).choose_spec.chart_band t b).disc_eval x bx).disc

end Shot

end

/-!
## Passage to Eulerian fields

Within a scan of wide frames (in particular for a single shot), the
push into physical space preserves regularity. We also give local
jet bounds, now allowing full bandwidth cost for spacetime. This
doesn't require control of the spacetime motion for a time of order
a negative power of bandwidth by propagation; we simply invert,
using uniform chart derivative and inverse bounds in the material
description.
-/

variable {e : EvalParams}

namespace EvalParams

variable (e : EvalParams)

lemma inv_pos : 0 < e.R⁻¹ := _root_.inv_pos.mpr e.R_pos

lemma price_ge : 1 ≤ e.price := one_le_pow₀ e.R_gt.le

lemma price_pos : 0 < e.price := zero_lt_one.trans_le e.price_ge

end EvalParams

/-! ### Exact reading of a single snapshot

Support by construction. Evaluation on parcels for vorticity uses
pullback of curl. Everything needed then has an explicit formula
on the image of the tube.
-/

namespace Still

namespace Fine

variable {F : Still} (h : F.Fine e)
include h

lemma state : F.c.w.OK e := h.valid.choose_spec.state

lemma badge : F.c.badge.OK e F.c.F h.valid.choose := h.valid.choose_spec.badge

lemma periodic_pushed (b i) (hi : i ∈ cInt) :
    Function.Periodic (F.pushed b) (i • asymptoticUnitVec 2) :=
  fun p => by
    rw [pushed, pushed, h.chart.jac_int _ hi, (h.badge.bW _).periodic_int hi]

lemma periodic_a (b i) (hi : i ∈ cInt) :
    Function.Periodic (F.c.badge.a b) (i • asymptoticUnitVec 2) :=
  (h.badge.ba b).periodic_int hi

lemma supp_pushed (b) : InTube (F.pushed b) (1 / 2) :=
  .of_zero fun p hp => by rw [pushed, (h.badge.supp_W b).eq_zero hp, Matrix.mulVec_zero]

lemma W (b) {p} (hp : p ∈ tube (4 / 5)) :
    F.raw.W (F.Y b p) = jacobianWithin univ (F.Y b) p *ᵥ F.c.badge.W b p :=
  h.chart.push_at h.periodic_pushed b (tube_mono (by norm_num) hp)

lemma a (b) {p} (hp : p ∈ tube (4 / 5)) :
    F.raw.a (F.Y b p) = F.c.badge.a b p :=
  h.chart.push_at h.periodic_a b (tube_mono (by norm_num) hp)

lemma off {x} (hx : x ∉ Chart.image F.Y (1 / 2)) : F.raw x = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact not_not.mp fun hn => hx (h.chart.supp_curl' h.valid.choose_spec.supp_N hn)
  · exact not_not.mp fun hn => hx (Chart.supp_push h.supp_pushed hn)
  · exact not_not.mp fun hn => hx (Chart.supp_push h.badge.supp_a hn)

lemma supp : Function.support F.raw ⊆ Chart.image F.Y (1 / 2) :=
  fun _ hx => not_not.mp fun hn => hx (h.off hn)

lemma confinement : Function.support F.raw ⊆ closedBall 0 1 := by
  intro x hx
  obtain ⟨b, p, _, rfl⟩ := Chart.mem_image_iff.mp (h.supp hx)
  exact mem_closedBall_zero_iff.mpr (h.pos b p)

lemma stretch (b) {p} (hp : p ∈ tube (4 / 5)) (v) :
    ‖v‖ ≤ e.L * ‖jacobianWithin univ (F.Y b) p *ᵥ v‖ := by
  have g := norm_mulVec_le (jacobianWithin univ (F.Y b) p)⁻¹ (jacobianWithin univ (F.Y b) p *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (h.sign b hp).ne'.isUnit,
    Matrix.one_mulVec] at g
  exact g.trans (mul_le_mul_of_nonneg_right (h.inv b hp) (norm_nonneg _))

lemma safe (x) (hx : F.raw.a x ≠ 0) : e.price⁻¹ ≤ ‖F.raw.W x‖ := by
  obtain ⟨b, p, hp, rfl⟩ := Chart.mem_image_iff.mp <| h.supp (show F.raw x ≠ 0 from
    fun he => hx (congrArg (fun y => y.2.2) he))
  have hp' : p ∈ tube (4 / 5) := tube_mono (by norm_num) hp
  rw [h.a b hp'] at hx
  rw [h.W b hp']
  apply le_of_mul_le_mul_left _ e.L_pos
  exact le_trans (by unfold EvalParams.price; eval_bound e)
    ((h.badge.safe b p hx).trans (h.stretch b hp' _))

lemma det_inv (b) {p} (hp : p ∈ tube (4 / 5)) :
    ‖(jacobianWithin univ (F.Y b) p).det‖⁻¹ ≤ e.L ^ 3 := by
  rw [← norm_inv, ← Ring.inverse_eq_inv, ← Matrix.det_nonsing_inv]
  apply (norm_det_le _).trans
  simpa using pow_le_pow_left₀ (norm_nonneg _) (h.inv b hp) 3

lemma regular_m : Regular F.m := h.chart.regular_impulse h.state

lemma div (x) : cdiv univ F.raw.ω x = 0 :=
  RegularAt.cdiv_ccurl (h.regular_m.regAt univ_mem)

lemma pull (b) {p} (hp : p ∈ tube (4 / 5)) :
    ccurl univ (F.c.w.N b) p =
      (jacobianWithin univ (F.Y b) p).adjugate *ᵥ F.raw.ω (F.Y b p) :=
  h.chart.pull_curl h.state b hp

lemma omega (b) {p} (hp : p ∈ tube (4 / 5)) :
    F.raw.ω (F.Y b p) =
      (jacobianWithin univ (F.Y b) p).det⁻¹ •
        (jacobianWithin univ (F.Y b) p *ᵥ ccurl univ (F.c.w.N b) p) := by
  rw [h.pull b hp, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec, inv_smul_smul₀ (h.sign b hp).ne']

/-- Reading the physical state in material coordinates. -/
lemma value (b) {p} (hp : p ∈ tube (4 / 5)) :
    F.raw (F.Y b p) =
      ((jacobianWithin univ (F.Y b) p).det⁻¹ •
        (jacobianWithin univ (F.Y b) p *ᵥ ccurl univ (F.c.w.N b) p),
        jacobianWithin univ (F.Y b) p *ᵥ F.c.badge.W b p, F.c.badge.a b p) :=
  Prod.ext (h.omega b hp) (Prod.ext (h.W b hp) (h.a b hp))

end Fine
end Still

namespace Wide

lemma cjac {S : Set 𝓡} {T r : ℝ} {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {A : ℝ}
    (hf : Wide S T r f A) (hs : DiscRegion 𝓡 S (closedBall 0 T)) :
    Wide S T r (fun t => jacobianWithin univ (f t)) (r⁻¹ * A) where
  band ht := (hf.band ht).cjac
  ni := .of_entry fun i j => (Band.ni_dirDerivWithin
    (fun _ ht => hf.band ht) hf.ni (asymptoticUnitVec j)).apply i
  line {_} ht {_} hv p := Disc.pi fun i => Disc.pi fun j =>
    (Band.disc_dirDerivWithin
      (fun _ hz => hf.band (hs.add_smul ht (mem_closedBall_zero_iff.mpr hv) hz))
      (hf.line ht hv) (asymptoticUnitVec j) p).apply i

end Wide

/-! ### Spacetime regularity

Here we need the actual pushforward, not just the explicit evaluation:
this is joint `RegularOn` for a fixed scan, not just local at each parcel.
-/

namespace Scan

variable {S : Set 𝓡} {T : ℝ} {F : 𝓡 → Still}
  (h : Scan e S T F) {t : 𝓡}

include h

lemma reg_Y (b) : RegularOn (fun q => (F q.1).Y b q.2) (S ×ˢ univ) :=
  (h.Y b).regOn h.region e.inv_pos

lemma reg_n (b) : RegularOn (fun q => (F q.1).c.w.N b q.2) (S ×ˢ univ) :=
  (h.n b).regOn h.region e.inv_pos

private lemma jac_D (b) :
    RegularOn (fun q => jacobianWithin univ ((F q.1).Y b) q.2) (S ×ˢ tube (17 / 20)) :=
  (((h.Y b).cjac h.region).regOn h.region e.inv_pos).mono
    (fun _ hx => ⟨hx.1, trivial⟩)

private lemma reg_m : RegularOn (fun q => (F q.1).m q.2) (S ×ˢ univ) :=
  Chart.regularOn_push (Y := fun t => (F t).Y) h.region.isOpen.uniqueDiffOn
    (fun _ ht => (h.fine ht).chart)
    (fun b => (h.reg_Y b).mono fun _ hx => ⟨hx.1, trivial⟩)
    (fun b => ((h.jac_D b).matInv fun q hq =>
      (h.fine hq.1).chart.det b (tube_mono (by norm_num) hq.2)).transpose.mulVec
      ((h.reg_n b).mono fun _ hx => ⟨hx.1, trivial⟩))
    (fun _ ht => (h.fine ht).chart.components_periodic (h.fine ht).state)
    (fun _ ht b _ hx => Chart.supp_components ((h.fine ht).state.supp_N b) hx.2)

private lemma reg_omega : RegularOn (fun q => (F q.1).raw.ω q.2) (S ×ˢ univ) :=
  (h.reg_m.jacobianWithin_slice (h.region.isOpen.prod isOpen_univ)).axial

lemma reg : RegularOn (fun q => (F q.1).raw q.2) (S ×ˢ univ) := by
  have hu : UniqueDiffOn 𝓡 S := h.region.isOpen.uniqueDiffOn
  have chart (t) (ht : t ∈ S) := (h.fine ht).chart
  have hy (b) : RegularOn (fun q => (F q.1).Y b q.2) (S ×ˢ tube (17 / 20)) :=
    (h.reg_Y b).mono fun _ hx => ⟨hx.1, trivial⟩
  have gW := Chart.regularOn_push (f := fun t => (F t).pushed) hu chart hy
    (fun b => (h.jac_D b).mulVec (((h.W b).regOn h.region e.inv_pos).mono fun _ hx =>
      ⟨hx.1, trivial⟩))
    (fun _ ht => (h.fine ht).periodic_pushed)
    (fun _ ht b _ hx => tube_mono (by norm_num) ((h.fine ht).supp_pushed b hx.2))
  have ga := Chart.regularOn_push (f := fun t => (F t).c.badge.a) hu chart hy
    (fun b => ((h.a b).regOn h.region e.inv_pos).mono fun _ hx => ⟨hx.1, trivial⟩)
    (fun _ ht => (h.fine ht).periodic_a)
    (fun _ ht b _ hx => tube_mono (by norm_num) ((h.fine ht).badge.supp_a b hx.2))
  exact h.reg_omega.prod (gW.prod ga)

-- For jets off the image. Parcel positions vary uniformly by the
-- wide-family disc bounds. So we can use closedness at a single time.
lemma off {x} (ht : t ∈ S) (hx : x ∉ Chart.image (F t).Y (1 / 2)) :
    (fun q => (F q.1).raw q.2) =ᶠ[𝓝 (t, x)] fun _ => 0 := by
  have tp := e.Linv_pos.trans_le h.rate
  obtain ⟨r, rp, far⟩ := Metric.mem_nhds_iff.mp
    (((h.fine ht).chart.closed_image _).isOpen_compl.mem_nhds hx)
  filter_upwards [prod_mem_nhds (ball_mem_nhds t (mul_pos (lt_min zero_lt_one rp) tp))
    (ball_mem_nhds x rp)] with ⟨s, y⟩ hy
  obtain ⟨z, v, he, hz, hv⟩ := NormSurj.normalize 𝓡 tp (s - t)
  have hz' : ‖z‖ < min 1 r := by
    rw [hz, div_lt_iff₀ tp, ← dist_eq_norm]
    exact hy.1
  obtain ⟨hz1, hzr⟩ := lt_min_iff.mp hz'
  rw [sub_eq_iff_eq_add'] at he
  subst s
  have shift {w : 𝓡} (hw : ‖w‖ < 1) := h.region.add_smul ht (mem_closedBall_zero_iff.mpr hv) hw
  apply (h.fine (shift hz1)).off
  intro hm
  obtain ⟨b, p, hp, rfl⟩ := Chart.mem_image_iff.mp hm
  apply far (a := (F t).Y b p) _ (Chart.mem_image _ _ hp)
  apply (IsUltrametricDist.dist_triangle_max _ ((F (t + z * v)).Y b p) _).trans_lt
  refine max_lt ?_ hy.2
  have disc := (h.Y b).bdisc h.region ht hv p
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ hzr
  simpa using disc.norm_sub_le hz1 (y := 0) (by simp)

/-! ### Quantitative descent

On parcels: differentiate motion and impulse, invert determinant,
use the evaluation formulas. Every step has a polynomial cost.
Then descend from material to physical jets. -/

private lemma jet_ball {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {f : 𝓡 → AsymptoticVector3 → X} {A}
    (w : Wide S T e.R⁻¹ f A) (ht : t ∈ S) (p) :
    JetBound {v | ‖v‖ ≤ e.R⁻¹} (Function.uncurry f) (t, p) A :=
  (w.jet h.region ht p).mono_set fun v hv => by
    rw [mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    have ⟨a, b⟩ := max_le_iff.mp (show ‖v‖ ≤ _ from hv)
    exact ⟨(a.trans e.inv_range).trans h.rate, b⟩

private lemma invdet (ht : t ∈ S) (b) {p} (hp : p ∈ tube (4 / 5)) :
    JetBound {v | ‖v‖ ≤ e.R⁻¹ ^ 4 * e.R⁻¹}
      (fun q => (jacobianWithin univ ((F q.1).Y b) q.2).det⁻¹) (t, p)
      (e.L ^ 3) := by
  have d := (h.fine ht).sign b hp
  have hi := (h.fine ht).det_inv b hp
  have g := h.jet_ball ((h.Y b).cjac h.region) ht p
  have k := g.det.map.shrink_ball (pow_pos e.inv_pos 4) (by eval_bound e)
  apply JetBound.mono _ hi
  refine ((k.mono ?_).cjet le_rfl).inv d.ne' le_rfl
  rw [Fintype.card_fin]
  exact fun _ hy => le_trans hy (le_trans (by eval_bound e)
    ((inv_le_comm₀ (norm_pos_iff.mpr d.ne') (pow_pos e.L_pos _)).mp hi))

omit h in
private lemma narrow :
    {v | ‖v‖ ≤ e.R⁻¹ ^ 4 * e.R⁻¹} ⊆ ({v | ‖v‖ ≤ e.R⁻¹} : Set (𝓡 × AsymptoticVector3)) :=
  fun v hv => show ‖v‖ ≤ e.R⁻¹ from le_trans (show ‖v‖ ≤ _ from hv) (by eval_bound e)

private lemma pull_jet (ht : t ∈ S) (b) {p} (hp : p ∈ tube (1 / 2)) :
    JetBound {v | ‖v‖ ≤ e.R⁻¹ ^ 4 * e.R⁻¹} (fun q => (F q.1).raw ((F q.1).Y b q.2))
      (t, p) e.price := by
  have g := h.jet_ball ((h.Y b).cjac h.region) ht p
  have curl := (h.jet_ball ((h.n b).cjac h.region) ht p).axial
  have cm := (h.invdet ht b (tube_mono (by norm_num) hp)).smul ((g.mulVec curl).mono_set narrow)
  have pair := (g.mulVec (h.jet_ball (h.W b) ht p)).prod (h.jet_ball (h.a b) ht p)
  refine ((cm.prod (pair.mono_set narrow)).mono ?_).congr ?_
  · unfold EvalParams.price
    exact max_le (by eval_bound e) (max_le (by eval_bound e) (by eval_bound e))
  · filter_upwards [prod_mem_nhds (h.region.isOpen.mem_nhds ht)
      (tube_nhds (s := 4 / 5) (by norm_num) hp)] with q hq
    exact (h.fine hq.1).value b hq.2

private lemma core_jet (ht : t ∈ S) (b) {p} (hp : p ∈ tube (1 / 2)) :
    JetBound (closedBall 0 e.price⁻¹) (fun q => (F q.1).raw q.2)
      (t, (F t).Y b p) e.price := by
  let y : 𝓡 × AsymptoticVector3 → AsymptoticVector3 := fun q => (F q.1).Y b q.2
  -- Pointwise chart is enough; no injectivity needed.
  have hl : 1 ≤ e.R ^ 5 := one_le_pow₀ e.R_gt.le
  have narrow' : {v | ‖v‖ ≤ (e.R ^ 5)⁻¹} ⊆
      ({v | ‖v‖ ≤ e.R⁻¹ ^ 4 * e.R⁻¹} : Set (𝓡 × AsymptoticVector3)) := by
    rw [← pow_succ, inv_pow]
  have hp' : p ∈ tube (4 / 5) := tube_mono (by norm_num) hp
  have chart : FiberJet (e.R ^ 5) y (t, p) :=
    { large := hl
      jetNorm :=
        (((h.jet_ball (h.Y b) ht p).mono_set (narrow'.trans narrow)).mono hl).map
      thick :=
        le_trans (by eval_bound e) ((inv_le_comm₀
          (norm_pos_iff.mpr ((h.fine ht).sign b hp').ne') (pow_pos e.L_pos _)).mp
            ((h.fine ht).det_inv b hp')) }
  refine (chart.descend (g := fun q => (F q.1).raw q.2)
    ((h.pull_jet ht b hp).mono_set narrow')).mono_set ?_
  intro v hv
  apply le_trans (mem_closedBall_zero_iff.mp hv)
  unfold EvalParams.price
  eval_bound e

/-- Eulerian jet; can cost a power of material bandwidth. -/
lemma jet (ht : t ∈ S) (x) :
    JetBound (closedBall 0 e.price⁻¹) (fun q => (F q.1).raw q.2)
      (t, x) e.price := by
  by_cases hx : x ∈ Chart.image (F t).Y (1 / 2)
  · obtain ⟨b, p, hp, rfl⟩ := Chart.mem_image_iff.mp hx
    exact h.core_jet ht b hp
  exact ((JetBound.const 0).congr (h.off ht hx)).mono (by rw [norm_zero]; exact e.price_pos.le)

lemma window (ht : t ∈ S) : (F t).raw.Window e.price where
  large := e.price_ge
  reg := h.reg.holdLeft ht
  jetNorm x := (h.jet ht x).right fun v hv => by
    simpa [mem_closedBall_zero_iff, Prod.norm_def] using hv
  support := (h.fine ht).confinement.trans (closedBall_subset_closedBall e.price_ge)
  safe := (h.fine ht).safe
  div := (h.fine ht).div

/-- Physical test on a small parameter/time disc. -/
lemma disc (ht : t ∈ S) {v : 𝓡} (hv : ‖v‖ ≤ e.price⁻¹) (x) :
    Disc (fun z => (F (t + z * v)).raw x) := by
  have tv := mem_closedBall_zero_iff.mpr (hv.trans (le_trans
    (by unfold EvalParams.price; eval_bound e) h.rate))
  have v0 : (v, (0 : AsymptoticVector3)) ∈ closedBall 0 e.price⁻¹ := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hv (by simpa using inv_nonneg.mpr e.price_pos.le)
  have g := (BDisc.of_cjet_line (x := (t, x)) (h.region.isOpen.prod isOpen_univ)
    h.reg (fun q hq => h.jet hq.1 q.2) v0 fun z hz => ⟨h.region.add_smul ht tv hz, trivial⟩).disc
  simpa using g

end Scan

namespace Shot.Ready

lemma photo [NearlyInternal.ColKernelTheory] {s : Shot} {W T τ t}
    (h : s.Ready W T τ) (ht : t ∈ s.showtime T) :
    (s.atTime t).Photo s.e (s.p.chart t) :=
  have g := h.fine ht
  ⟨g.toPhotoPlacement, h.scan.window ht, g.supp, g.value⟩

end Shot.Ready

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
