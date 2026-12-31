module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.Para
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.MessageCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

-- internal

/-!
# Scores: qualitative input for cusp para estimates

* `Score.near`: score hypothesis is open.
* `Score.bounded_cv`: from convergent scores, quantitative
  hypotheses in the ordinary gauge. Includes the case of a
  single score viewed over an entire monad.
* Basic regularity and support of the field.
* `mute`: restrict to any sub-schedule.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Price

open Set Filter Topology Cyl Wedge ER Torus Gauge

/-! ## Score on a neighborhood -/

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : Config} {lab : Bool}

namespace Score
open scoped Dominance

variable {L : ℝ} {b : P → Chorus c} {p : P} {t : ℝ} (h : Score lab L b p t)
include h

lemma plays : (b p).toConductor.Plays t := /-impl-/ h.exactness.self_of_nhds.1

lemma good : Good c (b p).v := /-impl-/ h.plays.usable.good

/-- Margins used in the estimates here. -/
lemma room : 10000000 ≤ c.D ∧ 900000 * c.D ≤ c.r ∧ 10 ^ 11 ≤ c.α * c.D := /-impl-/ by
  have g := h.good
  have hd : 10000000 ≤ c.D := by price only [g.deep, g.many]
  refine ⟨hd, ?_, g.deep_α⟩
  have hm := g.reg
  unfold Config.W at hm
  price only [hd, hm, (abs_lt.mp h.close).2]

variable {p' : ℋ P} {t' : ℋ ℝ} (hz : Cv (p', t') (p, t))
include hz

-- begin internal

omit h [NormedSpace ℝ P] in
/-- Even at a nonstandard spatial point, we can translate into a standard
monad, preserving coefficients on a neighborhood. -/
private lemma deck {b : ℋ (P → Chorus c)}
    (he : Ev (∀ᶠ q in 𝓝 (p', t'), Per (Wave.slice (b q.1).A q.2))) (x : ℋ (X 3)) :
    let z : ℋ (P × X 4) := (p', X.cons t' x)
    let f : ℋ (P × X 4 → Wave.Coeff ER.IdS) := fun q : P × X 4 => (b q.1).A q.2
    ∃ (d : ℋ (P × X 4)) (y : X 3), Cv (z + d) (p, X.cons t y) ∧
      Ev (f =ᶠ[𝓝 z] (fun q => f (q + d))) := by
  intro z f
  have hi : Ev (∃ k, x + step k ∈ cube 3) := Ev.all (existsUnique_cube _).exists
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp hi
  obtain ⟨y, _, hy⟩ :=
    exists_cv_mem (isCompact_closedBall _ _) (hk.mono fun h => cube_subset_ball 3 h)
  refine ⟨(0, X.cons 0 (step k)), y, ?_, ?_⟩
  · simp only [z, Prod.mk_add_mk, ← X.cons_add, add_zero]
    exact (hz.post continuousAt_fst).prodMk_nhds (Cv.post
      ((hz.post continuousAt_snd).prodMk_nhds hy) X.continuous_cons.continuousAt)
  evt [he] with he
  have hc : Tendsto (fun q : P × X 4 => (q.1, q.2 0)) (𝓝 z) (𝓝 (p', t')) := by
    apply continuousAt_fst.prodMk; fun_prop
  filter_upwards [hc.eventually he] with q hq
  have e := X.cons_add (q.2 0) 0 (X.tail q.2) (step k)
  simp only [add_zero, X.cons_tail] at e
  simpa [f, Wave.slice, e] using (hq (X.tail q.2) k).symm

private lemma nearby : Ev (Score lab L b p' t') := by
  have hd : 5 * (c.D : ℕ∞) ≠ ⊤ := by norm_cast; exact ENat.natCast_ne_top _
  have hc : Ev (∀ x : X 3, CAt (5 * c.D) (fun q => (b q.1).A q.2) (p', X.cons t' x)) := by
    refine Ev.forall_iff.mpr fun x => ?_
    obtain ⟨d, y, hc, he⟩ := deck hz (hz.ev
      (h.exactness.mono fun _ h => h.2.2).eventually_nhds) x
    evt [he, hc.ev ((h.coeff y).ev hd)] with e g
    exact (g.chain (f := fun y => y + d) (contDiffAt_id.add contDiffAt_const)).congr e
  have hp := hz.post continuousAt_fst
  have hv : ContinuousAt (fun q => |(b q).v.s - c.r|) p := by
    have hk : ContinuousAt (fun q => (b q).v.κ) p :=
      (continuous_apply _).continuousAt.comp h.rate.continuousAt
    unfold Rates.s
    exact ((continuousAt_const.add
      (continuousAt_const.div hk h.good.pos.ne')).sub continuousAt_const).abs
  have he : ∀ᶠ q in 𝓝 p, Cue (3 * c.r) (fun q => (b q).profiles) q := by
    have hh := h.cue
    norm_cast at hh ⊢
    exact hh.eventually
  evt [hc, (hp.post hv).ev (gt_mem_nhds h.close), hp.ev he,
    hp.ev (h.rate.ev (by norm_cast; exact ENat.natCast_ne_top _)),
    hz.ev h.exactness.eventually_nhds, hz.ev (h.slots.ev hd), hz.ev (h.amp.ev hd),
    hz.ev (h.metric.ev hd)] with d g f r e s a m
  exact ⟨g, h.clock, e, f, r, s, a, m, d⟩

-- end internal

omit hz in
/-- Qualitative hypotheses hold on a neighborhood. -/
theorem near : ∀ᶠ q in 𝓝 (p, t), Score lab L b q.1 q.2 := /-impl-/
  eventually_of_follows fun q hq => h.nearby (p' := q.1) (t' := q.2) hq

/-- Quantitative hypotheses from smooth convergence, with fixed underlying
profiles. For the coefficients, convergence along the time slice
is understood at every point (i.e., full jet convergence at any
sequence tending to such a point). -/
theorem bounded_cv [Axes P ι] {d : ℋ (P → Chorus c)}
    (hd : Ev (Score lab L d p' t'))
    (he : Ev (∀ q, (d q).profiles = (b q).profiles))
    (rate : CvJet (3 * c.r) (fun q => (d q).v) p' (fun q => (b q).v) p)
    (slots : CvJet (5 * c.D) (fun q => (d q.1).s q.2) (p', t')
      (fun q => (b q.1).s q.2) (p, t))
    (amp : CvJet (5 * c.D) (fun q => (d q.1).amp q.2) (p', t')
      (fun q => (b q.1).amp q.2) (p, t))
    (metric : CvJet (5 * c.D) (fun q => (d q.1).toConductor.metric q.2) (p', t')
      (fun q => (b q.1).toConductor.metric q.2) (p, t))
    (coeff : ∀ {z : ℋ (P × X 4)} {y}, Cv z (p, X.cons t y) →
      CvJet (5 * c.D) (fun q => (d q.1).A q.2) z
        (fun q => (b q.1).A q.2) (p, X.cons t y)) :
    ∃ B : ℋ (Set (X 3)), Bounds ordinary lab L d p' t' B (fun _ => 1) (⊤ : Mask ι) 1 1 := /-impl-/ by
  have hp := hz.post continuousAt_fst
  obtain ⟨B, hB, hs⟩ := h.cue.tight
  have st := (Radio.stage hB h.good h.clock cv_const cv_const).level
  have e (ι κ : Type) :
      Sum.elim (fun _ : ι => (1 : ℝ)) (fun _ : κ => 1) = fun _ => 1 := Sum.elim_const_const _
  refine ⟨B, hd, Dom.const _, ?_, ?_, rate.sym, st.tight,
    ?_, st.limited_box, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact slots.fst.fst.val.safe h.plays.usable.valid.eventually
  · exact metric.val.safe (temporal_eventually h.plays.usable.temporal)
  · evt [he, hp.ev hs.eventually_nhds] with he hs
    simpa only [he]
  · intro x hx; dominance only [st.off x hx]
  · intro i x
    refine ((Radio.cue_sym h.cue hp i x).mask le_top).congr ?_
    evt [he] with he
    exact Eventually.of_forall fun _ => by simp only [he]
  · simp only [e]; exact slots.sym.mask le_top
  · simp only [e]; exact amp.sym.mask le_top
  · simp only [e]; exact metric.sym.mask le_top
  · intro x
    obtain ⟨z, y, hc, he⟩ := deck hz (hd.mono fun h => h.exactness.mono fun _ h => h.2.2) x
    simp only [e]
    exact ((coeff hc).sym.translate.mask le_top).congr he

/-- Quantitative hypotheses all over the monad (ordinary gauge).
So bounds deduced there in the usual way are uniform on a neighborhood. -/
lemma bounded [Axes P ι] :
    ∃ B : ℋ (Set (X 3)), Bounds ordinary lab L b p' t' B (fun _ => 1) (⊤ : Mask ι) 1 1 := /-impl-/ by
  exact h.bounded_cv hz (h.nearby hz) (.all (fun _ => rfl))
    (.fixed h.rate (hz.post continuousAt_fst))
    (.fixed h.slots hz) (.fixed h.amp hz) (.fixed h.metric hz) fun hx =>
      .fixed (h.coeff _) hx

end Score

/-! ## Field basics -/

variable {k : ℕ∞}

/-- Spatial position in aligned coordinates. -/
def seat (lab : Bool) (z : Pose c) (x : X 3) := if lab then z.back x else x

lemma seat_reg {z : Pose c} (h : z.Valid) (y : X 3) :
    CAt k (Function.uncurry (seat lab)) (z, y) := /-impl-/ by
  cases lab
  · exact contDiffAt_snd
  · exact (h.smooth_back y).lower le_top

/-- Field without scalar amplitude, with slow slots and center metric as
free variables. Actual values: `knobs`. -/
def test (lab : Bool) (L : ℝ) (b : Chorus c) (t : ℝ) (z : Ten ℝ × Slots c) (x : X 3) :=
  cusp z.1 z.2 b.v L b.profiles t (seat lab z.2.pose x)

def knobs (b : Chorus c) (t : ℝ) := (b.toConductor.metric t, b.s t)

lemma field_test (L : ℝ) (b : Chorus c) (t : ℝ) (x : X 3) :
    b.field lab L (X.cons t x) = b.amp t • test lab L b t (knobs b t) x := /-impl-/ by
  cases lab <;> simp [field, test, song, knobs, Conductor.psi, seat, unchart, Conductor.pose]

lemma test_support (L : ℝ) (b : Chorus c) (t : ℝ) {z : Ten ℝ × Slots c} (h : z.2.pose.Valid)
    {x : X 3} (hx : 2 < ‖x‖) : test lab L b t z x = 0 := /-impl-/ by
  have e : 0.04 ≤ ‖x - focus‖ := by
    have hf : ‖focus‖ ≤ 1 := by norm_num [focus, X.norm_cons]
    linarith [norm_sub_norm_le x focus]
  have e' : 0.01 ≤ len (x - focus) := by linarith only [e, norm_le_len (x - focus)]
  cases lab <;> simp [test, cusp, seat, h.back_support _ e, cut_zero e']

lemma field_support {b : Chorus c} {L t : ℝ} (h : (b.s t).pose.Valid)
    {x : X 3} (hx : 2 < ‖x‖) : b.field lab L (X.cons t x) = 0 := /-impl-/ by
  rw [field_test, test_support _ _ _ h hx, smul_zero]

namespace Score

variable {b : P → Chorus c} {L t : ℝ} {p : P} (h : Score lab L b p t)
include h

lemma lowCue : Cue (2 + c.W) (fun q => (b q).profiles) p := /-impl-/
  h.cue.lower (by unfold Config.W; norm_cast; price only [h.room])

lemma playlist : Playlist c.W (b p).profiles := /-impl-/ h.lowCue.playlist.lower le_add_self

lemma valid : ((b p).s t).pose.Valid := /-impl-/ h.plays.usable.valid

/-- Even in lab coordinates, have enough regularity for pointwise wave
operators (and for covariance identities). -/
lemma field_reg {x : X 4} (hx : x 0 = t) (lab' : Bool) :
    CAt 2 ((b p).field lab' L) x := /-impl-/ by
  subst t
  have e : (b p).field lab' L =
      fun y => (b p).amp (y 0) • test lab' L (b p) (y 0) ((b p).knobs (y 0)) (X.tail y) := by
    funext y; simpa using field_test (lab := lab') L (b p) (y 0) (X.tail y)
  have hl : (2 : ℕ∞) ≤ 5 * c.D := by norm_cast; price only [h.room]
  have ht : CAt 2 (fun y : X 4 => y 0) x := contDiffAt_pi.mp contDiffAt_id 0
  have hz : CAt 2 (fun y : X 4 => (p, y 0)) x := contDiffAt_const.prodMk ht
  have hs := hz.thenPost (h.slots.lower hl)
  rw [e]
  refine (hz.thenPost (h.amp.lower hl)).smul ?_
  unfold test knobs
  refine cusp_reg (k := 2) (p := x) (g := fun y => (b p).toConductor.metric (y 0))
    (s := fun y => (b p).s (y 0)) (v := fun _ => (b p).v)
    h.plays.usable.temporal h.valid h.good h.clock (fun _ => ?_)
    (hz.thenPost (h.metric.lower hl)) hs contDiffAt_const contDiffAt_const
    (h.lowCue.comp (p' := x) (f := fun _ => p) contDiffAt_const) ht
    (CAt.thenPost (hs.fst.fst.prodMk X.contDiff_tail.contDiffAt) (seat_reg h.valid _))
  price only [h.room, (abs_lt.mp h.close).1, h.good.m_bounds.1]

end Score

/-! ## Splitting schedules -/

/-- Restrict to an arbitrary sub-schedule. This operation preserves
scores and bounds. -/
def mute (I : Set ℤ) (b : Chorus c) : Chorus c := { b with profiles := I.indicator b.profiles }

lemma mute_support (I : Set ℤ) (b : Chorus c) (n : ℤ) :
    tsupport ((mute I b).profiles n) ⊆ tsupport (b.profiles n) := /-impl-/ by
  by_cases hn : n ∈ I <;> simp [mute, hn]

namespace Score

variable {b : P → Chorus c} {L t : ℝ} {p : P} (h : Score lab L b p t)
include h

lemma muted (I : Set ℤ) : Score lab L (fun q => mute I (b q)) p t := /-impl-/ by
  refine ⟨h.close, h.clock, h.exactness, ⟨?_, ?_, ?_⟩, h.rate, h.slots, h.amp, h.metric, h.coeff⟩
  · refine (h.cue.finite.insert 0).subset ?_
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ∈ I
    · exact Or.inr ⟨n, by simp [mute, hn]⟩
    · left; funext; simp [mute, hn]
  · obtain ⟨B, hB, g⟩ := h.cue.tight
    exact ⟨B, hB, g.mono fun q e n => (mute_support ..).trans (e n)⟩
  · intro n x
    by_cases hn : n ∈ I
    · simpa [mute, hn] using h.cue.reg n x
    simp only [mute, indicator_of_notMem hn, Pi.zero_apply]
    exact contDiffAt_const

/-- Linearity. -/
lemma split (I : Set ℤ) :
    (b p).field lab L = (mute I (b p)).field lab L + (mute Iᶜ (b p)).field lab L := /-impl-/ by
  funext x
  rw [Pi.add_apply, ← X.cons_tail x]
  simp only [field_test, test]
  have e : (b p).profiles = (mute I (b p)).profiles + (mute Iᶜ (b p)).profiles :=
    (I.indicator_self_add_compl _).symm
  rw [e, cusp_add h.good h.clock (h.muted I).playlist (h.muted Iᶜ).playlist, smul_add]
  rfl

end Score

variable [Axes P ι] {G : Gauge} {M : Mask ι}

namespace Bounds

variable {b : ℋ (P → Chorus c)} {L : ℋ ℝ} {p : ℋ P} {t : ℋ ℝ}
  {B : ℋ (Set (X 3))} {cap : ℋ (ι → ℝ)} {a S : ℋ ℝ}
  (h : Bounds G lab L b p t B cap M a S)
include h

lemma muted (I : ℋ (Set ℤ)) :
    Bounds G lab L (fun q => mute I (b q)) p t B cap M a S := /-impl-/ by
  refine ⟨h.score.mono fun g => g.muted I, h.clock, h.pose, h.temporal, h.rate, h.tight, ?_,
    h.size, h.off, ?_, h.slots, h.amp, h.metric, h.coeff⟩
  · evt [h.support] with e; exact e.mono fun _ g n => (mute_support ..).trans (g n)
  · intro i x
    by_cases hi : Ev (i ∈ I)
    · refine (h.profile i x).congr ?_
      evt [hi] with hi; exact Eventually.of_forall fun _ => by simp [mute, hi]
    refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hi] with hi; exact Eventually.of_forall fun _ => by simp [mute, hi]

end Bounds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus
