module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Imprint
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Binding
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Return

/-!
# Playing trial atmospheres back into the velocity spaces

* Clock: precise realization including rates during cavity
  time (`Ticking`, `dialValue`, `dialRate`); also exact terms
  present from handoff onward (`Taper`).
* Nominal climate: clipping into càdlàg (`Clip`, `wav`).
* Binding: matching with the actual model stages on dispatch,
  pricing the output environments (`issueBinding`).

Uses the *scores* (`Leaf`, `Edition`) to play and identify the
fields; uses the *prints* (priced) to transfer bounds.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale] [p : Params]

open Function
open Main
open FrameRegistration (FieldsAt HighJet)

open StableCascade
open Guard (dSpan)
open ReturnCalibration Repinning Ports MovingDomain
open Coupon

open PressureFeedback Cage

open Aperture Basin Louver TrajectoryColumnBounds

/-!
## Running the cavity clock

Our actual print, on stamped trials, has a particularly simple
description with one regular plus one pole term during cavity
time. Furthermore it ticks exactly: the velocity-space derivative
of the periodic version represents the sharp derivative formula.
This is what we need for clock tilt.

The proof exploits having actual smooth representatives of the
control lines and differentiable velocity-space lifts of the
real vent operators.

Also record literal spout behaviour even in crossover, from
`Leaf.Clear`.
-/

section

open Vent Slot

def tone [Vent] (t : 𝓡) (j : Trio FieldsAt) :=
  reg narrow high j.1 + reg wide high j.2.1 + pole (anchor t) j.2.2

namespace Leaf

variable [Louver]

def music (a : Leaf) (i : ℕ) (t : ℝ) :=
  voice i t (a.reel i t)

def concert [Downbeat] (a : Leaf) (i : ℕ) (t : ℝ) :=
  Down.play high i t + a.music i t

variable {a : Leaf}

lemma Smooth.soft [Oiled] (h : a.Smooth) :
    Ev i, ContDiff ℝ 1 (a.music i) := by
  filter_upwards [Oiled.good, h.smooth] with i hi hs
  have k := hs.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  unfold music voice
  refine ContDiff.add (ContDiff.add (by fun_prop) (by fun_prop))
    ((hi.motion.smooth.comp ?_).clm_apply k.snd.snd)
  unfold hook FrameRegistration.Raw.center; fun_prop

private lemma raw_rate (i t) (g : (spout i).Good)
    (s : DifferentiableAt ℝ (a.reel i) t) :
    deriv (a.music i) t =
      voice i t (deriv (a.reel i) t) +
      (spout i).move (hook i t) (a.reel i t).2.2 (0, -FrameRegistration.Raw.boost i) := by
  have h : HasDerivAt (hook i) (0, -FrameRegistration.Raw.boost i) t := by
    refine (hasDerivAt_const ..).prodMk ?_
    simpa using! ((hasDerivAt_id' t).const_sub 1).smul_const (FrameRegistration.Raw.boost i)
  have u := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt _ s.hasDerivAt
  have v := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt _ s.hasDerivAt
  have w := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt _ v
  have j := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt _ v
  rw [voice, add_assoc (_ + _)]
  have n := ((spout i).reg narrow high).hasFDerivAt.comp_hasDerivAt _ u
  have b := ((spout i).reg wide high).hasFDerivAt.comp_hasDerivAt _ w
  exact ((n.add b).add (g.derivative h j)).deriv

section
variable [Vent] [Tracks]
variable {T : RepresentativeSequence ℝ} {t : 𝓡}

private lemma upload (ht : Represents T t) {J j} (hj : Represents J j) :
    Represents (fun i => voice i (T i) (J i)) (tone t j) :=
  (((Tracks.reg _ _).rep hj.fst).add ((Tracks.reg _ _).rep hj.snd.fst)).add
    (Tracks.pole (hook_sm.repOn trivial ht) hj.snd.snd)

lemma Writes.rep {w} (h : a.Writes w) (ht : Represents T t) (s : t ∈ Guard.dSpan) :
    Represents (fun i => a.music i (T i)) (tone t (w t)) :=
  upload ht (h.eqn s ▸ h.sm.repOn trivial ht)

private lemma Smooth.rate [Oiled] (h : a.Smooth) (ht : Represents T t) :
    Represents (fun i => deriv (a.music i) (T i))
      (tone t (deriv a.line t) + move (anchor t) (a.line t).2.2 (0, -Slot.boost)) := by
  have d := (h.sm.cd uniqueDiffOn_univ Represents.one).repOn trivial ht
  rw [dirDerivWithin_univ] at d
  have b : Represents FrameRegistration.Raw.boost Slot.boost := PhysicalCascade.Home.boost
  refine ((upload ht d).add (Tracks.move (hook_sm.repOn trivial ht)
    (h.sm.repOn trivial ht).snd.snd (Represents.zero.prod b.neg))).congr ?_
  filter_upwards [Oiled.good, h.smooth] with i g hi
  exact (raw_rate _ _ g (hi.differentiable (by simp) _)).symm
end

variable [Downbeat] [Downbeat.Ready] [FarApart]

lemma showtime [Vent] (a : Leaf) :
    Ev i, ∀ t, ⇑(a.concert i t) = a.full.per i t := by
  filter_upwards [Down.plays_high] with i hi t
  change ⇑(Down.play _ _ t) + ⇑(a.music i t) = _
  rw [hi.note]; rfl

lemma encore (a : Leaf) :
    Ev i, ∀ t, Downbeat.stop i ≤ t → a.concert i t = a.music i t := by
  filter_upwards [Down.plays_high] with i hi t ht
  rw [concert, hi.quiet (fun h => ht.not_gt h.2), Pi.zero_apply, zero_add]

private lemma cavity (a : Leaf) {T} {t : 𝓡} (ht : Represents T t) (h : 1 ≤ t) :
    Ev i, a.concert i =ᶠ[𝓝 (T i)] a.music i := by
  filter_upwards [a.encore, Downbeat.Ready.times, (Represents.ofScientific 30 true 2).lt ht
    (lt_of_lt_of_le (by norm_num) h)] with i hi he hc
  filter_upwards [le_mem_nhds (he.2.trans_lt hc)] with t ht
  exact hi t ht

end Leaf

omit p in
lemma cavity_span : Icc 1 Slot.last ⊆ Guard.dSpan :=
  dSpan_eq ▸ Icc_subset_Icc (by norm_num) le_rfl

private lemma cavity_hours {t} (ht : t ∈ Icc 1 Slot.last) :
    t ∈ hours ∧ Slot.psi t ∈ hours :=
  ⟨span_hours (cavity_span ht), Icc_subset_hours
    ⟨Slot.psi_one.symm.trans_le (Slot.psi_mono ht.1), (Slot.psi_mono ht.2).trans_eq Slot.psi_last⟩⟩

section
variable [Coupon] [Repinning.Base] [Mist] [Downbeat]

lemma cavity_text (x) {t} (ht : 1 ≤ t) :
    Text.trial x t = (0, x.H t, ReturnCalibration.shadow x (Slot.psi t)) := by
  rw [Text.trial, Text.lines_wide _ _ _ (MixLaw.times.2.2.le.trans ht), child_after ht]
  rfl

private lemma cavity_rate [Slate] [FarApart] [Pillar]
    {x} (hx : Stamp x) {a : Leaf} (h : a.Writes (Text.trial x)) {t}
    (ht : t ∈ Icc 1 Slot.last) :
    deriv a.line t =
      (0, deriv x.H t, (Nscl ^ 2) • deriv (ReturnCalibration.shadow x) (Slot.psi t)) := by
  have d := Pillar.dial_ok.clock
  have r := ((Slate.h hx).hist.diff d (cavity_hours ht).1).hasDerivAt
  have s := ((Slate.j hx).hist.diff d (cavity_hours ht).2).hasDerivAt.scomp t (Slot.hasDerivAt_psi _)
  have m := (h.sm.regOn.diff.differentiableAt univ_mem).hasDerivAt (x := t)
  exact (col_uniqueDiffOn_Icc Slot.one_lt_last t ht).eq_deriv _ m.hasDerivWithinAt
    (((hasDerivAt_const t (0 : FieldsAt)).prodMk (r.prodMk s)).hasDerivWithinAt.congr_of_mem
      (fun _ hg => (h.eqn (cavity_span hg)).trans (cavity_text x hg.1)) ht)
end

omit [Scale] p in
theorem timeBook :
    WStep (FarApart Pillar Slate Edition Tracks Oiled
        Downbeat.Ready) (: Ticking) := by
  filter_upwards with p
  intros
  constructor
  intro x hx
  obtain ⟨a, e, h, _⟩ := Edition.arm hx
  refine ⟨a.concert, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Down.plays_high, h.toSmooth.soft] with i a b
    exact a.smooth.add b
  · rw [e]
    exact Leaf.showtime _
  · intro T t r ht
    have v := h.rep r (cavity_span ht)
    rw [cavity_text x ht.1, tone] at v
    dsimp only at v
    rw [map_zero, zero_add] at v
    exact v.congr ((Leaf.cavity _ r ht.1).mono fun _ e => e.eq_of_nhds.symm)
  · intro T t r ht
    have v := h.toSmooth.rate r
    rw [cavity_rate hx h ht, h.eqn (cavity_span ht), cavity_text x ht.1, tone] at v
    dsimp only at v
    rw [map_zero, zero_add] at v
    exact v.congr ((Leaf.cavity _ r ht.1).mono fun _ e => e.deriv_eq.symm)

lemma represents_wideBegin :
    Represents (fun i => 0.30 + 0.2 * (scalePower (p.S 210) i)⁻¹) wideBegin :=
  (Represents.ofScientific ..).add
    ((Represents.ofScientific ..).mul ((represents_cpowN _).inv (cpowN_pos _).ne'))

omit [Scale] p in
theorem taperBook :
    WStep (FarApart Downbeat.Ready Edition) (: Taper) := by
  filter_upwards with p
  intros
  constructor
  intro x hx
  obtain ⟨a, e, h, c⟩ := Edition.arm hx
  rw [e]
  filter_upwards [h.smooth, a.showtime, a.encore,
    c.wide le_rfl represents_wideBegin, c.early] with i s e m w p
  exact ⟨_, s, fun t ht => (e t).symm.trans (congrArg _ (m t ht)), w, p⟩

end

/-!
## The nominal climate

A periodic print is realized by velocity-valued càdlàg histories,
by clipping its smooth representative to the half-open slots. Use
for nominal and (later) for binding in tests.
-/

section

open StableCascade.FrameRegistration (Tm)
open StableCascade.FrameRegistration.Mask (cut)

/-- Perfect playback in one basin and slot. -/
def Clip (b : Basin) (l r : RepresentativeSequence ℝ) (w : Print) (z : b.Wind) : Prop :=
  ∃ Z, Represents Z z ∧ (Ev i, ∀ t, ⇑(Z i t) = (Ico (l i) (r i)).indicator (w.per i) t)

namespace Clip

variable {b : Basin} {l r : RepresentativeSequence ℝ} {w w' : Print} {z z' : b.Wind}

lemma plays (h : Clip b l r w z) :
    ∃ Z, Represents Z z ∧ (Ev i, ∀ t ∈ Ico (l i) (r i), ⇑(Z i t) = w.per i t) := by
  obtain ⟨_, hz, c⟩ := h
  exact ⟨_, hz, c.mono fun _ hi t ht => (hi t).trans (indicator_of_mem ht _)⟩

lemma congr (h : Clip b l r w z) (e : Ev i, EqOn (w.per i) (w'.per i) (Ico (l i) (r i))) :
    Clip b l r w' z := by
  obtain ⟨_, hz, c⟩ := h
  refine ⟨_, hz, ?_⟩
  filter_upwards [c, e] with i ci ei t
  rw [ci, indicator_congr ei]

lemma zero (q : Ev i, EqOn (w.per i) 0 (Ico (l i) (r i))) : Clip b l r w 0 := by
  refine ⟨_, Represents.zero, ?_⟩
  filter_upwards [q] with i qi t
  rw [indicator_congr qi, indicator_zero']
  rfl

lemma sub (h : Clip b l r w z) (h' : Clip b l r w' z') : Clip b l r (w - w') (z - z') := by
  obtain ⟨Z, hz, c⟩ := h
  obtain ⟨Z', hz', c'⟩ := h'
  refine ⟨_, hz.sub hz', ?_⟩
  filter_upwards [c, c'] with i ci ci' t
  change ⇑(Z i t) - ⇑(Z' i t) = _
  rw [ci, ci', ← Pi.sub_apply, ← indicator_sub']
  rfl

lemma capture (f : ∀ i, ℝ → b.Raw i) (c : Ev i, Continuous (f i))
    (e : Ev i, ∀ t ∈ Ico (l i) (r i), ⇑(f i t) = w.per i t)
    (v : FrameRegistration.Tm → b.Vel)
    (s : ∀ T, Hyper.mk T ∈ Ico (Hyper.mk l) (Hyper.mk r) →
      Represents (fun i => f i (T i)) (v (Hyper.mk T))) :
    ∃ z, Clip b l r w z ∧ ∀ t, z t = cut
      (Hyper.mk l) (Hyper.mk r) t (v t) := by
  have cad : Ev i, ∃ z : Cad (b.Raw i), ⇑z = (Ico (l i) (r i)).indicator (f i) :=
    c.mono fun _ hi => ⟨Cad.mk _ (.indicator_Ico hi.continuousOn), rfl⟩
  obtain ⟨Z, eq⟩ := holds_exists_dep.mp cad
  let u (t : FrameRegistration.Tm) := cut (Hyper.mk l) (Hyper.mk r) t (v t)
  have h T : Represents (fun i => Z i (T i)) (u (Hyper.mk T)) := by
    unfold u cut
    split_ifs with ht
    · refine (s T ht).congr ?_
      transfer i [ht, eq]
      rw [eq, indicator_of_mem (mem_Ico.mpr ht)]
    · refine Represents.zero.congr ?_
      transfer i [ht, eq]
      rw [eq, indicator_of_notMem (mt mem_Ico.mp ht)]
  refine ⟨_, ⟨Z, MCad.represents_lift (MCad.poly_iff.mpr fun T => (h T).poly), ?_⟩,
    MCad.lift_apply u h⟩
  filter_upwards [e, eq] with i ei hi t
  rw [hi]
  by_cases ht : t ∈ Ico (l i) (r i)
  · rw [indicator_of_mem ht, indicator_of_mem ht, ei t ht]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht]; rfl

end Clip

variable [Downbeat]
open Downbeat

abbrev Early := Clip low (fun _ => 0.18) stop
abbrev Late := Clip high stop PhysicalCascade.lastTime

lemma Clip.fee [Ready] [FarApart] {w z d a} (h : Late w z) (b : w.Bill d a) :
    ‖z‖ ≤ Real.exp a := by
  obtain ⟨Z, hz, e⟩ := h
  refine hz.norm_le_exp_iff.mpr (Growth.of_le_scalePower ?_)
  have l : Ev i, high.radius i ≤ (PhysicalCascade.big 23 i)⁻¹ := by growth
  filter_upwards [e, b.roll, Ready.times, l] with i ei g t l
  refine Cad.norm_le fun s => ?_
  by_cases hs : s ∈ Ico (stop i) (PhysicalCascade.lastTime i)
  · have m : s ∈ PhysicalCascade.wakes i := ⟨le_trans (by norm_num) (t.1.trans hs.1), hs.2.le⟩
    apply SolX.norm_gev_le_iff.mpr
    rw [ei, indicator_of_mem hs]
    exact fun k => (g.price k m).shrink l
  · have hz : Z i s = 0 := DFunLike.coe_injective ((ei s).trans (indicator_of_notMem hs _))
    rw [hz, norm_zero]
    exact (scalePower_pos ..).le

variable [Ready]

lemma late_stage : Ico handoff Age.last ⊆ stage :=
  Ico_subset_Ico (le_trans (by norm_num) handoff_slot.1) le_rfl

def score [Vent] (f : 𝓡 → Trio FieldsAt) (t : FrameRegistration.Tm) :=
  cut handoff Age.last t (tone t.col (f t.col))

section
variable [Vent] [Louver] [Tracks] [Oiled]
variable {a : Leaf} {f : 𝓡 → Trio FieldsAt}

lemma Leaf.Writes.perform (h : a.Writes f) :
    ∃ z, Late a.plain z ∧ ∀ t, z t = AmbientField.score f t := by
  unfold AmbientField.score; rw [Age.last_eq]
  refine Clip.capture a.music (h.toSmooth.soft.mono fun _ hi => hi.continuous)
    (holds_of_all fun _ _ _ => rfl) _ ?_
  intro T ht
  have ht' : Hyper.mk T ∈ stage := late_stage (Age.last_eq.symm ▸ ht)
  exact h.rep (Hyper.projectsTo_mk.mp (during (stage_life ht'))) (stage_col ht')

lemma Leaf.Writes.performance [FarApart] (h : a.Writes f) :
    ∃ z, Late a.full z ∧ ∀ t, z t = AmbientField.score f t := by
  obtain ⟨z, l, s⟩ := h.perform
  refine ⟨z, l.congr ?_, s⟩
  filter_upwards [a.showtime, a.encore] with i e m t ht
  rw [← e, m t ht.1]; rfl

end

open Activation

class Playback [Cloud] [Nominal] : Prop where
  low : Early home Nominal.low
  high : Late home Nominal.high
  early (t) : Nominal.low t = cut 0.18 handoff t (Down.wind t)

omit [Scale] p [Downbeat] [Ready] in
theorem wav :
    WStep (FarApart Edition Tracks Oiled Downbeat.Ready Sunroof)
      (Nominal : Playback) := by
  filter_upwards with p
  intros
  obtain ⟨hi, L⟩ : ∃ z, Late home z := by
    obtain ⟨_, e, h⟩ := Edition.base
    rw [e]
    exact h.performance.imp fun _ h => h.1
  have low : ∃ z, Early home z ∧ ∀ t, z t =
    cut 0.18 handoff t (Down.wind t) := by
    rw [← Hyper.std_ofScientific]
    refine Clip.capture (fun i => Down.play low i) (Down.plays_low.mono fun _ h =>
      h.smooth.continuous) ?_ _ (fun T _ => Rep.atMk Down.wind_represents T)
    filter_upwards [Down.plays_low, Sunroof.handoff] with i h e t ht
    exact (h.note t).trans (e t ht.2.le).symm
  obtain ⟨lo, F, S⟩ := low
  let n : Nominal := ⟨lo, hi⟩
  exact ⟨n, ⟨F, L, S⟩⟩

end

/-!
## Binding the trial atmosphere

On the dispatched inputs the stage's clipped outputs match the
prints. This is proved at the finer level of actual velocity-space
representatives; we then use the prices to position the trial within
range of the nominal climate.
-/

open Read Vent Slot FrameRegistration.Mask
open StableCascade.FrameRegistration (lookFeed Tm)

variable {t : FrameRegistration.Tm}

/-! Reconciling the half-open slot masks with the print's continuous lines. -/

section
variable {h j : Line} {c : AsymptoticVector3} {m : 𝓡}

private lemma rate_zero : rate (diffuse h j c m t) = 0 := by
  simp [rate, diffuse, feed, cut]

private lemma raised (ht : t ∈ stage) (l : ¬ t < 1) :
    diffuse h j c m t =
      ((FrameRegistration.resize (h t.col), h t.col), (0, m, m), c, child j t.col, m) := by
  have h1 : t ∈ Ico 1 Age.last := ⟨not_lt.mp l, ht.2⟩
  have h2 : t ∈ Ico Tests.right Age.last :=
    ⟨Tests.right_lt.le.trans (le_trans (by norm_num) h1.1), h1.2⟩
  unfold diffuse feed cut
  unfold stage at ht; rw [mem_Ico] at ht h1 h2
  rw [ite_eq_left ht, ite_eq_left h2, ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]

variable [Vent] {b : Line}

private lemma song_first (mu : Mute j startup) (ht : t ∈ stage) (l : t < 1) (c m) :
    tone t.col (Text.lines b h j t.col) =
      mix t.col • reg narrow high ((diffuse h j c m t).1.1 - b t.col) +
      (1 - mix t.col) • reg wide high (diffuse h j c m t).1.2 := by
  have e := during (stage_life ht)
  have z := mu.child_eq_zero ((e.le Age.projectsTo_one l.le).trans
    (Slot.phi_zero.symm.trans_le (Slot.phi_mono (by norm_num [startup]))))
  dsimp only [tone, Text.lines, diffuse, feed]
  rw [z, map_zero, add_zero, map_smul, map_smul, cut, ite_eq_left (mem_Ico.mp ht)]
  rcases le_total Tests.right t with h | h
  · rw [cut, ite_eq_left (And.intro h ht.2)]
  · rw [MixLaw.narrow ((e.le Tests.moderate_right.represents h).trans right_early.le)]
    simp

private lemma song_last (ht : t ∈ stage) (l : ¬ t < 1) :
    tone t.col (Text.lines b h j t.col) =
      reg wide high (h t.col) + pole (1, Slot.center t.col) (child j t.col) := by
  have r := one_le_col ⟨not_lt.mp l, ht.2⟩
  rw [Text.lines_wide _ _ _ (MixLaw.times.2.2.le.trans r), tone]
  dsimp only
  rw [map_zero, zero_add]; rfl

end

section
variable [Vent]

private lemma dLine_tone (h j r s : Line) (m : Mute s startup) (ht : t ∈ stage) :
    dLine t (diffuse h j (Slot.center t.col) 1 t) (diffuse r s 0 0 t) =
      tone t.col (Text.lines 0 r s t.col) := by
  unfold dLine
  split_ifs with l
  · rw [song_first m ht l 0 0, Pi.zero_apply, sub_zero]
  · rw [rate_zero, rate_zero, add_zero, one_smul, zero_smul, add_zero, raised ht l, raised ht l,
      song_last ht l]
    dsimp only [dLate, position, Read.j]
    rw [show (0, 0) = (0 : Position) by rfl, map_zero, add_zero]

variable [Rig]

private lemma line_tone (b h j : Line) (m : Mute j startup) (ht : t ∈ stage)
    (base : Rig.narrowBase t = b t.col) :
    Read.line t (diffuse h j (Slot.center t.col) 1 t) = tone t.col (Text.lines b h j t.col) := by
  unfold Read.line
  split_ifs with l
  · rw [base, song_first m ht l (Slot.center t.col) 1]
  · rw [rate_zero, add_zero, one_smul, raised ht l, song_last ht l]; rfl

end

omit [Scale] p in
private lemma cut_congr {X : Type} [Zero X] [Scale] {a b t : FrameRegistration.Tm} {x y : X}
    (h : t ∈ Ico a b → x = y) :
    cut a b t x = cut a b t y := by
  unfold cut
  split
  · exact h ‹_›
  · rfl

variable [Downbeat]
open Downbeat Activation

private lemma match_post [Rig] [Vent] [Ready] {f} {res before after w}
    (r : Post (f, 0) res before after w) (eq : Rig.stop = handoff)
    {h j m} {c : FrameRegistration.Tm → AsymptoticVector3}
      (feed : ∀ t, FrameRegistration.lookFeed f t = diffuse h j (c t) m t)
    {lo : low.Wind} (L : ∀ t, lo t = cut 0.18 handoff t (before t))
    {F : Text} (A : ∀ t ∈ stage, after t = tone t.col (F t.col))
    {hi : high.Wind} (H : ∀ t, hi t = AmbientField.score F t) :
    w.2 = ((lo, hi), m, 0) := by
  refine Prod.ext (Prod.ext (MCad.ext (X := low.Vel) fun t => ?_)
    (MCad.ext (X := high.Vel) fun t => ?_)) (Prod.ext
    (r.viscosity.trans (congrArg (·.2.1.2.2) (feed 0))) (MCad.ext (X := 𝓡) fun t => ?_))
  · rw [r.low, eq]; exact (L t).symm
  · show _ = hi t
    rw [r.high, eq, H]
    apply cut_congr
    intro ht
    change after t + (0 : high.Wind) t = _
    rw [MCad.zero_apply, add_zero, A _ (late_stage ht)]
  · rw [r.rate]
    have hz : rate (FrameRegistration.lookFeed f t) = 0 := by rw [feed, rate_zero]
    change cut 1 Age.last t (rate (FrameRegistration.lookFeed f t)) = _
    rw [hz]; simp [cut]

section
wvariable Report Slate Mist.Prices Edition Downbeat.Ready FarApart
wvariable Tracks Oiled Dock

private lemma registered [Nominal] [Playback] [Rig.Defaults] {x} (hx : Stamp x) :
    ∃ z, Late (trial x) z ∧ env x = ((Nominal.low, z), 1, 0) := by
  obtain ⟨_, e, h, _⟩ := Edition.arm hx
  rw [e]
  obtain ⟨z, l, H⟩ := h.performance
  refine ⟨z, l, match_post (Report.post (toSky x)) Dock.stop
    (h := x.H) (j := x.J) (c := fun t => Slot.center t.col) (Slate.main hx) ?_ ?_ H⟩
  · intro t
    rw [Playback.early]
    exact cut_congr fun ht => by rw [locked_main hx
      ⟨le_trans (by norm_num) ht.1, ht.2⟩, add_zero, Rig.Defaults.seed]
  · intro t ht
    change Read.line t (FrameRegistration.lookFeed (dispatch x) t) = _
    rw [Slate.main hx]
    exact line_tone Mist.base x.H x.J (Mist.stamp_fee hx).mute ht (Rig.Defaults.narrow ht)

omit [FarApart] in
private lemma dotted [Pillar] {x} (hx : Stamp x) (c) :
    ∃ z, Late (turn c) z ∧ envDot x c = ((0, z), 0, 0) := by
  obtain ⟨_, e, h⟩ := Edition.turn c
  rw [e]
  obtain ⟨z, l, H⟩ := h.perform
  refine ⟨z, l, match_post (Report.push (toSky x) (draft c, 0)) Dock.stop
    (h := (bid c).h) (j := (bid c).j) (c := fun _ => 0) (Slate.dot c) ?_ ?_ H⟩
  · intro t
    rw [MCad.zero_apply, cut]
    exact (ite_eq_right_iff.mpr fun ht =>
      locked_wing c ⟨le_trans (by norm_num) ht.1, ht.2⟩).symm
  · intro t ht
    change dLine t (FrameRegistration.lookFeed (dispatch x) t)
      (FrameRegistration.lookFeed (draft c) t) = _
    rw [Slate.main hx, Slate.dot]
    exact dLine_tone x.H x.J (bid c).h (bid c).j (Mist.Prices.panel c).mute ht
end

private lemma holds {w lo hi v m} (l : Early w lo) (h : Late w hi)
    (r : Represents (fun _ => v) m) : Holds w ((lo, hi), m, 0) v := by
  obtain ⟨_, r1, e⟩ := l.plays
  obtain ⟨_, r2, d⟩ := h.plays
  exact ⟨_, (r1.prod r2).prod (r.prod Represents.zero), (e.and d).mono fun _ p => ⟨rfl, p⟩⟩

omit [Downbeat] in
private lemma climate [Nominal] {z g}
    (h : ‖z - Nominal.high‖ ≤ error (Grade.tolerance g)) :
    Activation.Climate g ((Nominal.low, z), 1, 0) := by
  refine ⟨?_, h, ?_, ?_⟩
  all_goals simp only [sub_self, norm_zero]; exact (Real.exp_pos _).le

omit [Scale] p [Downbeat] in
theorem issueBinding :
    WStep (FarApart Report Rig.Defaults Dock Playback Slate Pillar Edition
        TrajectoryColumnBounds.Prices Mist.Prices Theme.Schedule Downbeat.Ready Tracks Oiled)
      (: Binding) := by
  filter_upwards with p
  intros
  constructor
  · intro x hx
    obtain ⟨z, l, e⟩ := registered hx
    rw [e]
    refine holds (Playback.low.congr ?_) l Represents.one
    filter_upwards [Prices.match_arm hx, Theme.Schedule.early] with i hi early t ht
    exact (hi t (ht.2.trans early).le).symm
  · intro x c hx
    obtain ⟨z, l, e⟩ := dotted hx c
    rw [e]
    refine holds (Clip.zero ?_) l Represents.zero
    filter_upwards [Prices.dawn c, Theme.Schedule.early] with i hi early t ht
    exact hi t (ht.2.trans early).le
  · intro x c hx
    obtain ⟨z, _, e⟩ := dotted hx c
    rw [e]
  · intro x c hx
    obtain ⟨z, l, e⟩ := dotted hx c
    rw [e]
    refine max_le (max_le ?_ (l.fee (Prices.tangent c))) (max_le ?_ ?_)
    all_goals dsimp only; rw [norm_zero]; exact (Real.exp_pos _).le
  · intro x hx
    obtain ⟨z, l, e⟩ := registered hx
    rw [e]; exact climate (((l.sub Playback.high).fee (Prices.drop hx)).trans (by tfast))
  · obtain ⟨z, l, e⟩ := registered Pillar.stamp
    rw [e]; exact climate (((l.sub Playback.high).fee Prices.sharp).trans (by tfast))

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
