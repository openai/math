module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Plant
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Pulse
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.TwoRoomGeometry

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Track
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Alignment
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Loom

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Grid
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Narrow
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Paint
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.ShellPhysical
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Memory.SyntheticAnalyticityThroughShells
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Rates

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Read
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Peel

/-!
# Installing a theater

We use:

* pulse geometry of Paper I and its single rich Winding
* the polar Memory, including the evaluation-rate estimate
* its realization by Leray via shells
* high-order symmetrization and aliasing
* Deck playback results and scene identification
* the peeling property

At this point no more analytic work is needed for the theater claims; we
are assembling compatible choices of gears and bandwidths.

There are three parts.

* With the one-comparison identities (see `Reads`), pages link up by the
  deck-frame conjugacies.
* We give the scenes from the tiled memory. The crucial application of
  the rate theorem is here: with the choice of notch matching cycle size,
  we get aliasing and correction, hence peeling.
* Assemble. Use a genuine memory and its sparsity shade to guide
  selection of a cyclic loom. This lets us keep the extra compatibility
  for Paper III: pair sparsity relative to this very shade.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.LaunchDepth
open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped FastCol Asymptotic.Hyper

section
variable [Scale] {T : Theater} {W ε : ℝ}

/-! ## Aligning the pages -/

section

variable {r : 𝓡} {e : EvalParams}

namespace Theater.Reads

lemma realizes_tape (h : T.Reads r e)
    {U a b} (hc : T.D.Can r U T.L.tick T.L.d.cap a b) (δ)
    {i} (hi : i < U.length) {t} (ht : t ∈ collar) :
    (((T.reader r δ).tape U).scene (i, t)).Realizes e
      (T.D.Y r δ (U.get i).atom t) := by
  rw [tape_scene _ _ _ hc.performs hi]
  exact h.realizes δ (hc.depth hi) ht

lemma fitted {k : Scene} {Y} (h : k.Realizes e Y) :
    k.FitsChart e Y := ⟨h.chart, Y, 1, 0, h, by simp, by simp⟩

variable (hf : T.Frame W ε)
include hf

lemma page {i} (hi : i ≤ T.L.passes) (h : T.Reads (T.base r i) e) :
    ((T.skein r).page i).OK e where
  safe := h.safe 0
  short := (hf.laws.short hi).1

variable {e' : EvalParams}

lemma align (hr : ‖r‖ = 1) {i} (hi : i < T.L.passes)
    (h : T.Reads (T.base r (i + 1)) e) (h' : T.Reads (T.base r i) e') :
    Page.Align e e' T.pass ((T.reader (T.base r (i + 1)) 0).tape (T.L.graft i))
      ((T.reader (T.base r i) 0).tape (T.L.short i)) := by
  have hl : (T.L.graft i).length = (T.L.short i).length :=
    Hyper.length_prependAll ..
  refine ⟨hl, fun hi' => congrArg Hyper.col (Hyper.get_prependAll _ (hl ▸ hi')).1, ?_⟩

  rintro ⟨j, t⟩ ⟨hj : j < (T.L.graft i).length, ht⟩
  have hj' := hj.trans_eq hl
  have hc := hf.can_graft (hf.base_norm hr (i + 1)) hi
  have hc' := hf.can_short (hf.base_norm hr i) hi.le
  refine ⟨_, _, fitted (h.realizes_tape hc 0 hj ht), fitted (h'.realizes_tape hc' 0 hj' ht), ?_⟩
  intro b x _
  symm
  have fit := hf.fits_dcap.mono (hc'.depth hj').le
  rw [Excursion.Loom.graft, (Hyper.get_prependAll _ hj').2, hf.alignment.Y_prepend _ fit
    (hf.fits_stem hf.loom.passes), Excursion.Loom.length_stem,
      Excursion.Loom.steps_one, ← hf.base_eq _ hi]
  rfl

lemma above (hr : ‖r‖ = 1) {d} (hd : T.Ladder d)
    {i} (hi : i < T.L.passes) (h : T.Reads (T.base r (i + 1)) (d (i + 1)))
    (h' : T.Reads (T.base r i) (d i)) :
    ((T.skein r).page (i + 1)).Above (d (i + 1)) (d i) T.pass ((T.skein r).page i) where
  ok := hf.pass_ok (hd.room hi)
  L_eq := hd.L hi
  R_eq := hd.R hi
  graft := (hf.laws.graft hi).1
  join := (hf.laws.join hi).1
  align := h.align hf hr hi h'

end Theater.Reads
end

/-! ## Scene rates to reader laws -/

structure Seed where
  P : Profile
  stride : Hyper ℕ
  sh : Shade 𝓡

variable {S : Seed}

def grown (S : Seed) (D : Deck) (L : Excursion.Loom) : Theater where
  D := D
  L := L
  scene r δ := (((D.memory S.P).screen S.stride r).actual D.s L.d.cap δ).scene

structure Planted (T : Theater) (S : Seed) (W ε : ℝ) : Prop where
  frame : T.Frame W ε
  reader (r δ) : T.reader r δ =
    ((T.D.memory S.P).screen S.stride r).actual T.D.s T.L.d.cap δ
  actual : (T.D.memory S.P).Actual
  steps : (T.D.memory S.P).Steps S.stride
  sparse : (T.D.memory S.P).Sparse S.sh
  notch : Notch S.sh T.L.d.w.scheme.n

structure Rooted (T : Theater) (S : Seed) (W ε : ℝ) (r : 𝓡) (e : EvalParams) : Prop
    extends Planted T S W ε where
  pos : 0 < r
  norm : ‖r‖ = 1
  len : T.L.turns ^ 3 ≤ e.L

abbrev scr (T : Theater) (S : Seed) (r : 𝓡) := (T.D.memory S.P).screen S.stride r

namespace Rooted
variable {r : 𝓡} {e : EvalParams} (h : Rooted T S W ε r e)
include h

lemma realizes [NearlyInternal.ColKernelTheory] (δ) {s} (hs : T.L.d.allowed s) {t} (ht : t ∈ collar) :
    (T.scene r δ s t).Realizes e (T.D.Y r δ s t) := by
  change ((T.reader r δ).scene s t).Realizes _ _
  rw [h.reader]
  exact h.actual.realizes h.steps h.pos h.norm e
    (Screen.visit_actual_valid h.frame.fits_dcap δ hs ht).angle
    (h.frame.fits_dcap.mono hs.le)
    (Screen.sighting _ δ hs t)

lemma screen : (scr T S r).OK e T.L.d.cap :=
  h.actual.good.screen_ok h.steps h.pos h.norm h.frame.fits_dcap
    (le_trans h.frame.len_dcap.le h.len)

lemma safe [NearlyInternal.ColKernelTheory] (δ) : (T.reader r δ).Safe e true := by
  refine ⟨?_, fun _ _ ha _ ht => ⟨_, h.realizes δ ha ht⟩⟩
  rw [h.reader]
  exact h.screen.actual h.frame.fits_dcap δ

lemma plot (δ) {s} (hs : T.L.d.allowed s) {t d}
    (hd : ‖d‖ ≤ T.D.width) :
    Scene.Plot e (fun z => T.scene r δ s (t + z * d)) := by
  change Scene.Plot e (fun z => (T.reader r δ).scene s (t + z * d))
  rw [h.reader]
  let v := fun z : 𝓡 =>
    (Screen.visit s (t + z * d)).turn (T.D.s.ripple 0 T.L.d.cap δ)
  refine h.actual.good.scene_plot h.steps r .clear e
    (h.frame.fits_dcap.mono hs.le) (v := v) ?_
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro z _
    exact (Screen.ni_angle (NearlyInternalOn.const s) NearlyInternalOn.id (fun _ => t + z * d)).add
      (T.D.s.ni_ripple 0 h.frame.fits_dcap δ)
  · intro i _
    simp only [v, Visit.turn_angle, Screen.visit_angle, sub_self]
    exact (BDisc.const _).weaken (by simp)
  · have b : BDisc (fun z => z * d) T.D.width :=
      (BDisc.id.mul (BDisc.const d)).weaken (by simpa only [one_mul])
    simp only [v, Visit.turn_time, Screen.visit, Excursion.Screen.time, zero_mul, add_zero]
    split
    · simpa only [add_sub_cancel_left] using! b
    · simpa only [sub_sub_sub_cancel_left, sub_add_cancel_left] using! b.neg

def rates : Rate.Setup e T.D.s T.L.d (scr T S r) :=
  ⟨_, h.frame.loom.drum, h.frame.m, h.frame.fits_dcap, h.screen,
    h.actual.good.tint h.sparse h.steps h.frame.fits_dcap h.pos.ne' e, h.notch⟩

variable [NearlyInternal.ColKernelTheory]

lemma reads : T.Reads r e where
  safe := h.safe
  ni := by
    rw [show T.reader r = _ from funext (h.reader r)]
    exact h.screen.ni_actual h.frame.fits_dcap
  realizes := h.realizes
  plot δ _ hs _ _ := h.plot δ hs
  aliasing hf sym _ hF _ hw δ _ hu := by
    rw [h.reader, h.reader]
    exact h.rates.offset_eq hF hw hf sym hu δ

lemma correction (δ) {i} (hi : i < T.L.passes) :
    (T.reader r δ).Correction e (T.L.correction i) := by
  have hc : (T.reader r δ).Correction e (T.L.closed i) := by
    rw [h.reader]
    exact h.rates.correction h.frame.loom.stencil h.frame.loom.peels
      (h.frame.laws.child hi.le) δ
  intro w F hw hF h0 f0 Q hg wl fl u hu
  obtain ⟨lace, eq⟩ := hc w F hw hF h0 f0 Q hg wl fl u hu
  have ok := (h.safe δ).ok
  have same := h.frame.laws.same ((T.reader r δ).diskAction e F) rfl
    (ok.diskAction_laws hF) hi
  have agree := (Reader.diskAction_agrees ..).mp (same hu hw)
  exact ⟨fun z hz => (agree z hz).symm ▸ lace z hz,
    fun j hj => (j.eval_congr agree).trans (eq j hj)⟩

end Rooted

variable [NearlyInternal.ColKernelTheory]

lemma liftoff (hp : Planted T S W ε) : T.Law W ε := by
  have hf := hp.frame
  refine ⟨hf, ?_, ?_⟩
  · intro r p n e hl; exact (Rooted.mk hp p n hl).reads
  intro r p n e he
  have root {i} (hi : i ≤ T.L.passes) :=
    Rooted.mk hp (hf.base_pos p i) (hf.base_norm n i) (he.room hi)
  constructor
  · exact fun hi => (root hi).reads.page hf hi
  · exact fun hi => (root hi).reads.above hf n he hi (root hi.le).reads
  · intro i hi
    exact Page.peels_of_correction ((root hi).correction 0 hi)

end

/-! ## Supply the theater -/

lemma Deck.exists_law [Play.API] [Scale] {W ε w h : ℝ}
    (hb : Play.Budget W ε w h) : ∃ D : Deck, D.Law W ε ∧ D.width = w := by
  obtain ⟨t, r, p, n, l⟩ := buildTwin
  obtain ⟨P, hP⟩ := Play.exists_pulse hb p n.le l.request
  exact ⟨⟨t, P, w⟩, ⟨⟨_, l⟩, hP⟩, rfl⟩

variable [Play.API] [NearlyInternal.ColKernelTheory]

theorem install_painted [Scale] {D : Deck} {W ε a : ℝ} {p : ℕ} (hd : D.Law W ε)
    (hp : 0 < p) (ha : 1 < a) :
    ∃ T : Theater, T.Law W ε ∧ T.D = D ∧ T.L.passes = p ∧ T.L.turns = a ∧ T.Painted := by
  obtain ⟨_, l⟩ := hd.twin
  obtain ⟨P, h⟩ := Memory.exists_actual D.s D.backdrop l.law
    hd.aligned.backdrop
  change (D.memory P).Actual at h
  obtain ⟨sh, n, big, small, notch, sparse⟩ := h.good.sparse
  obtain ⟨j, stride⟩ := (D.memory P).exists_steps

  obtain ⟨L, v, m, eq, i, t⟩ := Loom.choose D.s big.pos small hp ha

  let S := Seed.mk P j sh
  let T := grown S D L
  subst n
  have plant : Planted T S W ε :=
    ⟨⟨hd, v, hd.replay, hd.aligned, Loom.Valid.laws v, m⟩, fun _ _ => rfl, h, stride, sparse, notch⟩
  refine ⟨T, liftoff plant, rfl, i, t, ?_, P, sh, notch, h.good, sparse, h.pair_sparse sparse⟩
  intro r hr hn e hl
  exact (Rooted.mk plant hr hn hl).correction

public theorem colorAPI : ColorAPI where
  install := install_painted
  build hb hp ha := by
    obtain ⟨D, hd, w⟩ := Deck.exists_law hb
    obtain ⟨T, h, d, p⟩ := install_painted hd hp ha
    exact ⟨T, h, d.symm ▸ w, p⟩

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
