module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.ScoreWidth
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Scores
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.EReserve
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltedLayerRegistration
public import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# P apertures

On EP and P-only calendars, hoist the P slots for focus (beside
the isolated beacon) and halo (ordinary lanes).

These gates are decided from broad cutoffs, the slope grid and
angular roster. No knowledge of the preceding deformation required.
In particular E is not yet running; even the full aperture layout
can go into the EP support gates without a forward reference.

Padding the P score with E angles does not change its voices,
except for the possibility of supplying different tuning signals
on the enlarged symbol space.

`colours`: hoist both banners at once (using the E wicks as input),
checking Epic surface and dual-calendar gate licensing.
`FlagsP`: both layouts are the script-prescribed wicks; stands
(i.e. score-width budgets) in place for playback.

Paper III §§RO, RE, RP.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

open NonlinearStack LeadingFrame PolarPhase
open Material

variable {n J : ℕ} {I : Type}

/-! ## Spell the angles -/

private lemma key_pad {k m s} (h : Key P.slot k m s) :
    Key EP.slot (.inr k) (pAngles m) s where
  tick := h.tick
  here
    | .inl _ => Or.inl rfl
    | .inr i => (h.here i).imp_right fun g => ⟨congrArg embP g.1, g.2⟩

lemma meter_pad {c : Script n} {a} (h : Spelling c a P.slot) :
    Spelling c (pad a) EP.slot where
  clearance r := by
    obtain ⟨h₁, h₂⟩ := h.clearance r
    exact ⟨Nat.add_lt_add_left h₁ _, Nat.add_lt_add_left h₂ _⟩
  later := Nat.add_lt_add_left h.later _
  clock i := key_pad (h.clock i)
  probe i j hj := key_pad (h.probe i j hj)
  ni i := NearlyInternalOn.pi fun
    | .inl _ => .const 0
    | .inr k => (h.ni i).apply k

/-- Spell any of the clock or probe modes in its own slot. -/
lemma keyP (slot) {s} (hs : 1 ≤ s) {c j : 𝓡}
    (hc : c ∈ cInt ∧ ‖c‖ ≤ 1) (hj : j ∈ cInt ∧ ‖j‖ ≤ s) :
    Key P.slot (.main slot) (P.mode slot j c) s where
  tick := by simp [P.mode]
  here i := by
    unfold P.mode
    split_ifs with h
    · refine Or.inr ⟨h, ?_⟩
      cases i
      · exact ⟨cInt.one_mem, (norm_one).trans_le hs⟩
      · exact hj
      · exact ⟨hc.1, hc.2.trans hs⟩
      · exact hj
      · exact ⟨cInt.neg_mem hc.1, (norm_neg c).trans_le (hc.2.trans hs)⟩
      · refine ⟨cInt.mul_mem hc.1 hj.1, (norm_mul c j).trans_le ?_⟩
        exact (mul_le_mul hc.2 hj.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · exact Or.inl rfl

lemma ni_modeP (S : Set 𝓡) (slot c) : NearlyInternalOn (fun j => P.mode slot j c) S := by
  refine NearlyInternalOn.pi fun i => ?_
  unfold P.mode
  split_ifs
  · cases i
    · exact .const _
    · exact .id
    · exact .const _
    · exact .id
    · exact .const _
    · exact (NearlyInternalOn.const _).mul .id
  · exact .const _

private lemma k0 : (0 : 𝓡) ∈ cInt ∧ ‖(0 : 𝓡)‖ ≤ 1 := by simp

lemma selectorO (i : Fin 3) :
    -(i.val : 𝓡) ∈ cInt ∧ ‖-(i.val : 𝓡)‖ ≤ 1 :=
  ⟨cInt.neg_mem (natCast_mem _ _), Carve.norm_index i⟩

section

variable [p : Params]

lemma meterI [Badge] (hs : 1 ≤ ‖meshP.J‖) : Spelling scoreI angI P.slot where
  clearance r := by cases r
  later := Nat.lt_succ_self 0
  clock _ := keyP 0 le_rfl k0 k0
  probe _ _ hj := keyP 1 hs k0 ⟨hj.1, norm_key hj⟩
  ni _ := ni_modeP _ 1 0

lemma meterO [Farm] (hs : 1 ≤ ‖meshP.J‖) : Spelling scoreO angO P.slot where
  clearance _ := ⟨Nat.lt_succ_self 2, Nat.lt_succ_self 3⟩
  later := Nat.lt_succ_self 4
  clock i := keyP 4 le_rfl (selectorO i) k0
  probe i _ hj := keyP 5 hs (selectorO i) ⟨hj.1, norm_key hj⟩
  ni i := ni_modeP _ 5 (-i.val)

end

/-! ## Padding -/

lemma tick_pad (a : Angles KP n) (q) : (pad a).tick q = Sum.inr (a.tick q) := by
  cases q <;> rfl

lemma mode_pad (a : Angles KP n) (t) : (pad a).mode t = pAngles (a.mode t) := by
  cases t
  · funext k
    cases k <;> simp [Angles.mode, pad, pAngles, Pi.single_apply]
  · funext k
    cases k <;> simp [Angles.mode, pad, pAngles, Pi.single_apply]
  · rfl
  · rfl

namespace Script

variable [Params] (c : Script n) (a : Angles KP n)

private lemma padded_phase (z : Banner.Z KP) (m : KP → 𝓡) :
    pAngles m ⬝ᵥ (projectZ z).2 = m ⬝ᵥ z.2 := by
  simp [dotProduct, Fintype.sum_sum_type, pAngles, projectZ, projectAngles]

private lemma clock_pad (z : Banner.Z KP) (i) :
    (pad a).clock i ⬝ᵥ (projectZ z).2 = a.clock i ⬝ᵥ z.2 :=
  padded_phase z _

private lemma probe_pad (z : Banner.Z KP) (i j) :
    (pad a).probe i j ⬝ᵥ (projectZ z).2 = a.probe i j ⬝ᵥ z.2 :=
  padded_phase z _

private lemma atom_pad (z : Banner.Z KP) (t s) :
    c.atom (pad a) t s (projectZ z) = c.atom a t s z := by
  cases t
  · rfl
  · rfl
  · rfl
  · simp only [atom, probe, read, clock_pad]
    rfl

lemma voice_pad (q) (z : Banner.Z KP) {w : Reset PolarPhase.K} {v : Reset KP}
    (h₁ : w.1 (projectZ z) = v.1 z) (h₂ : w.2 (projectZ z) = v.2 z) :
    c.voice (pad a) w q (projectZ z) = c.voice a v q z := by
  cases q
  · rw [voice, voice, h₁]; rfl
  · rw [voice, voice, h₂]; rfl
  · simp only [voice, train, clock_pad]
    rfl
  · simp only [voice, song, wave, readHat, clock_pad, probe_pad]
    rfl

lemma gate_pad (q) (z : Banner.Z KP) (s m)
    (h : z ∈ (c.wick a q).gate P.slot s m) :
    projectZ z ∈ (c.wick (pad a) q).gate EP.slot (embP s) (pAngles m) := by
  refine ⟨?_, ?_⟩
  · rintro (k | k) hk
    · rfl
    · exact h.1 k fun e => hk (congrArg embP e)
  intro hl
  have hl' : (c.wick a q).lit z := by
    simpa only [Wick.lit, wick, curtain, atom_pad] using hl
  have emode k : (c.wick (pad a) q).mode (projectZ z) (.inr k) = (c.wick a q).mode z k := by
    cases q <;> simp only [wick, atom_pad, mode_pad] <;> rfl
  simpa [dotProduct, Fintype.sum_sum_type, pAngles, emode] using h.2 hl'

end Script

/-! ## Score sheet -/

section
omit [Scale]

/-- Render the cues on the P slots. -/
def sheet {X : Type*} (focus halo : Cue → X) (i : Slot 5) : X :=
  match i.val with
  | 0 => focus .clock
  | 1 => focus .probe
  | 2 => halo .one
  | 3 => halo .two
  | 4 => halo .clock
  | _ => halo .probe

lemma useO (q) : Cue.Use true q := by cases q <;> trivial

lemma sheet_pitchI {X : Type*} (f g : Cue → X) {q} (hq : Cue.Use false q) :
    sheet f g (pitchI q) = f q := by
  cases q
  · cases hq
  · cases hq
  · rfl
  · rfl

lemma sheet_pitchO {X : Type*} (f g : Cue → X) (q) :
    sheet f g (pitchO q) = g q := by cases q <;> rfl

lemma lt_pitchI (q) : pitchI q < 2 := by cases q <;> decide
lemma ge_pitchO (q) : 2 ≤ pitchO q := by cases q <;> decide

lemma sheet_cases {M : Slot 5 → Prop} (focus : ∀ q, Cue.Use false q → M (pitchI q))
    (halo : ∀ q, M (pitchO q)) (i : Slot 5) : M i := by
  fin_cases i
  exact focus .clock trivial
  exact focus .probe trivial
  exact halo .one
  exact halo .two
  exact halo .clock
  exact halo .probe

end

lemma tickI (q) : angI.tick q = .main (pitchI q) := by cases q <;> rfl
lemma tickO (q) : angO.tick q = .main (pitchO q) := by cases q <;> rfl

/-! ## Both widths -/

variable [p : Params] [Farm] [Badge]

abbrev spreadP : 𝓡 := cpowN (2.43 * p.B 360)

section
variable [Fintype I] [DecidableEq I]

def pennants (a : Angles I 1) (d : Angles I 3) : Slot 5 → Wick I :=
  sheet (scoreI.wick a) (scoreO.wick d)

/-- A transcription of the six slots on a banner. -/
structure PanelP (B : Banner I J) (f : Slot 5 → Slot J)
    (a : Angles I 1) (d : Angles I 3) : Prop where
  focus : Stand B scoreI a shoreI broad spreadP (price 353.1)
  halo : Stand B scoreO d shoreO broad spreadP (price 348)
  slotI (q) : B.slot (a.tick q) = f (pitchI q)
  slotO (q) : B.slot (d.tick q) = f (pitchO q)
  uses (k) : (pennants a d k).Uses B (f k)

lemma PanelP.good {B : Banner I J} {f a d} (h : PanelP B f a d)
    (i) : (pennants a d i).SetUp B (f i) := by
  refine ⟨?_, h.uses _⟩
  unfold pennants
  induction i using sheet_cases with
  | focus q hq =>
    rw [sheet_pitchI _ _ hq, ← h.slotI]
    exact h.focus.cellar.wick hq
  | halo q =>
    rw [sheet_pitchO, ← h.slotO]
    exact h.halo.cellar.wick (useO q)

variable [YardLaws] [HarmonicTransfer.FarApart] [Lamp] [RoomsP]

private lemma bothP {B : Banner I J} {a d f}
    (uses : ∀ k, (pennants a d k).Uses B (f k))
    (si : ∀ q, B.slot (a.tick q) = f (pitchI q))
    (so : ∀ q, B.slot (d.tick q) = f (pitchO q))
    (hw : B.W = yard 8) (hx : ∀ j, pr 406 ≤ ‖B.dx j‖)
    (ha : ∀ i, ‖spreadP‖ ≤ ‖B.da i‖)
    (hm : 1 ≤ ‖meshP.J‖ → Spelling scoreI a B.slot ∧ Spelling scoreO d B.slot) :
    PanelP B f a d := by
  have ds {v} (hv : v ∈ B.xdirs) : ‖v‖ ≤ (pr 406)⁻¹ :=
    Banner.xdirs_le (Real.exp_pos _) hx hv
  have hr : 1 < ‖spreadP‖ := by trop
  have hy : Canopy B broad spreadP := by
    refine ⟨hw.subset, ?_, hr, ?_, ?_, Subset.rfl, fun i => hr.le.trans (ha i)⟩
    · rw [Banner.Thick, hw]
      intro x y hx' hy
      apply YardLaws.stable hx'
      rw [add_sub_cancel_left]
      exact (ds hy.le).trans (by trop)
    · intro v hv
      change ‖_‖ ≤ (price 300)⁻¹
      trop [ds hv]
    · exact fun _ hv => (ds hv).trans (by trop)
  obtain ⟨h₁, h₂⟩ := hm (by trop [Lamp.gridP.norm])
  have hwid : 1 ≤ ‖widthP‖ := by unfold widthP; trop
  have key : ‖meshP.J‖ ≤ ‖spreadP‖ := by trop [Lamp.gridP.norm]
  exact ⟨⟨hy, h₁, fun _ _ i _ => ha i, key, sceneryI, by trop,
      sceneryI.dew hy (fun _ => .static hwid rfl rfl)⟩,
    ⟨hy, h₂, fun _ _ i _ => ha i, key, sceneryO, by trop,
      sceneryO.dew hy (fun _ => .static hwid rfl rfl)⟩, si, so, uses⟩
end

class FlagsP [CoupledStages.StageGeometry] [RP.BannerID] : Prop where
  ep : PanelP CoupledStages.banner embP (pad angI) (pad angO)
  rp : PanelP RP.banner id angI angO

private lemma layout_pair {B B'} (h : Surface EP.plan B) (h' : Surface P.plan B')
    (hw : B'.W = B.W)
    (hu : PanelP B embP (pad angI) (pad angO)) (hu' : PanelP B' id angI angO) :
    Paired B B' := by
  refine ⟨h, h', hw, ?_⟩
  intro z i m _
  have g : (pennants angI angO i).Uses B' i := hu'.uses i
  rw [g, hu.uses i, h.uses.slot, h'.uses.slot]
  unfold pennants
  induction i using sheet_cases with
  | focus q hq =>
    rw [sheet_pitchI _ _ hq, sheet_pitchI _ _ hq]
    exact scoreI.gate_pad _ q z _ m
  | halo q =>
    rw [sheet_pitchO, sheet_pitchO]
    exact scoreO.gate_pad _ q z _ m

variable [YardLaws] [HarmonicTransfer.FarApart] [Lamp] [RoomsP]

private lemma panelEP {B} (hb : EP.plan.Uses B) (hw : B.W = yard 8)
    (uses : ∀ k, (pennants (pad angI) (pad angO) k).Uses B (embP k)) :
    PanelP B embP (pad angI) (pad angO) := by
  refine bothP uses ?_ ?_ hw ?_ ?_ ?_
  · intro; rw [hb.slot, tick_pad, tickI]; rfl
  · intro; rw [hb.slot, tick_pad, tickO]; rfl
  · intro j
    rw [hb.dx]
    change _ ≤ ‖spatial _ _ j‖
    rw [norm_spatial]; split <;> trop
  · rintro (i | i) <;> rw [hb.da]
    · change _ ≤ ‖E.rate (E.slot i)‖
      trop [E.rungs (E.slot i)]
    · change _ ≤ ‖P.rate‖
      trop
  intro hs
  rw [hb.slot]
  exact ⟨meter_pad (meterI hs), meter_pad (meterO hs)⟩

private lemma panelRP {B} (hb : P.plan.Uses B) (hw : B.W = yard 8)
    (uses : ∀ k, (pennants angI angO k).Uses B k) :
    PanelP B id angI angO := by
  refine bothP uses ?_ ?_ hw ?_ ?_ ?_
  · intro; rw [hb.slot, tickI]; rfl
  · intro; rw [hb.slot, tickO]; rfl
  · intro j
    rw [hb.dx]
    change _ ≤ ‖spatial _ _ j‖
    rw [norm_spatial]; split <;> trop
  · intro
    rw [hb.da]
    change _ ≤ ‖P.rate‖
    trop
  intro hs
  rw [hb.slot]
  exact ⟨meterI hs, meterO hs⟩

end PressureFeedback.ApertureScript

/-! ## Hoist both banners -/

open Filter Set
open scoped Topology

namespace PressureFeedback

open PressureFeedback NonlinearStack Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise
open ApertureScript
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open HarmonicTransfer (FarApart)
open Material (Farm)

section
variable [Scale] [p : Params] [FarApart] [Material.Farm] [YardLaws]


variable [PolarPhase.Kit] [CoupledStages.StageGeometry] [RP.BannerID] [Badge] [FlagsP]

namespace CoupledStages

open Reserve
variable [Garland] [WickOK] [Hung]

private theorem epi (w : banner.W = yard 8) (c : banner.core = yard 6.28)
    (u : PolarPhase.EP.plan.Uses banner) : HasStageBounds := by
  have e (i) : (wick i).SetUp banner (PolarPhase.embE i) :=
    ⟨WickOK.good w u i, Hung.uses i⟩
  have covers : Wick.Covers banner := by
    intro i
    induction i using PolarPhase.cases with
    | e i => exact ⟨_, e i⟩
    | p i => exact ⟨_, FlagsP.ep.good i⟩
  have surf : PolarPhase.Surface PolarPhase.EP.plan banner := {
    uses := u
    annulus := by rw [w, c]; exact annulus_yard (by norm_num)
    gates := covers.gates (w.symm ▸ (YardLaws.isClopen _).isOpen)
  }
  refine ⟨w, c, surf, PolarPhase.Kit.ep surf, ?_⟩
  intro i x θ m hx lic hz hm
  rw [← WickOK.tick i]
  exact (e i).license hx lic hz hm

end CoupledStages

namespace RP

private theorem rpi (w : banner.W = yard 8) (c : banner.core = yard 7)
    (u : PolarPhase.P.plan.Uses banner) : Ink := by
  have covers : Wick.Covers banner :=
    fun i => ⟨_, FlagsP.rp.good i⟩
  have surf : PolarPhase.Surface PolarPhase.P.plan banner := {
    uses := u
    annulus := by rw [w, c]; exact annulus_yard (by norm_num)
    gates := covers.gates (w.symm ▸ (YardLaws.isClopen _).isOpen)
  }
  have k := PolarPhase.Kit.rp surf
  refine ⟨w, c, surf, k, covers.stable k.ok ?_ ?_⟩
  · have : ‖banner.dx‖ ≤ PolarPhase.pr 440 := by
      rw [u.dx, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
      intro i
      change ‖PolarPhase.spatial 435 440 i‖ ≤ _
      rw [PolarPhase.norm_spatial]; split <;> trop
    trop [this]
  · have : ‖banner.da‖ ≤ PolarPhase.pr 361 :=
      (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => (k.da i).2
    trop [this]

end RP
end

open ApertureScript CoupledStages.Reserve

theorem colours [PolarPhase.Kit] :
    WStep (FarApart YardLaws WickOK LeadingFrame.Lamp RoomsP)
      (CoupledStages.StageGeometry RP.BannerID Hung FlagsP
        CoupledStages.HasStageBounds RP.Ink : CoupledStages.Coupled) := by
  filter_upwards
  intros
  let w := PolarPhase.append wick (pennants (pad angI) (pad angO))
  let e : CoupledStages.StageGeometry :=
    ⟨PolarPhase.EP.plan.banner (yard 8) (yard 6.28) (fun i => (w i).gate PolarPhase.EP.plan.slot i)⟩
  let r : RP.BannerID :=
    ⟨PolarPhase.P.plan.banner (yard 8) (yard 7)
      (fun i => (pennants angI angO i).gate PolarPhase.P.plan.slot i)⟩
  have g (i) : (w i).Uses CoupledStages.banner i := rfl
  have d : Hung := ⟨fun i => by simpa [w] using g (PolarPhase.embE i)⟩
  have flags : FlagsP := {
    ep := panelEP (PolarPhase.EP.plan.uses ..) rfl (fun i => by simpa [w] using g (PolarPhase.embP i))
    rp := panelRP (PolarPhase.P.plan.uses ..) rfl (fun _ => rfl) }
  have f := CoupledStages.epi rfl rfl (PolarPhase.EP.plan.uses ..)
  have k := RP.rpi rfl rfl (PolarPhase.P.plan.uses ..)
  exact ⟨e, r, d, flags, f, k, ⟨layout_pair f.surface k.surface rfl flags.ep flags.rp⟩⟩

end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
