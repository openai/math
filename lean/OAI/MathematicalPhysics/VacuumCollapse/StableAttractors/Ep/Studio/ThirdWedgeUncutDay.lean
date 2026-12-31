module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutPress
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadMailAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSafe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutClimate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.ThirdRibbonMatchLiftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTrialAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitDraftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeContractAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeInverse

/-!
# Assembling epoch hypotheses for the uncut solution

First discharge the input on messages of `Couple`, then bring together the
assumptions used in `Press`. `today` supplies a `Seal` at every
admissible knob.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance EvRW Tactic.Generic

open ER Wedge
open scoped Accelerate FastAdditive

section Fixed
variable [Epoch]

open Filter Topology

/-! ## Message input

Use the read station for the low message. `safety` controls supports
and is vastly smaller than rim width.
-/

private structure LetterRoom [Cur] : Prop where
  weights : Weights rates
  margin : safety < 0.0005 * rimWidth

private theorem room (h : Rims) : Ev LetterRoom := by
  obtain ⟨_, hp⟩ := h.point
  evt [hp, h.widthLarge 1e12, h.widthSafe 2] with hp hw hs
  refine ⟨(hp.drum lv95).sturdy.weights, ?_⟩
  rw [sq_abs] at hs
  linarith only [hs, hw, sq_nonneg (safety - 1e4)]

private theorem LetterRoom.fitsLow [Cur] (h : LetterRoom)
    {m : Source.Profile} (hm : SafeMail m) :
    Tail.FitsLow (drum 100) m := by
  intro x hx
  have hl : (drum 100).lower ≤ -safety := by
    simp only [drum, play]
    linarith only [h.margin, rimWidth_pos]
  refine le_trans (mul_le_mul_of_nonneg_right hl (h.weights.rho_nonneg _)) ?_
  rw [neg_mul]
  exact (neg_le_neg (hm x hx).2.2).trans (neg_abs_le _)

private theorem LetterRoom.cusp [Cur] (h : LetterRoom)
    (x : Draft) (hm : SafeMail x.msg) (y : X 4) (hy : y ∈ (drum 95).punct)
    (hv : 0.0005 * rimWidth * (drum 95).ρ y ≤ |(drum 95).v y|) :
    x.host =ᶠ[𝓝 y] x.rem := by
  have silent : ∀ᶠ z in 𝓝 y, Tail.Silent (drum 95) SafeMail z :=
    Tail.silent_abs (D := drum 95) rfl h.weights h.margin (fun _ g x hx => (g x hx).2.2) hy hv
  filter_upwards [silent] with z hz
  unfold Draft.host Cfg.host
  rw [Pi.add_apply]
  apply add_eq_left.mpr
  exact (hz cfg (fun _ => x.msg) (fun _ => hm) Δ).2 _ _

private theorem read_bound [Ladder] {x : ℋ (GateAddr → X 4)}
    (hsafe : MailSafe) (hr : Rims) (rule : MailRule x readMail)
    {k : ℋ ReadKnob} (hk : Ev (‖k‖ ≤ 1)) :
    spool.Msg 1 (readMail k) := by
  have hs : Ev (SafeMail (readMail k)) := hsafe.readMail.mono (fun h => h _)
  constructor
  · evt [room hr, hs] with h hs; exact h.fitsLow hs
  · obtain ⟨hs₁, hs₂⟩ := safety_bound
    constructor
    · intro x hx
      have h : Ev (‖x‖ ≤ safety) := by evt [hs, hx]; exact (hs x hx).1
      dominance only [hs₁, h]
    · intro x hx
      have h : Ev (safety⁻¹ ≤ ‖X.tail x‖) := by evt [hs, hx]; exact (hs x hx).2.1
      dominance only [hs₁, hs₂, h]
  · have hmm : Packet.LeanMail (readMail k) := rule.mail k hk
    obtain ⟨f, _, he, hb, _⟩ := hmm 0
    have he' : Ev (f = readMail k) := he
    intro x _
    evrw [← he']
    apply (hb x).cost
    intro i
    change K.g.Dom (1 : ℋ ℝ) RI
    dominance only

end Fixed

/-- Input on messages. Small size from the read gain; support margin from rim estimates. -/
private theorem letters : Usually Letters := by
  generic e =>
    have : Ladder := demand% ladder
    have hs := demand% mailSafe
    have hr := demand% rims
    have rm := demand% readMail_rule
    constructor
    · evt [room hr, hs.msgOn] with h hmsg
      intro k x he
      exact h.cusp x (by rw [he]; exact hmsg k)
    · exact rm.valid.mono (fun h k => h _)
    · intro k hk
      have hk' : Ev (‖k.2‖ ≤ 1) :=
        hk.mono fun hk => (le_max_right ‖k.1‖ ‖k.2‖).trans hk
      have h := (read_bound hs hr rm hk').const_smul readGain
      change spool.Msg _ (station.profile + readGain • readMail k.2 - station.profile)
      simp only [add_sub_cancel_left]
      exact h.mono (fun t => by
        change K.g.Dom (readGain * 1) (ε 0.64)
        unfold readGain ε; dominance only)
    · intro k l hk a
      -- Normalize knob difference at ε(a) first.
      have hn : K.Negl (l.2 - k.2) := by
        have h : Ev (‖l.2 - k.2‖ ≤ ‖k - l‖) := by
          apply Ev.all; intro
          rw [norm_sub_rev k l]
          exact le_max_right ‖l.1 - k.1‖ _
        dominance only [hk, h]
      let q : ℋ ReadKnob := (ε a)⁻¹ • (l.2 - k.2)
      have hq : Ev (‖q‖ ≤ 1) := by unfold q ε; dominance only [hn]
      have he : Ev (msgOn l - msgOn k = (readGain * ε a) • readMail q) := by
        evt [ε_pos a, rm.linear] with hp hlin
        have he : ε a • q = l.2 - k.2 := smul_inv_smul₀ hp.ne' _
        unfold msgOn
        rw [add_sub_add_left_eq_sub, ← smul_sub, mul_smul, ← hlin.map_smul, he, hlin.map_sub]
      evrw [he]
      exact ((read_bound hs hr rm hq).const_smul _).mono (fun t => by
        change K.g.Dom (readGain * ε a * 1) (ε a)
        unfold readGain ε; dominance only)

/-! ## Assembly -/

open Ribbon Filter

/-- Epoch-level conjunction enabling the uncut construction. -/
theorem today : Usually (StudioOK ∧ Climate ∧ Ladder) := by
  filter_upwards [ladder, climate, workshop, reels, letters, slowInversion,
    Stitch.smooth_lift, plannable, txPrep, txTrials] with _
    ld cl shop rs msgs inv lift plan prep tx
  exact ⟨⟨⟨lift, tx, plan, prep.metric⟩, shop, rs, inv, msgs⟩, cl, ld⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
