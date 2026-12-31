module

import OAI.NumberTheory.Langlands.Splits
public import OAI.NumberTheory.Langlands.FundamentalCurve.DisplacementAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.DisplacementBench
public import OAI.NumberTheory.Langlands.FundamentalCurve.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.BraidPrep
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
public import OAI.NumberTheory.Langlands.Profile.Splits
public import OAI.NumberTheory.Langlands.PointBand
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactReadings
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetSpectator
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TraceInstance
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Slot sweeps refine.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level Topology
open scoped Ac

variable {B : Base}



namespace Disp

variable {T : Tower B} [T.Valid] {q : LieQuotient T.K}
variable {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

theorem speaks (hl : (lie q).IsTape l) : l.Speaks (T.motion q) := by
  obtain ⟨m,hm,p,ph⟩ := hl.compatible
  refine ⟨hl.full, m, ph, ?_⟩
  have tr := (p.transition_iff (T.proj_motion q) hm (.id _)).2 rfl
  filter_upwards [tr.event] with p hp
  ext e
  exact congrArg Prod.snd (hp e)

variable [B.Valid]

theorem prep [BraidPrepTheory] (hl : (lie q).IsTape l) : l.BraidPrep :=
  braidPrep (speaks hl)

variable [SecondCountableTopology T.K] [JetLevelAPI]

theorem setup (hl : (lie q).IsTape l) : SlotSetup l (lie q).sample :=
  SlotSetup.ofFirm hl.jetSetup hl.full (fun _ => hl.firm)

variable [Ambient B.R] [SlotJetAPI]

theorem slotJets (hl : (lie q).IsTape l) : SlotJetTheory .all l (lie q).sample :=
  (setup hl).slotJets

theorem all (hl : (lie q).IsTape l) : ((lie q).stage false).AllSlots l :=
  (slotJets hl).all false (by simp)

theorem horiz (hl : (lie q).IsTape l) :
    ((lie q).stage false).Horizontal (lie q).sample :=
  (slotJets hl).horiz false (by simp)

theorem exactJet (hl : (lie q).IsTape l) :
    ((lie q).stage false).ExactJetLaws ((lie q).stage false) l (lie q).sample :=
  (slotJets hl).exactJet (horiz hl) (horiz hl).toValid


theorem split (hl : (lie q).IsTape l) {w a b c}
    (ha : l.slots.GOK w a b) (hb : l.slots.GOK w b c) :
    ((lie q).slotSweep l w a c).Split
      ((lie q).slotSweep l w b c) ((lie q).slotSweep l w a b) where
  factor := by simp only [slotSweep]; ring
  short X := ⟨_, _, (exactJet hl).exact ((all hl).gok ha) ((all hl).gok hb) X⟩


theorem refines : (lie q).Refines (lie q).slotSweeps := by
  rintro p trans small _ ⟨r,t,l,w,a,b,hl,h,rfl⟩
  refine ((setup hl).slot_splits (fun _ => hl.firm) w).induction (fun a b => p ((lie q).slotSweep l w a b))
    ?_ ?_ h.left h.right h.le
  · intro a b c ha hb hc hab hbc h₁ h₂
    have h : l.slots.GOK w a b := ⟨ha,hb,hab⟩
    have k : l.slots.GOK w b c := ⟨hb,hc,hbc⟩
    exact trans _ (hl.slotSweep_mem ⟨ha,hc,hab.trans hbc⟩)
      _ (hl.slotSweep_mem k) _ (hl.slotSweep_mem h) (split hl h k) h₂ h₁
  · intro z
    obtain ⟨U,hU,d,hd,t⟩ := small z
    obtain ⟨V,hV,hVU⟩ := exists_mem_nhds_isClosed_subset hU
    exact ⟨V,hV,d,hd,fun _ _ ha hb hab h₁ h₂ => t _ (hl.slotSweep_mem ⟨ha,hb,hab⟩)
      ⟨(closure_minimal h₁ hVU.1).trans hVU.2,h₂⟩⟩


variable [BandAPI] [IntervalAPI] [TraceKit B.R]

theorem sound (s : (lie q).Sweep) (hs : s ∈ (lie q).slotSweeps) : s.Sound := by
  obtain ⟨_,t,l,_,_,_,hl,ok,rfl⟩ := hs
  have g := (all hl).gok ok
  have p := exactJet hl
  have band := BandAPI.band (setup hl) (fun _ => hl.firm)
  exact {
    point X _ x h := band.jet_zero ok x X h
    spectator x s := p.jet_spectator (horiz hl).toValid g
      (x.trace_reading s) (x.trace_spectator s)
    factor := mul_nonneg band.mult_pos.le (sub_nonneg.mpr (Profile.moment_le_moment ok.le))
    total X _ := ((p.hasJet g).valid.affine X).trans (by
      rw [IsTorsion.rk_eq, mul_zero, add_zero]; rfl)
  }

end Disp
end OAI.NumberTheory.Langlands.FundamentalCurve
